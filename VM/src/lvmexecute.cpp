// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
// This code is based on Lua 5.x implementation licensed under MIT License; see lua_LICENSE.txt for details
#include "lclass.h"
#include "lvm.h"

#include "lstate.h"
#include "ltable.h"
#include "lfunc.h"
#include "lstring.h"
#include "lvecsimd.h"
#include "lgc.h"
#include "lmem.h"
#include "ldebug.h"
#include "ldo.h"
#include "lbuiltins.h"
#include "lnumutils.h"
#include "lbytecode.h"

#include <string.h>

LUAU_FASTFLAGVARIABLE(DebugLuauUserDefinedClassesRuntime)
LUAU_FASTFLAG(LuauRuntimeFeedback)

// Disable c99-designator to avoid the warning in computed goto dispatch table
#ifdef __clang__
#if __has_warning("-Wc99-designator")
#pragma clang diagnostic ignored "-Wc99-designator"
#endif
#endif

// When working with VM code, pay attention to these rules for correctness:
// 1. Many external Lua functions can fail; for them to fail and be able to generate a proper stack, we need to copy pc to L->ci->savedpc before the
// call
// 2. Many external Lua functions can reallocate the stack. This invalidates stack pointers in VM C stack frame, most importantly base, but also
// ra/rb/rc!
// 3. VM_PROTECT macro saves savedpc and restores base for you; most external calls need to be wrapped into that. However, it does NOT restore
// ra/rb/rc!
// 4. When copying an object to any existing object as a field, generally speaking you need to call luaC_barrier! Be careful with all setobj calls
// 5. To make 4 easier to follow, please use setobj2s for copies to stack, setobj2t for writes to tables, and setobj for other copies.
// 6. You can define HARDSTACKTESTS in luaconf.h which will aggressively realloc stack; with address sanitizer this should be effective at finding
// stack corruption bugs
// 7. Many external Lua functions can call GC! GC will *not* traverse pointers to new objects that aren't reachable from Lua root. Be careful when
// creating new Lua objects, store them to stack soon.

// When calling luau_callTM, we usually push the arguments to the top of the stack.
// This is safe to do for complicated reasons:
// - stack guarantees EXTRA_STACK room beyond stack_last (see luaD_reallocstack)
// - stack reallocation copies values past stack_last

// All external function calls that can cause stack realloc or Lua calls have to be wrapped in VM_PROTECT
// This makes sure that we save the pc (in case the Lua call needs to generate a backtrace) before the call,
// and restores the stack pointer after in case stack gets reallocated
// Should only be used on the slow paths.
#define VM_PROTECT(x) \
    { \
        L->ci->savedpc = pc; \
        { \
            x; \
        }; \
        base = L->base; \
    }

enum class LatchResume : uint8_t
{
    Dispatch,
    Call,
    CallFb,
    Return,
    ForNLoopGc,
    ForNLoop,
    ForGLoopGc,
    ForGLoop,
    JumpBackGc,
    JumpBack,
    JumpXGc,
    JumpX,
    FastPCall,
};

// To avoid VM_PROTECT(luaC_checkGC(L)) overhead for cases where GC step is not needed
#define VM_CHECK_GC(x, resume) \
    { \
        if (luaC_needsGC(L)) \
        { \
            L->ci->savedpc = pc; \
            luaC_step(L, true); \
            base = L->base; \
            VM_CHECK_DOUBLE_VEC_LATCH_RESUME(resume); \
        } \
    }

// Some external functions can cause an error, but never reallocate the stack; for these, VM_PROTECT_PC() is
// a cheaper version of VM_PROTECT that can be called before the external call.
#define VM_PROTECT_PC() L->ci->savedpc = pc
#define VM_ASSERT_PC(pc) LUAU_ASSERT(unsigned(pc - L->ci->p->code) < unsigned(L->ci->p->sizecode));

static LUAU_NOINLINE void callfastluddirectfieldaliased(lua_UserdataDirectFieldGet fn, const TValue* rb, void* resultarg)
{
    TValue vcopy = *rb;
    fn(&vcopy, resultarg);
}

static LUAU_NOINLINE void invokedirectaccesslud(
    lua_UserdataDirectAccess fn,
    lua_State* L,
    const TValue* self,
    int atom,
    uint16_t* cachedslot,
    int utag
)
{
    TValue vcopy = *self;
    fn(L, &vcopy, atom, cachedslot, utag);
}

static LUAU_NOINLINE int invokedirectnamecalllud(
    lua_UserdataDirectNamecall fn,
    lua_State* L,
    const TValue* self,
    int atom,
    uint16_t* cachedslot,
    int utag
)
{
    TValue vcopy = *self;
    return fn(L, &vcopy, atom, cachedslot, utag);
}

// Case-insensitive vector component lookup ("x"/"y"/"z"[/ "w"]) returning 0..LUA_VECTOR_SIZE-1 or -1.
static LUAU_FORCEINLINE int veccomponent(const char* name)
{
    int ic = (name[0] | ' ') - 'x';
#if LUA_VECTOR_SIZE == 4
    // 'w' is before 'x' in ascii, so ic is -1 when indexing with 'w'
    if (ic == -1)
        ic = 3;
#endif
    return (unsigned(ic) < LUA_VECTOR_SIZE && name[1] == '\0') ? ic : -1;
}

#define VM_REG(i) (LUAU_ASSERT(unsigned(i) < unsigned(L->top - base)), &base[i])
#define VM_KV(i) (LUAU_ASSERT(unsigned(i) < unsigned(L->ci->p->sizek)), &k[i])
#define VM_UV(i) (LUAU_ASSERT(unsigned(i) < unsigned(cl->nupvalues)), &cl->l.uprefs[i])

#define VM_PATCH_OP(pc, op) *const_cast<Instruction*>(pc) = (uint8_t(op) | (0xffffff00u & *(pc)))
#define VM_PATCH_C(pc, slot) *const_cast<Instruction*>(pc) = ((uint8_t(slot) << 24) | (0x00ffffffu & *(pc)))
#define VM_PATCH_E(pc, slot) *const_cast<Instruction*>(pc) = ((uint32_t(slot) << 8) | (0x000000ffu & *(pc)))
#define VM_PATCH_AUX(pc, slot) *const_cast<Instruction*>(pc) = uint32_t(slot)
#define VM_PATCH_AUX_SLOT(pc, k, slot) *const_cast<Instruction*>(pc) = ((k) | (uint32_t(slot) << 16))

static LUAU_NOINLINE bool executegettableksuserdataorlud(lua_State* L, const Instruction* pc, TValue* ra, TValue* rb, TValue* kv)
{
    Instruction insn = *(pc - 2);
#if LUA_VECTOR_DOUBLE == 1
    L->ci->savedpc = pc;
    DirectFieldResult dfr{L, ra};
    void* resultarg = &dfr;
#else
    void* resultarg = ra;
#endif

    if (ttisfathandle(rb))
    {
        LuauExtState* ext = L->global->ext;
        LuaTable* dispatch = ext ? ext->fathandledirectfields[fathandlekind(rb)] : nullptr;
        if (dispatch)
        {
            int slot = LUAU_INSN_C(insn) & dispatch->nodemask8;
            LuaNode* n = &dispatch->node[slot];

            if (LUAU_LIKELY(ttisstring(gkey(n)) && tsvalue(gkey(n)) == tsvalue(kv) && !ttisnil(gval(n))))
            {
                const TValue* fval = gval(n);
                if (ttisnumber(fval))
                {
                    luai_evalinlinefathandlefield(fathandlesubid(rb), ra, uint32_t(nvalue(fval)));
                    return true;
                }
                void* ownerdata = luai_fathandleownerdata(rb);
                uint32_t subid = fathandlesubid(rb);
                lua_FatHandleDirectFieldGet fn = reinterpret_cast<lua_FatHandleDirectFieldGet>(pvalue(fval));
                fn(ownerdata, subid, resultarg);
                return true;
            }

            const TValue* fptr = luaH_getstr(dispatch, tsvalue(kv));
            if (!ttisnil(fptr))
            {
                VM_PATCH_C(pc - 2, gval2slot(dispatch, fptr));
                if (ttisnumber(fptr))
                {
                    luai_evalinlinefathandlefield(fathandlesubid(rb), ra, uint32_t(nvalue(fptr)));
                    return true;
                }
                void* ownerdata = luai_fathandleownerdata(rb);
                uint32_t subid = fathandlesubid(rb);
                lua_FatHandleDirectFieldGet fn = reinterpret_cast<lua_FatHandleDirectFieldGet>(pvalue(fptr));
                fn(ownerdata, subid, resultarg);
                return true;
            }
        }
    }
    else if (ttisuserdata(rb))
    {
        LuaTable* dispatch =
            (ttisfastuserdata(rb) && (udataextracaps(rb) & LUA_UDATA_CAP_NO_DIRECT_FIELDS)) ? nullptr : L->global->udatadirectfields[userdatatag(rb)];
        if (dispatch)
        {
            int slot = LUAU_INSN_C(insn) & dispatch->nodemask8;
            LuaNode* n = &dispatch->node[slot];

            if (LUAU_LIKELY(ttisstring(gkey(n)) && tsvalue(gkey(n)) == tsvalue(kv) && !ttisnil(gval(n))))
            {
                lua_UserdataDirectFieldGet fn = reinterpret_cast<lua_UserdataDirectFieldGet>(pvalue(gval(n)));
                fn(uvalue(rb)->data, resultarg);
                return true;
            }

            const TValue* fptr = luaH_getstr(dispatch, tsvalue(kv));
            if (!ttisnil(fptr))
            {
                VM_PATCH_C(pc - 2, gval2slot(dispatch, fptr));
                lua_UserdataDirectFieldGet fn = reinterpret_cast<lua_UserdataDirectFieldGet>(pvalue(fptr));
                fn(uvalue(rb)->data, resultarg);
                return true;
            }
        }
    }
    else
    {
        LUAU_ASSERT(ttisfastlud(rb));
        LuauExtState* ext = L->global->ext;
        LuaTable* dispatch = ext ? ext->luddirectfields[fastludtag(rb)] : nullptr;
        if (dispatch)
        {
            int slot = LUAU_INSN_C(insn) & dispatch->nodemask8;
            LuaNode* n = &dispatch->node[slot];

            if (LUAU_LIKELY(ttisstring(gkey(n)) && tsvalue(gkey(n)) == tsvalue(kv) && !ttisnil(gval(n))))
            {
                const TValue* fval = gval(n);
                if (ttisnumber(fval))
                {
                    luai_evalinlinevaluetypefield(rb, ra, uint32_t(nvalue(fval)));
                    return true;
                }
                lua_UserdataDirectFieldGet fn = reinterpret_cast<lua_UserdataDirectFieldGet>(pvalue(fval));
                if (LUAU_LIKELY(ra != rb))
                    fn(rb, resultarg);
                else
                    callfastluddirectfieldaliased(fn, rb, resultarg);
                return true;
            }

            const TValue* fptr = luaH_getstr(dispatch, tsvalue(kv));
            if (!ttisnil(fptr))
            {
                VM_PATCH_C(pc - 2, gval2slot(dispatch, fptr));
                if (ttisnumber(fptr))
                {
                    luai_evalinlinevaluetypefield(rb, ra, uint32_t(nvalue(fptr)));
                    return true;
                }
                lua_UserdataDirectFieldGet fn = reinterpret_cast<lua_UserdataDirectFieldGet>(pvalue(fptr));
                if (LUAU_LIKELY(ra != rb))
                    fn(rb, resultarg);
                else
                    callfastluddirectfieldaliased(fn, rb, resultarg);
                return true;
            }
        }
    }

    // fast-path: user data or inline value userdata with C __index TM
    LuaTable* mt = ttisuserdata(rb) ? luai_udatametatable(L, rb) : (L->global->ext ? L->global->ext->ludmt[fastludtag(rb)] : nullptr);
    const TValue* fn;
    if (mt && (fn = fasttm(L, mt, TM_INDEX)) && iscfunction(fn))
    {
        // note: it's safe to push arguments past top for complicated reasons (see top of the file)
        LUAU_ASSERT(L->top + 3 < L->stack + L->stacksize);
        StkId top = L->top;
        setobj2s(L, top + 0, fn);
        setobj2s(L, top + 1, rb);
        setobj2s(L, top + 2, kv);
        L->top = top + 3;

        L->cachedslot = LUAU_INSN_C(insn);
        L->ci->savedpc = pc;
        luaV_callTM(L, 2, LUAU_INSN_A(insn));
        // save cachedslot to accelerate future lookups; patches currently executing instruction since pc-2 rolls back two pc++
        VM_PATCH_C(pc - 2, L->cachedslot);
        return true;
    }

    return false;
}

#if LUA_VECTOR_DOUBLE == 1
template<bool HasDoubleVectors>
static LUAU_FORCEINLINE void vm_setobj2s(lua_State* L, TValue* obj1, const TValue* obj2, const Instruction* pc)
{
    if (!HasDoubleVectors)
    {
        (void)pc;
        setobj2s_novec(L, obj1, obj2);
    }
    else
    {
        LUAU_ASSERT(obj1 >= L->stack && obj1 < L->stack + L->stacksize);
        if (LUAU_UNLIKELY(ttisvector(obj2)))
        {
            if (!luau_try_overwrite_vec(obj1, obj2))
            {
                if (LUAU_UNLIKELY(L->stacklanes == nullptr))
                    L->ci->savedpc = pc;
                luaV_copyvec2stack(L, obj1, obj2);
            }
        }
        else
        {
            *obj1 = *obj2;
        }
        checkliveness(L->global, obj1);
    }
}

template<bool HasDoubleVectors>
static LUAU_FORCEINLINE void vm_setobj2tablearr(lua_State* L, LuaTable* t, int idx, const TValue* obj2, const Instruction* pc)
{
    if (!HasDoubleVectors)
    {
        (void)pc;
        LUAU_ASSERT(!ttisvector(obj2));
        t->array[idx] = *obj2;
        checkliveness(L->global, &t->array[idx]);
    }
    else
    {
        if (LUAU_UNLIKELY(ttisvector(obj2)))
        {
            if (!luau_try_overwrite_vec(&t->array[idx], obj2))
            {
                L->ci->savedpc = pc;
                luaV_copyvec2tablearr(L, t, idx, obj2);
            }
        }
        else
        {
            t->array[idx] = *obj2;
        }
        checkliveness(L->global, &t->array[idx]);
    }
}

template<bool HasDoubleVectors>
static LUAU_FORCEINLINE void vm_setobj2tablenode(lua_State* L, LuaTable* t, TValue* obj1, const TValue* obj2, const Instruction* pc)
{
    if (!HasDoubleVectors)
    {
        (void)pc;
        setobj(L, obj1, obj2);
    }
    else
    {
        if (LUAU_UNLIKELY(ttisvector(obj2)))
        {
            if (!luau_try_overwrite_vec(obj1, obj2))
            {
                L->ci->savedpc = pc;
                luaV_copyvec2tablenode(L, t, obj1, obj2);
            }
        }
        else
        {
            *obj1 = *obj2;
        }
        checkliveness(L->global, obj1);
    }
}

template<bool HasDoubleVectors>
static LUAU_FORCEINLINE void vm_setobj2upval(lua_State* L, UpVal* uv, const TValue* obj2, const Instruction* pc)
{
    if (!HasDoubleVectors)
    {
        (void)pc;
        setobj(L, uv->v, obj2);
    }
    else
    {
        if (LUAU_UNLIKELY(ttisvector(obj2)))
        {
            if (!luau_try_overwrite_vec(uv->v, obj2))
            {
                L->ci->savedpc = pc;
                luaV_copyvec2upval(L, uv, obj2);
            }
        }
        else
        {
            *uv->v = *obj2;
        }
        checkliveness(L->global, uv->v);
    }
}

static LUAU_NOINLINE bool forgloop_densevec(lua_State* L, LuaTable* h, int index, int aux, TValue* ra)
{
    const DenseVecArrayHeader* hdr = luai_densevechdr(h);
    const DoubleVectorLanes* lanes = reinterpret_cast<const DoubleVectorLanes*>(hdr + 1);
    int cap = hdr->capacity;

    if (int(aux) < 0 && (unsigned(index) >= unsigned(cap) || luai_isdensehole(&lanes[index])))
        return false;

    while (unsigned(index) < unsigned(cap))
    {
        if (!luai_isdensehole(&lanes[index]))
        {
            setpvalue(ra + 2, reinterpret_cast<void*>(uintptr_t(index + 1)), LU_TAG_ITERATOR);
            setnvalue(ra + 3, double(index + 1));
            luaV_copyvecptr2stack(L, ra + 4, lanes[index].v);
            return true;
        }

        index++;
    }

    int sizenode = 1 << h->lsizenode;
    while (unsigned(index - cap) < unsigned(sizenode))
    {
        LuaNode* n = &h->node[index - cap];

        if (!ttisnil(gval(n)))
        {
            setpvalue(ra + 2, reinterpret_cast<void*>(uintptr_t(index + 1)), LU_TAG_ITERATOR);
            getnodekey(L, ra + 3, n);
            setobj2s(L, ra + 4, gval(n));
            return true;
        }

        index++;
    }

    return false;
}

template<bool HasDoubleVectors>
static LUAU_FORCEINLINE void vm_setobj2closure(lua_State* L, Closure* cl, TValue* obj1, const TValue* obj2)
{
    if (!HasDoubleVectors)
    {
        setobj(L, obj1, obj2);
    }
    else
    {
        setobj2closure(L, cl, obj1, obj2);
    }
}

template<bool HasDoubleVectors>
static LUAU_FORCEINLINE void vm_setobj2object(lua_State* L, LuauObject* obj, TValue* obj1, const TValue* obj2)
{
    if (!HasDoubleVectors)
    {
        setobj(L, obj1, obj2);
    }
    else
    {
        setobj2object(L, obj, obj1, obj2);
    }
}

#define VM_CHECK_DOUBLE_VEC_LATCH() \
    do \
    { \
        if (!HasDoubleVectors && LUAU_UNLIKELY(L->global->hasdoublevectors)) \
            goto switchtovec; \
    } while (0)

#define VM_CHECK_DOUBLE_VEC_LATCH_RESUME(resume) \
    do \
    { \
        if (!HasDoubleVectors && LUAU_UNLIKELY(L->global->hasdoublevectors)) \
        { \
            L->ci->savedpc = pc; \
            luau_execute_impl<SingleStep, true>(L, false, -1, (resume)); \
            return; \
        } \
    } while (0)
#else
template<bool HasDoubleVectors>
static LUAU_FORCEINLINE void vm_setobj2s(lua_State* L, TValue* obj1, const TValue* obj2, const Instruction* pc)
{
    (void)pc;
    setobj2s(L, obj1, obj2);
}

template<bool HasDoubleVectors>
static LUAU_FORCEINLINE void vm_setobj2tablearr(lua_State* L, LuaTable* t, int idx, const TValue* obj2, const Instruction* pc)
{
    (void)pc;
    setobj2tablearr(L, t, idx, obj2);
}

template<bool HasDoubleVectors>
static LUAU_FORCEINLINE void vm_setobj2tablenode(lua_State* L, LuaTable* t, TValue* obj1, const TValue* obj2, const Instruction* pc)
{
    (void)pc;
    setobj2tablenode(L, t, obj1, obj2);
}

template<bool HasDoubleVectors>
static LUAU_FORCEINLINE void vm_setobj2upval(lua_State* L, UpVal* uv, const TValue* obj2, const Instruction* pc)
{
    (void)pc;
    setobj2upval(L, uv, obj2);
}

template<bool HasDoubleVectors>
static LUAU_FORCEINLINE void vm_setobj2closure(lua_State* L, Closure* cl, TValue* obj1, const TValue* obj2)
{
    setobj2closure(L, cl, obj1, obj2);
}

template<bool HasDoubleVectors>
static LUAU_FORCEINLINE void vm_setobj2object(lua_State* L, LuauObject* obj, TValue* obj1, const TValue* obj2)
{
    setobj2object(L, obj, obj1, obj2);
}

#define VM_CHECK_DOUBLE_VEC_LATCH() \
    do \
    { \
    } while (0)

#define VM_CHECK_DOUBLE_VEC_LATCH_RESUME(resume) \
    do \
    { \
        (void)(resume); \
    } while (0)
#endif

#define VM_INTERRUPT(resume) \
    { \
        void (*interrupt)(lua_State*, int) = L->global->cb.interrupt; \
        if (LUAU_UNLIKELY(!!interrupt)) \
        { /* the interrupt hook is called right before we advance pc */ \
            VM_PROTECT(L->ci->savedpc++; interrupt(L, -1)); \
            if (L->status != 0) \
            { \
                L->ci->savedpc--; \
                goto exit; \
            } \
            VM_CHECK_DOUBLE_VEC_LATCH_RESUME(resume); \
        } \
    }

#define VM_DISPATCH_OP(op) &&CASE_##op

#define VM_DISPATCH_TABLE() \
    VM_DISPATCH_OP(LOP_NOP), VM_DISPATCH_OP(LOP_BREAK), VM_DISPATCH_OP(LOP_LOADNIL), VM_DISPATCH_OP(LOP_LOADB), VM_DISPATCH_OP(LOP_LOADN), \
        VM_DISPATCH_OP(LOP_LOADK), VM_DISPATCH_OP(LOP_MOVE), VM_DISPATCH_OP(LOP_GETGLOBAL), VM_DISPATCH_OP(LOP_SETGLOBAL), \
        VM_DISPATCH_OP(LOP_GETUPVAL), VM_DISPATCH_OP(LOP_SETUPVAL), VM_DISPATCH_OP(LOP_CLOSEUPVALS), VM_DISPATCH_OP(LOP_GETIMPORT), \
        VM_DISPATCH_OP(LOP_GETTABLE), VM_DISPATCH_OP(LOP_SETTABLE), VM_DISPATCH_OP(LOP_GETTABLEKS), VM_DISPATCH_OP(LOP_SETTABLEKS), \
        VM_DISPATCH_OP(LOP_GETTABLEN), VM_DISPATCH_OP(LOP_SETTABLEN), VM_DISPATCH_OP(LOP_NEWCLOSURE), VM_DISPATCH_OP(LOP_NAMECALL), \
        VM_DISPATCH_OP(LOP_CALL), VM_DISPATCH_OP(LOP_RETURN), VM_DISPATCH_OP(LOP_JUMP), VM_DISPATCH_OP(LOP_JUMPBACK), VM_DISPATCH_OP(LOP_JUMPIF), \
        VM_DISPATCH_OP(LOP_JUMPIFNOT), VM_DISPATCH_OP(LOP_JUMPIFEQ), VM_DISPATCH_OP(LOP_JUMPIFLE), VM_DISPATCH_OP(LOP_JUMPIFLT), \
        VM_DISPATCH_OP(LOP_JUMPIFNOTEQ), VM_DISPATCH_OP(LOP_JUMPIFNOTLE), VM_DISPATCH_OP(LOP_JUMPIFNOTLT), VM_DISPATCH_OP(LOP_ADD), \
        VM_DISPATCH_OP(LOP_SUB), VM_DISPATCH_OP(LOP_MUL), VM_DISPATCH_OP(LOP_DIV), VM_DISPATCH_OP(LOP_MOD), VM_DISPATCH_OP(LOP_POW), \
        VM_DISPATCH_OP(LOP_ADDK), VM_DISPATCH_OP(LOP_SUBK), VM_DISPATCH_OP(LOP_MULK), VM_DISPATCH_OP(LOP_DIVK), VM_DISPATCH_OP(LOP_MODK), \
        VM_DISPATCH_OP(LOP_POWK), VM_DISPATCH_OP(LOP_AND), VM_DISPATCH_OP(LOP_OR), VM_DISPATCH_OP(LOP_ANDK), VM_DISPATCH_OP(LOP_ORK), \
        VM_DISPATCH_OP(LOP_CONCAT), VM_DISPATCH_OP(LOP_NOT), VM_DISPATCH_OP(LOP_MINUS), VM_DISPATCH_OP(LOP_LENGTH), VM_DISPATCH_OP(LOP_NEWTABLE), \
        VM_DISPATCH_OP(LOP_DUPTABLE), VM_DISPATCH_OP(LOP_SETLIST), VM_DISPATCH_OP(LOP_FORNPREP), VM_DISPATCH_OP(LOP_FORNLOOP), \
        VM_DISPATCH_OP(LOP_FORGLOOP), VM_DISPATCH_OP(LOP_FORGPREP_INEXT), VM_DISPATCH_OP(LOP_FASTCALL3), VM_DISPATCH_OP(LOP_FORGPREP_NEXT), \
        VM_DISPATCH_OP(LOP_NATIVECALL), VM_DISPATCH_OP(LOP_GETVARARGS), VM_DISPATCH_OP(LOP_DUPCLOSURE), VM_DISPATCH_OP(LOP_PREPVARARGS), \
        VM_DISPATCH_OP(LOP_LOADKX), VM_DISPATCH_OP(LOP_JUMPX), VM_DISPATCH_OP(LOP_FASTCALL), VM_DISPATCH_OP(LOP_COVERAGE), \
        VM_DISPATCH_OP(LOP_CAPTURE), VM_DISPATCH_OP(LOP_SUBRK), VM_DISPATCH_OP(LOP_DIVRK), VM_DISPATCH_OP(LOP_FASTCALL1), \
        VM_DISPATCH_OP(LOP_FASTCALL2), VM_DISPATCH_OP(LOP_FASTCALL2K), VM_DISPATCH_OP(LOP_FORGPREP), VM_DISPATCH_OP(LOP_JUMPXEQKNIL), \
        VM_DISPATCH_OP(LOP_JUMPXEQKB), VM_DISPATCH_OP(LOP_JUMPXEQKN), VM_DISPATCH_OP(LOP_JUMPXEQKS), VM_DISPATCH_OP(LOP_IDIV), \
        VM_DISPATCH_OP(LOP_IDIVK), VM_DISPATCH_OP(LOP_GETUDATAKS), VM_DISPATCH_OP(LOP_SETUDATAKS), VM_DISPATCH_OP(LOP_NAMECALLUDATA), \
        VM_DISPATCH_OP(LOP_NEWCLASSMEMBER), VM_DISPATCH_OP(LOP_CALLFB), VM_DISPATCH_OP(LOP_CMPPROTO), VM_DISPATCH_OP(LOP_FASTPCALL), \
        VM_DISPATCH_OP(LOP_NEWCLASS), VM_DISPATCH_OP(LOP_CONSTRUCT), VM_DISPATCH_OP(LOP_FINCONSTRUCT), VM_DISPATCH_OP(LOP_GETPRIVATEFIELD), VM_DISPATCH_OP(LOP_SETPRIVATEFIELD),

#if defined(__GNUC__) || defined(__clang__)
#define VM_USE_CGOTO 1
#else
#define VM_USE_CGOTO 0
#endif

/**
 * These macros help dispatching Luau opcodes using either case
 * statements or computed goto.
 * VM_CASE(op) Generates either a case statement or a label
 * VM_NEXT() fetch a byte and dispatch or jump to the beginning of the switch statement
 * VM_CONTINUE() Use an opcode override to dispatch with computed goto or
 * switch statement to skip a LOP_BREAK instruction.
 */
#if VM_USE_CGOTO
#define VM_CASE(op) CASE_##op:
#define VM_NEXT() goto*(SingleStep ? &&dispatch : kDispatchTable[LUAU_INSN_OP(*pc)])
#define VM_CONTINUE(op) goto* kDispatchTable[uint8_t(op)]
#else
#define VM_CASE(op) case op:
#define VM_NEXT() goto dispatch
#define VM_CONTINUE(op) \
    dispatchOp = uint8_t(op); \
    goto dispatchContinue
#endif

LUAU_NOINLINE void luau_callhook(lua_State* L, lua_Hook hook, void* userdata)
{
    ptrdiff_t base = savestack(L, L->base);
    ptrdiff_t top = savestack(L, L->top);
    ptrdiff_t ci_top = savestack(L, L->ci->top);
    int status = L->status;

    // if the hook is called externally on a paused thread, we need to make sure the paused thread can emit Luau calls
    if (status == LUA_YIELD || status == LUA_BREAK)
    {
        L->status = 0;
        L->base = L->ci->base;
    }

    Closure* cl = clvalue(L->ci->func);

    // note: the pc expectations of the hook are matching the general "pc points to next instruction"
    // however, for the hook to be able to continue execution from the same point, this is called with savedpc at the *current* instruction
    // this needs to be called before luaD_checkstack in case it fails to reallocate stack
    const Instruction* oldsavedpc = L->ci->savedpc;

    if (L->ci->savedpc && L->ci->savedpc != L->ci->p->code + L->ci->p->sizecode)
        L->ci->savedpc++;

    luaD_checkstack(L, LUA_MINSTACK); // ensure minimum stack size
    L->ci->top = L->top + LUA_MINSTACK;
    LUAU_ASSERT(L->ci->top <= L->stack_last);

    lua_Debug ar;
    ar.currentline = cl->isC ? -1 : luaG_getline(L->ci->p, pcRel(L->ci->savedpc, L->ci->p));
    ar.userdata = userdata;

    hook(L, &ar);

    L->ci->savedpc = oldsavedpc;

    L->ci->top = restorestack(L, ci_top);
    L->top = restorestack(L, top);

    // note that we only restore the paused state if the hook hasn't yielded by itself
    if (status == LUA_YIELD && L->status != LUA_YIELD)
    {
        L->status = LUA_YIELD;
        L->base = restorestack(L, base);
    }
    else if (status == LUA_BREAK)
    {
        LUAU_ASSERT(L->status != LUA_BREAK); // hook shouldn't break again

        L->status = LUA_BREAK;
        L->base = restorestack(L, base);
    }
}

inline bool luau_skipstep(uint8_t op)
{
    return op == LOP_PREPVARARGS || op == LOP_BREAK;
}

LUAU_NOINLINE void luau_setupcci(lua_State* L, int nresults, StkId fun)
{
    CallInfo* ci = incr_ci(L);

    ci->func = fun;
    ci->p = getproto(clvalue(fun));
    ci->base = fun + 1;
    ci->top = L->top + LUA_MINSTACK;
    ci->savedpc = NULL;
    ci->flags = 0;
    ci->nresults = nresults;

    L->base = fun + 1;

    luaD_checkstackfornewci(L, LUA_MINSTACK);

    LUAU_ASSERT(ci->top <= L->stack_last);
    LUAU_ASSERT(ttisfunction(ci->func));
}

// Batch addition of loop execution counter increments
static void luau_addexeccount(Proto* p, double count)
{
    if (count > 0.0)
    {
        // Leaving room for regular counter hits to not overflow too fast
        uint32_t space = UINT32_MAX / 4 - p->execcount;

        p->execcount += count < double(space) ? uint32_t(count) : space;
    }
}

template<bool SingleStep, bool HasDoubleVectors>
static void luau_execute_impl(lua_State* L, bool enternative, int initialop = -1, LatchResume resume = LatchResume::Dispatch)
{
#if VM_USE_CGOTO
    static const void* kDispatchTable[256] = {VM_DISPATCH_TABLE()};
#endif

    // the critical interpreter state, stored in locals for performance
    // the hope is that these map to registers without spilling (which is not true for x86 :/)
    Closure* cl;
    StkId base;
    TValue* k;
    const Instruction* pc;
#if !VM_USE_CGOTO
    size_t dispatchOp = 0;
#endif

    // In debug builds, compilers will often layout each variable in its own stack slot
    // This can considerably increase the stack frame of the interpreter loop and cause C stack overflows under the LUAI_MAXCCALLS limit
    // By defining shared variables here, we force the stack slot reuse for these variables across the interpreter loop
#if defined(LUAU_ASSERTENABLED)

    Instruction insn;
    StkId ra;
    StkId rb;
    StkId rc;

#define VM_CASE_INSTRUCTION
#define VM_CASE_STKID

#else

#define VM_CASE_INSTRUCTION Instruction
#define VM_CASE_STKID StkId

#endif

    LUAU_ASSERT(isLua(L->ci));
    LUAU_ASSERT(L->isactive);
    LUAU_ASSERT(!isblack(obj2gco(L))); // we don't use luaC_threadbarrier because active threads never turn black
    (void)enternative;

#if !(defined(_MSC_VER) && _MSC_VER < 1930)
    if (enternative && (L->ci->flags & LUA_CALLINFO_NATIVE) && !SingleStep)
    {
        Proto* p = L->ci->p;
        LUAU_ASSERT(p->execdata);

        if (L->global->ecb.enter(L, p) == 0)
            return;
    }
#endif

reentry:

#if LUA_VECTOR_DOUBLE == 1
    if (!HasDoubleVectors && LUAU_UNLIKELY(L->global->hasdoublevectors))
    {
        luau_execute_impl<SingleStep, true>(L, false, -1, resume);
        return;
    }
#endif

    LUAU_ASSERT(isLua(L->ci));
    LUAU_ASSERT(L->ci->p != nullptr);

    pc = L->ci->savedpc;
    cl = clvalue(L->ci->func);
    base = L->base;
    k = L->ci->p->k;

#if LUA_VECTOR_DOUBLE == 1
    if (HasDoubleVectors && LUAU_UNLIKELY(resume != LatchResume::Dispatch))
    {
        LatchResume target = resume;
        resume = LatchResume::Dispatch;
        switch (target)
        {
        case LatchResume::Call:
            goto resume_LOP_CALL;
        case LatchResume::CallFb:
            goto resume_LOP_CALLFB;
        case LatchResume::Return:
            goto resume_LOP_RETURN;
        case LatchResume::ForNLoopGc:
            goto resume_LOP_FORNLOOP_GC;
        case LatchResume::ForNLoop:
            goto resume_LOP_FORNLOOP;
        case LatchResume::ForGLoopGc:
            goto resume_LOP_FORGLOOP_GC;
        case LatchResume::ForGLoop:
            goto resume_LOP_FORGLOOP;
        case LatchResume::JumpBackGc:
            goto resume_LOP_JUMPBACK_GC;
        case LatchResume::JumpBack:
            goto resume_LOP_JUMPBACK;
        case LatchResume::JumpXGc:
            goto resume_LOP_JUMPX_GC;
        case LatchResume::JumpX:
            goto resume_LOP_JUMPX;
        case LatchResume::FastPCall:
            goto resume_LOP_FASTPCALL;
        default:
            LUAU_ASSERT(!"Unexpected LatchResume target");
            LUAU_UNREACHABLE();
        }
    }
#else
    (void)resume;
#endif

    if (LUAU_UNLIKELY(initialop >= 0))
    {
        uint8_t op = uint8_t(initialop);
        initialop = -1;
        VM_CONTINUE(op);
    }

    VM_NEXT(); // starts the interpreter "loop"

    {
    dispatch:
        // Note: this code doesn't always execute! on some platforms we use computed goto which bypasses all of this unless we run in single-step mode
        // Therefore only ever put assertions here.
        LUAU_ASSERT(base == L->base && L->base == L->ci->base);
        LUAU_ASSERT(base <= L->top && L->top <= L->stack + L->stacksize);

        // ... and singlestep logic :)
        if (SingleStep)
        {
            if (L->global->cb.debugstep && !luau_skipstep(LUAU_INSN_OP(*pc)))
            {
                VM_PROTECT(luau_callhook(L, L->global->cb.debugstep, NULL));

                // allow debugstep hook to put thread into error/yield state
                if (L->status != 0)
                    goto exit;

                VM_CHECK_DOUBLE_VEC_LATCH();
            }

#if VM_USE_CGOTO
            VM_CONTINUE(LUAU_INSN_OP(*pc));
#endif
        }

#if !VM_USE_CGOTO
        dispatchOp = LUAU_INSN_OP(*pc);

    dispatchContinue:
        switch (dispatchOp)
#endif
        {
            VM_CASE(LOP_NOP)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                LUAU_ASSERT(insn == 0);
                VM_NEXT();
            }

            VM_CASE(LOP_LOADNIL)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));

                setnilvalue(ra);
                VM_NEXT();
            }

            VM_CASE(LOP_LOADB)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));

                setbvalue(ra, LUAU_INSN_B(insn));

                pc += LUAU_INSN_C(insn);
                VM_ASSERT_PC(pc);
                VM_NEXT();
            }

            VM_CASE(LOP_LOADN)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));

                setnvalue(ra, LUAU_INSN_D(insn));
                VM_NEXT();
            }

            VM_CASE(LOP_LOADK)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                TValue* kv = VM_KV(LUAU_INSN_D(insn));

                vm_setobj2s<HasDoubleVectors>(L, ra, kv, pc);
                VM_NEXT();
            }

            VM_CASE(LOP_MOVE)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));

                vm_setobj2s<HasDoubleVectors>(L, ra, rb, pc);
                VM_NEXT();
            }

            VM_CASE(LOP_GETGLOBAL)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                uint32_t aux = *pc++;
                TValue* kv = VM_KV(aux);
                LUAU_ASSERT(ttisstring(kv));

                // fast-path: value is in expected slot
                LuaTable* h = cl->env;
                int slot = LUAU_INSN_C(insn) & h->nodemask8;
                LuaNode* n = &h->node[slot];

                if (LUAU_LIKELY(ttisstring(gkey(n)) && tsvalue(gkey(n)) == tsvalue(kv)) && !ttisnil(gval(n)))
                {
#if LUA_VECTOR_DOUBLE == 1
                    if (!HasDoubleVectors && LUAU_UNLIKELY(ttisvector(gval(n))))
                    {
                        L->global->hasdoublevectors = 1;
                        pc -= 2;
                        goto switchtovec;
                    }
#endif
                    vm_setobj2s<HasDoubleVectors>(L, ra, gval(n), pc);
                    VM_NEXT();
                }
                else
                {
                    // slow-path, may invoke Lua calls via __index metamethod
                    TValue g;
                    sethvalue(L, &g, h);
                    L->cachedslot = slot;
                    VM_PROTECT(luaV_gettable(L, &g, kv, ra));
                    // save cachedslot to accelerate future lookups; patches currently executing instruction since pc-2 rolls back two pc++
                    VM_PATCH_C(pc - 2, L->cachedslot);
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_SETGLOBAL)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                uint32_t aux = *pc++;
                TValue* kv = VM_KV(aux);
                LUAU_ASSERT(ttisstring(kv));

                // fast-path: value is in expected slot
                LuaTable* h = cl->env;
                int slot = LUAU_INSN_C(insn) & h->nodemask8;
                LuaNode* n = &h->node[slot];

                if (LUAU_LIKELY(ttisstring(gkey(n)) && tsvalue(gkey(n)) == tsvalue(kv) && !ttisnil(gval(n)) && !h->readonly))
                {
                    vm_setobj2tablenode<HasDoubleVectors>(L, h, gval(n), ra, pc);
                    luaC_barriert(L, h, ra);
                    VM_NEXT();
                }
                else
                {
                    // slow-path, may invoke Lua calls via __newindex metamethod
                    TValue g;
                    sethvalue(L, &g, h);
                    L->cachedslot = slot;
                    VM_PROTECT(luaV_settable(L, &g, kv, ra));
                    // save cachedslot to accelerate future lookups; patches currently executing instruction since pc-2 rolls back two pc++
                    VM_PATCH_C(pc - 2, L->cachedslot);
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_GETUPVAL)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                TValue* ur = VM_UV(LUAU_INSN_B(insn));
                TValue* v = ttisupval(ur) ? upvalue(ur)->v : ur;

                vm_setobj2s<HasDoubleVectors>(L, ra, v, pc);
                VM_NEXT();
            }

            VM_CASE(LOP_SETUPVAL)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                TValue* ur = VM_UV(LUAU_INSN_B(insn));
                UpVal* uv = upvalue(ur);

                vm_setobj2upval<HasDoubleVectors>(L, uv, ra, pc);
                luaC_barrier(L, uv, ra);
                VM_NEXT();
            }

            VM_CASE(LOP_CLOSEUPVALS)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));

                if (L->openupval && L->openupval->v >= ra)
                    luaF_close(L, ra);
                VM_NEXT();
            }

            VM_CASE(LOP_GETIMPORT)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                TValue* kv = VM_KV(LUAU_INSN_D(insn));

                // fast-path: import resolution was successful and closure environment is "safe" for import
                if (!ttisnil(kv) && cl->env->safeenv)
                {
                    vm_setobj2s<HasDoubleVectors>(L, ra, kv, pc);
                    pc++; // skip over AUX
                    VM_NEXT();
                }
                else
                {
                    uint32_t aux = *pc++;

                    VM_PROTECT(luaV_getimport(L, cl->env, k, ra, aux, /* propagatenil= */ false));
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_GETTABLEKS)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                uint32_t aux = *pc++;
                TValue* kv = VM_KV(aux);
                LUAU_ASSERT(ttisstring(kv));

                // fast-path: built-in table
                if (LUAU_LIKELY(ttistable(rb)))
                {
                    LuaTable* h = hvalue(rb);

                    int slot = LUAU_INSN_C(insn) & h->nodemask8;
                    LuaNode* n = &h->node[slot];

                    // fast-path: value is in expected slot
                    if (LUAU_LIKELY(ttisstring(gkey(n)) && tsvalue(gkey(n)) == tsvalue(kv) && !ttisnil(gval(n))))
                    {
#if LUA_VECTOR_DOUBLE == 1
                        if (!HasDoubleVectors && LUAU_UNLIKELY(ttisvector(gval(n))))
                        {
                            L->global->hasdoublevectors = 1;
                            pc -= 2;
                            goto switchtovec;
                        }
#endif
                        vm_setobj2s<HasDoubleVectors>(L, ra, gval(n), pc);
                        VM_NEXT();
                    }
                    else if (!h->metatable)
                    {
                        // fast-path: value is not in expected slot, but the table lookup doesn't involve metatable
                        const TValue* res = luaH_getstr(h, tsvalue(kv));

                        if (res != luaO_nilobject)
                        {
                            int cachedslot = gval2slot(h, res);
                            // save cachedslot to accelerate future lookups; patches currently executing instruction since pc-2 rolls back two pc++
                            VM_PATCH_C(pc - 2, cachedslot);
                        }

#if LUA_VECTOR_DOUBLE == 1
                        if (!HasDoubleVectors && LUAU_UNLIKELY(ttisvector(res)))
                        {
                            L->global->hasdoublevectors = 1;
                            pc -= 2;
                            goto switchtovec;
                        }
#endif
                        vm_setobj2s<HasDoubleVectors>(L, ra, res, pc);
                        VM_NEXT();
                    }
                    else
                    {
                        // slow-path, may invoke Lua calls via __index metamethod
                        L->cachedslot = slot;
                        VM_PROTECT(luaV_gettable(L, rb, kv, ra));
                        // save cachedslot to accelerate future lookups; patches currently executing instruction since pc-2 rolls back two pc++
                        VM_PATCH_C(pc - 2, L->cachedslot);
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                }
                else
                {
#if LUA_VECTOR_DOUBLE == 0
                    // fast-path: inline vector component access (avoids userdata checks)
                    if (ttisvector(rb))
                    {
                        int ic = veccomponent(getstr(tsvalue(kv)));
                        if (ic >= 0)
                        {
                            const LUA_VECTOR_TYPE* v = vvalue(rb);
                            setnvalue(ra, v[ic]);
                            VM_NEXT();
                        }

                        const TValue* fn = fasttm(L, L->global->mt[LUA_TVECTOR], TM_INDEX);
                        if (fn && iscfunction(fn))
                        {
                            LUAU_ASSERT(L->top + 3 < L->stack + L->stacksize);
                            StkId top = L->top;
                            vm_setobj2s<HasDoubleVectors>(L, top + 0, fn, pc);
                            vm_setobj2s<HasDoubleVectors>(L, top + 1, rb, pc);
                            vm_setobj2s<HasDoubleVectors>(L, top + 2, kv, pc);
                            L->top = top + 3;

                            L->cachedslot = LUAU_INSN_C(insn);
                            VM_PROTECT(luaV_callTM(L, 2, LUAU_INSN_A(insn)));
                            VM_PATCH_C(pc - 2, L->cachedslot);
                            VM_NEXT();
                        }
                    }
#endif
                    // fast-path: registered direct field handler or C __index TM on userdata / inline value userdata
                    if (LUAU_UNLIKELY(ttisuserdata(rb) || ttisfastlud(rb)))
                    {
                        if (executegettableksuserdataorlud(L, pc, ra, rb, kv))
                        {
                            base = L->base;
                            VM_CHECK_DOUBLE_VEC_LATCH();
                            VM_NEXT();
                        }
                    }
#if LUA_VECTOR_DOUBLE == 1
                    else if (ttisvector(rb))
                    {
                        int ic = veccomponent(getstr(tsvalue(kv)));
                        if (ic >= 0)
                        {
                            const LUA_VECTOR_TYPE* v = vvalue(rb); // silences ubsan when indexing v[]
                            setnvalue(ra, v[ic]);
                            VM_NEXT();
                        }

                        const TValue* fn = fasttm(L, L->global->mt[LUA_TVECTOR], TM_INDEX);

                        if (fn && iscfunction(fn))
                        {
                            // note: it's safe to push arguments past top for complicated reasons (see top of the file)
                            LUAU_ASSERT(L->top + 3 < L->stack + L->stacksize);
                            StkId top = L->top;
                            vm_setobj2s<HasDoubleVectors>(L, top + 0, fn, pc);
                            vm_setobj2s<HasDoubleVectors>(L, top + 1, rb, pc);
                            vm_setobj2s<HasDoubleVectors>(L, top + 2, kv, pc);
                            L->top = top + 3;

                            L->cachedslot = LUAU_INSN_C(insn);
                            VM_PROTECT(luaV_callTM(L, 2, LUAU_INSN_A(insn)));
                            // save cachedslot to accelerate future lookups; patches currently executing instruction since pc-2 rolls back two pc++
                            VM_PATCH_C(pc - 2, L->cachedslot);
                            VM_CHECK_DOUBLE_VEC_LATCH();
                            VM_NEXT();
                        }

                        // fall through to slow path
                    }
#endif
                    else if (LUAU_UNLIKELY(FFlag::DebugLuauUserDefinedClassesRuntime && ttisobject(rb)))
                    {
                        // fast-path: the "hash line" is an offset that points
                        // to the class member with the same name.
                        uint8_t slot = LUAU_INSN_C(insn);
                        LuauObject* inst = objectvalue(rb);
                        if (LUAU_LIKELY(slot < luaR_offsettomemberlength(inst->lclass) && tsvalue(kv) == inst->lclass->offsettomember[slot]))
                        {
                            const TValue* member = luaR_lookupmemberatoffset(inst, slot);
                            vm_setobj2s<HasDoubleVectors>(L, ra, member, pc);
                            VM_NEXT();
                        }
                        // slow-er path: the slot mismatched so we fall back to looking up the offset from the string.
                        else
                        {
                            const TValue* offset = luaH_getstr(inst->lclass->memberstooffset, tsvalue(kv));
                            if (ttisnil(offset))
                                luaG_missingmembererror(L, rb, kv);
                            const uint32_t offsetnum = uint32_t(nvalue(offset));
                            const TValue* member = luaR_lookupmemberatoffset(inst, offsetnum);
                            vm_setobj2s<HasDoubleVectors>(L, ra, member, pc);
                            VM_PATCH_C(pc - 2, offsetnum);
                            VM_NEXT();
                        }
                    }

                    // fall through to slow path
                }

                // slow-path, may invoke Lua calls via __index metamethod
                VM_PROTECT(luaV_gettable(L, rb, kv, ra));
                VM_CHECK_DOUBLE_VEC_LATCH();
                VM_NEXT();
            }

            VM_CASE(LOP_SETTABLEKS)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                uint32_t aux = *pc++;
                TValue* kv = VM_KV(aux);
                LUAU_ASSERT(ttisstring(kv));

                // fast-path: built-in table
                if (LUAU_LIKELY(ttistable(rb)))
                {
                    LuaTable* h = hvalue(rb);

                    int slot = LUAU_INSN_C(insn) & h->nodemask8;
                    LuaNode* n = &h->node[slot];

                    // fast-path: value is in expected slot
                    if (LUAU_LIKELY(ttisstring(gkey(n)) && tsvalue(gkey(n)) == tsvalue(kv) && !ttisnil(gval(n)) && !h->readonly))
                    {
                        vm_setobj2tablenode<HasDoubleVectors>(L, h, gval(n), ra, pc);
                        luaC_barriert(L, h, ra);
                        VM_NEXT();
                    }
                    else if (fastnotm(h->metatable, TM_NEWINDEX) && !h->readonly)
                    {
                        VM_PROTECT_PC(); // set may fail

                        TValue* res = luaH_setstr(L, h, tsvalue(kv));
                        int cachedslot = gval2slot(h, res);
                        // save cachedslot to accelerate future lookups; patches currently executing instruction since pc-2 rolls back two pc++
                        VM_PATCH_C(pc - 2, cachedslot);
                        vm_setobj2tablenode<HasDoubleVectors>(L, h, res, ra, pc);
                        luaC_barriert(L, h, ra);
                        VM_NEXT();
                    }
                    else
                    {
                        // slow-path, may invoke Lua calls via __newindex metamethod
                        L->cachedslot = slot;
                        VM_PROTECT(luaV_settable(L, rb, kv, ra));
                        // save cachedslot to accelerate future lookups; patches currently executing instruction since pc-2 rolls back two pc++
                        VM_PATCH_C(pc - 2, L->cachedslot);
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                }
                else
                {
                    // fast-path: user data or inline value userdata with C __newindex TM
                    const TValue* fn = 0;
                    LuaTable* mt = ttisuserdata(rb) ? luai_udatametatable(L, rb)
                                                    : (ttisfastlud(rb) && L->global->ext ? L->global->ext->ludmt[fastludtag(rb)] : nullptr);
                    if (mt && (fn = fasttm(L, mt, TM_NEWINDEX)) && iscfunction(fn))
                    {
                        // note: it's safe to push arguments past top for complicated reasons (see top of the file)
                        LUAU_ASSERT(L->top + 4 < L->stack + L->stacksize);
                        StkId top = L->top;
                        vm_setobj2s<HasDoubleVectors>(L, top + 0, fn, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 1, rb, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 2, kv, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 3, ra, pc);
                        L->top = top + 4;

                        L->cachedslot = LUAU_INSN_C(insn);
                        VM_PROTECT(luaV_callTM(L, 3, -1));
                        // save cachedslot to accelerate future lookups; patches currently executing instruction since pc-2 rolls back two pc++
                        VM_PATCH_C(pc - 2, L->cachedslot);
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                    else
                    {
                        // slow-path, may invoke Lua calls via __newindex metamethod
                        VM_PROTECT(luaV_settable(L, rb, kv, ra));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                }
            }

            VM_CASE(LOP_GETTABLE)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                VM_CASE_STKID rc = VM_REG(LUAU_INSN_C(insn));

                // fast-path: array lookup (and inline vector hash lookup under NaN-tag)
                if (ttistable(rb))
                {
                    LuaTable* h = hvalue(rb);

                    if (ttisnumber(rc))
                    {
                        double indexd = nvalue(rc);
                        int index = int(indexd);

                        // index has to be an exact integer and in-bounds for the array portion
                        if (LUAU_LIKELY(unsigned(index) - 1 < unsigned(h->sizearray) && !h->metatable && double(index) == indexd))
                        {
                            vm_setobj2s<HasDoubleVectors>(L, ra, &h->array[unsigned(index - 1)], pc);
                            VM_NEXT();
                        }
#if LUA_VECTOR_DOUBLE == 1
                        if (HasDoubleVectors && LUAU_UNLIKELY(luai_isdensevecarray(h)) && !h->metatable && double(index) == indexd)
                        {
                            const DenseVecArrayHeader* hdr = luai_densevechdr(h);
                            if (unsigned(index) - 1 < unsigned(hdr->capacity))
                            {
                                const DoubleVectorLanes* lanes = reinterpret_cast<const DoubleVectorLanes*>(hdr + 1);
                                const DoubleVectorLanes* slot = &lanes[unsigned(index - 1)];
                                if (!luai_isdensehole(slot))
                                {
                                    if (ttisvector(ra))
                                    {
                                        double* dst = ra->value.vptr;
                                        if (dst != slot->v)
                                            memcpy(dst, slot->v, sizeof(DoubleVectorLanes));
                                    }
                                    else
                                    {
                                        VM_PROTECT_PC();
                                        luaV_copyvecptr2stack(L, ra, slot->v);
                                    }
                                    VM_NEXT();
                                }
                            }
                        }
#endif
                    }
                    else if (ttisvector(rc) && !h->metatable)
                    {
                        const TValue* res = luaH_getvectorinline(h, vvalue(rc));
                        vm_setobj2s<HasDoubleVectors>(L, ra, res, pc);
                        VM_NEXT();
                    }

                    // fall through to slow path
                }

                // slow-path: handles out of bounds array lookups, non-integer numeric keys, non-array table lookup, __index MT calls
                VM_PROTECT(luaV_gettable(L, rb, rc, ra));
                VM_CHECK_DOUBLE_VEC_LATCH();
                VM_NEXT();
            }

            VM_CASE(LOP_SETTABLE)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                VM_CASE_STKID rc = VM_REG(LUAU_INSN_C(insn));

                // fast-path: array assign
                if (ttistable(rb) && ttisnumber(rc))
                {
                    LuaTable* h = hvalue(rb);

                    double indexd = nvalue(rc);
                    int index = int(indexd);

                    // index has to be an exact integer and in-bounds for the array portion
                    if (LUAU_LIKELY(unsigned(index) - 1 < unsigned(h->sizearray) && !h->metatable && !h->readonly && double(index) == indexd))
                    {
                        vm_setobj2tablearr<HasDoubleVectors>(L, h, int(unsigned(index - 1)), ra, pc);
                        luaC_barriert(L, h, ra);
                        VM_NEXT();
                    }
#if LUA_VECTOR_DOUBLE == 1
                    if (HasDoubleVectors && LUAU_UNLIKELY(luai_isdensevecarray(h)) && !h->metatable && !h->readonly && double(index) == indexd &&
                        ttisvector(ra) && !luai_isdenseholeval(ra->value.vptr))
                    {
                        DenseVecArrayHeader* hdr = luai_densevechdr(h);
                        if (unsigned(index) - 1 < unsigned(hdr->capacity))
                        {
                            DoubleVectorLanes* lanes = reinterpret_cast<DoubleVectorLanes*>(hdr + 1);
                            double* dst = lanes[unsigned(index - 1)].v;
                            const double* src = ra->value.vptr;
                            if (dst != src)
                                memcpy(dst, src, sizeof(DoubleVectorLanes));
                            VM_NEXT();
                        }
                    }
#endif

                    // fall through to slow path
                }

                // slow-path: handles out of bounds array assignments, non-integer numeric keys, non-array table access, __newindex MT calls
                VM_PROTECT(luaV_settable(L, rb, rc, ra));
                VM_CHECK_DOUBLE_VEC_LATCH();
                VM_NEXT();
            }

            VM_CASE(LOP_GETTABLEN)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                int c = LUAU_INSN_C(insn);

                // fast-path: array lookup
                if (ttistable(rb))
                {
                    LuaTable* h = hvalue(rb);

                    if (LUAU_LIKELY(unsigned(c) < unsigned(h->sizearray) && !h->metatable))
                    {
                        vm_setobj2s<HasDoubleVectors>(L, ra, &h->array[c], pc);
                        VM_NEXT();
                    }
#if LUA_VECTOR_DOUBLE == 1
                    if (HasDoubleVectors && LUAU_UNLIKELY(luai_isdensevecarray(h)) && !h->metatable)
                    {
                        const DenseVecArrayHeader* hdr = luai_densevechdr(h);
                        if (unsigned(c) < unsigned(hdr->capacity))
                        {
                            const DoubleVectorLanes* lanes = reinterpret_cast<const DoubleVectorLanes*>(hdr + 1);
                            if (!luai_isdensehole(&lanes[c]))
                            {
                                if (ttisvector(ra))
                                {
                                    double* dst = ra->value.vptr;
                                    if (dst != lanes[c].v)
                                        memcpy(dst, lanes[c].v, sizeof(DoubleVectorLanes));
                                }
                                else
                                {
                                    VM_PROTECT_PC();
                                    luaV_copyvecptr2stack(L, ra, lanes[c].v);
                                }
                                VM_NEXT();
                            }
                        }
                    }
#endif

                    // fall through to slow path
                }

                // slow-path: handles out of bounds array lookups
                TValue n;
                setnvalue(&n, c + 1);
                VM_PROTECT(luaV_gettable(L, rb, &n, ra));
                VM_CHECK_DOUBLE_VEC_LATCH();
                VM_NEXT();
            }

            VM_CASE(LOP_SETTABLEN)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                int c = LUAU_INSN_C(insn);

                // fast-path: array assign
                if (ttistable(rb))
                {
                    LuaTable* h = hvalue(rb);

                    if (LUAU_LIKELY(unsigned(c) < unsigned(h->sizearray) && !h->metatable && !h->readonly))
                    {
                        vm_setobj2tablearr<HasDoubleVectors>(L, h, c, ra, pc);
                        luaC_barriert(L, h, ra);
                        VM_NEXT();
                    }
#if LUA_VECTOR_DOUBLE == 1
                    if (HasDoubleVectors && LUAU_UNLIKELY(luai_isdensevecarray(h)) && !h->metatable && !h->readonly && ttisvector(ra) &&
                        !luai_isdenseholeval(ra->value.vptr))
                    {
                        DenseVecArrayHeader* hdr = luai_densevechdr(h);
                        if (unsigned(c) < unsigned(hdr->capacity))
                        {
                            DoubleVectorLanes* lanes = reinterpret_cast<DoubleVectorLanes*>(hdr + 1);
                            double* dst = lanes[c].v;
                            const double* src = ra->value.vptr;
                            if (dst != src)
                                memcpy(dst, src, sizeof(DoubleVectorLanes));
                            VM_NEXT();
                        }
                    }
#endif

                    // fall through to slow path
                }

                // slow-path: handles out of bounds array lookups
                TValue n;
                setnvalue(&n, c + 1);
                VM_PROTECT(luaV_settable(L, rb, &n, ra));
                VM_CHECK_DOUBLE_VEC_LATCH();
                VM_NEXT();
            }

            VM_CASE(LOP_NEWCLOSURE)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));

                Proto* pv = L->ci->p->p[LUAU_INSN_D(insn)];
                LUAU_ASSERT(unsigned(LUAU_INSN_D(insn)) < unsigned(L->ci->p->sizep));

                VM_PROTECT_PC(); // luaF_newLclosure may fail due to OOM

                // note: we save closure to stack early in case the code below wants to capture it by value
                Closure* ncl = luaF_newLclosure(L, pv->nups, cl->env, pv);
                setclvalue(L, ra, ncl);

                for (int ui = 0; ui < pv->nups; ++ui)
                {
                    Instruction uinsn = *pc++;
                    LUAU_ASSERT(LUAU_INSN_OP(uinsn) == LOP_CAPTURE);

                    switch (LUAU_INSN_A(uinsn))
                    {
                    case LCT_VAL:
                        vm_setobj2closure<HasDoubleVectors>(L, ncl, &ncl->l.uprefs[ui], VM_REG(LUAU_INSN_B(uinsn)));
                        break;

                    case LCT_REF:
                        setupvalue(L, &ncl->l.uprefs[ui], luaF_findupval(L, VM_REG(LUAU_INSN_B(uinsn))));
                        break;

                    case LCT_UPVAL:
                        vm_setobj2closure<HasDoubleVectors>(L, ncl, &ncl->l.uprefs[ui], VM_UV(LUAU_INSN_B(uinsn)));
                        break;

                    default:
                        LUAU_ASSERT(!"Unknown upvalue capture type");
                        LUAU_UNREACHABLE(); // improves switch() codegen by eliding opcode bounds checks
                    }
                }

                VM_PROTECT(luaC_checkGC(L));
                VM_CHECK_DOUBLE_VEC_LATCH();
                VM_NEXT();
            }

            VM_CASE(LOP_NAMECALL)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                uint32_t aux = *pc++;
                TValue* kv = VM_KV(aux);
                LUAU_ASSERT(ttisstring(kv));

                if (LUAU_LIKELY(ttistable(rb)))
                {
                    LuaTable* h = hvalue(rb);
                    // note: we can't use nodemask8 here because we need to query the main position of the table, and 8-bit nodemask8 only works
                    // for predictive lookups
                    int idx = tsvalue(kv)->hash & (sizenode(h) - 1);
                    LuaNode* n = &h->node[idx];

                    const TValue* mt = 0;
                    const LuaNode* mtn = 0;

                    // fast-path: key is in the table in expected slot
                    if (ttisstring(gkey(n)) && tsvalue(gkey(n)) == tsvalue(kv) && !ttisnil(gval(n)))
                    {
#if LUA_VECTOR_DOUBLE == 1
                        if (!HasDoubleVectors && LUAU_UNLIKELY(ttisvector(gval(n))))
                        {
                            L->global->hasdoublevectors = 1;
                            pc -= 2;
                            goto switchtovec;
                        }
#endif
                        // note: order of copies allows rb to alias ra+1 or ra
                        vm_setobj2s<HasDoubleVectors>(L, ra + 1, rb, pc);
                        vm_setobj2s<HasDoubleVectors>(L, ra, gval(n), pc);
                    }
                    // fast-path: key is absent from the base, table has an __index table, and it has the result in the expected slot
                    else if (
                        luai_getnodenext(h, idx) == 0 && (mt = fasttm(L, hvalue(rb)->metatable, TM_INDEX)) && ttistable(mt) &&
                        (mtn = &hvalue(mt)->node[LUAU_INSN_C(insn) & hvalue(mt)->nodemask8]) && ttisstring(gkey(mtn)) &&
                        tsvalue(gkey(mtn)) == tsvalue(kv) && !ttisnil(gval(mtn))
                    )
                    {
#if LUA_VECTOR_DOUBLE == 1
                        if (!HasDoubleVectors && LUAU_UNLIKELY(ttisvector(gval(mtn))))
                        {
                            L->global->hasdoublevectors = 1;
                            pc -= 2;
                            goto switchtovec;
                        }
#endif
                        // note: order of copies allows rb to alias ra+1 or ra
                        vm_setobj2s<HasDoubleVectors>(L, ra + 1, rb, pc);
                        vm_setobj2s<HasDoubleVectors>(L, ra, gval(mtn), pc);
                    }
                    else
                    {
                        // slow-path: handles full table lookup
                        vm_setobj2s<HasDoubleVectors>(L, ra + 1, rb, pc);
                        L->cachedslot = LUAU_INSN_C(insn);
                        VM_PROTECT(luaV_gettable(L, rb, kv, ra));
                        // save cachedslot to accelerate future lookups; patches currently executing instruction since pc-2 rolls back two pc++
                        VM_PATCH_C(pc - 2, L->cachedslot);
                        // recompute ra since stack might have been reallocated
                        ra = VM_REG(LUAU_INSN_A(insn));
                        if (ttisnil(ra))
                            luaG_methoderror(L, ra + 1, tsvalue(kv));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                    }
                }
                else
                {
                    LuaTable* mt =
                        ttisuserdata(rb) ? luai_udatametatable(L, rb) : (ttisfastlud(rb) ? luai_ludmetatable(L, rb) : L->global->mt[ttype(rb)]);
                    const TValue* tmi = 0;

                    // fast-path: metatable with __namecall
                    if (const TValue* fn = fasttm(L, mt, TM_NAMECALL))
                    {
#if LUA_VECTOR_DOUBLE == 1
                        if (!HasDoubleVectors && LUAU_UNLIKELY(ttisvector(fn)))
                        {
                            L->global->hasdoublevectors = 1;
                            pc -= 2;
                            goto switchtovec;
                        }
#endif
                        // note: order of copies allows rb to alias ra+1 or ra
                        vm_setobj2s<HasDoubleVectors>(L, ra + 1, rb, pc);
                        vm_setobj2s<HasDoubleVectors>(L, ra, fn, pc);

                        L->namecall = tsvalue(kv);
                    }
                    else if ((tmi = fasttm(L, mt, TM_INDEX)) && ttistable(tmi))
                    {
                        LuaTable* h = hvalue(tmi);
                        int slot = LUAU_INSN_C(insn) & h->nodemask8;
                        LuaNode* n = &h->node[slot];

                        // fast-path: metatable with __index that has method in expected slot
                        if (LUAU_LIKELY(ttisstring(gkey(n)) && tsvalue(gkey(n)) == tsvalue(kv) && !ttisnil(gval(n))))
                        {
#if LUA_VECTOR_DOUBLE == 1
                            if (!HasDoubleVectors && LUAU_UNLIKELY(ttisvector(gval(n))))
                            {
                                L->global->hasdoublevectors = 1;
                                pc -= 2;
                                goto switchtovec;
                            }
#endif
                            // note: order of copies allows rb to alias ra+1 or ra
                            vm_setobj2s<HasDoubleVectors>(L, ra + 1, rb, pc);
                            vm_setobj2s<HasDoubleVectors>(L, ra, gval(n), pc);
                        }
                        else
                        {
                            // slow-path: handles slot mismatch
                            vm_setobj2s<HasDoubleVectors>(L, ra + 1, rb, pc);
                            L->cachedslot = slot;
                            VM_PROTECT(luaV_gettable(L, rb, kv, ra));
                            // save cachedslot to accelerate future lookups; patches currently executing instruction since pc-2 rolls back two pc++
                            VM_PATCH_C(pc - 2, L->cachedslot);
                            // recompute ra since stack might have been reallocated
                            ra = VM_REG(LUAU_INSN_A(insn));
                            if (ttisnil(ra))
                                luaG_methoderror(L, ra + 1, tsvalue(kv));
                            VM_CHECK_DOUBLE_VEC_LATCH();
                        }
                    }
                    else if (LUAU_UNLIKELY(FFlag::DebugLuauUserDefinedClassesRuntime && ttisobject(rb)))
                    {
                        uint8_t slot = LUAU_INSN_C(insn);
                        LuauObject* inst = objectvalue(rb);
                        if (slot < luaR_offsettomemberlength(inst->lclass) && tsvalue(kv) == inst->lclass->offsettomember[slot])
                        {
                            const TValue* member = luaR_lookupmemberatoffset(inst, slot);
                            // note: order of copies allows rb to alias ra+1 or ra
                            vm_setobj2s<HasDoubleVectors>(L, ra + 1, rb, pc);
                            vm_setobj2s<HasDoubleVectors>(L, ra, member, pc);
                        }
                        // slow-er path: try to fetch the field manually.
                        else
                        {
                            const TValue* offset = luaH_getstr(inst->lclass->memberstooffset, tsvalue(kv));
                            if (ttisnil(offset))
                                luaG_missingmembererror(L, rb, kv);
                            const uint32_t offsetnum = uint32_t(nvalue(offset));
                            const TValue* member = luaR_lookupmemberatoffset(inst, offsetnum);
                            vm_setobj2s<HasDoubleVectors>(L, ra + 1, rb, pc);
                            vm_setobj2s<HasDoubleVectors>(L, ra, member, pc);
                            VM_PATCH_C(pc - 2, offsetnum);
                        }
                    }
                    else
                    {
                        // slow-path: handles non-table __index
                        vm_setobj2s<HasDoubleVectors>(L, ra + 1, rb, pc);
                        VM_PROTECT(luaV_gettable(L, rb, kv, ra));
                        // recompute ra since stack might have been reallocated
                        ra = VM_REG(LUAU_INSN_A(insn));
                        if (ttisnil(ra))
                            luaG_methoderror(L, ra + 1, tsvalue(kv));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                    }
                }

                VM_NEXT();
            }

            VM_CASE(LOP_CALL)
            {
                VM_INTERRUPT(LatchResume::Call);
#if LUA_VECTOR_DOUBLE == 1
            resume_LOP_CALL:
#endif
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));

                int nparams = LUAU_INSN_B(insn) - 1;
                int nresults = LUAU_INSN_C(insn) - 1;

                StkId argtop = L->top;
                argtop = (nparams == LUA_MULTRET) ? argtop : ra + 1 + nparams;

                if (LUAU_UNLIKELY(!ttisfunction(ra)))
                {
                    // slow-path: not a function call
                    VM_PROTECT_PC(); // luaV_tryfuncTM may fail

                    luaV_tryfuncTM(L, ra);
                    argtop++; // __call adds an extra self
                }

                Closure* ccl = clvalue(ra);
                L->ci->savedpc = pc;

                CallInfo* ci = incr_ci(L);
                ci->func = ra;
                ci->p = getproto(ccl);
                ci->base = ra + 1;
                ci->top = argtop + ccl->stacksize; // note: technically UB since we haven't reallocated the stack yet
                ci->savedpc = NULL;
                ci->flags = 0;
                ci->nresults = nresults;

                L->base = ci->base;
                L->top = argtop;

                // note: this reallocs stack, but we don't need to VM_PROTECT this
                // this is because we're going to modify base/savedpc manually anyhow
                // crucially, we can't use ra/argtop after this line
                luaD_checkstackfornewci(L, ccl->stacksize);

                LUAU_ASSERT(ci->top <= L->stack_last);

                if (!ccl->isC)
                {
                    Proto* p = ccl->l.p;

                    if (FFlag::LuauRuntimeFeedback)
                        p->execcount++;

                    // fill unused parameters with nil
                    StkId argi = L->top;
                    StkId argend = L->base + p->numparams;
                    while (argi < argend)
                        setnilvalue(argi++); // complete missing arguments
                    L->top = p->is_vararg ? argi : ci->top;

                    // reentry
                    // codeentry may point to NATIVECALL instruction when proto is compiled to native code
                    // this will result in execution continuing in native code, and is equivalent to if (p->execdata) but has no additional overhead
                    // note that p->codeentry may point *outside* of p->code..p->code+p->sizecode, but that pointer never gets saved to savedpc.
                    pc = SingleStep ? p->code : p->codeentry;
                    cl = ccl;
                    base = L->base;
                    k = p->k;
                    VM_NEXT();
                }
                else
                {
                    lua_CFunction func = ccl->c.f;
                    int n = func(L);

                    // yield
                    if (n < 0)
                        goto exit;

                    // ci is our callinfo, cip is our parent
                    CallInfo* ci = L->ci;
                    CallInfo* cip = ci - 1;

                    // copy return values into parent stack (but only up to nresults!), fill the rest with nil
                    // note: in MULTRET context nresults starts as -1 so i != 0 condition never activates intentionally
                    StkId res = ci->func;
                    StkId vali = L->top - n;
                    StkId valend = L->top;

                    int i;
#if LUA_VECTOR_DOUBLE == 1
                    if (LUAU_LIKELY(L->stacklanes == nullptr))
                    {
                        for (i = nresults; i != 0 && vali < valend; i--)
                            setobj2s_novec(L, res++, vali++);
                    }
                    else
                    {
                        for (i = nresults; i != 0 && vali < valend; i--)
                            setobj2s(L, res++, vali++);
                    }
#else
                    for (i = nresults; i != 0 && vali < valend; i--)
                        setobj2s(L, res++, vali++);
#endif
                    while (i-- > 0)
                        setnilvalue(res++);

                    // pop the stack frame
                    L->ci = cip;
                    L->base = cip->base;
                    L->top = (nresults == LUA_MULTRET) ? res : cip->top;

                    base = L->base; // stack may have been reallocated, so we need to refresh base ptr
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_CALLFB)
            {
                VM_INTERRUPT(LatchResume::CallFb);
#if LUA_VECTOR_DOUBLE == 1
            resume_LOP_CALLFB:
#endif
                VM_CASE_INSTRUCTION insn = *pc++;
                Instruction feedback_slot = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));

                int nparams = LUAU_INSN_B(insn) - 1;
                int nresults = LUAU_INSN_C(insn) - 1;

                StkId argtop = L->top;
                argtop = (nparams == LUA_MULTRET) ? argtop : ra + 1 + nparams;

                // slow-path: not a function call
                if (LUAU_UNLIKELY(!ttisfunction(ra)))
                {
                    if (feedback_slot != LUAU_INSN_FBSLOT_SEALED)
                        VM_PATCH_AUX(pc - 1, LUAU_INSN_FBSLOT_SEALED);

                    VM_PROTECT_PC(); // luaV_tryfuncTM may fail

                    luaV_tryfuncTM(L, ra);
                    argtop++; // __call adds an extra self
                }

                Closure* ccl = clvalue(ra);
                L->ci->savedpc = pc;

                CallInfo* ci = incr_ci(L);
                ci->func = ra;
                ci->p = getproto(ccl);
                ci->base = ra + 1;
                ci->top = argtop + ccl->stacksize; // note: technically UB since we haven't reallocated the stack yet
                ci->savedpc = NULL;
                ci->flags = 0;
                ci->nresults = nresults;

                L->base = ci->base;
                L->top = argtop;

                // note: this reallocs stack, but we don't need to VM_PROTECT this
                // this is because we're going to modify base/savedpc manually anyhow
                // crucially, we can't use ra/argtop after this line
                luaD_checkstackfornewci(L, ccl->stacksize);

                LUAU_ASSERT(ci->top <= L->stack_last);

                if (!ccl->isC)
                {
                    Proto* p = ccl->l.p;

                    if (FFlag::LuauRuntimeFeedback)
                        p->execcount++;

                    if (feedback_slot != LUAU_INSN_FBSLOT_SEALED)
                    {
                        if (!luaF_recordhit(L, cl, ccl, feedback_slot))
                            VM_PATCH_AUX(pc - 1, LUAU_INSN_FBSLOT_SEALED);
                    }

                    // fill unused parameters with nil
                    StkId argi = L->top;
                    StkId argend = L->base + p->numparams;
                    while (argi < argend)
                        setnilvalue(argi++); // complete missing arguments
                    L->top = p->is_vararg ? argi : ci->top;

                    // reentry
                    // codeentry may point to NATIVECALL instruction when proto is compiled to native code
                    // this will result in execution continuing in native code, and is equivalent to if (p->execdata) but has no additional overhead
                    // note that p->codeentry may point *outside* of p->code..p->code+p->sizecode, but that pointer never gets saved to savedpc.
                    pc = SingleStep ? p->code : p->codeentry;
                    cl = ccl;
                    base = L->base;
                    k = p->k;
                    VM_NEXT();
                }
                else
                {
                    if (feedback_slot != LUAU_INSN_FBSLOT_SEALED)
                        VM_PATCH_AUX(pc - 1, LUAU_INSN_FBSLOT_SEALED);

                    lua_CFunction func = ccl->c.f;
                    int n = func(L);

                    // yield
                    if (n < 0)
                        goto exit;

                    // ci is our callinfo, cip is our parent
                    CallInfo* ci = L->ci;
                    CallInfo* cip = ci - 1;

                    // copy return values into parent stack (but only up to nresults!), fill the rest with nil
                    // note: in MULTRET context nresults starts as -1 so i != 0 condition never activates intentionally
                    StkId res = ci->func;
                    StkId vali = L->top - n;
                    StkId valend = L->top;

                    int i;
#if LUA_VECTOR_DOUBLE == 1
                    if (LUAU_LIKELY(L->stacklanes == nullptr))
                    {
                        for (i = nresults; i != 0 && vali < valend; i--)
                            setobj2s_novec(L, res++, vali++);
                    }
                    else
                    {
                        for (i = nresults; i != 0 && vali < valend; i--)
                            setobj2s(L, res++, vali++);
                    }
#else
                    for (i = nresults; i != 0 && vali < valend; i--)
                        setobj2s(L, res++, vali++);
#endif
                    while (i-- > 0)
                        setnilvalue(res++);

                    // pop the stack frame
                    L->ci = cip;
                    L->base = cip->base;
                    L->top = (nresults == LUA_MULTRET) ? res : cip->top;

                    base = L->base; // stack may have been reallocated, so we need to refresh base ptr
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_RETURN)
            {
                VM_INTERRUPT(LatchResume::Return);
#if LUA_VECTOR_DOUBLE == 1
            resume_LOP_RETURN:
#endif
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = &base[LUAU_INSN_A(insn)]; // note: this can point to L->top if b == LUA_MULTRET making VM_REG unsafe to use
                int b = LUAU_INSN_B(insn) - 1;

                // ci is our callinfo, cip is our parent
                CallInfo* ci = L->ci;
                CallInfo* cip = ci - 1;

                StkId res = ci->func; // note: we assume CALL always puts func+args and expects results to start at func

                StkId vali = ra;
                StkId valend =
                    (b == LUA_MULTRET) ? L->top : ra + b; // copy as much as possible for MULTRET calls, and only as much as needed otherwise

                int nresults = ci->nresults;

                // copy return values into parent stack (but only up to nresults!), fill the rest with nil
                // note: in MULTRET context nresults starts as -1 so i != 0 condition never activates intentionally
                int i;
#if LUA_VECTOR_DOUBLE == 1
                if (!HasDoubleVectors || LUAU_LIKELY(L->stacklanes == nullptr))
                {
                    for (i = nresults; i != 0 && vali < valend; i--)
                        setobj2s_novec(L, res++, vali++);
                }
                else
                {
                    for (i = nresults; i != 0 && vali < valend; i--)
                        setobj2s(L, res++, vali++);
                }
#else
                for (i = nresults; i != 0 && vali < valend; i--)
                    setobj2s(L, res++, vali++);
#endif
                while (i-- > 0)
                    setnilvalue(res++);

                // pop the stack frame
                L->ci = cip;
                L->base = cip->base;
                L->top = (nresults == LUA_MULTRET) ? res : cip->top;

                // we're done!
                if (LUAU_UNLIKELY(ci->flags & LUA_CALLINFO_RETURN))
                {
                    goto exit;
                }

                LUAU_ASSERT(isLua(L->ci));

                Closure* nextcl = clvalue(cip->func);
                LUAU_ASSERT(cip->p != nullptr);
                Proto* nextproto = cip->p;

                if (LUAU_UNLIKELY((cip->flags & LUA_CALLINFO_NATIVE) && !SingleStep))
                {
                    if (L->global->ecb.enter(L, nextproto) == 1)
                        goto reentry;
                    else
                        goto exit;
                }

                // reentry
                pc = cip->savedpc;
                cl = nextcl;
                base = L->base;
                k = nextproto->k;
                VM_NEXT();
            }

            VM_CASE(LOP_JUMP)
            {
                VM_CASE_INSTRUCTION insn = *pc++;

                pc += LUAU_INSN_D(insn);
                VM_ASSERT_PC(pc);
                VM_NEXT();
            }

            VM_CASE(LOP_JUMPIF)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));

                if (!l_isfalse(ra))
                {
                    pc += LUAU_INSN_D(insn);
                    VM_ASSERT_PC(pc);
                    VM_NEXT();
                }
                VM_NEXT();
            }

            VM_CASE(LOP_JUMPIFNOT)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));

                if (l_isfalse(ra))
                {
                    pc += LUAU_INSN_D(insn);
                    VM_ASSERT_PC(pc);
                    VM_NEXT();
                }
                VM_NEXT();
            }

            VM_CASE(LOP_JUMPIFEQ)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                uint32_t aux = *pc;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(aux);

                // Note that all jumps below jump by 1 in the "false" case to skip over aux
                if (luai_sameexacttag(ra, rb))
                {
                    switch (ttype(ra))
                    {
                    case LUA_TNIL:
                    case LUA_TBOOLEAN:
                        pc += LUAU_INSN_D(insn);
                        VM_ASSERT_PC(pc);
                        VM_NEXT();

                    case LUA_TLIGHTUSERDATA:
                        if (ttisfastlud(ra) && L->global->ext)
                        {
                            if (LuaTable* mt = L->global->ext->ludmt[fastludtag(ra)])
                            {
                                if (fasttm(L, mt, TM_EQ))
                                    break;
                            }
                        }
                        pc += (luai_ludlo64(ra) == luai_ludlo64(rb) && ra->extra == rb->extra) ? LUAU_INSN_D(insn) : 1;
                        VM_ASSERT_PC(pc);
                        VM_NEXT();

                    case LUA_TNUMBER:
                        pc += nvalue(ra) == nvalue(rb) ? LUAU_INSN_D(insn) : 1;
                        VM_ASSERT_PC(pc);
                        VM_NEXT();

                    case LUA_TVECTOR:
                        pc += luai_veceq(vvalue(ra), vvalue(rb)) ? LUAU_INSN_D(insn) : 1;
                        VM_ASSERT_PC(pc);
                        VM_NEXT();

                    case LUA_TSTRING:
                    case LUA_TFUNCTION:
                    case LUA_TTHREAD:
                    case LUA_TBUFFER:
                        pc += gcvalue(ra) == gcvalue(rb) ? LUAU_INSN_D(insn) : 1;
                        VM_ASSERT_PC(pc);
                        VM_NEXT();

                    case LUA_TTABLE:
                        // fast-path: same metatable, no EQ metamethod
                        if (hvalue(ra)->metatable == hvalue(rb)->metatable)
                        {
                            const TValue* fn = fasttm(L, hvalue(ra)->metatable, TM_EQ);

                            if (!fn)
                            {
                                pc += hvalue(ra) == hvalue(rb) ? LUAU_INSN_D(insn) : 1;
                                VM_ASSERT_PC(pc);
                                VM_NEXT();
                            }
                        }
                        // slow path after switch()
                        break;

                    case LUA_TUSERDATA:
                    {
                        // fast-path: same metatable, no EQ metamethod or C metamethod
                        LuaTable* mta = luai_udatametatable(L, ra);
                        LuaTable* mtb = luai_udatametatable(L, rb);
                        if (mta == mtb)
                        {
                            const TValue* fn = fasttm(L, mta, TM_EQ);

                            if (!fn)
                            {
                                bool eq = ttisfathandle(ra) ? (gcvalue(ra) == gcvalue(rb) && ra->extra == rb->extra) : (uvalue(ra) == uvalue(rb));
                                pc += eq ? LUAU_INSN_D(insn) : 1;
                                VM_ASSERT_PC(pc);
                                VM_NEXT();
                            }
                            else if (iscfunction(fn))
                            {
                                // note: it's safe to push arguments past top for complicated reasons (see top of the file)
                                LUAU_ASSERT(L->top + 3 < L->stack + L->stacksize);
                                StkId top = L->top;
                                vm_setobj2s<HasDoubleVectors>(L, top + 0, fn, pc);
                                vm_setobj2s<HasDoubleVectors>(L, top + 1, ra, pc);
                                vm_setobj2s<HasDoubleVectors>(L, top + 2, rb, pc);
                                int res = int(top - base);
                                L->top = top + 3;

                                VM_PROTECT(luaV_callTM(L, 2, res));
                                pc += !l_isfalse(&base[res]) ? LUAU_INSN_D(insn) : 1;
                                VM_ASSERT_PC(pc);
                                VM_CHECK_DOUBLE_VEC_LATCH();
                                VM_NEXT();
                            }
                        }
                        // slow path after switch()
                        break;
                    }

                    // Class objects are only ever physically equal, so check
                    // for pointer equality.
                    case LUA_TCLASS:
                        pc += classvalue(ra) == classvalue(rb) ? LUAU_INSN_D(insn) : 1;
                        VM_ASSERT_PC(pc);
                        VM_NEXT();
                        break;

                    case LUA_TOBJECT:
                        // For now, hit the slow path after the switch (we may
                        // need to invoke metamethods).
                        break;

                    default:
                        LUAU_ASSERT(!"Unknown value type");
                        LUAU_UNREACHABLE(); // improves switch() codegen by eliding opcode bounds checks
                    }

                    // slow-path: tables with metatables and userdata values
                    // note that we don't have a fast path for userdata values without metatables, since that's very rare
                    int res;
                    VM_PROTECT(res = luaV_equalval(L, ra, rb));

                    pc += (res == 1) ? LUAU_INSN_D(insn) : 1;
                    VM_ASSERT_PC(pc);
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
                else if (
                    LUAU_UNLIKELY(
                        (ttisuserdata(ra) && ttisuserdata(rb)) || (ttisfastlud(ra) && ttisfastlud(rb)) || (ttisobject(ra) && ttisobject(rb))
                    )
                )
                {
                    // Distinct userdata, inline value userdata, or fast class-slot object tags may still share a metatable with __eq
                    int res;
                    VM_PROTECT(res = luaV_equalval(L, ra, rb));

                    pc += (res == 1) ? LUAU_INSN_D(insn) : 1;
                    VM_ASSERT_PC(pc);
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
                else
                {
                    pc += 1;
                    VM_ASSERT_PC(pc);
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_JUMPIFNOTEQ)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                uint32_t aux = *pc;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(aux);

                // Note that all jumps below jump by 1 in the "true" case to skip over aux
                if (luai_sameexacttag(ra, rb))
                {
                    switch (ttype(ra))
                    {
                    case LUA_TNIL:
                    case LUA_TBOOLEAN:
                        pc += 1;
                        VM_ASSERT_PC(pc);
                        VM_NEXT();

                    case LUA_TLIGHTUSERDATA:
                        if (ttisfastlud(ra) && L->global->ext)
                        {
                            if (LuaTable* mt = L->global->ext->ludmt[fastludtag(ra)])
                            {
                                if (fasttm(L, mt, TM_EQ))
                                    break;
                            }
                        }
                        pc += (luai_ludlo64(ra) != luai_ludlo64(rb) || ra->extra != rb->extra) ? LUAU_INSN_D(insn) : 1;
                        VM_ASSERT_PC(pc);
                        VM_NEXT();

                    case LUA_TNUMBER:
                        pc += nvalue(ra) != nvalue(rb) ? LUAU_INSN_D(insn) : 1;
                        VM_ASSERT_PC(pc);
                        VM_NEXT();

                    case LUA_TVECTOR:
                        pc += !luai_veceq(vvalue(ra), vvalue(rb)) ? LUAU_INSN_D(insn) : 1;
                        VM_ASSERT_PC(pc);
                        VM_NEXT();

                    case LUA_TSTRING:
                    case LUA_TFUNCTION:
                    case LUA_TTHREAD:
                    case LUA_TBUFFER:
                        pc += gcvalue(ra) != gcvalue(rb) ? LUAU_INSN_D(insn) : 1;
                        VM_ASSERT_PC(pc);
                        VM_NEXT();

                    case LUA_TTABLE:
                        // fast-path: same metatable, no EQ metamethod
                        if (hvalue(ra)->metatable == hvalue(rb)->metatable)
                        {
                            const TValue* fn = fasttm(L, hvalue(ra)->metatable, TM_EQ);

                            if (!fn)
                            {
                                pc += hvalue(ra) != hvalue(rb) ? LUAU_INSN_D(insn) : 1;
                                VM_ASSERT_PC(pc);
                                VM_NEXT();
                            }
                        }
                        // slow path after switch()
                        break;

                    case LUA_TUSERDATA:
                    {
                        // fast-path: same metatable, no EQ metamethod or C metamethod
                        LuaTable* mta = luai_udatametatable(L, ra);
                        LuaTable* mtb = luai_udatametatable(L, rb);
                        if (mta == mtb)
                        {
                            const TValue* fn = fasttm(L, mta, TM_EQ);

                            if (!fn)
                            {
                                bool ne = ttisfathandle(ra) ? (gcvalue(ra) != gcvalue(rb) || ra->extra != rb->extra) : (uvalue(ra) != uvalue(rb));
                                pc += ne ? LUAU_INSN_D(insn) : 1;
                                VM_ASSERT_PC(pc);
                                VM_NEXT();
                            }
                            else if (iscfunction(fn))
                            {
                                // note: it's safe to push arguments past top for complicated reasons (see top of the file)
                                LUAU_ASSERT(L->top + 3 < L->stack + L->stacksize);
                                StkId top = L->top;
                                vm_setobj2s<HasDoubleVectors>(L, top + 0, fn, pc);
                                vm_setobj2s<HasDoubleVectors>(L, top + 1, ra, pc);
                                vm_setobj2s<HasDoubleVectors>(L, top + 2, rb, pc);
                                int res = int(top - base);
                                L->top = top + 3;

                                VM_PROTECT(luaV_callTM(L, 2, res));
                                pc += l_isfalse(&base[res]) ? LUAU_INSN_D(insn) : 1;
                                VM_ASSERT_PC(pc);
                                VM_CHECK_DOUBLE_VEC_LATCH();
                                VM_NEXT();
                            }
                        }
                        // slow path after switch()
                        break;
                    }

                    // Class objects are only ever physically equal, so check
                    // for pointer inequality.
                    case LUA_TCLASS:
                        pc += classvalue(ra) != classvalue(rb) ? LUAU_INSN_D(insn) : 1;
                        VM_ASSERT_PC(pc);
                        VM_NEXT();
                        break;

                    case LUA_TOBJECT:
                        // For now, hit the slow path after the switch (we may
                        // need to invoke metamethods).
                        break;

                    default:
                        LUAU_ASSERT(!"Unknown value type");
                        LUAU_UNREACHABLE(); // improves switch() codegen by eliding opcode bounds checks
                    }

                    // slow-path: tables with metatables and userdata values
                    // note that we don't have a fast path for userdata values without metatables, since that's very rare
                    int res;
                    VM_PROTECT(res = luaV_equalval(L, ra, rb));

                    pc += (res == 0) ? LUAU_INSN_D(insn) : 1;
                    VM_ASSERT_PC(pc);
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
                else if (
                    LUAU_UNLIKELY(
                        (ttisuserdata(ra) && ttisuserdata(rb)) || (ttisfastlud(ra) && ttisfastlud(rb)) || (ttisobject(ra) && ttisobject(rb))
                    )
                )
                {
                    // Distinct userdata, inline value userdata, or fast class-slot object tags may still share a metatable with __eq
                    int res;
                    VM_PROTECT(res = luaV_equalval(L, ra, rb));

                    pc += (res == 0) ? LUAU_INSN_D(insn) : 1;
                    VM_ASSERT_PC(pc);
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
                else
                {
                    pc += LUAU_INSN_D(insn);
                    VM_ASSERT_PC(pc);
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_JUMPIFLE)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                uint32_t aux = *pc;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(aux);

                // fast-path: number
                // Note that all jumps below jump by 1 in the "false" case to skip over aux
                if (LUAU_LIKELY(ttisnumber(ra) && ttisnumber(rb)))
                {
                    pc += nvalue(ra) <= nvalue(rb) ? LUAU_INSN_D(insn) : 1;
                    VM_ASSERT_PC(pc);
                    VM_NEXT();
                }
                // fast-path: string
                else if (ttisstring(ra) && ttisstring(rb))
                {
                    pc += luaV_strcmp(tsvalue(ra), tsvalue(rb)) <= 0 ? LUAU_INSN_D(insn) : 1;
                    VM_ASSERT_PC(pc);
                    VM_NEXT();
                }
                else
                {
                    int res;
                    VM_PROTECT(res = luaV_lessequal(L, ra, rb));

                    pc += (res == 1) ? LUAU_INSN_D(insn) : 1;
                    VM_ASSERT_PC(pc);
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_JUMPIFNOTLE)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                uint32_t aux = *pc;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(aux);

                // fast-path: number
                // Note that all jumps below jump by 1 in the "true" case to skip over aux
                if (LUAU_LIKELY(ttisnumber(ra) && ttisnumber(rb)))
                {
                    pc += !(nvalue(ra) <= nvalue(rb)) ? LUAU_INSN_D(insn) : 1;
                    VM_ASSERT_PC(pc);
                    VM_NEXT();
                }
                // fast-path: string
                else if (ttisstring(ra) && ttisstring(rb))
                {
                    pc += !(luaV_strcmp(tsvalue(ra), tsvalue(rb)) <= 0) ? LUAU_INSN_D(insn) : 1;
                    VM_ASSERT_PC(pc);
                    VM_NEXT();
                }
                else
                {
                    int res;
                    VM_PROTECT(res = luaV_lessequal(L, ra, rb));

                    pc += (res == 0) ? LUAU_INSN_D(insn) : 1;
                    VM_ASSERT_PC(pc);
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_JUMPIFLT)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                uint32_t aux = *pc;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(aux);

                // fast-path: number
                // Note that all jumps below jump by 1 in the "false" case to skip over aux
                if (LUAU_LIKELY(ttisnumber(ra) && ttisnumber(rb)))
                {
                    pc += nvalue(ra) < nvalue(rb) ? LUAU_INSN_D(insn) : 1;
                    VM_ASSERT_PC(pc);
                    VM_NEXT();
                }
                // fast-path: string
                else if (ttisstring(ra) && ttisstring(rb))
                {
                    pc += luaV_strcmp(tsvalue(ra), tsvalue(rb)) < 0 ? LUAU_INSN_D(insn) : 1;
                    VM_ASSERT_PC(pc);
                    VM_NEXT();
                }
                else
                {
                    int res;
                    VM_PROTECT(res = luaV_lessthan(L, ra, rb));

                    pc += (res == 1) ? LUAU_INSN_D(insn) : 1;
                    VM_ASSERT_PC(pc);
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_JUMPIFNOTLT)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                uint32_t aux = *pc;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(aux);

                // fast-path: number
                // Note that all jumps below jump by 1 in the "true" case to skip over aux
                if (LUAU_LIKELY(ttisnumber(ra) && ttisnumber(rb)))
                {
                    pc += !(nvalue(ra) < nvalue(rb)) ? LUAU_INSN_D(insn) : 1;
                    VM_ASSERT_PC(pc);
                    VM_NEXT();
                }
                // fast-path: string
                else if (ttisstring(ra) && ttisstring(rb))
                {
                    pc += !(luaV_strcmp(tsvalue(ra), tsvalue(rb)) < 0) ? LUAU_INSN_D(insn) : 1;
                    VM_ASSERT_PC(pc);
                    VM_NEXT();
                }
                else
                {
                    int res;
                    VM_PROTECT(res = luaV_lessthan(L, ra, rb));

                    pc += (res == 0) ? LUAU_INSN_D(insn) : 1;
                    VM_ASSERT_PC(pc);
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_ADD)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                VM_CASE_STKID rc = VM_REG(LUAU_INSN_C(insn));

                // fast-path
                if (LUAU_LIKELY(ttisnumber(rb) && ttisnumber(rc)))
                {
                    setnvalue(ra, nvalue(rb) + nvalue(rc));
                    VM_NEXT();
                }
                else if (ttisvector(rb) && ttisvector(rc))
                {
                    const LUA_VECTOR_TYPE* vb = vvalue(rb);
                    const LUA_VECTOR_TYPE* vc = vvalue(rc);
                    luai_vecadd(L, ra, vb, vc);
                    VM_NEXT();
                }
                else
                {
                    // fast-path for userdata with C functions
                    const TValue* fn = 0;
                    if (ttisuserdata(rb) && (fn = luaT_gettmbyobj(L, rb, TM_ADD)) && iscfunction(fn))
                    {
                        // note: it's safe to push arguments past top for complicated reasons (see top of the file)
                        LUAU_ASSERT(L->top + 3 < L->stack + L->stacksize);
                        StkId top = L->top;
                        vm_setobj2s<HasDoubleVectors>(L, top + 0, fn, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 1, rb, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 2, rc, pc);
                        L->top = top + 3;

                        VM_PROTECT(luaV_callTM(L, 2, LUAU_INSN_A(insn)));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                    else
                    {
                        // slow-path, may invoke C/Lua via metamethods
                        VM_PROTECT(luaV_doarithimpl<TM_ADD>(L, ra, rb, rc));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                }
            }

            VM_CASE(LOP_SUB)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                VM_CASE_STKID rc = VM_REG(LUAU_INSN_C(insn));

                // fast-path
                if (LUAU_LIKELY(ttisnumber(rb) && ttisnumber(rc)))
                {
                    setnvalue(ra, nvalue(rb) - nvalue(rc));
                    VM_NEXT();
                }
                else if (ttisvector(rb) && ttisvector(rc))
                {
                    const LUA_VECTOR_TYPE* vb = vvalue(rb);
                    const LUA_VECTOR_TYPE* vc = vvalue(rc);
                    luai_vecsub(L, ra, vb, vc);
                    VM_NEXT();
                }
                else
                {
                    // fast-path for userdata with C functions
                    const TValue* fn = 0;
                    if (ttisuserdata(rb) && (fn = luaT_gettmbyobj(L, rb, TM_SUB)) && iscfunction(fn))
                    {
                        // note: it's safe to push arguments past top for complicated reasons (see top of the file)
                        LUAU_ASSERT(L->top + 3 < L->stack + L->stacksize);
                        StkId top = L->top;
                        vm_setobj2s<HasDoubleVectors>(L, top + 0, fn, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 1, rb, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 2, rc, pc);
                        L->top = top + 3;

                        VM_PROTECT(luaV_callTM(L, 2, LUAU_INSN_A(insn)));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                    else
                    {
                        // slow-path, may invoke C/Lua via metamethods
                        VM_PROTECT(luaV_doarithimpl<TM_SUB>(L, ra, rb, rc));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                }
            }

            VM_CASE(LOP_MUL)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                VM_CASE_STKID rc = VM_REG(LUAU_INSN_C(insn));

                // fast-path
                if (LUAU_LIKELY(ttisnumber(rb) && ttisnumber(rc)))
                {
                    setnvalue(ra, nvalue(rb) * nvalue(rc));
                    VM_NEXT();
                }
                else if (ttisvector(rb) && ttisnumber(rc))
                {
                    const LUA_VECTOR_TYPE* vb = vvalue(rb);
                    LUA_VECTOR_TYPE vc = cast_to(LUA_VECTOR_TYPE, nvalue(rc));
                    luai_vecmuls(L, ra, vb, vc);
                    VM_NEXT();
                }
                else if (ttisvector(rb) && ttisvector(rc))
                {
                    const LUA_VECTOR_TYPE* vb = vvalue(rb);
                    const LUA_VECTOR_TYPE* vc = vvalue(rc);
                    luai_vecmul(L, ra, vb, vc);
                    VM_NEXT();
                }
                else if (ttisnumber(rb) && ttisvector(rc))
                {
                    LUA_VECTOR_TYPE vb = cast_to(LUA_VECTOR_TYPE, nvalue(rb));
                    const LUA_VECTOR_TYPE* vc = vvalue(rc);
                    luai_vecsmul(L, ra, vb, vc);
                    VM_NEXT();
                }
                else
                {
                    // fast-path for userdata with C functions
                    StkId rbc = ttisnumber(rb) ? rc : rb;
                    const TValue* fn = 0;
                    if (ttisuserdata(rbc) && (fn = luaT_gettmbyobj(L, rbc, TM_MUL)) && iscfunction(fn))
                    {
                        // note: it's safe to push arguments past top for complicated reasons (see top of the file)
                        LUAU_ASSERT(L->top + 3 < L->stack + L->stacksize);
                        StkId top = L->top;
                        vm_setobj2s<HasDoubleVectors>(L, top + 0, fn, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 1, rb, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 2, rc, pc);
                        L->top = top + 3;

                        VM_PROTECT(luaV_callTM(L, 2, LUAU_INSN_A(insn)));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                    else
                    {
                        // slow-path, may invoke C/Lua via metamethods
                        VM_PROTECT(luaV_doarithimpl<TM_MUL>(L, ra, rb, rc));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                }
            }

            VM_CASE(LOP_DIV)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                VM_CASE_STKID rc = VM_REG(LUAU_INSN_C(insn));

                // fast-path
                if (LUAU_LIKELY(ttisnumber(rb) && ttisnumber(rc)))
                {
                    setnvalue(ra, nvalue(rb) / nvalue(rc));
                    VM_NEXT();
                }
                else if (ttisvector(rb) && ttisnumber(rc))
                {
                    const LUA_VECTOR_TYPE* vb = vvalue(rb);
                    LUA_VECTOR_TYPE vc = cast_to(LUA_VECTOR_TYPE, nvalue(rc));
                    luai_vecdivs(L, ra, vb, vc);
                    VM_NEXT();
                }
                else if (ttisvector(rb) && ttisvector(rc))
                {
                    const LUA_VECTOR_TYPE* vb = vvalue(rb);
                    const LUA_VECTOR_TYPE* vc = vvalue(rc);
                    luai_vecdiv(L, ra, vb, vc);
                    VM_NEXT();
                }
                else if (ttisnumber(rb) && ttisvector(rc))
                {
                    LUA_VECTOR_TYPE vb = cast_to(LUA_VECTOR_TYPE, nvalue(rb));
                    const LUA_VECTOR_TYPE* vc = vvalue(rc);
                    luai_vecsdiv(L, ra, vb, vc);
                    VM_NEXT();
                }
                else
                {
                    // fast-path for userdata with C functions
                    StkId rbc = ttisnumber(rb) ? rc : rb;
                    const TValue* fn = 0;
                    if (ttisuserdata(rbc) && (fn = luaT_gettmbyobj(L, rbc, TM_DIV)) && iscfunction(fn))
                    {
                        // note: it's safe to push arguments past top for complicated reasons (see top of the file)
                        LUAU_ASSERT(L->top + 3 < L->stack + L->stacksize);
                        StkId top = L->top;
                        vm_setobj2s<HasDoubleVectors>(L, top + 0, fn, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 1, rb, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 2, rc, pc);
                        L->top = top + 3;

                        VM_PROTECT(luaV_callTM(L, 2, LUAU_INSN_A(insn)));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                    else
                    {
                        // slow-path, may invoke C/Lua via metamethods
                        VM_PROTECT(luaV_doarithimpl<TM_DIV>(L, ra, rb, rc));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                }
            }

            VM_CASE(LOP_IDIV)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                VM_CASE_STKID rc = VM_REG(LUAU_INSN_C(insn));

                // fast-path
                if (LUAU_LIKELY(ttisnumber(rb) && ttisnumber(rc)))
                {
                    setnvalue(ra, luai_numidiv(nvalue(rb), nvalue(rc)));
                    VM_NEXT();
                }
                else if (ttisvector(rb) && ttisnumber(rc))
                {
                    const LUA_VECTOR_TYPE* vb = vvalue(rb);
                    LUA_VECTOR_TYPE vc = cast_to(LUA_VECTOR_TYPE, nvalue(rc));
                    luai_vecidivs(L, ra, vb, vc);
                    VM_NEXT();
                }
                else
                {
                    // fast-path for userdata with C functions
                    StkId rbc = ttisnumber(rb) ? rc : rb;
                    const TValue* fn = 0;
                    if (ttisuserdata(rbc) && (fn = luaT_gettmbyobj(L, rbc, TM_IDIV)) && iscfunction(fn))
                    {
                        // note: it's safe to push arguments past top for complicated reasons (see top of the file)
                        LUAU_ASSERT(L->top + 3 < L->stack + L->stacksize);
                        StkId top = L->top;
                        vm_setobj2s<HasDoubleVectors>(L, top + 0, fn, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 1, rb, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 2, rc, pc);
                        L->top = top + 3;

                        VM_PROTECT(luaV_callTM(L, 2, LUAU_INSN_A(insn)));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                    else
                    {
                        // slow-path, may invoke C/Lua via metamethods
                        VM_PROTECT(luaV_doarithimpl<TM_IDIV>(L, ra, rb, rc));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                }
            }

            VM_CASE(LOP_MOD)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                VM_CASE_STKID rc = VM_REG(LUAU_INSN_C(insn));

                // fast-path
                if (ttisnumber(rb) && ttisnumber(rc))
                {
                    double nb = nvalue(rb);
                    double nc = nvalue(rc);
                    setnvalue(ra, luai_nummod(nb, nc));
                    VM_NEXT();
                }
                else
                {
                    // slow-path, may invoke C/Lua via metamethods
                    VM_PROTECT(luaV_doarithimpl<TM_MOD>(L, ra, rb, rc));
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_POW)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                VM_CASE_STKID rc = VM_REG(LUAU_INSN_C(insn));

                // fast-path
                if (ttisnumber(rb) && ttisnumber(rc))
                {
                    setnvalue(ra, pow(nvalue(rb), nvalue(rc)));
                    VM_NEXT();
                }
                else
                {
                    // slow-path, may invoke C/Lua via metamethods
                    VM_PROTECT(luaV_doarithimpl<TM_POW>(L, ra, rb, rc));
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_ADDK)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                TValue* kv = VM_KV(LUAU_INSN_C(insn));

                // fast-path
                if (ttisnumber(rb))
                {
                    setnvalue(ra, nvalue(rb) + nvalue(kv));
                    VM_NEXT();
                }
                else
                {
                    // slow-path, may invoke C/Lua via metamethods
                    VM_PROTECT(luaV_doarithimpl<TM_ADD>(L, ra, rb, kv));
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_SUBK)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                TValue* kv = VM_KV(LUAU_INSN_C(insn));

                // fast-path
                if (ttisnumber(rb))
                {
                    setnvalue(ra, nvalue(rb) - nvalue(kv));
                    VM_NEXT();
                }
                else
                {
                    // slow-path, may invoke C/Lua via metamethods
                    VM_PROTECT(luaV_doarithimpl<TM_SUB>(L, ra, rb, kv));
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_MULK)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                TValue* kv = VM_KV(LUAU_INSN_C(insn));

                // fast-path
                if (LUAU_LIKELY(ttisnumber(rb)))
                {
                    setnvalue(ra, nvalue(rb) * nvalue(kv));
                    VM_NEXT();
                }
                else if (ttisvector(rb))
                {
                    const LUA_VECTOR_TYPE* vb = vvalue(rb);
                    LUA_VECTOR_TYPE vc = cast_to(LUA_VECTOR_TYPE, nvalue(kv));
                    luai_vecmuls(L, ra, vb, vc);
                    VM_NEXT();
                }
                else
                {
                    // fast-path for userdata with C functions
                    const TValue* fn = 0;
                    if (ttisuserdata(rb) && (fn = luaT_gettmbyobj(L, rb, TM_MUL)) && iscfunction(fn))
                    {
                        // note: it's safe to push arguments past top for complicated reasons (see top of the file)
                        LUAU_ASSERT(L->top + 3 < L->stack + L->stacksize);
                        StkId top = L->top;
                        vm_setobj2s<HasDoubleVectors>(L, top + 0, fn, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 1, rb, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 2, kv, pc);
                        L->top = top + 3;

                        VM_PROTECT(luaV_callTM(L, 2, LUAU_INSN_A(insn)));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                    else
                    {
                        // slow-path, may invoke C/Lua via metamethods
                        VM_PROTECT(luaV_doarithimpl<TM_MUL>(L, ra, rb, kv));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                }
            }

            VM_CASE(LOP_DIVK)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                TValue* kv = VM_KV(LUAU_INSN_C(insn));

                // fast-path
                if (LUAU_LIKELY(ttisnumber(rb)))
                {
                    setnvalue(ra, nvalue(rb) / nvalue(kv));
                    VM_NEXT();
                }
                else if (ttisvector(rb))
                {
                    const LUA_VECTOR_TYPE* vb = vvalue(rb);
                    LUA_VECTOR_TYPE nc = cast_to(LUA_VECTOR_TYPE, nvalue(kv));
                    luai_vecdivs(L, ra, vb, nc);
                    VM_NEXT();
                }
                else
                {
                    // fast-path for userdata with C functions
                    const TValue* fn = 0;
                    if (ttisuserdata(rb) && (fn = luaT_gettmbyobj(L, rb, TM_DIV)) && iscfunction(fn))
                    {
                        // note: it's safe to push arguments past top for complicated reasons (see top of the file)
                        LUAU_ASSERT(L->top + 3 < L->stack + L->stacksize);
                        StkId top = L->top;
                        vm_setobj2s<HasDoubleVectors>(L, top + 0, fn, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 1, rb, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 2, kv, pc);
                        L->top = top + 3;

                        VM_PROTECT(luaV_callTM(L, 2, LUAU_INSN_A(insn)));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                    else
                    {
                        // slow-path, may invoke C/Lua via metamethods
                        VM_PROTECT(luaV_doarithimpl<TM_DIV>(L, ra, rb, kv));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                }
            }

            VM_CASE(LOP_IDIVK)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                TValue* kv = VM_KV(LUAU_INSN_C(insn));

                // fast-path
                if (LUAU_LIKELY(ttisnumber(rb)))
                {
                    setnvalue(ra, luai_numidiv(nvalue(rb), nvalue(kv)));
                    VM_NEXT();
                }
                else if (ttisvector(rb))
                {
                    const LUA_VECTOR_TYPE* vb = vvalue(rb);
                    LUA_VECTOR_TYPE vc = cast_to(LUA_VECTOR_TYPE, nvalue(kv));
                    luai_vecidivs(L, ra, vb, vc);
                    VM_NEXT();
                }
                else
                {
                    // fast-path for userdata with C functions
                    const TValue* fn = 0;
                    if (ttisuserdata(rb) && (fn = luaT_gettmbyobj(L, rb, TM_IDIV)) && iscfunction(fn))
                    {
                        // note: it's safe to push arguments past top for complicated reasons (see top of the file)
                        LUAU_ASSERT(L->top + 3 < L->stack + L->stacksize);
                        StkId top = L->top;
                        vm_setobj2s<HasDoubleVectors>(L, top + 0, fn, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 1, rb, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 2, kv, pc);
                        L->top = top + 3;

                        VM_PROTECT(luaV_callTM(L, 2, LUAU_INSN_A(insn)));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                    else
                    {
                        // slow-path, may invoke C/Lua via metamethods
                        VM_PROTECT(luaV_doarithimpl<TM_IDIV>(L, ra, rb, kv));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                }
            }

            VM_CASE(LOP_MODK)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                TValue* kv = VM_KV(LUAU_INSN_C(insn));

                // fast-path
                if (ttisnumber(rb))
                {
                    double nb = nvalue(rb);
                    double nk = nvalue(kv);
                    setnvalue(ra, luai_nummod(nb, nk));
                    VM_NEXT();
                }
                else
                {
                    // slow-path, may invoke C/Lua via metamethods
                    VM_PROTECT(luaV_doarithimpl<TM_MOD>(L, ra, rb, kv));
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_POWK)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                TValue* kv = VM_KV(LUAU_INSN_C(insn));

                // fast-path
                if (ttisnumber(rb))
                {
                    double nb = nvalue(rb);
                    double nk = nvalue(kv);

                    // pow is very slow so we specialize this for ^2, ^0.5 and ^3
                    double r = (nk == 2.0) ? nb * nb : (nk == 0.5) ? sqrt(nb) : (nk == 3.0) ? nb * nb * nb : pow(nb, nk);

                    setnvalue(ra, r);
                    VM_NEXT();
                }
                else
                {
                    // slow-path, may invoke C/Lua via metamethods
                    VM_PROTECT(luaV_doarithimpl<TM_POW>(L, ra, rb, kv));
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_AND)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                VM_CASE_STKID rc = VM_REG(LUAU_INSN_C(insn));

                vm_setobj2s<HasDoubleVectors>(L, ra, l_isfalse(rb) ? rb : rc, pc);
                VM_NEXT();
            }

            VM_CASE(LOP_OR)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                VM_CASE_STKID rc = VM_REG(LUAU_INSN_C(insn));

                vm_setobj2s<HasDoubleVectors>(L, ra, l_isfalse(rb) ? rc : rb, pc);
                VM_NEXT();
            }

            VM_CASE(LOP_ANDK)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                TValue* kv = VM_KV(LUAU_INSN_C(insn));

                vm_setobj2s<HasDoubleVectors>(L, ra, l_isfalse(rb) ? rb : kv, pc);
                VM_NEXT();
            }

            VM_CASE(LOP_ORK)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                TValue* kv = VM_KV(LUAU_INSN_C(insn));

                vm_setobj2s<HasDoubleVectors>(L, ra, l_isfalse(rb) ? kv : rb, pc);
                VM_NEXT();
            }

            VM_CASE(LOP_CONCAT)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                int b = LUAU_INSN_B(insn);
                int c = LUAU_INSN_C(insn);

                // This call may realloc the stack! So we need to query args further down
                VM_PROTECT(luaV_concat(L, c - b + 1, c));

                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));

                setobj2s(L, ra, base + b);
                VM_PROTECT(luaC_checkGC(L));
                VM_CHECK_DOUBLE_VEC_LATCH();
                VM_NEXT();
            }

            VM_CASE(LOP_NOT)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));

                int res = l_isfalse(rb);
                setbvalue(ra, res);
                VM_NEXT();
            }

            VM_CASE(LOP_MINUS)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));

                // fast-path
                if (LUAU_LIKELY(ttisnumber(rb)))
                {
                    setnvalue(ra, -nvalue(rb));
                    VM_NEXT();
                }
                else if (ttisvector(rb))
                {
                    const LUA_VECTOR_TYPE* vb = vvalue(rb);
                    luai_vecneg(L, ra, vb);
                    VM_NEXT();
                }
                else
                {
                    // fast-path for userdata with C functions
                    const TValue* fn = 0;
                    if (ttisuserdata(rb) && (fn = luaT_gettmbyobj(L, rb, TM_UNM)) && iscfunction(fn))
                    {
                        // note: it's safe to push arguments past top for complicated reasons (see top of the file)
                        LUAU_ASSERT(L->top + 2 < L->stack + L->stacksize);
                        StkId top = L->top;
                        vm_setobj2s<HasDoubleVectors>(L, top + 0, fn, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 1, rb, pc);
                        L->top = top + 2;

                        VM_PROTECT(luaV_callTM(L, 1, LUAU_INSN_A(insn)));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                    else
                    {
                        // slow-path, may invoke C/Lua via metamethods
                        VM_PROTECT(luaV_doarithimpl<TM_UNM>(L, ra, rb, rb));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                }
            }

            VM_CASE(LOP_LENGTH)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));

                // fast-path #1: tables
                if (LUAU_LIKELY(ttistable(rb)))
                {
                    LuaTable* h = hvalue(rb);

                    if (fastnotm(h->metatable, TM_LEN))
                    {
                        setnvalue(ra, cast_num(luaH_getn(h)));
                        VM_NEXT();
                    }
                    else
                    {
                        // slow-path, may invoke C/Lua via metamethods
                        VM_PROTECT(luaV_dolen(L, ra, rb));
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                }
                // fast-path #2: strings (not very important but easy to do)
                else if (ttisstring(rb))
                {
                    TString* ts = tsvalue(rb);
                    setnvalue(ra, cast_num(ts->len));
                    VM_NEXT();
                }
                else
                {
                    // slow-path, may invoke C/Lua via metamethods
                    VM_PROTECT(luaV_dolen(L, ra, rb));
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_NEWTABLE)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                int b = LUAU_INSN_B(insn);
                uint32_t aux = *pc++;

                VM_PROTECT_PC(); // luaH_new may fail due to OOM

                sethvalue(L, ra, luaH_new(L, aux, b == 0 ? 0 : (1 << (b - 1))));
                VM_PROTECT(luaC_checkGC(L));
                VM_CHECK_DOUBLE_VEC_LATCH();
                VM_NEXT();
            }

            VM_CASE(LOP_DUPTABLE)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                TValue* kv = VM_KV(LUAU_INSN_D(insn));

                VM_PROTECT_PC(); // luaH_clone may fail due to OOM

                sethvalue(L, ra, luaH_clone(L, hvalue(kv)));
                VM_PROTECT(luaC_checkGC(L));
                VM_CHECK_DOUBLE_VEC_LATCH();
                VM_NEXT();
            }

            VM_CASE(LOP_SETLIST)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = &base[LUAU_INSN_B(insn)]; // note: this can point to L->top if c == LUA_MULTRET making VM_REG unsafe to use
                int c = LUAU_INSN_C(insn) - 1;
                uint32_t index = *pc++;

                if (c == LUA_MULTRET)
                {
                    c = int(L->top - rb);
                    L->top = L->ci->top;
                }

                LuaTable* h = hvalue(ra);

                // TODO: we really don't need this anymore
                if (!ttistable(ra))
                    return; // temporary workaround to weaken a rather powerful exploitation primitive in case of a MITM attack on bytecode

                int last = index + c - 1;
                if (last > h->sizearray)
                {
                    VM_PROTECT_PC(); // luaH_resizearray may fail due to OOM

                    luaH_resizearray(L, h, last);
                }

                TValue* array = h->array;
                luaC_barrierfast(L, h);

#if LUA_VECTOR_DOUBLE == 1
                if (!HasDoubleVectors || LUAU_LIKELY(L->stacklanes == nullptr))
                {
                    for (int i = 0; i < c; ++i)
                        setobj(L, &array[index + i - 1], rb + i);
                }
                else
                {
                    VM_PROTECT_PC();

                    for (int i = 0; i < c; ++i)
                        setobj2tablearr(L, h, index + i - 1, rb + i);
                }
#else
                for (int i = 0; i < c; ++i)
                    setobj2table(L, h, &array[index + i - 1], rb + i);
#endif

                VM_NEXT();
            }

            VM_CASE(LOP_FORNPREP)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));

                if (!ttisnumber(ra + 0) || !ttisnumber(ra + 1) || !ttisnumber(ra + 2))
                {
                    // slow-path: can convert arguments to numbers and trigger Lua errors
                    // Note: this doesn't reallocate stack so we don't need to recompute ra/base
                    VM_PROTECT_PC();

                    luaV_prepareFORN(L, ra + 0, ra + 1, ra + 2);
                }

                double limit = nvalue(ra + 0);
                double step = nvalue(ra + 1);
                double idx = nvalue(ra + 2);

                // Note: make sure the loop condition is exactly the same between this and LOP_FORNLOOP so that we handle NaN/etc. consistently
                if (FFlag::LuauRuntimeFeedback)
                {
                    if (step > 0 ? idx <= limit : limit <= idx)
                        luau_addexeccount(L->ci->p, (limit - idx) / step + 1);
                    else
                        pc += LUAU_INSN_D(insn);
                }
                else
                {
                    pc += (step > 0 ? idx <= limit : limit <= idx) ? 0 : LUAU_INSN_D(insn);
                }

                VM_ASSERT_PC(pc);
                VM_NEXT();
            }

            VM_CASE(LOP_FORNLOOP)
            {
                VM_INTERRUPT(LatchResume::ForNLoopGc);
#if LUA_VECTOR_DOUBLE == 1
            resume_LOP_FORNLOOP_GC:
#endif
                VM_CHECK_GC(L, LatchResume::ForNLoop);
#if LUA_VECTOR_DOUBLE == 1
            resume_LOP_FORNLOOP:
#endif
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                LUAU_ASSERT(ttisnumber(ra + 0) && ttisnumber(ra + 1) && ttisnumber(ra + 2));

                double limit = nvalue(ra + 0);
                double step = nvalue(ra + 1);
                double idx = nvalue(ra + 2) + step;

                setnvalue(ra + 2, idx);

                // Note: make sure the loop condition is exactly the same between this and LOP_FORNPREP so that we handle NaN/etc. consistently
                if (step > 0 ? idx <= limit : limit <= idx)
                {
                    pc += LUAU_INSN_D(insn);
                    VM_ASSERT_PC(pc);
                    VM_NEXT();
                }
                else
                {
                    // fallthrough to exit
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_FORGPREP)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));

                if (FFlag::DebugLuauUserDefinedClassesRuntime)
                {
                    // If this is a function it will be called
                    // during FORGLOOP
                    if (!ttisfunction(ra))
                    {
                        LuaTable* mt = ttistable(ra)                         ? hvalue(ra)->metatable
                                       : ttisuserdata(ra)                    ? luai_udatametatable(L, ra)
                                       : (ttisfastlud(ra) && L->global->ext) ? L->global->ext->ludmt[fastludtag(ra)]
                                                                             : cast_to(LuaTable*, NULL);
                        const TValue* fn = fasttm(L, mt, TM_ITER);

                        if (LUAU_UNLIKELY(fn == NULL && ttisobject(ra)))
                        {
                            fn = luaT_gettmbyobj(L, ra, TM_ITER);
                            // if the metamethod is not present, error.
                            if (ttisnil(fn))
                            {
                                VM_PROTECT_PC();
                                luaG_typeerror(L, ra, "iterate over");
                            }
                        }

                        if (fn)
                        {
                            vm_setobj2s<HasDoubleVectors>(L, ra + 1, ra, pc);
                            vm_setobj2s<HasDoubleVectors>(L, ra, fn, pc);

                            L->top = ra + 2; // func + self arg
                            LUAU_ASSERT(L->top <= L->stack_last);

                            VM_PROTECT(luaD_call(L, ra, 3));
                            L->top = L->ci->top;

                            // recompute ra since stack might have been reallocated
                            ra = VM_REG(LUAU_INSN_A(insn));

                            // protect against __iter returning nil, since nil is used as a marker for builtin iteration in FORGLOOP
                            if (ttisnil(ra))
                            {
                                VM_PROTECT_PC(); // next call always errors
                                luaG_typeerror(L, ra, "call");
                            }
                        }
                        else if (fasttm(L, mt, TM_CALL))
                        {
                            // table or userdata with __call, will be called during FORGLOOP
                            // TODO: we might be able to stop supporting this depending on whether it's used in practice
                        }
                        else if (ttistable(ra))
                        {
                            if (FFlag::LuauRuntimeFeedback)
                            {
                                LuaTable* h = hvalue(ra);
#if LUA_VECTOR_DOUBLE == 1
                                int arrsize = luai_isdensevecarray(h) ? luai_denseveccap(h) : h->sizearray;
#else
                                int arrsize = h->sizearray;
#endif
                                luau_addexeccount(L->ci->p, arrsize + sizenode(h));
                            }

                            // set up registers for builtin iteration
                            vm_setobj2s<HasDoubleVectors>(L, ra + 1, ra, pc);
                            setpvalue(ra + 2, reinterpret_cast<void*>(uintptr_t(0)), LU_TAG_ITERATOR);
                            setnilvalue(ra);
                        }
                        else
                        {
                            VM_PROTECT_PC(); // next call always errors
                            luaG_typeerror(L, ra, "iterate over");
                        }
                    }
                }
                else
                {

                    if (ttisfunction(ra))
                    {
                        // will be called during FORGLOOP
                    }
                    else
                    {
                        LuaTable* mt = ttistable(ra)                         ? hvalue(ra)->metatable
                                       : ttisuserdata(ra)                    ? luai_udatametatable(L, ra)
                                       : (ttisfastlud(ra) && L->global->ext) ? L->global->ext->ludmt[fastludtag(ra)]
                                                                             : cast_to(LuaTable*, NULL);

                        if (const TValue* fn = fasttm(L, mt, TM_ITER))
                        {
                            vm_setobj2s<HasDoubleVectors>(L, ra + 1, ra, pc);
                            vm_setobj2s<HasDoubleVectors>(L, ra, fn, pc);

                            L->top = ra + 2; // func + self arg
                            LUAU_ASSERT(L->top <= L->stack_last);

                            VM_PROTECT(luaD_call(L, ra, 3));
                            L->top = L->ci->top;

                            // recompute ra since stack might have been reallocated
                            ra = VM_REG(LUAU_INSN_A(insn));

                            // protect against __iter returning nil, since nil is used as a marker for builtin iteration in FORGLOOP
                            if (ttisnil(ra))
                            {
                                VM_PROTECT_PC(); // next call always errors
                                luaG_typeerror(L, ra, "call");
                            }
                        }
                        else if (fasttm(L, mt, TM_CALL))
                        {
                            // table or userdata with __call, will be called during FORGLOOP
                            // TODO: we might be able to stop supporting this depending on whether it's used in practice
                        }
                        else if (ttistable(ra))
                        {
                            if (FFlag::LuauRuntimeFeedback)
                            {
                                LuaTable* h = hvalue(ra);
#if LUA_VECTOR_DOUBLE == 1
                                int arrsize = luai_isdensevecarray(h) ? luai_denseveccap(h) : h->sizearray;
#else
                                int arrsize = h->sizearray;
#endif
                                luau_addexeccount(L->ci->p, arrsize + sizenode(h));
                            }

                            // set up registers for builtin iteration
                            vm_setobj2s<HasDoubleVectors>(L, ra + 1, ra, pc);
                            setpvalue(ra + 2, reinterpret_cast<void*>(uintptr_t(0)), LU_TAG_ITERATOR);
                            setnilvalue(ra);
                        }
                        else
                        {
                            VM_PROTECT_PC(); // next call always errors
                            luaG_typeerror(L, ra, "iterate over");
                        }
                    }
                }

                pc += LUAU_INSN_D(insn);
                VM_ASSERT_PC(pc);
                VM_CHECK_DOUBLE_VEC_LATCH();
                VM_NEXT();
            }

            VM_CASE(LOP_FORGLOOP)
            {
                VM_INTERRUPT(LatchResume::ForGLoopGc);
#if LUA_VECTOR_DOUBLE == 1
            resume_LOP_FORGLOOP_GC:
#endif
                VM_CHECK_GC(L, LatchResume::ForGLoop);
#if LUA_VECTOR_DOUBLE == 1
            resume_LOP_FORGLOOP:
#endif
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                uint32_t aux = *pc;

                // fast-path: builtin table iteration
                // note: ra=nil guarantees ra+1=table and ra+2=userdata because of the setup by FORGPREP* opcodes
                // TODO: remove the table check per guarantee above
                if (ttisnil(ra) && ttistable(ra + 1))
                {
                    LuaTable* h = hvalue(ra + 1);
                    int index = int(reinterpret_cast<uintptr_t>(pvalue(ra + 2)));

                    int sizearray = h->sizearray;

                    // clear extra variables since we might have more than two
                    // note: while aux encodes ipairs bit, when set we always use 2 variables, so it's safe to check this via a signed comparison
                    if (LUAU_UNLIKELY(int(aux) > 2))
                        for (int i = 2; i < int(aux); ++i)
                            setnilvalue(ra + 3 + i);

#if LUA_VECTOR_DOUBLE == 1
                    if (HasDoubleVectors && LUAU_UNLIKELY(luai_isdensevecarray(h)))
                    {
                        VM_PROTECT_PC();
                        if (forgloop_densevec(L, h, index, int(aux), ra))
                        {
                            pc += LUAU_INSN_D(insn);
                            VM_ASSERT_PC(pc);
                        }
                        else
                        {
                            pc++;
                        }
                        VM_NEXT();
                    }
#endif

                    // terminate ipairs-style traversal early when encountering nil
                    if (int(aux) < 0 && (unsigned(index) >= unsigned(sizearray) || ttisnil(&h->array[index])))
                    {
                        pc++;
                        VM_NEXT();
                    }

                    // first we advance index through the array portion
                    while (unsigned(index) < unsigned(sizearray))
                    {
                        TValue* e = &h->array[index];

                        if (!ttisnil(e))
                        {
                            setpvalue(ra + 2, reinterpret_cast<void*>(uintptr_t(index + 1)), LU_TAG_ITERATOR);
                            setnvalue(ra + 3, double(index + 1));
                            vm_setobj2s<HasDoubleVectors>(L, ra + 4, e, pc);

                            pc += LUAU_INSN_D(insn);
                            VM_ASSERT_PC(pc);
                            VM_NEXT();
                        }

                        index++;
                    }

                    int sizenode = 1 << h->lsizenode;

                    // then we advance index through the hash portion
                    while (unsigned(index - sizearray) < unsigned(sizenode))
                    {
                        LuaNode* n = &h->node[index - sizearray];

                        if (!ttisnil(gval(n)))
                        {
#if LUA_VECTOR_DOUBLE == 1
                            if (!HasDoubleVectors && LUAU_UNLIKELY(ttisvector(gval(n)) || n->key.tt == LUA_TVECTOR))
                            {
                                L->global->hasdoublevectors = 1;
                                pc -= 1;
                                L->ci->savedpc = pc;
                                luau_execute_impl<SingleStep, true>(L, false, -1, LatchResume::ForGLoop);
                                return;
                            }
#endif
                            setpvalue(ra + 2, reinterpret_cast<void*>(uintptr_t(index + 1)), LU_TAG_ITERATOR);
#if LUA_VECTOR_DOUBLE == 1
                            if (HasDoubleVectors && LUAU_UNLIKELY(n->key.tt == LUA_TVECTOR && L->stacklanes == nullptr))
                                VM_PROTECT_PC();
#endif
                            getnodekey(L, ra + 3, n);
                            vm_setobj2s<HasDoubleVectors>(L, ra + 4, gval(n), pc);

                            pc += LUAU_INSN_D(insn);
                            VM_ASSERT_PC(pc);
                            VM_NEXT();
                        }

                        index++;
                    }

                    // fallthrough to exit
                    pc++;
                    VM_NEXT();
                }
                else
                {
                    if (FFlag::LuauRuntimeFeedback)
                        L->ci->p->execcount++;

                    // note: it's safe to push arguments past top for complicated reasons (see top of the file)
                    vm_setobj2s<HasDoubleVectors>(L, ra + 3 + 2, ra + 2, pc);
                    vm_setobj2s<HasDoubleVectors>(L, ra + 3 + 1, ra + 1, pc);
                    vm_setobj2s<HasDoubleVectors>(L, ra + 3, ra, pc);

                    L->top = ra + 3 + 3; // func + 2 args (state and index)
                    LUAU_ASSERT(L->top <= L->stack_last);

                    bool yielded;
                    VM_PROTECT(yielded = luaD_performcally(L, ra + 3, uint8_t(aux)));

                    if (yielded)
                        goto exit;

                    L->top = L->ci->top;

                    // recompute ra since stack might have been reallocated
                    ra = VM_REG(LUAU_INSN_A(insn));

                    // copy first variable back into the iteration index
                    setobj2s(L, ra + 2, ra + 3);

                    // note that we need to increment pc by 1 to exit the loop since we need to skip over aux
                    pc += ttisnil(ra + 3) ? 1 : LUAU_INSN_D(insn);
                    VM_ASSERT_PC(pc);
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_FORGPREP_INEXT)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));

                // fast-path: ipairs/inext
                if (cl->env->safeenv && ttistable(ra + 1) && ttisnumber(ra + 2) && nvalue(ra + 2) == 0.0)
                {
                    if (FFlag::LuauRuntimeFeedback)
                    {
                        LuaTable* h = hvalue(ra + 1);
#if LUA_VECTOR_DOUBLE == 1
                        int arrsize = luai_isdensevecarray(h) ? luai_denseveccap(h) : h->sizearray;
#else
                        int arrsize = h->sizearray;
#endif
                        luau_addexeccount(L->ci->p, arrsize);
                    }

                    setnilvalue(ra);
                    // ra+1 is already the table
                    setpvalue(ra + 2, reinterpret_cast<void*>(uintptr_t(0)), LU_TAG_ITERATOR);
                }
                else if (!ttisfunction(ra))
                {
                    VM_PROTECT_PC(); // next call always errors
                    luaG_typeerror(L, ra, "iterate over");
                }

                pc += LUAU_INSN_D(insn);
                VM_ASSERT_PC(pc);
                VM_NEXT();
            }

            VM_CASE(LOP_FORGPREP_NEXT)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));

                // fast-path: pairs/next
                if (cl->env->safeenv && ttistable(ra + 1) && ttisnil(ra + 2))
                {
                    if (FFlag::LuauRuntimeFeedback)
                    {
                        LuaTable* h = hvalue(ra + 1);
#if LUA_VECTOR_DOUBLE == 1
                        int arrsize = luai_isdensevecarray(h) ? luai_denseveccap(h) : h->sizearray;
#else
                        int arrsize = h->sizearray;
#endif
                        luau_addexeccount(L->ci->p, arrsize + sizenode(h));
                    }

                    setnilvalue(ra);
                    // ra+1 is already the table
                    setpvalue(ra + 2, reinterpret_cast<void*>(uintptr_t(0)), LU_TAG_ITERATOR);
                }
                else if (!ttisfunction(ra))
                {
                    VM_PROTECT_PC(); // next call always errors
                    luaG_typeerror(L, ra, "iterate over");
                }

                pc += LUAU_INSN_D(insn);
                VM_ASSERT_PC(pc);
                VM_NEXT();
            }

            VM_CASE(LOP_NATIVECALL)
            {
                Proto* p = L->ci->p;

                // a lazy-load stub (luau_loadlazy): build the function, then enter it like LOP_CALL does
                // stubs never have execdata and native functions always do; checking execdata avoids loading lazychunk on the native path
                if (LUAU_UNLIKELY(!p->execdata))
                {
                    LUAU_ASSERT(p->lazychunk);

                    VM_PROTECT(luaV_buildlazyproto(L, p));

                    pc = SingleStep ? p->code : p->codeentry;
                    L->ci->savedpc = pc;
#if LUA_VECTOR_DOUBLE == 1
                    if (!HasDoubleVectors && LUAU_UNLIKELY(L->global->hasdoublevectors))
                    {
                        luau_execute_impl<SingleStep, true>(L, false);
                        return;
                    }
#endif
                    k = p->k;
                    VM_NEXT();
                }

                LUAU_ASSERT(p->execdata);

                CallInfo* ci = L->ci;

                ci->flags |= LUA_CALLINFO_NATIVE;
                ci->savedpc = p->code;

                if (L->global->ecb.enter(L, p) == 1)
                    goto reentry;
                else
                    goto exit;
            }

            VM_CASE(LOP_GETVARARGS)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                int b = LUAU_INSN_B(insn) - 1;
                int n = cast_int(base - L->ci->func) - L->ci->p->numparams - 1;

                if (b == LUA_MULTRET)
                {
                    VM_PROTECT(luaD_checkstack(L, n));
                    VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn)); // previous call may change the stack

#if LUA_VECTOR_DOUBLE == 1
                    if (!HasDoubleVectors || LUAU_LIKELY(L->stacklanes == nullptr))
                    {
                        for (int j = 0; j < n; j++)
                            setobj2s_novec(L, ra + j, base - n + j);
                    }
                    else
                    {
                        for (int j = 0; j < n; j++)
                            setobj2s(L, ra + j, base - n + j);
                    }
#else
                    for (int j = 0; j < n; j++)
                        setobj2s(L, ra + j, base - n + j);
#endif

                    L->top = ra + n;
                    VM_NEXT();
                }
                else
                {
                    VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));

#if LUA_VECTOR_DOUBLE == 1
                    if (!HasDoubleVectors || LUAU_LIKELY(L->stacklanes == nullptr))
                    {
                        for (int j = 0; j < b && j < n; j++)
                            setobj2s_novec(L, ra + j, base - n + j);
                    }
                    else
                    {
                        for (int j = 0; j < b && j < n; j++)
                            setobj2s(L, ra + j, base - n + j);
                    }
#else
                    for (int j = 0; j < b && j < n; j++)
                        setobj2s(L, ra + j, base - n + j);
#endif
                    for (int j = n; j < b; j++)
                        setnilvalue(ra + j);
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_DUPCLOSURE)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                TValue* kv = VM_KV(LUAU_INSN_D(insn));

                Closure* kcl = clvalue(kv);

                VM_PROTECT_PC(); // luaF_newLclosure may fail due to OOM

                // clone closure if the environment is not shared
                // note: we save closure to stack early in case the code below wants to capture it by value
                Closure* ncl = (kcl->env == cl->env) ? kcl : luaF_newLclosure(L, kcl->nupvalues, cl->env, getproto(kcl));
                setclvalue(L, ra, ncl);

                // this loop does three things:
                // - if the closure was created anew, it just fills it with upvalues
                // - if the closure from the constant table is used, it fills it with upvalues so that it can be shared in the future
                // - if the closure is reused, it checks if the reuse is safe via rawequal, and falls back to duplicating the closure
                // normally this would use two separate loops, for reuse check and upvalue setup, but MSVC codegen goes crazy if you do that
                for (int ui = 0; ui < kcl->nupvalues; ++ui)
                {
                    Instruction uinsn = pc[ui];
                    LUAU_ASSERT(LUAU_INSN_OP(uinsn) == LOP_CAPTURE);
                    LUAU_ASSERT(LUAU_INSN_A(uinsn) == LCT_VAL || LUAU_INSN_A(uinsn) == LCT_UPVAL);

                    TValue* uv = (LUAU_INSN_A(uinsn) == LCT_VAL) ? VM_REG(LUAU_INSN_B(uinsn)) : VM_UV(LUAU_INSN_B(uinsn));

                    // check if the existing closure is safe to reuse
                    if (ncl == kcl && luaO_rawequalObj(&ncl->l.uprefs[ui], uv))
                        continue;

                    // lazily clone the closure and update the upvalues
                    if (ncl == kcl && kcl->preload == 0)
                    {
                        ncl = luaF_newLclosure(L, kcl->nupvalues, cl->env, getproto(kcl));
                        setclvalue(L, ra, ncl);

                        ui = -1; // restart the loop to fill all upvalues
                        continue;
                    }

                    // this updates a newly created closure, or an existing closure created during preload, in which case we need a barrier
                    vm_setobj2closure<HasDoubleVectors>(L, ncl, &ncl->l.uprefs[ui], uv);
                    luaC_barrier(L, ncl, uv);
                }

                // this is a noop if ncl is newly created or shared successfully, but it has to run after the closure is preloaded for the first time
                ncl->preload = 0;

                if (kcl != ncl)
                    VM_PROTECT(luaC_checkGC(L));

                pc += kcl->nupvalues;
                VM_CHECK_DOUBLE_VEC_LATCH();
                VM_NEXT();
            }

            VM_CASE(LOP_PREPVARARGS)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                int numparams = LUAU_INSN_A(insn);

                // all fixed parameters are copied after the top so we need more stack space
                VM_PROTECT(luaD_checkstack(L, cl->stacksize + numparams));

                // the caller must have filled extra fixed arguments with nil
                LUAU_ASSERT(cast_int(L->top - base) >= numparams);

                // move fixed parameters to final position
                StkId fixed = base; // first fixed argument
                base = L->top;      // final position of first argument

#if LUA_VECTOR_DOUBLE == 1
                if (!HasDoubleVectors || LUAU_LIKELY(L->stacklanes == nullptr))
                {
                    for (int i = 0; i < numparams; ++i)
                    {
                        setobj2s_novec(L, base + i, fixed + i);
                        setnilvalue(fixed + i);
                    }
                }
                else
                {
                    for (int i = 0; i < numparams; ++i)
                    {
                        setobj2s(L, base + i, fixed + i);
                        setnilvalue(fixed + i);
                    }
                }
#else
                for (int i = 0; i < numparams; ++i)
                {
                    setobj2s(L, base + i, fixed + i);
                    setnilvalue(fixed + i);
                }
#endif

                // rewire our stack frame to point to the new base
                L->ci->base = base;
                L->ci->top = base + cl->stacksize;

                L->base = base;
                L->top = L->ci->top;
                VM_NEXT();
            }
            VM_CASE(LOP_JUMPBACK)
            {
                VM_INTERRUPT(LatchResume::JumpBackGc);
#if LUA_VECTOR_DOUBLE == 1
            resume_LOP_JUMPBACK_GC:
#endif
                VM_CHECK_GC(L, LatchResume::JumpBack);
#if LUA_VECTOR_DOUBLE == 1
            resume_LOP_JUMPBACK:
#endif
                VM_CASE_INSTRUCTION insn = *pc++;

                if (FFlag::LuauRuntimeFeedback)
                    L->ci->p->execcount++;

                pc += LUAU_INSN_D(insn);
                VM_ASSERT_PC(pc);
                VM_NEXT();
            }

            VM_CASE(LOP_LOADKX)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                uint32_t aux = *pc++;
                TValue* kv = VM_KV(aux);

                vm_setobj2s<HasDoubleVectors>(L, ra, kv, pc);
                VM_NEXT();
            }

            VM_CASE(LOP_JUMPX)
            {
                VM_INTERRUPT(LatchResume::JumpXGc);
#if LUA_VECTOR_DOUBLE == 1
            resume_LOP_JUMPX_GC:
#endif
                VM_CHECK_GC(L, LatchResume::JumpX);
#if LUA_VECTOR_DOUBLE == 1
            resume_LOP_JUMPX:
#endif
                VM_CASE_INSTRUCTION insn = *pc++;

                pc += LUAU_INSN_E(insn);
                VM_ASSERT_PC(pc);
                VM_NEXT();
            }

            VM_CASE(LOP_FASTCALL)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                int bfid = LUAU_INSN_A(insn);
                int skip = LUAU_INSN_C(insn);
                VM_ASSERT_PC(pc + skip);

                Instruction call = pc[skip];
                LUAU_ASSERT(LUAU_INSN_OP(call) == LOP_CALL);

                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(call));

                int nparams = LUAU_INSN_B(call) - 1;
                int nresults = LUAU_INSN_C(call) - 1;

                nparams = (nparams == LUA_MULTRET) ? int(L->top - ra - 1) : nparams;

                luau_FastFunction f = luauF_table[bfid];
                LUAU_ASSERT(f);

                if (cl->env->safeenv)
                {
                    VM_PROTECT_PC(); // f may fail due to OOM

                    int n = f(L, ra, ra + 1, nresults, ra + 2, nparams);

                    if (n >= 0)
                    {
                        // when nresults != MULTRET, L->top might be pointing to the middle of stack frame if nparams is equal to MULTRET
                        // instead of restoring L->top to L->ci->top if nparams is MULTRET, we do it unconditionally to skip an extra check
                        L->top = (nresults == LUA_MULTRET) ? ra + n : L->ci->top;

                        pc += skip + 1; // skip instructions that compute function as well as CALL
                        VM_ASSERT_PC(pc);
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                    else
                    {
                        // continue execution through the fallback code
                        VM_NEXT();
                    }
                }
                else
                {
                    // continue execution through the fallback code
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_COVERAGE)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                int hits = LUAU_INSN_E(insn);

                // update hits with saturated add and patch the instruction in place
                hits = (hits < (1 << 23) - 1) ? hits + 1 : hits;
                VM_PATCH_E(pc - 1, hits);

                VM_NEXT();
            }

            VM_CASE(LOP_CAPTURE)
            {
                LUAU_ASSERT(!"CAPTURE is a pseudo-opcode and must be executed as part of NEWCLOSURE");
                LUAU_UNREACHABLE();
            }

            VM_CASE(LOP_SUBRK)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                TValue* kv = VM_KV(LUAU_INSN_B(insn));
                VM_CASE_STKID rc = VM_REG(LUAU_INSN_C(insn));

                // fast-path
                if (ttisnumber(rc))
                {
                    setnvalue(ra, nvalue(kv) - nvalue(rc));
                    VM_NEXT();
                }
                else
                {
                    // slow-path, may invoke C/Lua via metamethods
                    VM_PROTECT(luaV_doarithimpl<TM_SUB>(L, ra, kv, rc));
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_DIVRK)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                TValue* kv = VM_KV(LUAU_INSN_B(insn));
                VM_CASE_STKID rc = VM_REG(LUAU_INSN_C(insn));

                // fast-path
                if (LUAU_LIKELY(ttisnumber(rc)))
                {
                    setnvalue(ra, nvalue(kv) / nvalue(rc));
                    VM_NEXT();
                }
                else if (ttisvector(rc))
                {
                    LUA_VECTOR_TYPE nb = cast_to(LUA_VECTOR_TYPE, nvalue(kv));
                    const LUA_VECTOR_TYPE* vc = vvalue(rc);
                    luai_vecsdiv(L, ra, nb, vc);
                    VM_NEXT();
                }
                else
                {
                    // slow-path, may invoke C/Lua via metamethods
                    VM_PROTECT(luaV_doarithimpl<TM_DIV>(L, ra, kv, rc));
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_FASTCALL1)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                int bfid = LUAU_INSN_A(insn);
                TValue* arg = VM_REG(LUAU_INSN_B(insn));
                int skip = LUAU_INSN_C(insn);
                VM_ASSERT_PC(pc + skip);

                Instruction call = pc[skip];
                LUAU_ASSERT(LUAU_INSN_OP(call) == LOP_CALL);

                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(call));

                int nparams = 1;
                int nresults = LUAU_INSN_C(call) - 1;

                luau_FastFunction f = luauF_table[bfid];
                LUAU_ASSERT(f);

                if (cl->env->safeenv)
                {
                    VM_PROTECT_PC(); // f may fail due to OOM

                    int n = f(L, ra, arg, nresults, NULL, nparams);

                    if (n >= 0)
                    {
                        if (nresults == LUA_MULTRET)
                            L->top = ra + n;

                        pc += skip + 1; // skip instructions that compute function as well as CALL
                        VM_ASSERT_PC(pc);
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                    else
                    {
                        // continue execution through the fallback code
                        VM_NEXT();
                    }
                }
                else
                {
                    // continue execution through the fallback code
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_FASTCALL2)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                int bfid = LUAU_INSN_A(insn);
                int skip = LUAU_INSN_C(insn) - 1;
                uint32_t aux = *pc++;
                TValue* arg1 = VM_REG(LUAU_INSN_B(insn));
                TValue* arg2 = VM_REG(aux);

                VM_ASSERT_PC(pc + skip);

                Instruction call = pc[skip];
                LUAU_ASSERT(LUAU_INSN_OP(call) == LOP_CALL);

                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(call));

                int nparams = 2;
                int nresults = LUAU_INSN_C(call) - 1;

                luau_FastFunction f = luauF_table[bfid];
                LUAU_ASSERT(f);

                if (cl->env->safeenv)
                {
                    VM_PROTECT_PC(); // f may fail due to OOM

                    int n = f(L, ra, arg1, nresults, arg2, nparams);

                    if (n >= 0)
                    {
                        if (nresults == LUA_MULTRET)
                            L->top = ra + n;

                        pc += skip + 1; // skip instructions that compute function as well as CALL
                        VM_ASSERT_PC(pc);
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                    else
                    {
                        // continue execution through the fallback code
                        VM_NEXT();
                    }
                }
                else
                {
                    // continue execution through the fallback code
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_FASTCALL2K)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                int bfid = LUAU_INSN_A(insn);
                int skip = LUAU_INSN_C(insn) - 1;
                uint32_t aux = *pc++;
                TValue* arg1 = VM_REG(LUAU_INSN_B(insn));
                TValue* arg2 = VM_KV(aux);

                VM_ASSERT_PC(pc + skip);

                Instruction call = pc[skip];
                LUAU_ASSERT(LUAU_INSN_OP(call) == LOP_CALL);

                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(call));

                int nparams = 2;
                int nresults = LUAU_INSN_C(call) - 1;

                luau_FastFunction f = luauF_table[bfid];
                LUAU_ASSERT(f);

                if (cl->env->safeenv)
                {
                    VM_PROTECT_PC(); // f may fail due to OOM

                    int n = f(L, ra, arg1, nresults, arg2, nparams);

                    if (n >= 0)
                    {
                        if (nresults == LUA_MULTRET)
                            L->top = ra + n;

                        pc += skip + 1; // skip instructions that compute function as well as CALL
                        VM_ASSERT_PC(pc);
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                    else
                    {
                        // continue execution through the fallback code
                        VM_NEXT();
                    }
                }
                else
                {
                    // continue execution through the fallback code
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_FASTCALL3)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                int bfid = LUAU_INSN_A(insn);
                int skip = LUAU_INSN_C(insn) - 1;
                uint32_t aux = *pc++;
                TValue* arg1 = VM_REG(LUAU_INSN_B(insn));
                TValue* arg2 = VM_REG(LUAU_INSN_AUX_A(aux));
                TValue* arg3 = VM_REG(LUAU_INSN_AUX_B(aux));

                VM_ASSERT_PC(pc + skip);

                Instruction call = pc[skip];
                LUAU_ASSERT(LUAU_INSN_OP(call) == LOP_CALL);

                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(call));

                int nparams = 3;
                int nresults = LUAU_INSN_C(call) - 1;

                luau_FastFunction f = luauF_table[bfid];
                LUAU_ASSERT(f);

                if (cl->env->safeenv)
                {
                    VM_PROTECT_PC(); // f may fail due to OOM

                    // note: it's safe to push arguments past top for complicated reasons (see top of the file)
                    LUAU_ASSERT(L->top + 2 < L->stack + L->stacksize);
                    StkId top = L->top;
                    vm_setobj2s<HasDoubleVectors>(L, top, arg2, pc);
                    vm_setobj2s<HasDoubleVectors>(L, top + 1, arg3, pc);

                    int n = f(L, ra, arg1, nresults, top, nparams);

                    if (n >= 0)
                    {
                        if (nresults == LUA_MULTRET)
                            L->top = ra + n;

                        pc += skip + 1; // skip instructions that compute function as well as CALL
                        VM_ASSERT_PC(pc);
                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                    else
                    {
                        // continue execution through the fallback code
                        VM_NEXT();
                    }
                }
                else
                {
                    // continue execution through the fallback code
                    VM_NEXT();
                }
            }

            VM_CASE(LOP_BREAK)
            {
                LUAU_ASSERT(L->ci->p->debuginsn);

                uint8_t op = L->ci->p->debuginsn[unsigned(pc - L->ci->p->code)];
                LUAU_ASSERT(op != LOP_BREAK);

                if (L->global->cb.debugbreak)
                {
                    VM_PROTECT(luau_callhook(L, L->global->cb.debugbreak, NULL));

                    // allow debugbreak hook to put thread into error/yield state
                    if (L->status != 0)
                        goto exit;
                }

#if LUA_VECTOR_DOUBLE == 1
                if (!HasDoubleVectors && LUAU_UNLIKELY(L->global->hasdoublevectors))
                {
                    L->ci->savedpc = pc;
                    luau_execute_impl<SingleStep, true>(L, false, op);
                    return;
                }
#endif

                VM_CONTINUE(op);
            }

            VM_CASE(LOP_JUMPXEQKNIL)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                uint32_t aux = *pc;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));

                pc += int(ttisnil(ra)) != LUAU_INSN_AUX_NOT(aux) ? LUAU_INSN_D(insn) : 1;
                VM_ASSERT_PC(pc);
                VM_NEXT();
            }

            VM_CASE(LOP_JUMPXEQKB)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                uint32_t aux = *pc;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                uint32_t expected = LUA_NANTAG_FALSE | (LUAU_INSN_AUX_KB(aux) ? LUA_NANTAG_SUB_BIT : 0u);

                pc += int(ra->tt.bits == expected) != LUAU_INSN_AUX_NOT(aux) ? LUAU_INSN_D(insn) : 1;
                VM_ASSERT_PC(pc);
                VM_NEXT();
            }

            VM_CASE(LOP_JUMPXEQKN)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                uint32_t aux = *pc;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                TValue* kv = VM_KV(LUAU_INSN_AUX_KV(aux));
                LUAU_ASSERT(ttisnumber(kv));

#if defined(__aarch64__)
                // On several ARM chips (Apple M1/M2, Neoverse N1), comparing the result of a floating-point comparison is expensive, and a branch
                // is much cheaper; on some 32-bit ARM chips (Cortex A53) the performance is about the same so we prefer less branchy variant there
                if (LUAU_INSN_AUX_NOT(aux))
                    pc += !(ttisnumber(ra) && nvalue(ra) == nvalue(kv)) ? LUAU_INSN_D(insn) : 1;
                else
                    pc += (ttisnumber(ra) && nvalue(ra) == nvalue(kv)) ? LUAU_INSN_D(insn) : 1;
#else
                pc += int(ttisnumber(ra) && nvalue(ra) == nvalue(kv)) != LUAU_INSN_AUX_NOT(aux) ? LUAU_INSN_D(insn) : 1;
#endif
                VM_ASSERT_PC(pc);
                VM_NEXT();
            }

            VM_CASE(LOP_JUMPXEQKS)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                uint32_t aux = *pc;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                TValue* kv = VM_KV(LUAU_INSN_AUX_KV(aux));
                LUAU_ASSERT(ttisstring(kv));

                pc += int(ttisstring(ra) && gcvalue(ra) == gcvalue(kv)) != LUAU_INSN_AUX_NOT(aux) ? LUAU_INSN_D(insn) : 1;
                VM_ASSERT_PC(pc);
                VM_NEXT();
            }

            VM_CASE(LOP_GETUDATAKS)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                uint32_t aux = *pc++;
                uint32_t kidx = LUAU_INSN_AUX_KV16(aux);
                TValue* kv = VM_KV(kidx);

                if (LUAU_LIKELY(ttisrealuserdata(rb) || (ttisfastlud(rb) && L->global->ext)))
                {
                    bool islud = ttisfastlud(rb);
                    int utag = islud ? fastludtag(rb) : userdatatag(rb);
                    LuaTable* dispatch = islud ? L->global->ext->luddirectfields[utag]
                                               : ((ttisfastuserdata(rb) && (udataextracaps(rb) & LUA_UDATA_CAP_NO_DIRECT_FIELDS))
                                                      ? nullptr
                                                      : L->global->udatadirectfields[utag]);
                    if (LUAU_UNLIKELY(dispatch != nullptr))
                    {
                        const TValue* fptr = luaH_getstr(dispatch, tsvalue(kv));
                        if (!ttisnil(fptr))
                        {
                            if (islud && ttisnumber(fptr))
                            {
                                luai_evalinlinevaluetypefield(rb, ra, uint32_t(nvalue(fptr)));
                            }
                            else
                            {
#if LUA_VECTOR_DOUBLE == 1
                                VM_PROTECT_PC();
                                DirectFieldResult dfr{L, ra};
                                void* resultarg = &dfr;
#else
                                void* resultarg = ra;
#endif
                                lua_UserdataDirectFieldGet fn = reinterpret_cast<lua_UserdataDirectFieldGet>(pvalue(fptr));
                                if (islud)
                                {
                                    if (LUAU_LIKELY(ra != rb))
                                        fn(rb, resultarg);
                                    else
                                        callfastluddirectfieldaliased(fn, rb, resultarg);
                                }
                                else
                                {
                                    fn(uvalue(rb)->data, resultarg);
                                }
                            }
                            VM_CHECK_DOUBLE_VEC_LATCH();
                            VM_NEXT();
                        }
                    }

                    lua_UdataDirectAccessData& udatadirect = islud ? L->global->ext->luddirect[utag] : L->global->udatadirect[utag];
                    lua_UserdataDirectAccess onudataindex = udatadirect.index;
                    TValue* tm = &udatadirect.indextm;

                    if (LUAU_LIKELY(onudataindex != nullptr && !ttisnil(tm)))
                    {
                        // note: it's safe to push arguments past top for complicated reasons (see top of the file)
                        LUAU_ASSERT(L->top + 3 < L->stack + L->stacksize);
                        StkId top = L->top;
                        vm_setobj2s<HasDoubleVectors>(L, top + 0, tm, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 1, rb, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 2, kv, pc);
                        L->top += 3;

                        L->ci->savedpc = pc;

                        ++L->nCcalls;

                        if (L->nCcalls >= LUAI_MAXCCALLS)
                            luaD_checkCstack(L);

                        luau_setupcci(L, 1, top);

                        uint16_t cachedslot = LUAU_INSN_AUX_SLOT(aux);
                        if (LUAU_UNLIKELY(islud))
                            invokedirectaccesslud(onudataindex, L, L->base, tsvalue(kv)->atom, &cachedslot, utag);
                        else
                            onudataindex(L, uvalue(L->base)->data, tsvalue(kv)->atom, &cachedslot, utag);

                        // update cached slot if instruction didn't deoptimize
                        if (cachedslot != LUAU_INSN_AUX_SLOT(aux) && LUAU_INSN_OP(*(pc - 2)) == LOP_GETUDATAKS)
                            VM_PATCH_AUX_SLOT(pc - 1, kidx, cachedslot);

                        // ci is our callinfo, cip is our parent
                        CallInfo* ci = L->ci;
                        CallInfo* cip = ci - 1;

                        L->ci = cip;
                        L->base = cip->base;
                        --L->nCcalls;

                        // stack may have been reallocated, so we need to refresh base ptr
                        base = L->base;
                        ra = VM_REG(LUAU_INSN_A(insn));

                        // grab result while L->top is still pointed to the previous function frame
                        setobj2s(L, ra, L->top - 1);

                        // then update top
                        L->top = cip->top;

                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                }

                // Slow path - backpatch and dispatch to regular table access
                VM_PATCH_OP(pc - 2, LOP_GETTABLEKS);
                VM_PATCH_AUX_SLOT(pc - 1, kidx, 0);

                pc -= 2;
                VM_CONTINUE(LOP_GETTABLEKS);
            }

            VM_CASE(LOP_SETUDATAKS)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                uint32_t aux = *pc++;
                uint32_t kidx = LUAU_INSN_AUX_KV16(aux);
                TValue* kv = VM_KV(kidx);

                if (LUAU_LIKELY(ttisrealuserdata(rb) || (ttisfastlud(rb) && L->global->ext)))
                {
                    bool islud = ttisfastlud(rb);
                    int utag = islud ? fastludtag(rb) : userdatatag(rb);
                    lua_UdataDirectAccessData& udatadirect = islud ? L->global->ext->luddirect[utag] : L->global->udatadirect[utag];
                    lua_UserdataDirectAccess onudatanewindex = udatadirect.newindex;
                    TValue* tm = &udatadirect.newindextm;

                    if (LUAU_LIKELY(onudatanewindex != nullptr && !ttisnil(tm)))
                    {
                        // note: it's safe to push arguments past top for complicated reasons (see top of the file)
                        LUAU_ASSERT(L->top + 4 < L->stack + L->stacksize);
                        StkId top = L->top;
                        vm_setobj2s<HasDoubleVectors>(L, top + 0, tm, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 1, rb, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 2, kv, pc);
                        vm_setobj2s<HasDoubleVectors>(L, top + 3, ra, pc);
                        L->top += 4;

                        L->ci->savedpc = pc;

                        ++L->nCcalls;

                        if (L->nCcalls >= LUAI_MAXCCALLS)
                            luaD_checkCstack(L);

                        luau_setupcci(L, 0, top);

                        uint16_t cachedslot = LUAU_INSN_AUX_SLOT(aux);
                        if (LUAU_UNLIKELY(islud))
                            invokedirectaccesslud(onudatanewindex, L, L->base, tsvalue(kv)->atom, &cachedslot, utag);
                        else
                            onudatanewindex(L, uvalue(L->base)->data, tsvalue(kv)->atom, &cachedslot, utag);

                        // update cached slot if instruction didn't deoptimize
                        if (cachedslot != LUAU_INSN_AUX_SLOT(aux) && LUAU_INSN_OP(*(pc - 2)) == LOP_SETUDATAKS)
                            VM_PATCH_AUX_SLOT(pc - 1, kidx, cachedslot);

                        // ci is our callinfo, cip is our parent
                        CallInfo* ci = L->ci;
                        CallInfo* cip = ci - 1;

                        L->ci = cip;
                        L->base = cip->base;
                        L->top = cip->top;
                        --L->nCcalls;

                        // stack may have been reallocated, so we need to refresh base ptr
                        base = L->base;

                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                }

                // Slow path - backpatch and dispatch to regular table access
                VM_PATCH_OP(pc - 2, LOP_SETTABLEKS);
                VM_PATCH_AUX_SLOT(pc - 1, kidx, 0);

                pc -= 2;
                VM_CONTINUE(LOP_SETTABLEKS);
            }

            VM_CASE(LOP_NAMECALLUDATA)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                uint32_t aux = *pc++;
                uint32_t kidx = LUAU_INSN_AUX_KV16(aux);
                TValue* kv = VM_KV(kidx);

                if (LUAU_LIKELY(ttisrealuserdata(rb) || (ttisfastlud(rb) && L->global->ext)))
                {
                    bool islud = ttisfastlud(rb);
                    int utag = islud ? fastludtag(rb) : userdatatag(rb);
                    lua_UdataDirectAccessData& udatadirect = islud ? L->global->ext->luddirect[utag] : L->global->udatadirect[utag];
                    lua_UserdataDirectNamecall onudatanamecall = udatadirect.namecall;
                    TValue* tm = &udatadirect.namecalltm;

                    if (LUAU_LIKELY(onudatanamecall != nullptr && !ttisnil(tm)))
                    {
                        // note: order of copies allows rb to alias ra+1 or ra
                        vm_setobj2s<HasDoubleVectors>(L, ra + 1, rb, pc);
                        vm_setobj2s<HasDoubleVectors>(L, ra, tm, pc);
                        const Instruction* ncslot = pc - 1;

                        LUAU_ASSERT(LUAU_INSN_OP(*pc) == LOP_CALL || LUAU_INSN_OP(*pc) == LOP_CALLFB);
                        insn = *pc++;
                        if (LUAU_INSN_OP(insn) == LOP_CALLFB)
                            pc++;

                        StkId callRa = VM_REG(LUAU_INSN_A(insn));
                        LUAU_ASSERT(callRa == ra);

                        // first half of OP_CALL
                        int nparams = LUAU_INSN_B(insn) - 1;
                        int nresults = LUAU_INSN_C(insn) - 1;

                        L->ci->savedpc = pc;
                        L->namecall = tsvalue(kv);
                        L->top = (nparams == LUA_MULTRET) ? L->top : ra + 1 + nparams;

                        // note: namecalls do not increase C call number and allow yielding

                        luau_setupcci(L, nresults, ra);

                        LUAU_ASSERT(tsvalue(kv)->atom >= 0);

                        uint16_t cachedslot = LUAU_INSN_AUX_SLOT(aux);
                        int results = LUAU_UNLIKELY(islud)
                                          ? invokedirectnamecalllud(onudatanamecall, L, L->base, tsvalue(kv)->atom, &cachedslot, utag)
                                          : onudatanamecall(L, uvalue(L->base)->data, tsvalue(kv)->atom, &cachedslot, utag);

                        // update cached slot if instruction didn't deoptimize
                        if (cachedslot != LUAU_INSN_AUX_SLOT(aux) && LUAU_INSN_OP(*(ncslot - 1)) == LOP_NAMECALLUDATA)
                            VM_PATCH_AUX_SLOT(ncslot, kidx, cachedslot);

                        // yield
                        if (results < 0)
                            return;

                        // ci is our callinfo, cip is our parent
                        CallInfo* ci = L->ci;
                        CallInfo* cip = ci - 1;

                        StkId res = ci->func;
                        StkId vali = L->top - results;
                        StkId valend = L->top;

                        int i;
#if LUA_VECTOR_DOUBLE == 1
                        if (LUAU_LIKELY(L->stacklanes == nullptr))
                        {
                            for (i = nresults; i != 0 && vali < valend; i--)
                                setobj2s_novec(L, res++, vali++);
                        }
                        else
                        {
                            for (i = nresults; i != 0 && vali < valend; i--)
                                setobj2s(L, res++, vali++);
                        }
#else
                        for (i = nresults; i != 0 && vali < valend; i--)
                            setobj2s(L, res++, vali++);
#endif
                        while (i-- > 0)
                            setnilvalue(res++);

                        L->ci = cip;
                        L->base = cip->base;
                        L->top = (nresults == LUA_MULTRET) ? res : cip->top;

                        // stack may have been reallocated, so we need to refresh base ptr
                        base = L->base;

                        VM_CHECK_DOUBLE_VEC_LATCH();
                        VM_NEXT();
                    }
                }

                // Slow path - backpatch and dispatch to regular namecall
                VM_PATCH_OP(pc - 2, LOP_NAMECALL);
                VM_PATCH_AUX_SLOT(pc - 1, kidx, 0);

                pc -= 2;
                VM_CONTINUE(LOP_NAMECALL);
            }

            VM_CASE(LOP_NEWCLASSMEMBER)
            {
                LUAU_ASSERT(FFlag::DebugLuauUserDefinedClassesRuntime);
                VM_CASE_INSTRUCTION insn = *pc++;
                uint32_t aux = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                uint8_t visibility = LuauClassMemberVisibility(LUAU_INSN_B(insn));
                LUAU_ASSERT(visibility == LuauClassMemberVisibility::LCMV_PUBLIC || visibility == LuauClassMemberVisibility::LCMV_PRIVATE);
                VM_CASE_STKID rc = VM_REG(LUAU_INSN_C(insn));
                VM_PROTECT_PC();
                if (visibility == LuauClassMemberVisibility::LCMV_PUBLIC)
                {
                    TValue* membername = VM_KV(aux);
                    luaR_addpublicstaticmember(L, classvalue(ra), tsvalue(membername), rc);
                }
                else
                {
                    uint8_t pindex = LUAU_INSN_AUX_A(aux);
                    luaR_addprivatestaticmember(L, classvalue(ra), pindex, rc);
                }
                VM_CHECK_DOUBLE_VEC_LATCH();
                VM_NEXT();
            }

            VM_CASE(LOP_CMPPROTO)
            {
                Instruction insn = *pc++;
                uint32_t funid = *pc++;
                StkId ra = VM_REG(LUAU_INSN_A(insn));

                if (LUAU_UNLIKELY(!isLfunction(ra)))
                {
                    pc += LUAU_INSN_D(insn) - 1;
                    VM_ASSERT_PC(pc);
                    VM_NEXT();
                }

                Closure* ccl = clvalue(ra);
                if (ccl->l.p->funid != funid)
                    pc += LUAU_INSN_D(insn) - 1;

                VM_ASSERT_PC(pc);
                VM_NEXT();
            }

            VM_CASE(LOP_FASTPCALL)
            {
                pc++;
                VM_INTERRUPT(LatchResume::FastPCall);
#if LUA_VECTOR_DOUBLE == 1
            resume_LOP_FASTPCALL:
#endif
                VM_CASE_INSTRUCTION insn = *(pc - 1);

                int pfid = LUAU_INSN_A(insn);
                int skip = LUAU_INSN_C(insn);
                VM_ASSERT_PC(pc + skip);

                Instruction call = pc[skip];
                LUAU_ASSERT(LUAU_INSN_OP(call) == LOP_CALL);

                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(call));

                int nparams = LUAU_INSN_B(call) - 1;
                int nresults = LUAU_INSN_C(call) - 1;

                nparams = (nparams == LUA_MULTRET) ? int(L->top - ra - 1) : nparams;

                // fast protected calls are only supported in safe environments and in yieldable contexts
                if (LUAU_UNLIKELY(!cl->env->safeenv) || L->nCcalls > L->baseCcalls)
                    VM_NEXT();

                int errfunc = luauPF_table[pfid](L, ra, nparams);

                if (errfunc < 0)
                    VM_NEXT();

                L->ci->savedpc = pc + skip + 1; // return skips the fallback path

                L->top = ra + 1 + nparams;

                // note: creating a call frame can invalidate 'ra' and other StkId
                luau_pushhandlerci(L, ra, errfunc, nresults);

                // prepare target call, note that we request fewer results from the target as pcalls provide 'status'
                StkId callerfunc = L->ci->base + errfunc;
                int calleeresults = (nresults > 0) ? nresults - 1 : nresults;
                int pr = luau_precall(L, callerfunc, calleeresults);

                if (LUAU_LIKELY(pr == PCRLUA))
                {
                    // target Luau function must return so that C continuation can be processed
                    L->ci->flags |= LUA_CALLINFO_RETURN;

                    Closure* fcl = clvalue(L->ci->func);
                    Proto* p = L->ci->p;

                    // reentry into the call (see LOP_CALL for description of how native calls are handled with 'codeentry')
                    pc = SingleStep ? p->code : p->codeentry;
                    cl = fcl;
                    base = L->base;
                    k = p->k;
                    VM_NEXT();
                }
                else if (pr == PCRC)
                {
                    luau_pospcallsuccess(L);
                    base = L->base;

                    pc += skip + 1; // skip instructions that compute function as well as CALL
                    VM_ASSERT_PC(pc);
                    VM_CHECK_DOUBLE_VEC_LATCH();
                    VM_NEXT();
                }

                LUAU_ASSERT(pr == PCRYIELD);
                goto exit;
            }

            VM_CASE(LOP_NEWCLASS)
            {
                LUAU_ASSERT(FFlag::DebugLuauUserDefinedClassesRuntime);
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                uint8_t super = LUAU_INSN_B(insn);

                // Load unreified class object from constant table using offset in aux
                uint32_t aux = *pc++;
                TValue* kv = VM_KV(aux);

                VM_PROTECT_PC();
                vm_setobj2s<HasDoubleVectors>(L, ra, kv, pc);

                LuauClass* newcls = classvalue(ra);
                newcls->isopen = (LUAU_INSN_C(insn) & 0x1u) != 0; // bottom bit of C is the isopen flag

                if (super != 0xff)
                {
                    VM_CASE_STKID rb = VM_REG(super);

                    if (LUAU_UNLIKELY(!ttisclass(rb)))
                        luaG_typeerror(L, rb, "extend");

                    LuauClass* inherited = luaR_inheritclass(L, newcls, classvalue(rb));
                    setclassvalue(L, ra, inherited);
                }

                VM_CHECK_DOUBLE_VEC_LATCH();
                VM_NEXT();
            }

            VM_CASE(LOP_CONSTRUCT)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                uint32_t fbslot = *pc++;

                VM_PROTECT_PC();
                luaR_tryconstructobject(L, ra, rb, fbslot);
                VM_CHECK_DOUBLE_VEC_LATCH();
                VM_NEXT();
            }

            VM_CASE(LOP_FINCONSTRUCT)
            {
                VM_CASE_INSTRUCTION insn = *pc++;
                TValue* arg = VM_REG(LUAU_INSN_A(insn));

                if (ttisobject(arg))
                {
                    // Class construction from a previous CONSTRUCT was successful, so do the work of the CALL and skip it
                    int skip = LUAU_INSN_C(insn);
                    VM_ASSERT_PC(pc + skip);

                    Instruction call = pc[skip];
                    LUAU_ASSERT(LUAU_INSN_OP(call) == LOP_CALL);

                    VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(call));
                    int nresults = LUAU_INSN_C(call) - 1;

                    StkId res = ra;
                    vm_setobj2s<HasDoubleVectors>(L, res++, arg, pc);

                    for (int i = 1; i < nresults; ++i)
                        setnilvalue(res++);

                    L->top = nresults == LUA_MULTRET ? ra + 1 : L->ci->top;
                    pc += skip + 1;
                    VM_ASSERT_PC(pc);
                }

                VM_NEXT();
            }

            VM_CASE(LOP_GETPRIVATEFIELD)
            {
                LUAU_ASSERT(FFlag::DebugLuauUserDefinedClassesRuntime);

                VM_CASE_INSTRUCTION insn = *pc++;
                uint32_t aux = *pc++;

                VM_PROTECT_PC();

                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));

                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));
                if (LUAU_UNLIKELY(!(ttisobject(rb) || ttisclass(rb))))
                    luaG_typeerror(L, rb, "access private field of");

                TValue* clsuv = VM_UV(LUAU_INSN_C(insn));
                TValue* clsv = ttisupval(clsuv) ? upvalue(clsuv)->v : clsuv;
                if (LUAU_UNLIKELY(!ttisclass(clsv)))
                    luaG_typeerror(L, clsv, "verify object is an instance of");

                LuauClass* cls = classvalue(clsv);

                if (ttisobject(rb))
                {
                    LuauObject* inst = objectvalue(rb);

                    if (!luaR_isinstance(inst, cls))
                        luaG_runerror(L, "attempt to illegally access private field");

                    if (LUAU_INSN_AUX_STATIC(aux))
                    {
                        uint8_t pindex = LUAU_INSN_AUX_A(aux);
                        // If namecall flag is set, put class instance/object into register after target
                        if (LUAU_INSN_AUX_NAMECALL(aux))
                            vm_setobj2s<HasDoubleVectors>(L, ra + 1, rb, pc);
                        vm_setobj2s<HasDoubleVectors>(L, ra, luaR_privatestaticmember(cls, pindex), pc);
                    }
                    else
                    {
                        uint32_t pindex = LUAU_INSN_AUX_A(aux) + cls->ownprivatefieldsstart;
                        LUAU_ASSERT(pindex < inst->numberofmembers);
                        // If namecall flag is set, put class instance/object into register after target
                        if (LUAU_INSN_AUX_NAMECALL(aux))
                            vm_setobj2s<HasDoubleVectors>(L, ra + 1, rb, pc);
                        vm_setobj2s<HasDoubleVectors>(L, ra, &inst->members[pindex], pc);
                    }
                }
                else
                {
                    LuauClass* srccls = classvalue(rb);

                    if (LUAU_UNLIKELY(!luaR_issubclass(srccls, cls)))
                        luaG_runerror(L, "attempt to illegally access private field of a class");
                    if (LUAU_UNLIKELY(!LUAU_INSN_AUX_STATIC(aux)))
                        luaG_runerror(L, "attempt to access private instance field of a class");

                    uint8_t pindex = LUAU_INSN_AUX_A(aux);
                    // If namecall flag is set, put class instance/object into register after target
                    if (LUAU_INSN_AUX_NAMECALL(aux))
                        vm_setobj2s<HasDoubleVectors>(L, ra + 1, rb, pc);
                    vm_setobj2s<HasDoubleVectors>(L, ra, luaR_privatestaticmember(cls, pindex), pc);
                }

                VM_NEXT();
            }

            VM_CASE(LOP_SETPRIVATEFIELD)
            {
                LUAU_ASSERT(FFlag::DebugLuauUserDefinedClassesRuntime);

                VM_CASE_INSTRUCTION insn = *pc++;
                uint32_t aux = *pc++;

                VM_CASE_STKID ra = VM_REG(LUAU_INSN_A(insn));
                VM_CASE_STKID rb = VM_REG(LUAU_INSN_B(insn));

                VM_PROTECT_PC();

                if (!ttisobject(rb))
                    luaG_typeerror(L, rb, "assign private field of");

                TValue* clsuv = VM_UV(LUAU_INSN_C(insn));
                TValue* clsv = ttisupval(clsuv) ? upvalue(clsuv)->v : clsuv;
                if (!ttisclass(clsv))
                    luaG_typeerror(L, clsv, "assign private field of");

                LuauObject* inst = objectvalue(rb);
                LuauClass* cls = classvalue(clsv);

                if (!luaR_isinstance(inst, cls))
                    luaG_runerror(L, "attempt to assign private field of an object with a different class");

                uint32_t pindex = (aux & 0xffu) + cls->ownprivatefieldsstart;
                LUAU_ASSERT(pindex < inst->numberofmembers);

                vm_setobj2object<HasDoubleVectors>(L, inst, &inst->members[pindex], ra);
                luaC_barrier(L, inst, ra);

                VM_NEXT();
            }

#if !VM_USE_CGOTO
        default:
            LUAU_ASSERT(!"Unknown opcode");
            LUAU_UNREACHABLE(); // improves switch() codegen by eliding opcode bounds checks
#endif
        }
    }

#if LUA_VECTOR_DOUBLE == 1
switchtovec:
    if (!HasDoubleVectors)
    {
        L->ci->savedpc = pc;
        luau_execute_impl<SingleStep, true>(L, false);
        return;
    }
    return;
#endif

exit:;
}

void luau_execute(lua_State* L)
{
    if (L->singlestep)
    {
        luau_execute_impl<true, true>(L, true);
        return;
    }

#if defined(_MSC_VER) && _MSC_VER < 1930
    // Work-around for MSVC 2019 unwind data miscompilation
    if (L->ci->flags & LUA_CALLINFO_NATIVE)
    {
        Proto* p = L->ci->p;
        LUAU_ASSERT(p->execdata);

        if (L->global->ecb.enter(L, p) == 0)
            return;
    }
#endif

#if LUA_VECTOR_DOUBLE == 1
    if (L->global->hasdoublevectors)
        luau_execute_impl<false, true>(L, true);
    else
        luau_execute_impl<false, false>(L, true);
#else
    luau_execute_impl<false, false>(L, true);
#endif
}

void luau_finishop(lua_State* L)
{
    CallInfo* ci = L->ci;
    ci->flags &= ~LUA_CALLINFO_OPYIELD;

    StkId base = L->base;

    const Instruction* pc = ci->savedpc;
    Instruction insn = *(pc - 1); // the interrupted instruction

    switch (LUAU_INSN_OP(insn))
    {
    case LOP_FORGLOOP:
    {
        StkId ra = VM_REG(LUAU_INSN_A(insn));

        // copy first variable back into the iteration index
        setobj2s(L, ra + 2, ra + 3);

        // note that we need to increment pc by 1 to exit the loop since we need to skip over aux
        pc += ttisnil(ra + 3) ? 1 : LUAU_INSN_D(insn);
        VM_ASSERT_PC(pc);
        break;
    }
    default:
        LUAU_ASSERT(!"Unknown opcode");
        LUAU_UNREACHABLE();
    }

    L->ci->savedpc = pc;
}

int luau_precall(lua_State* L, StkId func, int nresults)
{
    bool is_lua = isLfunction(func);
    if (LUAU_UNLIKELY(!is_lua && !iscfunction(func)))
    {
        luaV_tryfuncTM(L, func);
        // L->top is incremented by tryfuncTM
        is_lua = isLfunction(func);
    }

    Closure* ccl = clvalue(func);
    LUAU_ASSERT(is_lua == !ccl->isC);

    CallInfo* ci = incr_ci(L);
    ci->func = func;
    ci->p = is_lua ? ccl->l.p : NULL;
    ci->base = func + 1;
    ci->top = L->top + ccl->stacksize;
    ci->savedpc = NULL;
    ci->flags = 0;
    ci->nresults = nresults;

    L->base = ci->base;
    // Note: L->top is assigned externally

    luaD_checkstackfornewci(L, ccl->stacksize);
    LUAU_ASSERT(ci->top <= L->stack_last);

    if (is_lua)
    {
        Proto* p = ccl->l.p;

        if (FFlag::LuauRuntimeFeedback)
            p->execcount++;

        // fill unused parameters with nil
        StkId argi = L->top;
        StkId argend = L->base + p->numparams;
        while (argi < argend)
            setnilvalue(argi++); // complete missing arguments
        L->top = p->is_vararg ? argi : ci->top;

        ci->savedpc = p->code;

        if (p->exectarget != 0 && p->execdata)
            ci->flags = LUA_CALLINFO_NATIVE;

        return PCRLUA;
    }
    else
    {
        lua_CFunction func = ccl->c.f;
        int n = func(L);

        // yield
        if (n < 0)
            return PCRYIELD;

        // ci is our callinfo, cip is our parent
        CallInfo* ci = L->ci;
        CallInfo* cip = ci - 1;

        // copy return values into parent stack (but only up to nresults!), fill the rest with nil
        // TODO: it might be worthwhile to handle the case when nresults==b explicitly?
        StkId res = ci->func;
        StkId vali = L->top - n;
        StkId valend = L->top;

        int i;
#if LUA_VECTOR_DOUBLE == 1
        if (LUAU_LIKELY(L->stacklanes == nullptr))
        {
            for (i = nresults; i != 0 && vali < valend; i--)
                setobj2s_novec(L, res++, vali++);
        }
        else
        {
            for (i = nresults; i != 0 && vali < valend; i--)
                setobj2s(L, res++, vali++);
        }
#else
        for (i = nresults; i != 0 && vali < valend; i--)
            setobj2s(L, res++, vali++);
#endif
        while (i-- > 0)
            setnilvalue(res++);

        // pop the stack frame
        L->ci = cip;
        L->base = cip->base;
        L->top = res;

        return PCRC;
    }
}

void luau_pushhandlerci(lua_State* L, StkId funcslot, int errfunc, int nresults)
{
    Closure* ccl = clvalue(funcslot);
    LUAU_ASSERT(ccl->isC && ccl->c.cont);

    CallInfo* ci = incr_ci(L);
    ci->func = funcslot;
    ci->p = nullptr;
    ci->base = funcslot + 1;
    ci->top = L->top + ccl->stacksize;
    ci->flags = LUA_CALLINFO_HANDLE | LUA_CALLINFO_PCALL;
    ci->nresults = nresults;
    ci->errfunc = errfunc;

    // Note: L->top is assigned externally

    luaD_checkstackfornewci(L, int(ccl->stacksize));
    LUAU_ASSERT(ci->top <= L->stack_last);
}

void luau_poscall(lua_State* L, StkId first)
{
    // finish interrupted execution of `OP_CALL'
    // ci is our callinfo, cip is our parent
    CallInfo* ci = L->ci;
    CallInfo* cip = ci - 1;

    // copy return values into parent stack (but only up to nresults!), fill the rest with nil
    // TODO: it might be worthwhile to handle the case when nresults==b explicitly?
    StkId res = ci->func;
    StkId vali = first;
    StkId valend = L->top;

    int i;
#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_LIKELY(L->stacklanes == nullptr))
    {
        for (i = ci->nresults; i != 0 && vali < valend; i--)
            setobj2s_novec(L, res++, vali++);
    }
    else
    {
        for (i = ci->nresults; i != 0 && vali < valend; i--)
            setobj2s(L, res++, vali++);
    }
#else
    for (i = ci->nresults; i != 0 && vali < valend; i--)
        setobj2s(L, res++, vali++);
#endif
    while (i-- > 0)
        setnilvalue(res++);

    // pop the stack frame
    L->ci = cip;
    L->base = cip->base;
    L->top = (ci->nresults == LUA_MULTRET) ? res : cip->top;
}

void luau_pospcallsuccess(lua_State* L)
{
    // finish interrupted execution of a fast protected call
    // ci is our callinfo, cip is our parent
    CallInfo* ci = L->ci;
    CallInfo* cip = ci - 1;
    int calleeresults = (ci->nresults > 0) ? ci->nresults - 1 : ci->nresults;

    // return 'status' value in-place
    StkId res = ci->func;
    setbvalue(res++, 1);

    // for functions with an error handler (e.g. xpcall), shift results one left over it
    if (ci->errfunc != 0)
    {
        StkId vali = L->base + ci->errfunc;
        StkId valend = (calleeresults == LUA_MULTRET) ? L->top : (vali + calleeresults);
#if LUA_VECTOR_DOUBLE == 1
        if (LUAU_LIKELY(L->stacklanes == nullptr))
        {
            while (vali < valend)
                setobj2s_novec(L, res++, vali++);
        }
        else
        {
            while (vali < valend)
                setobj2s(L, res++, vali++);
        }
#else
        while (vali < valend)
            setobj2s(L, res++, vali++);
#endif
    }
    else
    {
        res += (calleeresults == LUA_MULTRET) ? int(L->top - L->base) : calleeresults;
    }

    // pop the stack frame
    L->ci = cip;
    L->base = cip->base;
    L->top = (calleeresults == LUA_MULTRET) ? res : cip->top;
}
