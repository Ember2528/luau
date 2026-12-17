// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
// This code is based on Lua 5.x implementation licensed under MIT License; see lua_LICENSE.txt for details
#include "lstate.h"

#include "ltable.h"
#include "lstring.h"
#include "lfunc.h"
#include "lmem.h"
#include "lgc.h"
#include "ldo.h"
#include "ldebug.h"
#include "ludata.h"

#include <string.h>
#include <new>

LUAU_FASTFLAG(LuauGcTraceUdata)
LUAU_FASTFLAGVARIABLE(LuauBufferCage)

/*
** Main thread combines a thread state and the global state
*/
typedef struct LG
{
    lua_State l;
    global_State g;
} LG;

static void stack_init(lua_State* L1, lua_State* L)
{
    // initialize CallInfo array
    L1->base_ci = luaM_newarray(L, BASIC_CI_SIZE, CallInfo, L1->memcat);
    L1->ci = L1->base_ci;
    L1->size_ci = BASIC_CI_SIZE;
    L1->end_ci = L1->base_ci + L1->size_ci - 1;
    // initialize stack array
#if LUA_VECTOR_DOUBLE == 1
    // Reserve 1 leading TValue slot storing L1 for O(1) cross-coroutine open-upvalue owner lookup.
    TValue* rawstack = luaM_newarray(L, BASIC_STACK_SIZE + EXTRA_STACK + 1, TValue, L1->memcat);
    L1->stack = rawstack + 1;
    luaV_setstackowner(L1->stack, L1);
#else
    L1->stack = luaM_newarray(L, BASIC_STACK_SIZE + EXTRA_STACK, TValue, L1->memcat);
#endif
    L1->stacksize = BASIC_STACK_SIZE + EXTRA_STACK;
    TValue* stack = L1->stack;
    for (int i = 0; i < BASIC_STACK_SIZE + EXTRA_STACK; i++)
        setnilvalue(stack + i); // erase new stack
    L1->top = stack;
    L1->stack_last = stack + (L1->stacksize - EXTRA_STACK);
    // initialize first ci
    L1->ci->func = L1->top;
    L1->ci->p = nullptr;
    setnilvalue(L1->top++); // `function' entry for this `ci'
    L1->base = L1->ci->base = L1->top;
    L1->ci->top = L1->top + LUA_MINSTACK;
}

static void freestack(lua_State* L, lua_State* L1)
{
#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_UNLIKELY(L1->stacklanes != nullptr))
        luaV_freestacklanes(L, L1);
#endif
    luaM_freearray(L, L1->base_ci, L1->size_ci, CallInfo, L1->memcat);
#if LUA_VECTOR_DOUBLE == 1
    if (L1->stack != nullptr)
        luaM_freearray(L, L1->stack - 1, L1->stacksize + 1, TValue, L1->memcat);
#else
    luaM_freearray(L, L1->stack, L1->stacksize, TValue, L1->memcat);
#endif
}

static LuaTable* weakenvalues(lua_State* L, LuaTable* wt)
{
    LUAU_ASSERT(FFlag::LuauGcTraceUdata);
    LuaTable* mt = luaH_new(L, 0, 1);
    TValue* slot = luaH_setstr(L, mt, L->global->tmname[TM_MODE]);
    setsvalue(L, slot, luaS_newliteral(L, "v"));
    wt->metatable = mt;
    return wt;
}

/*
** open parts that may cause memory-allocation errors
*/
static void f_luaopen(lua_State* L, void* ud)
{
    global_State* g = L->global;
    stack_init(L, L);                             // init stack
    L->gt = luaH_new(L, 0, 2);                    // table of globals
    sethvalue(L, registry(L), luaH_new(L, 0, 2)); // registry
    luaS_resize(L, LUA_MINSTRTABSIZE);            // initial size of string table
    luaT_init(L);
    if (FFlag::LuauGcTraceUdata)
    {
        LuaTable* wt = weakenvalues(L, luaH_new(L, 0, 0)); // weakregistry
        sethvalue(L, &L->global->weakregistry, wt);
    }
    luaS_fix(luaS_newliteral(L, LUA_MEMERRMSG)); // pin to make sure we can always throw this error
    luaS_fix(luaS_newliteral(L, LUA_ERRERRMSG)); // pin to make sure we can always throw this error
    g->GCthreshold = 4 * g->totalbytes;
}

static void close_state(lua_State* L)
{
    global_State* g = L->global;
    luaF_close(L, L->stack); // close all upvalues for this thread
    luaC_freeall(L);         // collect all objects
    LUAU_ASSERT(g->strt.nuse == 0);
    luaM_freearray(L, L->global->strt.hash, L->global->strt.size, TString*, 0);
    freestack(L, L);
#if LUA_VECTOR_DOUBLE == 1
    luaV_freelanemap(L);
#endif
    if (g->ext)
    {
        luaM_free_(L, g->ext, sizeof(LuauExtState), 0);
        g->ext = NULL;
    }
    for (int i = 0; i < LUA_SIZECLASSES; i++)
    {
        LUAU_ASSERT(g->freepages[i] == NULL);
        LUAU_ASSERT(g->freegcopages[i] == NULL);
        LUAU_ASSERT(g->freegcopages_cage[i] == NULL);

        for (int set = 0; set < TAGGED_PAGESET_SIZE; set++)
            LUAU_ASSERT(g->taggedpageset[set].freepages[i] == NULL);
    }
    LUAU_ASSERT(g->allgcopages == NULL);
    LUAU_ASSERT(g->allgcopages_cage == NULL);

    for (int set = 0; set < TAGGED_PAGESET_SIZE; set++)
        LUAU_ASSERT(g->taggedpageset[set].allpages == NULL);

    LUAU_ASSERT(g->totalbytes == sizeof(LG));
    LUAU_ASSERT(g->memcatbytes[0] == sizeof(LG));
    for (int i = 1; i < LUA_MEMORY_CATEGORIES; i++)
        LUAU_ASSERT(g->memcatbytes[i] == 0);

    if (L->global->ecb.close)
        L->global->ecb.close(L);

    (*g->frealloc)(g->ud, L, sizeof(LG), 0);
}

LuauExtState* luaE_ensureextstate(lua_State* L)
{
    global_State* g = L->global;
    if (g->ext)
        return g->ext;

    void* mem = luaM_new_(L, sizeof(LuauExtState), 0);
    LuauExtState* ext = new (mem) LuauExtState();
    memset(ext->udatafastslot, 0xff, sizeof(ext->udatafastslot));
    g->ext = ext;
    return ext;
}

lua_State* luaE_newthread(lua_State* L)
{
    lua_State* L1 = luaM_newgco(L, lua_State, sizeof(lua_State), L->activememcat, LUA_TTHREAD);
    memset(L1, 0, sizeof(lua_State));

    luaC_init(L, L1, LUA_TTHREAD);

    L1->global = L->global;
    L1->activememcat = L->activememcat; // inherit the active memory category
    stack_init(L1, L);                  // init stack
    L1->gt = L->gt;                     // share table of globals
    L1->singlestep = L->singlestep;
    LUAU_ASSERT(iswhite(obj2gco(L1)));
    return L1;
}

void luaE_freethread(lua_State* L, lua_State* L1, lua_Page* page)
{
    global_State* g = L->global;
    if (g->cb.userthread)
        g->cb.userthread(NULL, L1);

    freestack(L, L1);
    luaM_freegco(L, L1, sizeof(lua_State), L1->memcat, page);
}

void lua_resetthread(lua_State* L)
{
    api_check(L, !L->isactive);
    api_check(L, L->status != LUA_OK || L->ci == L->base_ci);

    // close upvalues before clearing anything
    luaF_close(L, L->stack);

    // clear call frames
    CallInfo* ci = L->base_ci;
    ci->p = nullptr;
    ci->func = L->stack;
    ci->base = ci->func + 1;
    ci->top = ci->base + LUA_MINSTACK;
    setnilvalue(ci->func);
    L->ci = ci;
    if (L->size_ci != BASIC_CI_SIZE)
        luaD_reallocCI(L, BASIC_CI_SIZE);
    // clear thread state
    L->status = LUA_OK;
    L->base = L->ci->base;
    L->top = L->ci->base;
    L->nCcalls = L->baseCcalls = 0;
    // clear thread stack
    // Nil-clear stack slots before freeing owner-local lanes or reallocating stack so an OOM throw cannot leave dangling vector pointers.
    for (int i = 0; i < L->stacksize; i++)
        setnilvalue(L->stack + i);
#if LUA_VECTOR_DOUBLE == 1
    // Free owner-local stack lanes before shrinking/resetting stack so reset threads return to zero-overhead scalar state.
    if (LUAU_UNLIKELY(L->stacklanes != nullptr))
        luaV_freestacklanes(L, L);
#endif
    if (L->stacksize != BASIC_STACK_SIZE + EXTRA_STACK)
        luaD_reallocstack(L, BASIC_STACK_SIZE, 0);
    L->finalizers = nullptr;
}

int lua_isthreadreset(lua_State* L)
{
    return L->ci == L->base_ci && L->base == L->top && L->status == LUA_OK;
}

void lua_setmemorycage(lua_State* L, lua_CageAlloc alloc, void* ud)
{
    global_State* g = L->global;
    g->cagealloc = alloc;
    g->cageud = ud;
}

lua_State* lua_newstate(lua_Alloc allocator, void* ud)
{
    void* l = allocator(ud, nullptr, 0, sizeof(LG));
    if (l == nullptr)
        return nullptr;

    // Value-initialize LG so every embedded TValue (pseudotemp, registry, weakregistry,
    // udatadirect, and any future TValue members) starts as LUA_TNIL via NaNTag's default constructor.
    LG* lg = new (l) LG();
    lua_State* L = &lg->l;
    global_State* g = &lg->g;

    L->tt = LUA_TTHREAD;
    L->marked = g->currentwhite = bit2mask(WHITE0BIT, FIXEDBIT);

    L->global = g;
    g->mainthread = L;

    g->frealloc = allocator;
    g->ud = ud;

    g->uvhead.u.open.prev = &g->uvhead;
    g->uvhead.u.open.next = &g->uvhead;

    g->ptrenckey[0] = 1;

    g->strt.saltmult = 0x9e3779b9u; // default string table salt provides additional Fibonacci hash mixing

    g->totalbytes = sizeof(LG);
    g->memcatbytes[0] = sizeof(LG);

    g->gcstate = GCSpause;
    g->gcgoal = LUAI_GCGOAL;
    g->gcstepmul = LUAI_GCSTEPMUL;
    g->gcstepsize = LUAI_GCSTEPSIZE << 10;

    g->cb = lua_Callbacks();
    g->ecb = lua_ExecutionCallbacks();
    g->gcstats = GCStats();

    g->lastprotoid = 1;
    g->lastclassid = 1;

#ifdef LUAI_GCMETRICS
    g->gcmetrics = GCMetrics();
#endif

    if (luaD_rawrunprotected(L, f_luaopen, nullptr) != 0)
    {
        // memory allocation error: free partial state
        close_state(L);
        L = nullptr;
    }
    return L;
}

void lua_close(lua_State* L)
{
    L = L->global->mainthread; // only the main thread can be closed
    luaF_close(L, L->stack);   // close all upvalues for this thread
    close_state(L);
}
