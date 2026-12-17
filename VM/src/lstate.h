// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
// This code is based on Lua 5.x implementation licensed under MIT License; see lua_LICENSE.txt for details
#pragma once

#include "lobject.h"
#include "ltm.h"
#include "ludata.h"

// registry
#define registry(L) (&L->global->registry)

// extra stack space to handle TM calls and some other extras
#define EXTRA_STACK 5

#define BASIC_CI_SIZE 8

#define BASIC_STACK_SIZE (2 * LUA_MINSTACK)

static_assert(LUA_UTAG_LIMIT > 0 && LUA_UTAG_LIMIT <= 254, "LUA_UTAG_LIMIT must be in 1..254");
static_assert(LUA_LUTAG_LIMIT >= LUA_LUTAG_FAST_LIMIT, "LUA_LUTAG_LIMIT must be at least LUA_LUTAG_FAST_LIMIT");
static_assert(
    LU_TAG_ITERATOR >= LUA_LUTAG_FAST_LIMIT && LU_TAG_ITERATOR == LUA_LUTAG_LIMIT,
    "LU_TAG_ITERATOR must be distinct from user lightuserdata and fast value tags"
);
#define LUA_UTAG_MASK_WORDS ((LUA_UTAG_LIMIT + 63) / 64)

// clang-format off
typedef struct stringtable
{
    TString** hash;
    uint32_t nuse; // number of elements
    int size;
    uint32_t saltmult;
    uint32_t saltadd;
    uint8_t hashshift;
} stringtable;
// clang-format on

/*
** information about a call
**
** the general Lua stack frame structure is as follows:
** - each function gets a stack frame, with function "registers" being stack slots on the frame
** - function arguments are associated with registers 0+
** - function locals and temporaries follow after; usually locals are a consecutive block per scope, and temporaries are allocated after this, but
*this is up to the compiler
**
** when function doesn't have varargs, the stack layout is as follows:
** ^ (func) ^^ [fixed args] [locals + temporaries]
** where ^ is the 'func' pointer in CallInfo struct, and ^^ is the 'base' pointer (which is what registers are relative to)
**
** when function *does* have varargs, the stack layout is more complex - the runtime has to copy the fixed arguments so that the 0+ addressing still
*works as follows:
** ^ (func) [fixed args] [varargs] ^^ [fixed args] [locals + temporaries]
**
** computing the sizes of these individual blocks works as follows:
** - the number of fixed args is always matching the `numparams` in a function's Proto object; runtime adds `nil` during the call execution as
*necessary
** - the number of variadic args can be computed by evaluating (ci->base - ci->func - 1 - numparams)
**
** the CallInfo structures are allocated as an array, with each subsequent call being *appended* to this array (so if f calls g, CallInfo for g
*immediately follows CallInfo for f)
** the `nresults` field in CallInfo is set by the caller to tell the function how many arguments the caller is expecting on the stack after the
*function returns
** the `flags` field in CallInfo contains internal execution flags that are important for pcall/etc, see LUA_CALLINFO_*
*/
// clang-format off
typedef struct CallInfo
{
    StkId base;    // base for this function
    StkId func;    // function index in the stack
    StkId top;     // top for this function
    Proto* p;

    union
    {
        const Instruction* savedpc;
        int errfunc; // For C functions, the error function index in the stack
    };

    int nresults;       // expected number of results from this function
    unsigned int flags; // call frame flags, see LUA_CALLINFO_*
} CallInfo;
// clang-format on

#define LUA_CALLINFO_RETURN (1 << 0) // should the interpreter return after returning from this callinfo? first frame must have this set
#define LUA_CALLINFO_HANDLE (1 << 1) // should the error thrown during execution get handled by continuation from this callinfo? func must be C
#define LUA_CALLINFO_NATIVE (1 << 2) // should this function be executed using execution callback for native code
#define LUA_CALLINFO_OPYIELD (1 << 3) // call frame has yielded on a non-call opcode and requires luau_finishop
#define LUA_CALLINFO_PCALL (1 << 4)   // call frame was setup by a synthetic protected call and requires luau_pospcallsuccess

#define TAGGED_PAGESET_BASE (LUA_TSTRING)
#define TAGGED_PAGESET_SIZE (LUA_T_COUNT - TAGGED_PAGESET_BASE)

#define curr_func(L) (clvalue(L->ci->func))
#define ci_func(ci) (clvalue((ci)->func))
#define f_isLua(ci) (!ci_func(ci)->isC)
#define isLua(ci) isLfunction((ci)->func)

struct GCStats
{
    // data for proportional-integral controller of heap trigger value
    int32_t triggerterms[32] = {0};
    uint32_t triggertermpos = 0;
    int32_t triggerintegral = 0;

    size_t atomicstarttotalsizebytes = 0;
    size_t endtotalsizebytes = 0;
    size_t heapgoalsizebytes = 0;

    double starttimestamp = 0;
    double atomicstarttimestamp = 0;
    double endtimestamp = 0;
};

#ifdef LUAI_GCMETRICS
struct GCCycleMetrics
{
    size_t starttotalsizebytes = 0;
    size_t heaptriggersizebytes = 0;

    double pausetime = 0.0; // time from end of the last cycle to the start of a new one

    double starttimestamp = 0.0;
    double endtimestamp = 0.0;

    double marktime = 0.0;
    double markassisttime = 0.0;
    double markmaxexplicittime = 0.0;
    size_t markexplicitsteps = 0;
    size_t markwork = 0;

    double atomicstarttimestamp = 0.0;
    size_t atomicstarttotalsizebytes = 0;
    double atomictime = 0.0;

    // specific atomic stage parts
    double atomictimeupval = 0.0;
    double atomictimeweak = 0.0;
    double atomictimegray = 0.0;
    double atomictimeembedder = 0.0;
    double atomictimeclear = 0.0;

    double sweeptime = 0.0;
    double sweepassisttime = 0.0;
    double sweepmaxexplicittime = 0.0;
    size_t sweepexplicitsteps = 0;
    size_t sweepwork = 0;

    size_t assistwork = 0;
    size_t explicitwork = 0;

    size_t propagatework = 0;
    size_t propagateagainwork = 0;

    size_t endtotalsizebytes = 0;
};

struct GCMetrics
{
    double stepexplicittimeacc = 0.0;
    double stepassisttimeacc = 0.0;

    // when cycle is completed, last cycle values are updated
    uint64_t completedcycles = 0;

    GCCycleMetrics lastcycle;
    GCCycleMetrics currcycle;
};
#endif

// Callbacks that can be used to to redirect code execution from Luau bytecode VM to a custom implementation (AoT/JiT/sandboxing/...)
struct lua_ExecutionCallbacks
{
    void* context;
    void (*close)(lua_State* L);                 // called when global VM state is closed
    void (*destroy)(lua_State* L, Proto* proto); // called when function is destroyed
    int (*enter)(lua_State* L, Proto* proto);    // called when function is about to start/resume (when execdata is present), return 0 to exit VM
    void (*disable)(lua_State* L, Proto* proto); // called when function has to be switched from native to bytecode in the debugger
    size_t (*getmemorysize)(lua_State* L, Proto* proto); // called to request the size of memory associated with native part of the Proto
    uint8_t (*gettypemapping)(lua_State* L, const char* str, size_t len); // called to get the userdata type index
    char* (*getcounterdata)(
        lua_State* L,
        Proto* proto,
        size_t* count
    ); // called to get the execution counter data and count {uint32_t, uint32_t, uint64_t}
    Proto* (*inlinefunction)(lua_State* L, Closure* caller, Closure* target, uint32_t pc); // called when inlining threshold is reached

    // called when GC marks the function unless opted out with PEF_EXECLOCKED to examine if an action on a function will be needed later
    void (*examinefunction)(lua_State* L, Proto* proto);
    // called when GC cycle has been completed and the collector is paused
    // functions previoulsy recorded by 'examinefunction' can be processed safely
    void (*commitfunctions)(lua_State* L);
};

struct lua_UdataDirectAccessData
{
    TValue indextm;
    TValue newindextm;
    TValue namecalltm;
    lua_UserdataDirectAccess index;
    lua_UserdataDirectAccess newindex;
    lua_UserdataDirectNamecall namecall;
};

struct LuauPageset
{
    struct lua_Page* freepages[LUA_SIZECLASSES]; // cage GCO free pages, per size class
    struct lua_Page* allpages;                   // all cage GCO pages (sweep target)
    struct lua_Page* sweeppage;                  // sweep cursor
};

/*
** `global state', shared by all threads of this state
*/
// clang-format off
typedef struct global_State
{
    stringtable strt; // hash table for strings

    lua_Alloc frealloc;   // function to reallocate memory
    void* ud;             // auxiliary data to `frealloc'

    uint8_t currentwhite;
    uint8_t gcstate; // state of garbage collector
    uint8_t gcdisabled;

    GCObject* gray;      // list of gray objects
    GCObject* grayagain; // list of objects to be traversed atomically
    GCObject* weak;      // list of weak tables (to be cleared)

    size_t GCthreshold;                       // when totalbytes >= GCthreshold, run GC step
    size_t totalbytes;                        // number of bytes currently allocated

    int gcgoal;                               // see LUAI_GCGOAL
    int gcstepmul;                            // see LUAI_GCSTEPMUL
    int gcstepsize;                           // see LUAI_GCSTEPSIZE

    struct lua_Page* freepages[LUA_SIZECLASSES]; // free page linked list for each size class for non-collectable objects
    struct lua_Page* freegcopages[LUA_SIZECLASSES]; // free page linked list for each size class for collectable objects
    struct lua_Page* allpages; // page linked list with all pages for all non-collectable object classes (available with LUAU_ASSERTENABLED)
    struct lua_Page* allgcopages; // page linked list with all pages for all collectable object classes
    struct lua_Page* sweepgcopage; // position of the sweep in `allgcopages'

    struct lua_State* mainthread;
    UpVal uvhead; // head of double-linked list of all open upvalues
    struct LuaTable* mt[LUA_T_COUNT]; // metatables for basic types
    TString* ttname[LUA_T_COUNT]; // names for basic types
    TString* tmname[TM_N]; // array with tag-method names

    // lazily allocated opt-in extension tables (NULL until first opt-in registration); kept early for A64 ldr immediate range
    struct LuauExtState* ext;
#if LUA_VECTOR_DOUBLE == 1
    // 2-slot MRU cache for LuaTable -> TableLanes* lookups; kept early alongside ext for single-instruction A64 ldr immediate range
    const struct LuaTable* lastlanetable[2];
    struct TableLanes* lasttablelanes[2];
#endif

    lua_CageAlloc cagealloc;
    void* cageud;
    struct lua_Page* freegcopages_cage[LUA_SIZECLASSES]; // cage GCO free pages, per size class
    struct lua_Page* allgcopages_cage; // all cage GCO pages (sweep target)
    struct lua_Page* sweepgcopage_cage; // sweep cursor

    TValue pseudotemp; // storage for temporary values used in pseudo2addr

    TValue registry; // registry table, used by lua_ref and LUA_REGISTRYINDEX
    int registryfree; // next free slot in registry

    struct lua_jmpbuf* errorjmp; // jump buffer data for longjmp-style error handling

    uint64_t rngstate; // PCG random number generator state
    uint64_t ptrenckey[4]; // pointer encoding key for display (remove when unreferenced)

    lua_Callbacks cb;

    lua_ExecutionCallbacks ecb;

    alignas(16) uint8_t ecbdata[LUA_EXECUTION_CALLBACK_STORAGE];

    // Set of userdata __index/__newindex/__namecall metamethods for a direct access
    lua_UdataDirectAccessData udatadirect[UTAG_INTERNAL_LIMIT];

    LuauPageset taggedpageset[TAGGED_PAGESET_SIZE]; // Page sets which only hold allocations for a specific GCO type
    int sweeppageset; // Which array is being swept

    size_t memcatbytes[LUA_MEMORY_CATEGORIES]; // total amount of memory used by each memory category

    void (*udatagc[LUA_UTAG_LIMIT])(lua_State*, void*); // for each userdata tag, a gc callback to be called immediately before freeing memory
    lua_UserdataMark udatamark[LUA_UTAG_LIMIT]; // gc callbacks allowing the embedder to mark underlying native objects for the given userdata
    LuaTable* udatamt[LUA_UTAG_LIMIT]; // metatables for tagged userdata

    TValue weakregistry; // backing table for lua_weakref/lua_weakunref/lua_getweakref
    int weakregistryfree; // next free slot in weakregistry
    int weakregistrytop; // top of the weakregistry (highest used index)
    lua_EmbedderGc embeddergc; // embedder GC callback for keeping weak references alive

    TString* lightuserdataname[LUA_LUTAG_LIMIT]; // names for tagged lightuserdata

    // per-tag direct field dispatch tables; NULL until first field is registered for that tag
    struct LuaTable* udatadirectfields[UTAG_INTERNAL_LIMIT];

    // cached closures for fast protected calls
    struct Closure* builtinPcall;
    struct Closure* builtinXpcall;

    uint64_t ptrenckeynew[8]; // pointer encoding key for display
    bool ptrencactive;
    bool hasimmutableudata;
    bool udatagenericstorelocked;
#if LUA_VECTOR_DOUBLE == 1
    uint8_t hasdoublevectors;
#endif

    GCStats gcstats;
    uint32_t lastprotoid;
    uint32_t lastclassid;

#ifdef LUAI_GCMETRICS
    GCMetrics gcmetrics;
#endif

    // per-tag allocation tracking across all LUA_UTAG_LIMIT userdata tags (0..LUA_UTAG_LIMIT-1)
    uint64_t udataallocatedmask[LUA_UTAG_MASK_WORDS];
    // per-tag mask of tags whose layout/caps were statically specialized in compiled native code
    uint64_t udatastaticbaked[LUA_UTAG_MASK_WORDS];

#if LUA_VECTOR_DOUBLE == 1
    // owner-local double vector backing storage (cold tail)
    ObjLaneMap objlanes;
    UpValLanePool upvallanepool;
#endif
} global_State;

#define LUA_INLINE_FIELD_LIMIT 128

typedef struct LuauInlineFieldDesc
{
    TString* name;       // pinned interned field name (via luaS_fix)
    uint8_t kind;        // 0 = valuetype (fast lud), 1 = fathandle subid bitfield
    uint8_t tagorkind;   // fast lud tag (0..31) or fathandle kind (0..7)
    uint8_t fieldtype;   // lua_DirectFieldType (for valuetype), or 0=unsigned / 1=signed (for fathandle subid)
    uint8_t offsetorbit; // byte offset (0..11) for valuetype; bit offset (0..31) for fathandle subid
    uint8_t bitwidth;    // bit width (1..32) for fathandle subid; 0 for valuetype
    uint8_t locked;      // non-zero once native compilation specializes against this descriptor
} LuauInlineFieldDesc;

typedef struct LuauExtState
{
    // Kept at offset 0 for zero-displacement indexed loads in JIT emitLoadUdataTagAndExtra*
    // udataimmpack[tag]: [63:32]=NaNTag (0xffffffe0..0xffffffef or LUA_NANTAG_UDATA_EXTRA), [15:8]=caps, [7:0]=tag
    uint64_t udataimmpack[LUA_UTAG_LIMIT];

    uint8_t udatafastslot[LUA_UTAG_LIMIT];
    uint8_t udataimmutable[LUA_UTAG_LIMIT];
    uint8_t udatacaps[LUA_UTAG_LIMIT];
    uint8_t udatafastslotcount;
    uint8_t nextfastclassslot;
    uint8_t inlinefieldcount;

    uint32_t fastclassids[LUA_OBJECT_FAST_SLOTS];
    struct LuauClass* fastclasses[LUA_OBJECT_FAST_SLOTS]; // non-owning; cleared in luaR_freeclass

    LuaTable* ludmt[LUA_LUTAG_FAST_LIMIT]; // per-tag metatables for fast 96-bit inline value userdata (0..31)
    lua_UdataDirectAccessData luddirect[LUA_LUTAG_FAST_LIMIT];
    struct LuaTable* luddirectfields[LUA_LUTAG_FAST_LIMIT];

    // per-kind metatables, type names, and direct field dispatch tables for GC-rooted fat handles (0..7)
    LuaTable* fathandlemt[LUA_FATHANDLE_KIND_LIMIT];
    TString* fathandlename[LUA_FATHANDLE_KIND_LIMIT];
    struct LuaTable* fathandledirectfields[LUA_FATHANDLE_KIND_LIMIT];

    // flat compile-time index of declarative inline fields for zero-table CodeGen snapshot
    LuauInlineFieldDesc inlinefields[LUA_INLINE_FIELD_LIMIT];
} LuauExtState;
// clang-format on

/*
** `per thread' state
*/
// clang-format off
struct lua_State
{
    CommonHeader;
    uint8_t status;

    uint8_t activememcat; // memory category that is used for new GC object allocations

    bool isactive;   // thread is currently executing, stack may be mutated without barriers
    bool singlestep; // call debugstep hook after each instruction

    StkId top;                                        // first free slot in the stack
    StkId base;                                       // base of current function
    global_State* global;
    CallInfo* ci;                                     // call info for current function
    StkId stack_last;                                 // last free slot in the stack
    StkId stack;                                      // stack base

    CallInfo* end_ci;                          // points after end of ci array
    CallInfo* base_ci;                         // array of CallInfo's

    int stacksize;
    int size_ci;                               // size of array `base_ci'

    unsigned short nCcalls;     // number of nested C calls
    unsigned short baseCcalls;  // nested C calls when resuming coroutine

    int cachedslot;    // when table operations or INDEX/NEWINDEX is invoked from Luau, what is the expected slot for lookup?

    LuaTable* gt;           // table of globals
    UpVal* openupval;       // list of open upvalues in this stack
    GCObject* gclist;

    TString* namecall; // when invoked from Luau using NAMECALL, what method do we need to invoke?

    LuaTable* finalizers; // optional table of all the callbacks to run when this thread completes (see coroutine.finally)

    void* userdata;

#if LUA_VECTOR_DOUBLE == 1
    struct DoubleVectorLanes* stacklanes; // cold tail: lazily allocated (NULL for scalar threads); length == stacksize
#endif
};
// clang-format on

/*
** Union of all collectible objects
*/
union GCObject
{
    GCheader gch;
    struct TString ts;
    struct Udata u;
    struct Closure cl;
    struct LuaTable h;
    struct Proto p;
    struct UpVal uv;
    struct lua_State th; // thread
    struct LuauBuffer buf;
    struct LuauClass lclass;
    struct LuauObject lobject;
};

// macros to convert a GCObject into a specific value
#define gco2ts(o) check_exp((o)->gch.tt == LUA_TSTRING, &((o)->ts))
#define gco2u(o) check_exp((o)->gch.tt == LUA_TUSERDATA, &((o)->u))
#define gco2cl(o) check_exp((o)->gch.tt == LUA_TFUNCTION, &((o)->cl))
#define gco2h(o) check_exp((o)->gch.tt == LUA_TTABLE, &((o)->h))
#define gco2p(o) check_exp((o)->gch.tt == LUA_TPROTO, &((o)->p))
#define gco2uv(o) check_exp((o)->gch.tt == LUA_TUPVAL, &((o)->uv))
#define gco2th(o) check_exp((o)->gch.tt == LUA_TTHREAD, &((o)->th))
#define gco2buf(o) check_exp((o)->gch.tt == LUA_TBUFFER, &((o)->buf))
#define gco2class(o) check_exp((o)->gch.tt == LUA_TCLASS, &((o)->lclass))
#define gco2object(o) check_exp((o)->gch.tt == LUA_TOBJECT, &((o)->lobject))

// macro to convert any Lua object into a GCObject
#define obj2gco(v) check_exp(iscollectable(v), cast_to(GCObject*, (v) + 0))

inline bool luai_checktagmatch(const TValue* obj)
{
    return ttisfathandle(obj) ? (obj->value.gc->gch.tt >= LUA_TSTRING) : (ttype(obj) == obj->value.gc->gch.tt);
}

inline bool luai_checktagmatch(const TKey* k)
{
    return issidecarfathandlekey(k) ? (luai_gcvalue(k)->gch.tt >= LUA_TSTRING) : (k->tt == luai_gcvalue(k)->gch.tt);
}

inline void* luai_fathandleownerdata(const TValue* o)
{
    LUAU_ASSERT(ttisfathandle(o));
    GCObject* gc = gcvalue(o);
    if (gc->gch.tt == LUA_TBUFFER)
        return gco2buf(gc)->data;
    if (gc->gch.tt == LUA_TUSERDATA)
        return gco2u(gc)->data;
    return gc;
}

inline void luai_setuvalue(lua_State* L, TValue* obj, Udata* u)
{
    obj->value.gc = cast_to(GCObject*, u);
    if (LUAU_UNLIKELY((u->marked & UDATA_IMMUTABLE_MASK) != 0))
    {
        LUAU_ASSERT(L->global->ext != NULL);
        uint64_t pack = L->global->ext->udataimmpack[u->tag];
        uint32_t clamped = uint32_t(u->len) >= 0xffffu ? 0xffffu : uint32_t(u->len);
        obj->extra = int((clamped << 16) | uint32_t(pack));
        obj->tt.bits = uint32_t(pack >> 32);
    }
    else
    {
        obj->tt.bits = LUA_NANTAG_USERDATA;
    }
}

inline LuaTable* luai_udatametatable(lua_State* L, const TValue* o)
{
    LUAU_ASSERT(ttisuserdata(o));
    if (o->tt.bits == LUA_NANTAG_USERDATA)
        return uvalue(o)->metatable;
    if (LUAU_LIKELY(ttisimmudata(o)))
    {
        uint8_t caps = udataextracaps(o);
        if (caps & LUA_UDATA_CAP_CANONICAL_MT)
            return L->global->udatamt[udataextratag(o)];
        if (caps & LUA_UDATA_CAP_NO_MT)
            return NULL;
        return uvalue(o)->metatable;
    }
    LuauExtState* ext = L->global->ext;
    return ext ? ext->fathandlemt[fathandlekind(o)] : NULL;
}

inline LuaTable* luai_ludmetatable(lua_State* L, const TValue* o)
{
    LUAU_ASSERT(ttislightuserdata(o));
    if (ttisfastlud(o))
    {
        if (LuauExtState* ext = L->global->ext)
        {
            if (LuaTable* mt = ext->ludmt[fastludtag(o)])
                return mt;
        }
    }
    return L->global->mt[LUA_TLIGHTUSERDATA];
}

inline void luai_evalinlinevaluetypefield(const TValue* rb, TValue* ra, uint32_t packed)
{
    static_assert(
        offsetof(TValue, value) == 0 && offsetof(TValue, extra) == 8 && offsetof(TValue, tt) == 12,
        "Inline valuetype payload expects value@0, extra@8, tt@12"
    );
    uint32_t fieldtype = packed & 0xffu;
    uint32_t offset = (packed >> 8) & 0xffu;
    const unsigned char* raw = reinterpret_cast<const unsigned char*>(rb) + offset;
    switch (fieldtype)
    {
    case LUA_DFIELD_F32:
    {
        float f;
        memcpy(&f, raw, sizeof(f));
        setnvalue(ra, double(f));
        break;
    }
    case LUA_DFIELD_F64:
    {
        double d;
        memcpy(&d, raw, sizeof(d));
        setnvalue(ra, d);
        break;
    }
    case LUA_DFIELD_I32:
    {
        int32_t v;
        memcpy(&v, raw, sizeof(v));
        setnvalue(ra, double(v));
        break;
    }
    case LUA_DFIELD_U32:
    {
        uint32_t v;
        memcpy(&v, raw, sizeof(v));
        setnvalue(ra, double(v));
        break;
    }
    case LUA_DFIELD_U16:
    {
        uint16_t v;
        memcpy(&v, raw, sizeof(v));
        setnvalue(ra, double(v));
        break;
    }
    case LUA_DFIELD_U8:
    {
        setnvalue(ra, double(raw[0]));
        break;
    }
    case LUA_DFIELD_BOOL:
    {
        setbvalue(ra, raw[0] != 0 ? 1 : 0);
        break;
    }
    default:
        LUAU_ASSERT(!"Invalid inline valuetype field descriptor");
        setnilvalue(ra);
        break;
    }
}

inline void luai_evalinlinefathandlefield(uint32_t subid, TValue* ra, uint32_t packed)
{
    uint32_t issigned = packed & 0xffu;
    uint32_t bitoffset = (packed >> 8) & 0xffu;
    uint32_t bitwidth = (packed >> 16) & 0xffu;
    if (issigned)
    {
        uint32_t uv = subid >> bitoffset;
        if (bitwidth < 32u)
        {
            uint32_t signbit = uint32_t(1) << (bitwidth - 1u);
            uv &= (signbit << 1) - 1u;
            uv = (uv ^ signbit) - signbit;
        }
        int32_t sv;
        memcpy(&sv, &uv, sizeof(sv));
        setnvalue(ra, double(sv));
    }
    else
    {
        uint32_t uv = subid >> bitoffset;
        if (bitwidth < 32u)
            uv &= (uint32_t(1) << bitwidth) - 1u;
        setnvalue(ra, double(uv));
    }
}

LUAI_FUNC LuauExtState* luaE_ensureextstate(lua_State* L);
LUAI_FUNC lua_State* luaE_newthread(lua_State* L);
LUAI_FUNC void luaE_freethread(lua_State* L, lua_State* L1, struct lua_Page* page);
