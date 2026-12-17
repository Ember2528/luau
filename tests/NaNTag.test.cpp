// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#include "Luau/Bytecode.h"
#include "Luau/CodeGen.h"
#include "Luau/Common.h"
#include "Luau/Compiler.h"
#include "Luau/IrAnalysis.h"
#include "Luau/IrBuilder.h"
#include "Luau/OptimizeConstProp.h"

#include "lua.h"
#include "lualib.h"
#include "lclass.h"
#include "ldo.h"
#include "lgc.h"
#include "lmem.h"
#include "lobject.h"
#include "lstate.h"
#include "lstring.h"
#include "ltable.h"

#include "doctest.h"
#include "ScopedFlags.h"

#include <climits>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <string>
#include <vector>

LUAU_FASTFLAG(LuauBufferVectorLibrary)
LUAU_FASTFLAG(LuauBufferVectorFastcalls)
LUAU_FASTFLAG(DebugLuauUserDefinedClasses)
LUAU_FASTFLAG(DebugLuauUserDefinedClassesRuntime)
LUAU_FASTFLAG(DebugCodegenLimitRegs)
LUAU_FASTFLAG(DebugLuauAbortingChecks)

#if LUA_VECTOR_SIZE == 4
#define lua_pushvector3(L, x, y, z) lua_pushvector(L, x, y, z, 0.0f)
#else
#define lua_pushvector3(L, x, y, z) lua_pushvector(L, x, y, z)
#endif

extern bool codegen;

TEST_SUITE_BEGIN("Conformance");

using LuauStatePtr = std::unique_ptr<lua_State, void (*)(lua_State*)>;

static LuauStatePtr makeTestState(bool openLibs = true, lua_Alloc alloc = nullptr, void* ud = nullptr)
{
    lua_State* L = alloc ? lua_newstate(alloc, ud) : luaL_newstate();
    if (L && openLibs)
        luaL_openlibs(L);
    return LuauStatePtr(L, lua_close);
}

static void registerClassFastSlot(lua_State* L)
{
    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            lua_pushinteger(L, lua_getclassfastslot(L, 1));
            return 1;
        },
        "classFastSlot"
    );
    lua_setglobal(L, "classFastSlot");
}

static void registerTestGc(lua_State* L)
{
    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            lua_gc(L, LUA_GCCOLLECT, 0);
            return 0;
        },
        "collectgarbage"
    );
    lua_setglobal(L, "collectgarbage");
}

struct OomAllocState
{
    size_t liveBytes = 0;
    int allocCalls = 0;
    int failAt = -1;
    bool poison = false;
    bool active = false;
    bool triggered = false;
};

static void* oomAlloc(void* ud, void* ptr, size_t osize, size_t nsize)
{
    OomAllocState* st = static_cast<OomAllocState*>(ud);
    if (nsize == 0)
    {
        if (ptr)
        {
            st->liveBytes -= osize;
            std::free(ptr);
        }
        return nullptr;
    }
    if (st->active)
    {
        st->allocCalls++;
        if (st->failAt > 0 && st->allocCalls == st->failAt)
        {
            st->triggered = true;
            return nullptr;
        }
    }
    void* next = std::realloc(ptr, nsize);
    if (!next)
        return nullptr;
    if (st->poison && !ptr)
        std::memset(next, 0x5a, nsize);
    else if (st->poison && nsize > osize)
        std::memset(static_cast<unsigned char*>(next) + osize, 0x5a, nsize - osize);
    if (ptr)
        st->liveBytes -= osize;
    st->liveBytes += nsize;
    return next;
}

static void registerVectorHelpers(lua_State* L)
{
    lua_pushinteger(L, LUA_VECTOR_SIZE);
    lua_setglobal(L, "vector_size");
    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            lua_gc(L, LUA_GCCOLLECT, 0);
            luaC_validate(L);
            return 0;
        },
        "collectgarbage"
    );
    lua_setglobal(L, "collectgarbage");
    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            lua_gc(L, LUA_GCSTEP, 4);
            luaC_validate(L);
            return 0;
        },
        "gcstep"
    );
    lua_setglobal(L, "gcstep");
    lua_setlightuserdataname(L, 7, "TagSeven");
    lua_setlightuserdataname(L, 127, "TagMax");
    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            uintptr_t id = uintptr_t(luaL_checkinteger(L, 1));
            int tag = luaL_checkinteger(L, 2);
            lua_pushlightuserdatatagged(L, reinterpret_cast<void*>(id * 16), tag);
            return 1;
        },
        "makeLightUserdata"
    );
    lua_setglobal(L, "makeLightUserdata");
}

static std::string compileNanTagScript(const char* source, int optimizationLevel = 2, bool vectorConstFolder = false)
{
    Luau::CompileOptions opts;
    opts.optimizationLevel = optimizationLevel;
    opts.vectorPrecision = LUA_VECTOR_DOUBLE;
    if (vectorConstFolder)
    {
        opts.vectorLib = "vector";
        opts.vectorCtor = "create";
        opts.vectorType = "vector";
    }
    return Luau::compile(source, opts);
}

static void loadNanTagBytecode(
    lua_State* L,
    const char* chunkName,
    const std::string& bytecode,
    bool enableCodegen = codegen,
    bool requireCodegen = false
)
{
    REQUIRE(luau_load(L, chunkName, bytecode.data(), bytecode.size(), 0) == 0);

    if (enableCodegen)
    {
        if (requireCodegen)
            REQUIRE(Luau::CodeGen::isSupported());

        if (Luau::CodeGen::isSupported())
        {
            if (!L->global->ecb.context)
                Luau::CodeGen::create(L);
            Luau::CodeGen::CompilationOptions nativeOptions{Luau::CodeGen::CodeGen_ColdFunctions};
            Luau::CodeGen::CompilationResult compileResult = Luau::CodeGen::compile(L, -1, nativeOptions);
            CHECK(compileResult.result == Luau::CodeGen::CodeGenCompilationResult::Success);
            CHECK(!compileResult.hasErrors());
        }
    }
}

static void loadNanTagScript(
    lua_State* L,
    const char* chunkName,
    const char* source,
    bool enableCodegen = codegen,
    int optimizationLevel = 2,
    bool requireCodegen = false,
    bool vectorConstFolder = false
)
{
    std::string bytecode = compileNanTagScript(source, optimizationLevel, vectorConstFolder);
    loadNanTagBytecode(L, chunkName, bytecode, enableCodegen, requireCodegen);
}

static void runNanTagScript(
    lua_State* L,
    const char* chunkName,
    const char* source,
    bool enableCodegen = codegen,
    int optimizationLevel = 2,
    bool checkResultOne = true,
    bool requireCodegen = false,
    bool sandbox = true
)
{
    if (sandbox)
    {
        luaL_sandbox(L);
        luaL_sandboxthread(L);
    }

    loadNanTagScript(L, chunkName, source, enableCodegen, optimizationLevel, requireCodegen);

    int status = lua_pcall(L, 0, checkResultOne ? 1 : 0, 0);
    std::string err = status != 0 && lua_tostring(L, -1) ? lua_tostring(L, -1) : "";
    REQUIRE_MESSAGE(status == 0, err);
    if (checkResultOne)
    {
        CHECK_EQ(lua_tonumber(L, -1), 1.0);
        lua_pop(L, 1);
    }
}

TEST_CASE("NaNTagClosureSplit")
{
    LuauStatePtr state = makeTestState();
    lua_State* L = state.get();

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            lua_pushboolean(L, lua_iscfunction(L, 1));
            return 1;
        },
        "isC"
    );
    lua_setglobal(L, "isC");

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            lua_pushboolean(L, lua_isLfunction(L, 1));
            return 1;
        },
        "isL"
    );
    lua_setglobal(L, "isL");

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            lua_pushnumber(L, luaL_checknumber(L, 1) + 10);
            return 1;
        },
        "add10C"
    );
    lua_setglobal(L, "add10C");

    const char* source = R"(
local function add10L(x: number): number
    return x + 10
end
local function add20L(x: number): number
    return x + 20
end

assert(type(add10L) == "function" and type(add10C) == "function")
assert(typeof(add10L) == "function" and typeof(add10C) == "function")
assert(isL(add10L) and not isC(add10L))
assert(isC(add10C) and not isL(add10C))
assert(not isL(123) and not isC(123) and not isL(nil) and not isC(nil))

assert(add10L == add10L and add10C == add10C)
assert(add10L ~= add10C and not rawequal(add10L, add10C))
assert(not pcall(function() return (add10L :: any) < (add10C :: any) end))

-- Dynamic tag checks (type equality across LCLOSURE vs CCLOSURE)
local function isFuncAny(v: any): boolean
    return type(v) == "function"
end
assert(isFuncAny(add10L) and isFuncAny(add10C) and not isFuncAny(true))

-- Table key round-trip through pairs/next must preserve LCLOSURE vs CCLOSURE tags
local ft = { [add10L] = "L1", [add20L] = "L2", [add10C] = "C1", [math.sin] = "C2" }
assert(ft[add10L] == "L1" and ft[add20L] == "L2" and ft[add10C] == "C1" and ft[math.sin] == "C2")
local seenL, seenC = 0, 0
for k, v in pairs(ft) do
    assert(type(k) == "function")
    if v == "L1" or v == "L2" then
        assert(isL(k) and not isC(k))
        seenL += 1
    else
        assert(isC(k) and not isL(k))
        seenC += 1
    end
end
assert(seenL == 2 and seenC == 2)

-- pcall / xpcall accept both Lua and C closures
local ok1, r1 = pcall(add10L, 5)
local ok2, r2 = pcall(add10C, 5)
assert(ok1 and r1 == 15 and ok2 and r2 == 15)

-- Devirtualized/inlined call sites must distinguish matching Lua proto, other Lua proto, and C closure
local function dispatch(fn: (number) -> number, x: number): number
    return fn(x)
end
local sum = 0
for i = 1, 20 do
    sum += dispatch(add10L, i)
    sum += dispatch(add20L, i)
    sum += dispatch(add10C, i)
end
assert(sum == 20 * 21 * 3 / 2 + 20 * (10 + 20 + 10))
return 1
)";

    runNanTagScript(L, "=NaNTagClosureSplit", source);
}

TEST_CASE("SetupvalueClosedUpvalBarrier")
{
    LuauStatePtr state = makeTestState();
    lua_State* L = state.get();

    // Create a closure holding a closed mutable upvalue plus enough reachable objects to pause in GCSpropagate
    loadNanTagScript(
        L,
        "=SetupvalueBarrier",
        "local keep = {}\n"
        "for i = 1, 512 do keep[i] = { i } end\n"
        "_G.keep = keep\n"
        "local u = { tag = 1 }\n"
        "return function(nv)\n"
        "    if nv then u = nv end\n"
        "    return u\n"
        "end\n",
        /*enableCodegen=*/false
    );
    REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
    Closure* cl1 = clvalue(L->top - 1);
    REQUIRE(!cl1->isC);
    REQUIRE(cl1->nupvalues == 1);
    REQUIRE(ttisupval(&cl1->l.uprefs[0]));
    UpVal* uv = upvalue(&cl1->l.uprefs[0]);
    REQUIRE(!upisopen(uv));
    // Store f1 in registry (marked after _G in markroot LIFO order) so f1/uv mark black before _G.keep
    lua_setfield(L, LUA_REGISTRYINDEX, "setupval_f1");

    lua_gc(L, LUA_GCCOLLECT, 0);
    for (int s = 0; s < 512 && (L->global->gcstate != GCSpropagate || !isblack(obj2gco(uv))); ++s)
        lua_gc(L, LUA_GCSTEP, 0);
    REQUIRE_EQ(L->global->gcstate, GCSpropagate);
    REQUIRE(isblack(obj2gco(uv)));

    // Clone produces a white closure sharing the already-black closed UpVal*; lua_setupvalue must barrier uv, not f2
    lua_getfield(L, LUA_REGISTRYINDEX, "setupval_f1");
    lua_clonefunction(L, -1);
    REQUIRE(iswhite(obj2gco(clvalue(L->top - 1))));
    lua_createtable(L, 0, 1);
    REQUIRE(iswhite(obj2gco(hvalue(L->top - 1))));
    lua_pushinteger(L, 4242);
    lua_setfield(L, -2, "tag");

    const char* upname = lua_setupvalue(L, -2, 1);
    REQUIRE(upname != nullptr);
    lua_pop(L, 2); // pop f2 and f1 while f1 stays anchored in registry
    luaC_validate(L);

    while (L->global->gcstate != GCSpause)
        lua_gc(L, LUA_GCSTEP, 1);
    luaC_validate(L);

    lua_getfield(L, LUA_REGISTRYINDEX, "setupval_f1");
    REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
    lua_getfield(L, -1, "tag");
    CHECK_EQ(lua_tointeger(L, -1), 4242);
    lua_pop(L, 2);
}

TEST_CASE("NaNTagFastUserdataAndCaps")
{
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();

        constexpr int kImm0 = 0;
        constexpr int kImm15 = 15;
        constexpr int kImm31 = 31;
        constexpr int kMut30 = 30;
        constexpr int kMut32 = 32;
        constexpr int kMut127 = 127;

        lua_setuserdatatagimmutable(L, kImm0);
        lua_setuserdatatagimmutable(L, kImm15);
        lua_setuserdatatagimmutable(L, kImm31);
        // Idempotent re-marking of an already immutable tag is allowed
        lua_setuserdatatagimmutable(L, kImm15);

        struct Box
        {
            int id;
        };

        // Shared metatable with __eq across multiple distinct tags (immutable + mutable)
        lua_newtable(L);
        lua_pushstring(L, "SharedBox");
        lua_setfield(L, -2, "__type");
        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                const Box* a = static_cast<const Box*>(lua_touserdata(L, 1));
                const Box* b = static_cast<const Box*>(lua_touserdata(L, 2));
                lua_pushboolean(L, a && b && a->id == b->id);
                return 1;
            },
            "box_eq"
        );
        lua_setfield(L, -2, "__eq");
        for (int tag : {kImm0, kImm15, kImm31, kMut30, kMut32, kMut127})
        {
            lua_pushvalue(L, -1);
            lua_setuserdatametatable(L, tag);
        }
        lua_pop(L, 1);

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                int tag = luaL_checkinteger(L, 1);
                int id = luaL_checkinteger(L, 2);
                Box* b = static_cast<Box*>(lua_newuserdatataggedwithmetatable(L, sizeof(Box), tag));
                b->id = id;
                return 1;
            },
            "makeBox"
        );
        lua_setglobal(L, "makeBox");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                lua_pushinteger(L, lua_userdatatag(L, 1));
                return 1;
            },
            "getUtag"
        );
        lua_setglobal(L, "getUtag");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                int tag = luaL_checkinteger(L, 2);
                Box* b = static_cast<Box*>(lua_touserdatatagged(L, 1, tag));
                if (b)
                    lua_pushinteger(L, b->id);
                else
                    lua_pushnil(L);
                return 1;
            },
            "readBoxTagged"
        );
        lua_setglobal(L, "readBoxTagged");
        registerTestGc(L);

        const char* source = R"(
local u0 = makeBox(0, 100)
local u15 = makeBox(15, 100)
local u31 = makeBox(31, 200)
local u30m = makeBox(30, 100)
local u32m = makeBox(32, 100)
local u127m = makeBox(127, 200)

-- Basic type/typeof/tag queries
for _, pair in { {u0, 0, 100}, {u15, 15, 100}, {u31, 31, 200}, {u30m, 30, 100}, {u32m, 32, 100}, {u127m, 127, 200} } do
    local u, tag, id = pair[1], pair[2], pair[3]
    assert(type(u) == "userdata")
    assert(typeof(u) == "SharedBox")
    assert(getUtag(u) == tag)
    assert(readBoxTagged(u, tag) == id)
    assert(readBoxTagged(u, (tag + 1) % 32) == nil)
end
assert(readBoxTagged(123, 0) == nil and readBoxTagged(nil, 15) == nil and getUtag("abc") == -1)

-- Cross-tag shared __eq metatable across immutable/immutable and immutable/mutable pairs
local function eqAny(a: any, b: any): boolean
    return a == b
end
local function neqAny(a: any, b: any): boolean
    return a ~= b
end
assert(u0 == u15 and eqAny(u0, u15) and not neqAny(u0, u15))
assert(u0 == u30m and eqAny(u0, u30m) and u15 == u32m and eqAny(u15, u32m))
assert(u31 == u127m and eqAny(u31, u127m))
assert(u0 ~= u31 and not eqAny(u0, u31) and neqAny(u0, u31))
assert(not rawequal(u0, u15) and not rawequal(u0, u32m))
assert(table.find({ u31, u15 }, u0) == 2)
assert(table.find({ u31, u32m }, u0) == 2)

-- Table key round-trip + GC cycles must preserve fast immutable tag bits
local kt = { [u0] = 0, [u15] = 15, [u31] = 31, [u30m] = 30, [u32m] = 32, [u127m] = 127 }
collectgarbage()
collectgarbage()
local seen = 0
for k, expectedTag in pairs(kt) do
    seen += 1
    assert(type(k) == "userdata" and typeof(k) == "SharedBox")
    assert(getUtag(k) == expectedTag)
    assert(readBoxTagged(k, expectedTag) ~= nil)
end
assert(seen == 6)

-- Also verify fast userdata survives GC sweeps inside weak-value/strong-key tables
local wt = setmetatable({}, { __mode = "v" })
wt[u0] = makeBox(15, 999)
collectgarbage()
assert(wt[u0] == nil and getUtag(u0) == 0 and readBoxTagged(u0, 0) == 100)
return 1
)";
        runNanTagScript(L, "=NaNTagFastUserdata", source, codegen, 2, true, false, false);
    }

    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();

        // Register 20 immutable userdata tags including high tags (> 31); first 16 get dynamic fast slots 0..15, rest stay LUA_NANTAG_USERDATA
        const int tags[20] = {127, 120, 115, 100, 90, 80, 70, 60, 50, 40, 35, 32, 25, 18, 12, 5, 125, 126, 44, 7};
        for (int i = 0; i < 20; ++i)
        {
            int tag = tags[i];
            if (tag != 126)
            {
                lua_newtable(L);
                lua_pushfstringL(L, "ImmTag_%d", tag);
                lua_setfield(L, -2, "__type");
                lua_pushcfunction(
                    L,
                    [](lua_State* L) -> int
                    {
                        const int* p = static_cast<const int*>(lua_touserdata(L, 1));
                        const char* k = luaL_checkstring(L, 2);
                        if (strcmp(k, "Val") == 0 && p)
                        {
                            lua_pushinteger(L, *p);
                            return 1;
                        }
                        lua_pushnil(L);
                        return 1;
                    },
                    "imm_index"
                );
                lua_setfield(L, -2, "__index");
                lua_setuserdatametatable(L, tag);
            }

            lua_setuserdatatagimmutable(L, tag);
            int expectedSlot = i < LUA_UTAG_FAST_SLOTS ? i : -1;
            CHECK_EQ(lua_getuserdatatagfastslot(L, tag), expectedSlot);
        }

        // Configure capabilities on a high fast-slot tag (120), an overflow immutable tag (125), and a NO_MT overflow immutable tag (126)
        lua_setuserdatatagcaps(L, 120, LUA_UDATA_CAP_CANONICAL_MT | LUA_UDATA_CAP_NO_DIRECT_FIELDS);
        lua_setuserdatatagcaps(L, 125, LUA_UDATA_CAP_CANONICAL_MT | LUA_UDATA_CAP_NO_DIRECT_FIELDS);
        lua_setuserdatatagcaps(L, 126, LUA_UDATA_CAP_NO_MT | LUA_UDATA_CAP_NO_DIRECT_FIELDS);

        // Verify encoding directly: fast-slot tags use 0xffffffe0..0xffffffef, overflow immutable tags stay standard LUA_NANTAG_USERDATA
        {
            lua_newuserdatatagged(L, sizeof(int), 120);
            CHECK(ttisfastuserdata(L->top - 1));
            CHECK_EQ(L->top[-1].tt.bits, LUA_NANTAG_FAST_UDATA_BASE | 1u);
            lua_pop(L, 1);

            lua_newuserdatatagged(L, 70000, 120);
            CHECK(ttisfastuserdata(L->top - 1));
            CHECK_EQ(udataextralen(L->top - 1), 0xffffu);
            CHECK_EQ(lua_objlen(L, -1), 70000);
            lua_pop(L, 1);

            lua_newuserdatatagged(L, sizeof(int), 125);
            CHECK(!ttisfastuserdata(L->top - 1));
            CHECK_EQ(L->top[-1].tt.bits, LUA_NANTAG_USERDATA);
            CHECK_EQ(lua_userdatatag(L, -1), 125);
            lua_pop(L, 1);
        }

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                int tag = luaL_checkinteger(L, 1);
                int val = luaL_checkinteger(L, 2);
                size_t sz = lua_gettop(L) >= 3 ? size_t(luaL_checkinteger(L, 3)) : sizeof(int);
                // Note: CANONICAL_MT attaches udatamt[tag] automatically even via lua_newuserdatatagged
                int* p = static_cast<int*>(lua_newuserdatatagged(L, sz, tag));
                *p = val;
                return 1;
            },
            "makeImm"
        );
        lua_setglobal(L, "makeImm");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                lua_pushinteger(L, lua_userdatatag(L, 1));
                lua_pushinteger(L, lua_objlen(L, 1));
                int checkTag = luaL_checkinteger(L, 2);
                void* p = lua_touserdatatagged(L, 1, checkTag);
                lua_pushboolean(L, p != nullptr);
                return 3;
            },
            "inspectImm"
        );
        lua_setglobal(L, "inspectImm");
        registerTestGc(L);

        const char* source = R"(
local uFast = makeImm(120, 42, 64)
local uExtra = makeImm(125, 99, 128)
local uLarge = makeImm(125, 77, 70000) -- exceeds 16-bit clampedLen -> must fall back to Udata::len
local uNoMt1 = makeImm(126, 1, 16)
local uNoMt2 = makeImm(126, 2, 16)

local t1, l1, m1 = inspectImm(uFast, 120)
assert(t1 == 120 and l1 == 64 and m1 == true)
local _, _, m1wrong = inspectImm(uFast, 125)
assert(m1wrong == false)

local t2, l2, m2 = inspectImm(uExtra, 125)
assert(t2 == 125 and l2 == 128 and m2 == true)
local _, _, m2wrong = inspectImm(uExtra, 120)
assert(m2wrong == false)

local t3, l3, m3 = inspectImm(uLarge, 125)
assert(t3 == 125 and l3 == 70000 and m3 == true)

-- CANONICAL_MT works via lua_newuserdatatagged without explicit lua_newuserdatataggedwithmetatable
assert(typeof(uFast) == "ImmTag_120" and uFast.Val == 42 and getmetatable(uFast) ~= nil)
assert(typeof(uExtra) == "ImmTag_125" and uExtra.Val == 99 and getmetatable(uExtra) ~= nil)
assert(typeof(uNoMt1) == "userdata" and getmetatable(uNoMt1) == nil)
assert(uNoMt1 == uNoMt1 and uNoMt1 ~= uNoMt2)

-- Table key round-trip preserves full 16-byte NaNTag + extra descriptor
local tbl = {}
tbl[uFast] = "fast"
tbl[uExtra] = "extra"
tbl[uLarge] = "large"
tbl[uNoMt1] = "nomt"
collectgarbage()
for k, v in pairs(tbl) do
    if v == "fast" then
        local kt, kl, km = inspectImm(k, 120)
        assert(kt == 120 and kl == 64 and km and k.Val == 42)
    elseif v == "extra" then
        local kt, kl, km = inspectImm(k, 125)
        assert(kt == 125 and kl == 128 and km and k.Val == 99)
    elseif v == "large" then
        local kt, kl, km = inspectImm(k, 125)
        assert(kt == 125 and kl == 70000 and km and k.Val == 77)
    elseif v == "nomt" then
        local kt, kl, km = inspectImm(k, 126)
        assert(kt == 126 and kl == 16 and km and getmetatable(k) == nil)
    end
end
return 1
)";
        runNanTagScript(L, "=NaNTagDynamicFastUdataAndCaps", source, codegen, 2, true, false, false);
    }
}

TEST_CASE("NaNTagInlineValueTypes96")
{
    CHECK_EQ(LU_TAG_ITERATOR, LUA_LUTAG_LIMIT);
    CHECK(LU_TAG_ITERATOR >= LUA_LUTAG_FAST_LIMIT);

    // Part 1: Fast lightuserdata (0..31) vs generic (32..127), 96-bit inline storage, equality, and inline 16B hash keys
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();

        lua_setlightuserdataname(L, 0, "Handle96_0");
        lua_setlightuserdataname(L, 7, "Handle96_7");
        lua_setlightuserdataname(L, 15, "FastLud15");
        lua_setlightuserdataname(L, 31, "Handle96_31");
        lua_setlightuserdataname(L, 32, "GenLud32");
        lua_setlightuserdataname(L, 127, "GenLud127");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                uint32_t words[3];
                words[0] = uint32_t(luaL_checkunsigned(L, 1));
                words[1] = uint32_t(luaL_checkunsigned(L, 2));
                words[2] = uint32_t(luaL_checkunsigned(L, 3));
                int tag = luaL_checkinteger(L, 4);
                lua_pushvaluetype(L, words, sizeof(words), tag);
                return 1;
            },
            "makeLud96"
        );
        lua_setglobal(L, "makeLud96");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                uintptr_t p = uintptr_t(luaL_checkunsigned(L, 1));
                int tag = luaL_checkinteger(L, 2);
                lua_pushlightuserdatatagged(L, reinterpret_cast<void*>(p), tag);
                return 1;
            },
            "makeLud"
        );
        lua_setglobal(L, "makeLud");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                int tag = luaL_checkinteger(L, 2);
                const void* raw = lua_tovaluetype(L, 1, tag);
                if (!raw)
                    return 0;
                uint32_t words[3] = {};
                memcpy(words, raw, sizeof(words));
                lua_pushunsigned(L, words[0]);
                lua_pushunsigned(L, words[1]);
                lua_pushunsigned(L, words[2]);
                return 3;
            },
            "readLud96"
        );
        lua_setglobal(L, "readLud96");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                int tag = luaL_checkinteger(L, 2);
                void* p = lua_tolightuserdatatagged(L, 1, tag);
                if (p)
                    lua_pushunsigned(L, unsigned(reinterpret_cast<uintptr_t>(p)));
                else
                    lua_pushnil(L);
                return 1;
            },
            "readLudTagged"
        );
        lua_setglobal(L, "readLudTagged");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                lua_pushinteger(L, lua_lightuserdatatag(L, 1));
                return 1;
            },
            "getLudTag"
        );
        lua_setglobal(L, "getLudTag");
        registerTestGc(L);

        const char* source = R"(
local function eqAny(a: any, b: any): boolean return a == b end
local function neqAny(a: any, b: any): boolean return a ~= b end
local function typeAny(x: any): string return type(x) end

local h0_zero = makeLud96(0x12345678, 0, 0, 0)
local h0_ptr = makeLud(0x12345678, 0)
local h0_hi1 = makeLud96(0x12345678, 0, 1, 0)
local h0_hi1_dup = makeLud96(0x12345678, 0, 1, 0)
local h0_hi2 = makeLud96(0x12345678, 0, 2, 0)
local h0_lo1 = makeLud96(0x12345678, 0xabcdef01, 0x80000000, 0)
local h0_lo1_dup = makeLud96(0x12345678, 0xabcdef01, 0x80000000, 0)
local h7_max = makeLud96(0xdeadbeef, 0xcafebabe, 0xffffffff, 7)
local h31_max = makeLud96(0xdeadbeef, 0xcafebabe, 0xffffffff, 31)
local h7_hi0 = makeLud96(0xdeadbeef, 0xcafebabe, 0, 7)
local a15 = makeLud(10, 15)
local other15 = makeLud(20, 15)
local g32 = makeLud(0x12345678, 32)
local g127 = makeLud(0x12345678, 127)

-- Type, typeof, tag, pointer-tagged, and 96-bit round-trip queries
assert(type(h0_hi1) == "userdata" and typeAny(h0_hi1) == "userdata")
assert(typeof(h0_hi1) == "Handle96_0" and typeof(a15) == "FastLud15" and typeof(h7_max) == "Handle96_7" and typeof(h31_max) == "Handle96_31")
assert(typeof(g32) == "GenLud32" and typeof(g127) == "GenLud127")
assert(getLudTag(h0_hi1) == 0 and getLudTag(a15) == 15 and getLudTag(h7_max) == 7 and getLudTag(h31_max) == 31 and getLudTag(123) == -1)
assert(readLudTagged(a15, 15) == 10 and readLudTagged(a15, 16) == nil and readLudTagged(g32, 32) == 0x12345678 and readLudTagged(123, 0) == nil)
do
    local lo0, lo1, hi = readLud96(h7_max, 7)
    assert(lo0 == 0xdeadbeef and lo1 == 0xcafebabe and hi == 0xffffffff)
    assert(readLud96(h7_max, 0) == nil and readLud96(h7_max, 31) == nil)
    assert(readLud96(g32, 0) == nil and readLud96(123, 0) == nil and readLud96(nil, 7) == nil)
    local plo0, plo1, phi = readLud96(h0_ptr, 0)
    assert(plo0 == 0x12345678 and plo1 == 0 and phi == 0)
end

-- Full 96-bit + tag equality across interpreter, native CMP_ANY, rawequal, and table.find
assert(h0_zero == h0_ptr and eqAny(h0_zero, h0_ptr) and rawequal(h0_zero, h0_ptr))
assert(h0_hi1 == h0_hi1_dup and eqAny(h0_hi1, h0_hi1_dup) and not neqAny(h0_hi1, h0_hi1_dup) and rawequal(h0_hi1, h0_hi1_dup))
assert(h0_lo1 == h0_lo1_dup and eqAny(h0_lo1, h0_lo1_dup) and rawequal(h0_lo1, h0_lo1_dup))
assert(h0_zero ~= h0_hi1 and not eqAny(h0_zero, h0_hi1) and neqAny(h0_zero, h0_hi1) and not rawequal(h0_zero, h0_hi1))
assert(h0_hi1 ~= h0_hi2 and not eqAny(h0_hi1, h0_hi2) and neqAny(h0_hi1, h0_hi2))
assert(h7_max ~= h31_max and not eqAny(h7_max, h31_max) and neqAny(h7_max, h31_max))
assert(h7_max ~= h7_hi0 and not eqAny(h7_max, h7_hi0))
assert(h0_zero ~= g32 and h0_hi1 ~= g32 and g32 ~= g127 and a15 ~= other15)
assert(table.find({ h0_zero, h0_hi2, h7_max, h0_hi1 }, h0_hi1_dup) == 4)
assert(table.find({ h0_hi1, h31_max, h7_hi0, h7_max }, h7_max) == 4)
assert(table.find({ h0_hi1, h0_hi2, h31_max }, h0_zero) == nil)

-- Generic for (LU_TAG_ITERATOR = 128) round-trip over fast and generic lightuserdata keys
local gt = { [h0_ptr] = 0, [a15] = 15, [h31_max] = 31, [g32] = 32, [g127] = 127, [other15] = 115 }
local seenGt, sumGt = 0, 0
for k, v in gt do
    seenGt += 1
    sumGt += v
    assert(typeAny(k) == "userdata")
    local expectedTag = if v == 115 then 15 else v
    assert(getLudTag(k) == expectedTag)
end
assert(seenGt == 6 and sumGt == 0 + 15 + 31 + 32 + 127 + 115)

-- Mixed table keys: 96-bit fast LUD (hi != 0), hi == 0 fast LUD, generic LUD (32/127), vectors, strings, numbers
local t = {}
t[h0_zero] = "h0_zero"
t[h0_hi1] = "h0_hi1"
t[h0_hi2] = "h0_hi2"
t[h0_lo1] = "h0_lo1"
t[h7_max] = "h7_max"
t[h31_max] = "h31_max"
t[h7_hi0] = "h7_hi0"
t[g32] = "g32"
t[g127] = "g127"
t[vector.create(1, 2, 3)] = "vec123"
t["str"] = "strval"
t[1000] = "numval"

assert(t[h0_ptr] == "h0_zero")
assert(t[h0_hi1_dup] == "h0_hi1")
assert(t[h0_hi2] == "h0_hi2")
assert(t[h0_lo1_dup] == "h0_lo1")
assert(t[h7_max] == "h7_max")
assert(t[h31_max] == "h31_max")
assert(t[h7_hi0] == "h7_hi0")
assert(t[g32] == "g32" and t[g127] == "g127")
assert(t[vector.create(1, 2, 3)] == "vec123" and t["str"] == "strval" and t[1000] == "numval")

-- Stress resize + colliding keys + inline 16B key rehash with 128 distinct 96-bit keys across multiple tags and hi patterns
local expected = {}
for i = 1, 128 do
    local tag = i % 32
    local lo0 = 0x10000 + (i % 7) -- deliberate low-bit reuse to exercise hash collisions & hi differentiation
    local lo1 = 0x80000000 + i * 17
    local hi = if i % 4 == 0 then 0x80000000 + i elseif i % 4 == 1 then 0xffffffff - i else i
    local k = makeLud96(lo0, lo1, hi, tag)
    t[k] = i
    expected[i] = { lo0, lo1, hi, tag }
end

-- Verify lookup via freshly constructed equal keys after multiple resizes
for i = 1, 128 do
    local e = expected[i]
    local k = makeLud96(e[1], e[2], e[3], e[4])
    assert(t[k] == i)
end
assert(t[h0_ptr] == "h0_zero" and t[h0_hi1_dup] == "h0_hi1" and t[h7_max] == "h7_max")
assert(t[vector.create(1, 2, 3)] == "vec123" and t[g32] == "g32" and t[g127] == "g127")

-- Exact pairs() and next() round-trip of every 96-bit key
local seen96 = 0
local k, v = next(t, nil)
while k ~= nil do
    if type(v) == "number" and v >= 1 and v <= 128 then
        local e = expected[v]
        assert(typeAny(k) == "userdata" and getLudTag(k) == e[4])
        local lo0, lo1, hi = readLud96(k, e[4])
        assert(lo0 == e[1] and lo1 == e[2] and hi == e[3])
        seen96 += 1
    end
    k, v = next(t, k)
end
assert(seen96 == 128)

local seenPairs = 0
for pk, pv in pairs(t) do
    seenPairs += 1
    assert(t[pk] == pv)
end
assert(seenPairs == 128 + 12)

-- table.clone must preserve inline 96-bit keys cleanly and remain independent under mutation and GC
local cloned = table.clone(t)
collectgarbage()
for i = 1, 128 do
    local e = expected[i]
    local ck = makeLud96(e[1], e[2], e[3], e[4])
    assert(cloned[ck] == i)
end
assert(cloned[h0_hi1_dup] == "h0_hi1" and cloned[vector.create(1, 2, 3)] == "vec123")
cloned[h0_hi1_dup] = "mutated_in_clone"
cloned[makeLud96(1, 2, 3, 7)] = "extra_in_clone"
assert(t[h0_hi1_dup] == "h0_hi1" and t[makeLud96(1, 2, 3, 7)] == nil)
assert(cloned[h0_hi1_dup] == "mutated_in_clone" and cloned[makeLud96(1, 2, 3, 7)] == "extra_in_clone")

-- Delete all 96-bit keys and trigger resize, then re-insert cleanly
for i = 1, 128 do
    local e = expected[i]
    t[makeLud96(e[1], e[2], e[3], e[4])] = nil
end
t[h0_hi1] = nil
t[h0_hi2] = nil
t[h0_lo1] = nil
t[h7_max] = nil
t[h31_max] = nil
t[vector.create(1, 2, 3)] = nil
for i = 1, 200 do
    t["pad" .. i] = i
end
assert(t[h0_ptr] == "h0_zero" and t[h0_hi1_dup] == nil and t[g32] == "g32")

-- table.clear + fresh re-insertion of 96-bit key
table.clear(cloned)
assert(next(cloned) == nil)
cloned[h7_max] = "reborn"
assert(cloned[makeLud96(0xdeadbeef, 0xcafebabe, 0xffffffff, 7)] == "reborn")
collectgarbage()
assert(cloned[h7_max] == "reborn")
return 1
)";
        runNanTagScript(L, "=NaNTagLightUserdata96", source, codegen, 2, true, false, false);
    }

    // Part 2: 96-bit value userdata with metatables, DirectAccess, DirectFieldAccess, and zero heap allocations
    {
        struct Color3
        {
            float r, g, b;
        };
        static_assert(sizeof(Color3) == 12, "Color3 fits in 96-bit inline value userdata");

        static constexpr int kColorTag = 3;
        static constexpr int kAliasColorTag = 4;

        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();

        // Enable string atom assignment so LOP_GETUDATAKS / LOP_SETUDATAKS / LOP_NAMECALLUDATA fire
        lua_callbacks(L)->useratom = [](lua_State* L, const char* s, size_t l) -> int16_t
        {
            if (l == 4 && memcmp(s, "Luma", 4) == 0)
                return 10;
            if (l == 5 && memcmp(s, "Scale", 5) == 0)
                return 11;
            return -1;
        };

        // Per-tag metatable shared by kColorTag and kAliasColorTag (verifies cross-tag __eq)
        lua_newtable(L);
        lua_pushstring(L, "Color3");
        lua_setfield(L, -2, "__type");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                const Color3* a = static_cast<const Color3*>(lua_tovaluetype(L, 1, kColorTag));
                const Color3* b = static_cast<const Color3*>(lua_tovaluetype(L, 2, kColorTag));
                if (!a || !b)
                    luaL_error(L, "expected Color3");
                Color3 out;
                out.r = a->r + b->r;
                out.g = a->g + b->g;
                out.b = a->b + b->b;
                lua_pushvaluetype(L, &out, sizeof(out), kColorTag);
                return 1;
            },
            "color_add"
        );
        lua_setfield(L, -2, "__add");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                const Color3* a = static_cast<const Color3*>(lua_tovaluetype(L, 1, kColorTag));
                if (!a)
                    a = static_cast<const Color3*>(lua_tovaluetype(L, 1, kAliasColorTag));
                const Color3* b = static_cast<const Color3*>(lua_tovaluetype(L, 2, kColorTag));
                if (!b)
                    b = static_cast<const Color3*>(lua_tovaluetype(L, 2, kAliasColorTag));
                bool eq = a && b && fabs(a->r - b->r) < 1e-4f && fabs(a->g - b->g) < 1e-4f && fabs(a->b - b->b) < 1e-4f;
                lua_pushboolean(L, eq ? 1 : 0);
                return 1;
            },
            "color_eq"
        );
        lua_setfield(L, -2, "__eq");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                const Color3* a = static_cast<const Color3*>(lua_tovaluetype(L, 1, kColorTag));
                const Color3* b = static_cast<const Color3*>(lua_tovaluetype(L, 2, kColorTag));
                lua_pushboolean(L, (a && b && (a->r + a->g + a->b) < (b->r + b->g + b->b)) ? 1 : 0);
                return 1;
            },
            "color_lt"
        );
        lua_setfield(L, -2, "__lt");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                const Color3* a = static_cast<const Color3*>(lua_tovaluetype(L, 1, kColorTag));
                if (!a)
                    luaL_error(L, "expected Color3");
                lua_pushfstringL(L, "Color3(%d,%d,%d)", int(a->r), int(a->g), int(a->b));
                return 1;
            },
            "color_tostring"
        );
        lua_setfield(L, -2, "__tostring");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                const Color3* a = static_cast<const Color3*>(lua_tovaluetype(L, 1, kColorTag));
                const char* k = luaL_checkstring(L, 2);
                if (!a)
                    luaL_error(L, "expected Color3");
                if (strcmp(k, "Sum") == 0)
                {
                    lua_pushnumber(L, double(a->r) + double(a->g) + double(a->b));
                    return 1;
                }
                if (strcmp(k, "Luma") == 0)
                {
                    lua_pushnumber(L, 0.25 * a->r + 0.5 * a->g + 0.25 * a->b);
                    return 1;
                }
                lua_pushnil(L);
                return 1;
            },
            "color_index"
        );
        lua_setfield(L, -2, "__index");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                const Color3* a = static_cast<const Color3*>(lua_tovaluetype(L, 1, kColorTag));
                const char* method = lua_namecallatom(L, nullptr);
                if (a && method && strcmp(method, "Scale") == 0)
                {
                    float s = float(luaL_checknumber(L, 2));
                    Color3 out;
                    out.r = a->r * s;
                    out.g = a->g * s;
                    out.b = a->b * s;
                    lua_pushvaluetype(L, &out, sizeof(out), kColorTag);
                    return 1;
                }
                luaL_error(L, "unknown method");
            },
            "color_namecall"
        );
        lua_setfield(L, -2, "__namecall");

        lua_pushvalue(L, -1);
        lua_setlightuserdatametatable(L, kColorTag);
        lua_setlightuserdatametatable(L, kAliasColorTag);

        // DirectAccess handlers for atomized properties/methods on kColorTag
        int regDirect = lua_registerlightuserdatadirectaccess(
            L,
            kColorTag,
            [](lua_State* L, void* data, int atom, uint16_t* cachedslot, int utag)
            {
                CHECK(utag == kColorTag);
                const Color3* c = static_cast<const Color3*>(data);
                if (atom == 10)
                {
                    *cachedslot = 7;
                    lua_pushnumber(L, 0.25 * c->r + 0.5 * c->g + 0.25 * c->b);
                }
                else
                {
                    lua_pushnil(L);
                }
            },
            nullptr,
            [](lua_State* L, void* data, int atom, uint16_t* cachedslot, int utag) -> int
            {
                CHECK(utag == kColorTag);
                const Color3* c = static_cast<const Color3*>(data);
                if (atom == 11)
                {
                    *cachedslot = 8;
                    float s = float(luaL_checknumber(L, 2));
                    Color3 out{c->r * s, c->g * s, c->b * s};
                    lua_pushvaluetype(L, &out, sizeof(out), kColorTag);
                    return 1;
                }
                return 0;
            }
        );
        CHECK(regDirect == 1);

        // DirectFieldAccess handlers (including returning a 96-bit valuetype into aliased register)
        lua_registerlightuserdatadirectfieldget(
            L,
            kColorTag,
            "R",
            [](void* ud, void* res)
            {
                lua_userdatadirectfield_setnumber(res, static_cast<const Color3*>(ud)->r);
            }
        );
        lua_registerlightuserdatadirectfieldget(
            L,
            kColorTag,
            "Inverted",
            [](void* ud, void* res)
            {
                const Color3* c = static_cast<const Color3*>(ud);
                Color3 inv{255.0f - c->r, 255.0f - c->g, 255.0f - c->b};
                lua_userdatadirectfield_setvaluetype(res, &inv, sizeof(inv), kColorTag);
            }
        );

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                Color3 c;
                c.r = float(luaL_checknumber(L, 1));
                c.g = float(luaL_checknumber(L, 2));
                c.b = float(luaL_checknumber(L, 3));
                int tag = lua_gettop(L) >= 4 ? luaL_checkinteger(L, 4) : kColorTag;
                lua_pushvaluetype(L, &c, sizeof(c), tag);
                return 1;
            },
            "Color3"
        );
        lua_setglobal(L, "Color3");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                lua_pushnumber(L, double(lua_totalbytes(L, -1)));
                return 1;
            },
            "totalBytes"
        );
        lua_setglobal(L, "totalBytes");

        const char* source = R"LUAU(
local function eqAny(a: any, b: any): boolean return a == b end
local function neqAny(a: any, b: any): boolean return a ~= b end

local a = Color3(10, 20, 30)
local b = Color3(5, 10, 15)
local aAlias = Color3(10, 20, 30, 4)

assert(type(a) == "userdata")
assert(typeof(a) == "Color3")
assert(getmetatable(a) ~= nil and getmetatable(a).__type == "Color3")
assert(tostring(a) == "Color3(10,20,30)")

-- DirectFieldAccess & self-aliasing valuetype return
assert(a.R == 10)
do
    local tmp = a
    tmp = tmp.Inverted
    assert(tmp.R == 245 and tmp.Sum == 245 + 235 + 225)
end

-- Regular __index, DirectAccess LOP_GETUDATAKS, and LOP_NAMECALLUDATA
assert(a.Sum == 60)
assert(a.Luma == 20)
local scaled = a:Scale(2)
assert(scaled.R == 20 and scaled.Sum == 120)

-- Arithmetic & comparison metamethods + cross-tag shared ludmt __eq
local sum = a + b
assert(sum.R == 15 and sum.Sum == 90)
assert(b < a and not (a < b))
assert(a == Color3(10, 20, 30) and eqAny(a, Color3(10, 20, 30)))
assert(a == aAlias and eqAny(a, aAlias) and not neqAny(a, aAlias))
assert(not rawequal(a, aAlias))
assert(a ~= b and neqAny(a, b))

-- Zero heap allocation for value creation, arithmetic, direct fields, and namecall
local before = totalBytes()
local acc = Color3(1, 2, 3)
for i = 1, 500 do
    acc = (acc + Color3(1, 0, 0)):Scale(1)
    local _r = acc.R
    local _l = acc.Luma
end
local after = totalBytes()
assert(after == before, "96-bit inline value userdata must allocate zero heap bytes")
assert(acc.R == 501)

-- Inline 16B hash-key support for fat handles
local m = {}
m[a] = "primary"
m[aAlias] = "alias"
assert(m[Color3(10, 20, 30)] == "primary")
assert(m[Color3(10, 20, 30, 4)] == "alias")
return 1
)LUAU";
        runNanTagScript(L, "=NaNTagValueUserdata96", source, codegen, 2, true, false, false);
    }
}

TEST_CASE("NaNTagFatHandlesGCAndViews")
{
    static constexpr int kBufSliceKind = 0;
    static constexpr int kBoneKind = 1;
    static constexpr int kTableViewKind = 2;
    static constexpr int kRigUdataTag = 6;

    struct Rig
    {
        double bonePos[4];
    };

    LuauStatePtr state = makeTestState();
    lua_State* L = state.get();

    lua_setfathandlename(L, kBufSliceKind, "BufferSlice");
    CHECK(strcmp(lua_getfathandlename(L, kBufSliceKind), "BufferSlice") == 0);

    // Metatable for BufferSlice fat handle: subid = (len16 << 16) | off16
    lua_newtable(L);
    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            uint32_t subid = 0;
            size_t blen = 0;
            void* data = lua_tofathandlebuffer(L, 1, kBufSliceKind, &subid, &blen);
            if (!data)
                luaL_error(L, "expected BufferSlice");
            lua_pushinteger(L, int(subid >> 16));
            return 1;
        },
        "slice_len"
    );
    lua_setfield(L, -2, "__len");

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            uint32_t subid = 0;
            size_t blen = 0;
            const uint8_t* data = static_cast<const uint8_t*>(lua_tofathandlebuffer(L, 1, kBufSliceKind, &subid, &blen));
            if (!data)
                luaL_error(L, "expected BufferSlice");
            uint32_t off = subid & 0xffffu;
            uint32_t len = subid >> 16;
            int idx = luaL_checkinteger(L, 2);
            if (idx < 0 || uint32_t(idx) >= len || off + uint32_t(idx) >= blen)
                luaL_error(L, "slice index out of bounds");
            lua_pushinteger(L, int(data[off + uint32_t(idx)]));
            return 1;
        },
        "slice_index"
    );
    lua_setfield(L, -2, "__index");
    lua_setfathandlemetatable(L, kBufSliceKind);

    // DirectFieldAccess for Udata sub-object fat handle (Bone view into Rig userdata)
    lua_setfathandlename(L, kBoneKind, "RigBone");
    lua_registerfathandledirectfieldget(
        L,
        kBoneKind,
        "Pos",
        [](void* ownerdata, uint32_t subid, void* res)
        {
            const Rig* rig = static_cast<const Rig*>(ownerdata);
            lua_userdatadirectfield_setnumber(res, rig->bonePos[subid & 3u]);
        }
    );

    // 1-bit and 32-bit signed subid bitfield views
    lua_registerfathandlesubidfield(L, kTableViewKind, "sign1", 31, 1, 1);
    lua_registerfathandlesubidfield(L, kTableViewKind, "s32", 0, 32, 1);

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            uint32_t off = uint32_t(luaL_checkinteger(L, 2));
            uint32_t len = uint32_t(luaL_checkinteger(L, 3));
            lua_pushfathandle(L, 1, (len << 16) | (off & 0xffffu), kBufSliceKind);
            return 1;
        },
        "makeSlice"
    );
    lua_setglobal(L, "makeSlice");

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            Rig* rig = static_cast<Rig*>(lua_newuserdatatagged(L, sizeof(Rig), kRigUdataTag));
            rig->bonePos[0] = 10.5;
            rig->bonePos[1] = 20.5;
            rig->bonePos[2] = 30.5;
            rig->bonePos[3] = 40.5;
            return 1;
        },
        "makeRig"
    );
    lua_setglobal(L, "makeRig");

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            uint32_t boneIdx = uint32_t(luaL_checkinteger(L, 2));
            lua_pushfathandle(L, 1, boneIdx, kBoneKind);
            return 1;
        },
        "makeBone"
    );
    lua_setglobal(L, "makeBone");

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            uint32_t subid = uint32_t(luaL_checkinteger(L, 2));
            lua_pushfathandle(L, 1, subid, kTableViewKind);
            return 1;
        },
        "makeTableView"
    );
    lua_setglobal(L, "makeTableView");

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            // Verify safety invariants: fat handle must NOT masquerade as a Udata pointer
            CHECK(lua_touserdata(L, 1) == nullptr);
            CHECK(lua_touserdatatagged(L, 1, kRigUdataTag) == nullptr);
            CHECK(lua_userdatatag(L, 1) == -1);
            CHECK(lua_objlen(L, 1) == 0);
            lua_pushinteger(L, lua_fathandlekind(L, 1));
            int pushed = lua_pushfathandleowner(L, 1, -1);
            if (!pushed)
                lua_pushnil(L);
            return 2;
        },
        "checkFatHandleSafety"
    );
    lua_setglobal(L, "checkFatHandleSafety");
    registerTestGc(L);

    const char* source = R"(
local function eqAny(a: any, b: any): boolean return a == b end
local function typeAny(x: any): string return type(x) end

-- 1. GC rooting: drop all direct references to buffer (non-inlined global helper pops its stack frame), keep only BufferSlice fat handle
function makeRootedSlice()
    local b = buffer.create(16)
    for i = 0, 15 do
        buffer.writeu8(b, i, 100 + i)
    end
    return makeSlice(b, 4, 6)
end
local slice = makeRootedSlice()
collectgarbage()
assert(type(slice) == "userdata" and typeAny(slice) == "userdata")
assert(typeof(slice) == "BufferSlice")
assert(#slice == 6)
assert(slice[0] == 104 and slice[5] == 109)
local kind, owner = checkFatHandleSafety(slice)
assert(kind == 0 and type(owner) == "buffer" and buffer.readu8(owner, 4) == 104)

-- 2. Udata sub-object view with DirectFieldAccess + coexistence with raw Udata in tables & table.find
local rig = makeRig()
local bone0 = makeBone(rig, 0)
local bone0Dup = makeBone(rig, 0)
local bone2 = makeBone(rig, 2)
local tblView = makeTableView(rig, 0) -- same owner + subid, DIFFERENT kind

assert(typeof(bone0) == "RigBone")
assert(bone0.Pos == 10.5 and bone2.Pos == 30.5)
local function readSignedSubid(v)
    return v.sign1, v.s32
end
local tvMin = makeTableView(rig, -2147483648)
local tvNeg1 = makeTableView(rig, -1)
local tvPos = makeTableView(rig, 2147483647)
local s0, v0 = readSignedSubid(tblView)
local sMin, vMin = readSignedSubid(tvMin)
local sNeg1, vNeg1 = readSignedSubid(tvNeg1)
local sPos, vPos = readSignedSubid(tvPos)
assert(s0 == 0 and v0 == 0)
assert(sMin == -1 and vMin == -2147483648)
assert(sNeg1 == -1 and vNeg1 == -1)
assert(sPos == 0 and vPos == 2147483647)
assert(bone0 == bone0Dup and eqAny(bone0, bone0Dup) and rawequal(bone0, bone0Dup))
assert(bone0 ~= bone2 and not eqAny(bone0, bone2) and not rawequal(bone0, bone2))
assert(bone0 ~= rig and not eqAny(bone0, rig) and not rawequal(bone0, rig))
assert(bone0 ~= tblView and not eqAny(bone0, tblView))

assert(table.find({ bone0, rig, bone2 }, rig) == 2)
assert(table.find({ rig, bone2, bone0 }, bone0Dup) == 3)
assert(table.find({ rig, bone2 }, bone0) == nil)

-- 3. Strong table keys, collisions, resize, pairs/next, table.clone, and GC
local t = {}
t[rig] = "raw_rig"
t[bone0] = "bone0"
t[bone2] = "bone2"
t[tblView] = "tblview"
t[slice] = "slice"
for i = 1, 64 do
    t[makeBone(rig, i + 10)] = i
end
collectgarbage()
assert(t[rig] == "raw_rig" and t[bone0Dup] == "bone0" and t[bone2] == "bone2" and t[tblView] == "tblview" and t[slice] == "slice")
for i = 1, 64 do
    assert(t[makeBone(rig, i + 10)] == i)
end

local cloned = table.clone(t)
collectgarbage()
assert(cloned[rig] == "raw_rig" and cloned[bone0Dup] == "bone0" and cloned[slice] == "slice")
local count = 0
for k, v in pairs(cloned) do
    assert(cloned[k] == v)
    count += 1
end
assert(count == 69)

-- 4. Weak-key table collects fat handle when owner becomes unreachable
local wt = setmetatable({}, { __mode = "k" })
function populateWeak()
    local tmpBuf = buffer.create(8)
    local h1 = makeSlice(tmpBuf, 0, 4)
    local h2 = makeSlice(tmpBuf, 4, 4)
    wt[h1] = "alive_via_owner"
    return h2 -- keeps tmpBuf alive after populateWeak returns
end
function countWeak(): number
    local n = 0
    for _k, _v in pairs(wt) do
        n += 1
    end
    return n
end
local pinned = populateWeak()
collectgarbage()
assert(countWeak() == 1)
pinned = nil
collectgarbage()
assert(next(wt) == nil)
return 1
)";
    runNanTagScript(L, "=NaNTagFatHandlesGCAndViews", source, codegen, 2, true, false, false);
}

TEST_CASE("NaNTagInlineCmpAnyNoMtAndFastLud")
{
    LuauStatePtr state = makeTestState();
    lua_State* L = state.get();

    // Reserve fast udata slots: tags 2, 3 have NO_MT; tag 4 has __eq metatable; tags 10..22 fill remaining 13 fast slots;
    // overflow immutable tags 40 (NO_MT) and 41 (__eq metatable) fall back to LUA_NANTAG_USERDATA; tag 50 is mutable with __eq.
    constexpr int kNoMtA = 2;
    constexpr int kNoMtB = 3;
    constexpr int kWithEqTag = 4;
    constexpr int kExtraNoMt = 40;
    constexpr int kExtraWithEq = 41;
    constexpr int kMutWithEq = 50;

    lua_setuserdatatagimmutable(L, kNoMtA);
    lua_setuserdatatagcaps(L, kNoMtA, LUA_UDATA_CAP_NO_MT);
    lua_setuserdatatagimmutable(L, kNoMtB);
    lua_setuserdatatagcaps(L, kNoMtB, LUA_UDATA_CAP_NO_MT);
    lua_setuserdatatagimmutable(L, kWithEqTag);
    for (int t = 10; t < 23; t++)
        lua_setuserdatatagimmutable(L, t);
    lua_setuserdatatagimmutable(L, kExtraNoMt);
    lua_setuserdatatagcaps(L, kExtraNoMt, LUA_UDATA_CAP_NO_MT);
    lua_setuserdatatagimmutable(L, kExtraWithEq);

    REQUIRE(lua_getuserdatatagfastslot(L, kNoMtA) == 0);
    REQUIRE(lua_getuserdatatagfastslot(L, kNoMtB) == 1);
    REQUIRE(lua_getuserdatatagfastslot(L, kExtraNoMt) == -1);
    REQUIRE(lua_getuserdatatagfastslot(L, kExtraWithEq) == -1);

    // Shared __eq metatable comparing int32 payload for kWithEqTag, kExtraWithEq, kMutWithEq
    lua_newtable(L);
    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            int* a = static_cast<int*>(lua_touserdata(L, 1));
            int* b = static_cast<int*>(lua_touserdata(L, 2));
            lua_pushboolean(L, a && b && *a == *b);
            return 1;
        },
        "udEq"
    );
    lua_setfield(L, -2, "__eq");
    lua_pushvalue(L, -1);
    lua_setuserdatametatable(L, kWithEqTag);
    lua_pushvalue(L, -1);
    lua_setuserdatametatable(L, kExtraWithEq);
    lua_setuserdatametatable(L, kMutWithEq);

    // Fast inline 96-bit value types:
    // tag 1, tag 2: no metatable
    // tag 3: metatable without __eq initially (we expose it as _G.lud3mt to attach __eq dynamically after compile)
    // tag 4, tag 5: shared metatable with __eq comparing low 32 bits only
    lua_newtable(L);
    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            lua_pushstring(L, "lud3");
            return 1;
        },
        "lud3Str"
    );
    lua_setfield(L, -2, "__tostring");
    lua_pushvalue(L, -1);
    lua_setglobal(L, "lud3mt");
    lua_setlightuserdatametatable(L, 3);

    lua_newtable(L);
    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            int tagA = lua_lightuserdatatag(L, 1);
            int tagB = lua_lightuserdatatag(L, 2);
            const void* rawA = tagA >= 0 ? lua_tovaluetype(L, 1, tagA) : nullptr;
            const void* rawB = tagB >= 0 ? lua_tovaluetype(L, 2, tagB) : nullptr;
            uint32_t loA = 0;
            uint32_t loB = 0;
            if (rawA)
                memcpy(&loA, rawA, sizeof(loA));
            if (rawB)
                memcpy(&loB, rawB, sizeof(loB));
            lua_pushboolean(L, rawA && rawB && loA == loB);
            return 1;
        },
        "lud45Eq"
    );
    lua_setfield(L, -2, "__eq");
    lua_pushvalue(L, -1);
    lua_setlightuserdatametatable(L, 4);
    lua_setlightuserdatametatable(L, 5);

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            int tag = luaL_checkinteger(L, 1);
            int val = luaL_checkinteger(L, 2);
            bool withMt = lua_toboolean(L, 3) != 0;
            int* p = static_cast<int*>(withMt ? lua_newuserdatataggedwithmetatable(L, sizeof(int), tag) : lua_newuserdatatagged(L, sizeof(int), tag));
            *p = val;
            return 1;
        },
        "makeUd"
    );
    lua_setglobal(L, "makeUd");

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            int tag = luaL_checkinteger(L, 1);
            uint32_t words[3];
            words[0] = uint32_t(luaL_checkunsigned(L, 2));
            words[1] = 0u;
            words[2] = uint32_t(luaL_checkunsigned(L, 3));
            lua_pushvaluetype(L, words, sizeof(words), tag);
            return 1;
        },
        "makeLud96"
    );
    lua_setglobal(L, "makeLud96");

    const char* source = R"(
local function eqVal(a: any, b: any): boolean
    return a == b
end
local function neVal(a: any, b: any): boolean
    return a ~= b
end
local function eqBranch(a: any, b: any): number
    if a == b then
        return 1
    end
    return 0
end
local function neBranch(a: any, b: any): number
    if a ~= b then
        return 1
    end
    return 0
end
local function checkEq(a: any, b: any, expected: boolean)
    assert(eqVal(a, b) == expected)
    assert(neVal(a, b) == not expected)
    assert(eqBranch(a, b) == (expected and 1 or 0))
    assert(neBranch(a, b) == (expected and 0 or 1))
end

local uA1 = makeUd(2, 42, false)
local uA2 = makeUd(2, 42, false)
local uB1 = makeUd(3, 42, false)
local uEq1 = makeUd(4, 42, true)
local uEq2 = makeUd(4, 42, true)
local uExNoMt1 = makeUd(40, 42, false)
local uExNoMt2 = makeUd(40, 42, false)
local uExEq = makeUd(41, 42, true)
local uMutEq = makeUd(50, 42, true)

-- NO_MT same-tag: pointer identity (no __eq)
checkEq(uA1, uA1, true)
checkEq(uA1, uA2, false)
-- NO_MT cross-tag and NO_MT vs with-__eq (fast, extra, mutable, non-userdata)
checkEq(uA1, uB1, false)
checkEq(uA1, uEq1, false)
checkEq(uEq1, uA1, false)
checkEq(uA1, uMutEq, false)
checkEq(uMutEq, uA1, false)
checkEq(uA1, 42, false)
-- Overflow immutable NO_MT vs same/different/with-__eq
checkEq(uExNoMt1, uExNoMt1, true)
checkEq(uExNoMt1, uExNoMt2, false)
checkEq(uExNoMt1, uExEq, false)
checkEq(uExEq, uExNoMt1, false)
-- Non-NO_MT shared __eq still works across fast, extra, and mutable tags
checkEq(uEq1, uEq2, true)
checkEq(uEq1, uExEq, true)
checkEq(uExEq, uMutEq, true)

-- Metatable-free fastlud 96-bit equality (same tag & cross tag)
local l1a = makeLud96(1, 100, 200)
local l1b = makeLud96(1, 100, 200)
local l1diffHi = makeLud96(1, 100, 201)
local l1diffLo = makeLud96(1, 101, 200)
local l2a = makeLud96(2, 100, 200)
checkEq(l1a, l1b, true)
checkEq(l1a, l1diffHi, false)
checkEq(l1a, l1diffLo, false)
checkEq(l1a, l2a, false)
checkEq(l1a, uA1, false)

-- fastlud with metatable lacking __eq: probes tmcache then stays inline; later attaching __eq invalidates tmcache
local l3a = makeLud96(3, 55, 1)
local l3b = makeLud96(3, 55, 1)
local l3c = makeLud96(3, 55, 2)
for i = 1, 4 do
    checkEq(l3a, l3b, true)
    checkEq(l3a, l3c, false)
    checkEq(l3a, l1a, false)
end
lud3mt.__eq = function(x, y)
    return true
end
checkEq(l3a, l3c, true)

-- fastlud cross-tag shared metatable with __eq
local l4 = makeLud96(4, 777, 1)
local l5 = makeLud96(5, 777, 999)
local l5diff = makeLud96(5, 888, 1)
checkEq(l4, l5, true)
checkEq(l4, l5diff, false)
return 1
)";
    runNanTagScript(L, "=NaNTagInlineCmpAnyNoMtAndFastLud", source, codegen, 2, true, false, false);
}

#ifdef LUAU_ASSERTENABLED
static int nanTagAssertHitCount = 0;

struct ScopedNanTagAssertCatcher
{
    static int handler(const char*, const char*, int, const char*)
    {
        nanTagAssertHitCount++;
        return 0;
    }

    ScopedNanTagAssertCatcher()
    {
        nanTagAssertHitCount = 0;
        prev = Luau::assertHandler();
        Luau::assertHandler() = handler;
    }

    ~ScopedNanTagAssertCatcher()
    {
        Luau::assertHandler() = prev;
    }

    Luau::AssertHandler prev = nullptr;
};
#endif

TEST_CASE("NaNTagSharedCodeGenUserdataCrossVm")
{
    if (!Luau::CodeGen::isSupported())
        return;

    constexpr int kTagTest = 10;
    static const char* const kUdTypes[] = {"UdBox", nullptr};

    auto remapUdType = [](void*, const char* name, size_t len) -> uint8_t
    {
        if (len == 5 && memcmp(name, "UdBox", 5) == 0)
            return 0;
        return 0xff;
    };

    auto accessHook = [](Luau::CodeGen::IrBuilder& build, uint8_t type, const char* member, size_t memberLen, int ra, int rb, int pcpos, int) -> bool
    {
        using namespace Luau::CodeGen;
        if (type != LBC_TYPE_TAGGED_USERDATA_BASE)
            return false;
        if (memberLen == 5 && memcmp(member, "clone", 5) == 0)
        {
            IrOp ud = build.inst(IrCmd::LOAD_POINTER, build.vmReg(rb));
            build.inst(IrCmd::CHECK_USERDATA_TAG, ud, build.constInt(kTagTest), build.vmExit(pcpos));
            IrOp out = build.inst(IrCmd::NEW_USERDATA, build.constInt(8), build.constInt(kTagTest));
            IrOp val = build.inst(IrCmd::BUFFER_READF64, ud, build.constInt(0), build.constTag(LUA_TUSERDATA));
            build.inst(IrCmd::BUFFER_WRITEF64, out, build.constInt(0), val, build.constTag(LUA_TUSERDATA));
            build.inst(IrCmd::STORE_POINTER, build.vmReg(ra), out);
            build.inst(IrCmd::STORE_TAG, build.vmReg(ra), build.constTag(LUA_TUSERDATA));
            return true;
        }
        if (memberLen == 8 && memcmp(member, "cloneRev", 8) == 0)
        {
            IrOp ud = build.inst(IrCmd::LOAD_POINTER, build.vmReg(rb));
            build.inst(IrCmd::CHECK_USERDATA_TAG, ud, build.constInt(kTagTest), build.vmExit(pcpos));
            IrOp out = build.inst(IrCmd::NEW_USERDATA, build.constInt(8), build.constInt(kTagTest));
            IrOp val = build.inst(IrCmd::BUFFER_READF64, ud, build.constInt(0), build.constTag(LUA_TUSERDATA));
            build.inst(IrCmd::STORE_TAG, build.vmReg(ra), build.constTag(LUA_TUSERDATA));
            build.inst(IrCmd::BUFFER_WRITEF64, out, build.constInt(0), val, build.constTag(LUA_TUSERDATA));
            build.inst(IrCmd::STORE_POINTER, build.vmReg(ra), out);
            return true;
        }
        return false;
    };

    const char* src = R"(
local function run(a: UdBox, b: UdBox)
    local c = a.clone
    local d = a.cloneRev
    return c, d, (a == b)
end
return run(_G.u1, _G.u2)
)";

    Luau::CompileOptions copts;
    copts.optimizationLevel = 2;
    copts.typeInfoLevel = 1;
    copts.vectorPrecision = LUA_VECTOR_DOUBLE;
    copts.userdataTypes = kUdTypes;
    std::string bytecode = Luau::compile(src, copts);

    Luau::CodeGen::CompilationOptions nativeOptions{Luau::CodeGen::CodeGen_ColdFunctions};
    nativeOptions.hooks.userdataAccess = accessHook;
    nativeOptions.userdataTypes = kUdTypes;

    auto registerBoxMaker = [](lua_State* L)
    {
        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                double v = luaL_checknumber(L, 1);
                double* p = static_cast<double*>(lua_newuserdatatagged(L, sizeof(double), kTagTest));
                *p = v;
                return 1;
            },
            "makeUdBox"
        );
        lua_setglobal(L, "makeUdBox");
    };

    // Direction A: L1 has ext == nullptr & mutable tag 10; L2 has tag 10 in fast slot 1 with NO_MT
    {
        Luau::CodeGen::UniqueSharedCodeGenContext shared = Luau::CodeGen::createSharedCodeGenContext();
        LuauStatePtr state1 = makeTestState();
        LuauStatePtr state2 = makeTestState();
        lua_State* L1 = state1.get();
        lua_State* L2 = state2.get();
        Luau::CodeGen::create(L1, shared.get());
        Luau::CodeGen::create(L2, shared.get());
        Luau::CodeGen::setUserdataRemapper(L1, const_cast<char**>(kUdTypes), remapUdType);
        Luau::CodeGen::setUserdataRemapper(L2, const_cast<char**>(kUdTypes), remapUdType);
        registerBoxMaker(L1);
        registerBoxMaker(L2);

        lua_setuserdatatagimmutable(L2, 9);
        lua_setuserdatatagimmutable(L2, kTagTest);
        lua_setuserdatatagcaps(L2, kTagTest, LUA_UDATA_CAP_NO_MT);

        REQUIRE(L1->global->ext == nullptr);
        loadNanTagScript(L1, "=setupA1", "_G.u1 = makeUdBox(11) _G.u2 = makeUdBox(22)", /*enableCodegen=*/false);
        REQUIRE(lua_pcall(L1, 0, 0, 0) == 0);
        loadNanTagScript(L2, "=setupA2", "_G.u1 = makeUdBox(11) _G.u2 = makeUdBox(22)", /*enableCodegen=*/false);
        REQUIRE(lua_pcall(L2, 0, 0, 0) == 0);

        const Luau::CodeGen::ModuleId modId = {0x62};
        REQUIRE(luau_load(L1, "=SharedUdA", bytecode.data(), bytecode.size(), 0) == 0);
        Luau::CodeGen::CompilationStats s1 = {};
        REQUIRE(Luau::CodeGen::compile(modId, L1, -1, nativeOptions, &s1).result == Luau::CodeGen::CodeGenCompilationResult::Success);
        REQUIRE(s1.functionsCompiled > 0);
        REQUIRE(lua_pcall(L1, 0, 3, 0) == 0);
        const TValue* cloned1 = L1->top - 3;
        const TValue* clonedRev1 = L1->top - 2;
        CHECK(ttisuserdata(cloned1));
        CHECK(!ttisfastuserdata(cloned1));
        CHECK_EQ(uvalue(cloned1)->tag, uint8_t(kTagTest));
        CHECK(ttisuserdata(clonedRev1));
        CHECK(!ttisfastuserdata(clonedRev1));
        CHECK_EQ(uvalue(clonedRev1)->tag, uint8_t(kTagTest));
        double clonedVal1 = 0.0;
        double clonedRevVal1 = 0.0;
        memcpy(&clonedVal1, uvalue(cloned1)->data, sizeof(clonedVal1));
        memcpy(&clonedRevVal1, uvalue(clonedRev1)->data, sizeof(clonedRevVal1));
        CHECK_EQ(clonedVal1, 11.0);
        CHECK_EQ(clonedRevVal1, 11.0);
        CHECK_EQ(lua_toboolean(L1, -1), 0);
        lua_pop(L1, 3);

        REQUIRE(luau_load(L2, "=SharedUdA", bytecode.data(), bytecode.size(), 0) == 0);
        Luau::CodeGen::CompilationStats s2 = {};
        REQUIRE(Luau::CodeGen::compile(modId, L2, -1, nativeOptions, &s2).result == Luau::CodeGen::CodeGenCompilationResult::Success);
        CHECK_EQ(s2.functionsCompiled, 0u);
        CHECK_GT(s2.functionsBound, 0u);
        REQUIRE(lua_pcall(L2, 0, 3, 0) == 0);
        const TValue* cloned2 = L2->top - 3;
        const TValue* clonedRev2 = L2->top - 2;
        CHECK(ttisuserdata(cloned2));
        CHECK(ttisfastuserdata(cloned2));
        CHECK_EQ(int(cloned2->tt.bits - LUA_NANTAG_FAST_UDATA_BASE), 1);
        CHECK_EQ(udataextratag(cloned2), uint8_t(kTagTest));
        CHECK((udataextracaps(cloned2) & LUA_UDATA_CAP_NO_MT) != 0);
        CHECK(ttisuserdata(clonedRev2));
        CHECK(ttisfastuserdata(clonedRev2));
        CHECK_EQ(int(clonedRev2->tt.bits - LUA_NANTAG_FAST_UDATA_BASE), 1);
        CHECK_EQ(udataextratag(clonedRev2), uint8_t(kTagTest));
        CHECK((udataextracaps(clonedRev2) & LUA_UDATA_CAP_NO_MT) != 0);
        double clonedVal2 = 0.0;
        double clonedRevVal2 = 0.0;
        memcpy(&clonedVal2, uvalue(cloned2)->data, sizeof(clonedVal2));
        memcpy(&clonedRevVal2, uvalue(clonedRev2)->data, sizeof(clonedRevVal2));
        CHECK_EQ(clonedVal2, 11.0);
        CHECK_EQ(clonedRevVal2, 11.0);
        CHECK_EQ(lua_toboolean(L2, -1), 0);
        lua_pop(L2, 3);
    }

    // Direction B: L1 has tag 10 in fast slot 0 with NO_MT; L2 has tag 10 in fast slot 1 with __eq metatable
    {
        Luau::CodeGen::UniqueSharedCodeGenContext shared = Luau::CodeGen::createSharedCodeGenContext();
        LuauStatePtr state1 = makeTestState();
        LuauStatePtr state2 = makeTestState();
        lua_State* L1 = state1.get();
        lua_State* L2 = state2.get();
        Luau::CodeGen::create(L1, shared.get());
        Luau::CodeGen::create(L2, shared.get());
        Luau::CodeGen::setUserdataRemapper(L1, const_cast<char**>(kUdTypes), remapUdType);
        Luau::CodeGen::setUserdataRemapper(L2, const_cast<char**>(kUdTypes), remapUdType);
        registerBoxMaker(L1);
        registerBoxMaker(L2);

        lua_setuserdatatagimmutable(L1, kTagTest);
        lua_setuserdatatagcaps(L1, kTagTest, LUA_UDATA_CAP_NO_MT);

        lua_setuserdatatagimmutable(L2, 9);
        lua_setuserdatatagimmutable(L2, kTagTest);

        loadNanTagScript(L1, "=setupB1", "_G.u1 = makeUdBox(10) _G.u2 = makeUdBox(20)", /*enableCodegen=*/false);
        REQUIRE(lua_pcall(L1, 0, 0, 0) == 0);

        lua_newtable(L2);
        lua_pushcfunction(
            L2,
            [](lua_State* L) -> int
            {
                lua_pushboolean(L, 1);
                return 1;
            },
            "eqTrue"
        );
        lua_setfield(L2, -2, "__eq");
        lua_setuserdatametatable(L2, kTagTest);

        auto* p1 = static_cast<double*>(lua_newuserdatataggedwithmetatable(L2, sizeof(double), kTagTest));
        *p1 = 10.0;
        lua_setglobal(L2, "u1");
        auto* p2 = static_cast<double*>(lua_newuserdatataggedwithmetatable(L2, sizeof(double), kTagTest));
        *p2 = 20.0;
        lua_setglobal(L2, "u2");

        const Luau::CodeGen::ModuleId modId = {0x63};
        REQUIRE(luau_load(L1, "=SharedUdB", bytecode.data(), bytecode.size(), 0) == 0);
        Luau::CodeGen::CompilationStats s1 = {};
        REQUIRE(Luau::CodeGen::compile(modId, L1, -1, nativeOptions, &s1).result == Luau::CodeGen::CodeGenCompilationResult::Success);
        REQUIRE(s1.functionsCompiled > 0);
        REQUIRE(lua_pcall(L1, 0, 3, 0) == 0);
        CHECK(ttisfastuserdata(L1->top - 3));
        CHECK_EQ(int((L1->top - 3)->tt.bits - LUA_NANTAG_FAST_UDATA_BASE), 0);
        CHECK(ttisfastuserdata(L1->top - 2));
        CHECK_EQ(int((L1->top - 2)->tt.bits - LUA_NANTAG_FAST_UDATA_BASE), 0);
        CHECK_EQ(lua_toboolean(L1, -1), 0);
        lua_pop(L1, 3);

        REQUIRE(luau_load(L2, "=SharedUdB", bytecode.data(), bytecode.size(), 0) == 0);
        Luau::CodeGen::CompilationStats s2 = {};
        REQUIRE(Luau::CodeGen::compile(modId, L2, -1, nativeOptions, &s2).result == Luau::CodeGen::CodeGenCompilationResult::Success);
        CHECK_EQ(s2.functionsCompiled, 0u);
        CHECK_GT(s2.functionsBound, 0u);
        REQUIRE(lua_pcall(L2, 0, 3, 0) == 0);
        const TValue* cloned2 = L2->top - 3;
        const TValue* clonedRev2 = L2->top - 2;
        CHECK(ttisfastuserdata(cloned2));
        CHECK_EQ(int(cloned2->tt.bits - LUA_NANTAG_FAST_UDATA_BASE), 1);
        CHECK_EQ(udataextratag(cloned2), uint8_t(kTagTest));
        CHECK(ttisfastuserdata(clonedRev2));
        CHECK_EQ(int(clonedRev2->tt.bits - LUA_NANTAG_FAST_UDATA_BASE), 1);
        CHECK_EQ(udataextratag(clonedRev2), uint8_t(kTagTest));
        // L2's __eq metamethod returned true despite L1 having compiled with NO_MT
        CHECK_EQ(lua_toboolean(L2, -1), 1);
        lua_pop(L2, 3);
    }
}

TEST_CASE("NaNTagUserdataPostCompileAndNoMtGuards")
{
    LuauStatePtr state = makeTestState();
    lua_State* L = state.get();

    // 1. Mutual exclusion between NO_MT capability and udatamt
    lua_setuserdatatagimmutable(L, 15);
    lua_setuserdatatagcaps(L, 15, LUA_UDATA_CAP_NO_MT);
    lua_newtable(L);
#ifdef LUAU_ASSERTENABLED
    {
        ScopedNanTagAssertCatcher catcher;
        lua_setuserdatametatable(L, 15);
        CHECK(nanTagAssertHitCount == 1);
    }
#else
    lua_setuserdatametatable(L, 15);
#endif
    CHECK(L->global->udatamt[15] == nullptr);
    CHECK_EQ(lua_gettop(L), 0);

    lua_newtable(L);
    lua_setuserdatametatable(L, 16);
    lua_setuserdatatagimmutable(L, 16);
#ifdef LUAU_ASSERTENABLED
    {
        ScopedNanTagAssertCatcher catcher;
        lua_setuserdatatagcaps(L, 16, LUA_UDATA_CAP_NO_MT);
        CHECK(nanTagAssertHitCount == 1);
    }
#else
    lua_setuserdatatagcaps(L, 16, LUA_UDATA_CAP_NO_MT);
#endif
    CHECK((L->global->ext->udatacaps[16] & LUA_UDATA_CAP_NO_MT) == 0);

    // 2. Native NEW_USERDATA baking locks post-compile tag immutability and caps changes
    if (!Luau::CodeGen::isSupported())
        return;

    Luau::CodeGen::create(L);
    static const char* const kUdTypes[] = {"BakeMut", "BakeImm", nullptr};
    auto remapUdType = [](void*, const char* name, size_t len) -> uint8_t
    {
        if (len == 7 && memcmp(name, "BakeMut", 7) == 0)
            return 0;
        if (len == 7 && memcmp(name, "BakeImm", 7) == 0)
            return 1;
        return 0xff;
    };
    Luau::CodeGen::setUserdataRemapper(L, const_cast<char**>(kUdTypes), remapUdType);

    lua_setuserdatatagimmutable(L, 22);
    lua_setuserdatatagimmutable(L, 23);

    auto bakeHook = [](Luau::CodeGen::IrBuilder& build, uint8_t type, const char* member, size_t memberLen, int ra, int, int pcpos, int) -> bool
    {
        using namespace Luau::CodeGen;
        if (memberLen != 4 || memcmp(member, "make", 4) != 0)
            return false;
        int targetTag = (type == LBC_TYPE_TAGGED_USERDATA_BASE) ? 20 : 22;
        IrOp out = build.inst(IrCmd::NEW_USERDATA, build.constInt(8), build.constInt(targetTag));
        build.inst(IrCmd::STORE_POINTER, build.vmReg(ra), out);
        build.inst(IrCmd::STORE_TAG, build.vmReg(ra), build.constTag(LUA_TUSERDATA));
        (void)pcpos;
        return true;
    };

    const char* bakeSrc = R"(
local function f(a: BakeMut, b: BakeImm)
    return a.make, b.make
end
return f
)";
    Luau::CompileOptions copts;
    copts.optimizationLevel = 2;
    copts.typeInfoLevel = 1;
    copts.userdataTypes = kUdTypes;
    std::string bytecode = Luau::compile(bakeSrc, copts);

    REQUIRE(luau_load(L, "=BakeTags", bytecode.data(), bytecode.size(), 0) == 0);
    Luau::CodeGen::CompilationOptions nativeOptions{Luau::CodeGen::CodeGen_ColdFunctions};
    nativeOptions.hooks.userdataAccess = bakeHook;
    nativeOptions.userdataTypes = kUdTypes;
    REQUIRE(Luau::CodeGen::compile(L, -1, nativeOptions).result == Luau::CodeGen::CodeGenCompilationResult::Success);
    lua_pop(L, 1);

    // Baked mutable tag 20 cannot become immutable post-compile (asserts in Debug, ignored in Release)
#ifdef LUAU_ASSERTENABLED
    {
        ScopedNanTagAssertCatcher catcher;
        lua_setuserdatatagimmutable(L, 20);
        CHECK(nanTagAssertHitCount == 1);
    }
#else
    lua_setuserdatatagimmutable(L, 20);
#endif
    CHECK(L->global->ext->udataimmutable[20] == 0);

    // Baked immutable tag 22 permits identical caps, rejects cap changes
#ifdef LUAU_ASSERTENABLED
    {
        ScopedNanTagAssertCatcher catcher;
        lua_setuserdatatagcaps(L, 22, 0);
        CHECK(nanTagAssertHitCount == 0);
        lua_setuserdatatagcaps(L, 22, LUA_UDATA_CAP_NO_MT);
        CHECK(nanTagAssertHitCount == 1);
    }
#else
    lua_setuserdatatagcaps(L, 22, 0);
    lua_setuserdatatagcaps(L, 22, LUA_UDATA_CAP_NO_MT);
#endif
    CHECK(L->global->ext->udatacaps[22] == 0);

    // Unbaked immutable tag 23 remains configurable
#ifdef LUAU_ASSERTENABLED
    {
        ScopedNanTagAssertCatcher catcher;
        lua_setuserdatatagcaps(L, 23, LUA_UDATA_CAP_NO_MT);
        CHECK(nanTagAssertHitCount == 0);
    }
#else
    lua_setuserdatatagcaps(L, 23, LUA_UDATA_CAP_NO_MT);
#endif
    CHECK((L->global->ext->udatacaps[23] & LUA_UDATA_CAP_NO_MT) != 0);
}

TEST_CASE("NaNTagInlineValueTypeTableFindEq")
{
    static constexpr int kEqTag = 9;
    static constexpr int kRawTag = 10;

    auto runCase = [&](bool enableCodegen)
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();

        lua_newtable(L);
        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                const uint32_t* a = static_cast<const uint32_t*>(lua_tovaluetype(L, 1, kEqTag));
                const uint32_t* b = static_cast<const uint32_t*>(lua_tovaluetype(L, 2, kEqTag));
                lua_pushboolean(L, a && b && a[0] == b[0]);
                return 1;
            },
            "val96_eq"
        );
        lua_setfield(L, -2, "__eq");
        lua_setlightuserdatametatable(L, kEqTag);

        auto registerFactory = [&](const char* name, int tag)
        {
            lua_CFunction factory = [](lua_State* L) -> int
            {
                uint32_t words[3] = {
                    uint32_t(luaL_checkunsigned(L, 1)),
                    uint32_t(luaL_checkunsigned(L, 2)),
                    0u,
                };
                int t = lua_tointeger(L, lua_upvalueindex(1));
                lua_pushvaluetype(L, words, sizeof(words), t);
                return 1;
            };
            lua_pushinteger(L, tag);
            lua_pushcclosure(L, factory, name, 1);
            lua_setglobal(L, name);
        };
        registerFactory("makeValEq", kEqTag);
        registerFactory("makeValRaw", kRawTag);

        const char* source = R"(
local arr = { makeValEq(1, 100), makeValEq(2, 200), makeValEq(3, 300) }
assert(table.find(arr, makeValEq(2, 999)) == 2)
assert(table.find(arr, makeValEq(2, 999), 3) == nil)
assert(table.find(arr, makeValEq(99, 200)) == nil)

local function findIn(t, v, init)
    return table.find(t, v, init)
end
assert(findIn(arr, makeValEq(2, 999)) == 2)
assert(findIn(arr, makeValEq(2, 999), 3) == nil)

local rawArr = { makeValRaw(1, 100), makeValRaw(2, 200) }
assert(table.find(rawArr, makeValRaw(2, 200)) == 2)
assert(table.find(rawArr, makeValRaw(2, 999)) == nil)
return 1
)";
        runNanTagScript(L, "=TableFindEq", source, enableCodegen);
    };

    runCase(false);
    if (Luau::CodeGen::isSupported())
        runCase(true);
}

TEST_CASE("NaNTagFatHandleDoesNotBypassRealUdataCheck")
{
    // Part 1: Direct IR ConstProp verification (CHECK_FATHANDLE_KIND must NOT satisfy LUA_TUSERDATA or CHECK_FAST_UDATA_TAG)
    {
        using namespace Luau::CodeGen;

        HostIrHooks hooks;
        IrBuilder build(hooks, {});
        IrOp block = build.block(IrBlockKind::Internal);
        build.beginBlock(block);
        build.inst(IrCmd::CHECK_FATHANDLE_KIND, build.vmReg(0), build.constInt(0), build.vmExit(1));
        IrOp redundant = build.inst(IrCmd::CHECK_FATHANDLE_KIND, build.vmReg(0), build.constInt(0), build.vmExit(2));
        IrOp tag0 = build.inst(IrCmd::LOAD_TAG, build.vmReg(0));
        IrOp checkReal = build.inst(IrCmd::CHECK_TAG, tag0, build.constTag(LUA_TUSERDATA), build.vmExit(3));
        build.inst(IrCmd::RETURN, build.vmReg(0), build.constInt(0));

        updateUseCounts(build.function);
        computeCfgInfo(build.function);
        constPropInBlockChains(build);

        if (FFlag::DebugLuauAbortingChecks)
        {
            bool isUndef = OP_C(build.function.instOp(redundant)).kind == IrOpKind::Undef;
            CHECK(isUndef);
        }
        else
            CHECK(build.function.instOp(redundant).cmd == IrCmd::NOP);

        CHECK(build.function.instOp(checkReal).cmd == IrCmd::JUMP);
        CHECK(OP_A(build.function.instOp(checkReal)) == build.vmExit(3));

        IrBuilder build2(hooks, {});
        IrOp block2 = build2.block(IrBlockKind::Internal);
        build2.beginBlock(block2);
        build2.inst(IrCmd::CHECK_FATHANDLE_KIND, build2.vmReg(0), build2.constInt(0), build2.vmExit(1));
        IrOp checkFastUd = build2.inst(IrCmd::CHECK_FAST_UDATA_TAG, build2.vmReg(0), build2.constInt(0), build2.vmExit(4));
        build2.inst(IrCmd::RETURN, build2.vmReg(0), build2.constInt(0));

        updateUseCounts(build2.function);
        computeCfgInfo(build2.function);
        constPropInBlockChains(build2);

        CHECK(build2.function.instOp(checkFastUd).cmd == IrCmd::JUMP);
        CHECK(OP_A(build2.function.instOp(checkFastUd)) == build2.vmExit(4));
    }

    // Part 2: End-to-end native execution of fat handle vs typed real userdata
    if (!Luau::CodeGen::isSupported())
        return;

    static constexpr int kFatKind = 0;
    static constexpr int kRealUdataTag = 24;

    LuauStatePtr state = makeTestState();
    lua_State* L = state.get();
    Luau::CodeGen::create(L);

    // Fat handle kind 0 with inline subid fields ("idx", "flags") and __index returning 777 for "hostField"
    lua_setfathandlename(L, kFatKind, "FatSlice");
    lua_registerfathandlesubidfield(L, kFatKind, "idx", 0, 16, 0);
    lua_registerfathandlesubidfield(L, kFatKind, "flags", 16, 16, 0);
    lua_newtable(L);
    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            const char* k = lua_tostring(L, 2);
            if (k && strcmp(k, "hostField") == 0)
                lua_pushinteger(L, 777);
            else
                lua_pushnil(L);
            return 1;
        },
        "fh_index"
    );
    lua_setfield(L, -2, "__index");
    lua_setfathandlemetatable(L, kFatKind);

    // Real heap userdata "RealBox" (tag 24): fallback returns 10/20/555, native userdataAccess hook returns 999
    static const char* const kUdTypes[] = {"RealBox", nullptr};
    auto remapUdType = [](void*, const char* name, size_t len) -> uint8_t
    {
        if (len == 7 && memcmp(name, "RealBox", 7) == 0)
            return 0;
        return 0xff;
    };
    Luau::CodeGen::setUserdataRemapper(L, const_cast<char**>(kUdTypes), remapUdType);

    lua_newtable(L);
    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            const char* k = lua_tostring(L, 2);
            if (k && strcmp(k, "idx") == 0)
                lua_pushinteger(L, 10);
            else if (k && strcmp(k, "flags") == 0)
                lua_pushinteger(L, 20);
            else if (k && strcmp(k, "hostField") == 0)
                lua_pushinteger(L, 555);
            else
                lua_pushnil(L);
            return 1;
        },
        "rb_index"
    );
    lua_setfield(L, -2, "__index");
    lua_setuserdatametatable(L, kRealUdataTag);

    auto hostAccessHook = [](Luau::CodeGen::IrBuilder& build, uint8_t type, const char* member, size_t memberLen, int ra, int, int, int) -> bool
    {
        using namespace Luau::CodeGen;
        if (type != LBC_TYPE_TAGGED_USERDATA_BASE || memberLen != 9 || memcmp(member, "hostField", 9) != 0)
            return false;
        build.inst(IrCmd::STORE_DOUBLE, build.vmReg(ra), build.constDouble(999.0));
        build.inst(IrCmd::STORE_TAG, build.vmReg(ra), build.constTag(LUA_TNUMBER));
        return true;
    };

    lua_newbuffer(L, 16);
    lua_pushfathandle(L, -1, (3u << 16) | 42u, kFatKind);
    lua_setglobal(L, "fh");
    lua_pop(L, 1);

    lua_newuserdatataggedwithmetatable(L, 8, kRealUdataTag);
    lua_setglobal(L, "rb");

    const char* source = R"(
local function readLinearized(x: any, t: any)
    local a = x.idx
    local p = t.k1
    local q = t.k2
    local y: RealBox = x
    local d = y.hostField
    return a, p + q, d, type(x)
end

local function readDirect(x: any)
    local a = x.idx
    local y: RealBox = x
    local d = y.hostField
    return a, d
end

return readLinearized, readDirect
)";
    Luau::CompileOptions copts;
    copts.optimizationLevel = 2;
    copts.typeInfoLevel = 1;
    copts.userdataTypes = kUdTypes;
    std::string bytecode = Luau::compile(source, copts);

    REQUIRE(luau_load(L, "=FatHandleGuard", bytecode.data(), bytecode.size(), 0) == 0);
    Luau::CodeGen::CompilationOptions nativeOptions{Luau::CodeGen::CodeGen_ColdFunctions};
    nativeOptions.hooks.userdataAccess = hostAccessHook;
    nativeOptions.userdataTypes = kUdTypes;
    Luau::CodeGen::CompilationResult compileResult = Luau::CodeGen::compile(L, -1, nativeOptions);
    REQUIRE(compileResult.result == Luau::CodeGen::CodeGenCompilationResult::Success);
    REQUIRE(!compileResult.hasErrors());
    REQUIRE(lua_pcall(L, 0, 2, 0) == 0);

    auto pushTbl = [&]()
    {
        lua_newtable(L);
        lua_pushinteger(L, 1);
        lua_setfield(L, -2, "k1");
        lua_pushinteger(L, 2);
        lua_setfield(L, -2, "k2");
    };

    // readLinearized at -2, readDirect at -1
    lua_pushvalue(L, -2);
    lua_getglobal(L, "fh");
    pushTbl();
    REQUIRE(lua_pcall(L, 2, 4, 0) == 0);
    CHECK_EQ(lua_tointeger(L, -4), 42);
    CHECK_EQ(lua_tointeger(L, -3), 3);
    CHECK_EQ(lua_tointeger(L, -2), 777);
    CHECK(std::string(lua_tostring(L, -1)) == "userdata");
    lua_pop(L, 4);

    lua_pushvalue(L, -1);
    lua_getglobal(L, "fh");
    REQUIRE(lua_pcall(L, 1, 2, 0) == 0);
    CHECK_EQ(lua_tointeger(L, -2), 42);
    CHECK_EQ(lua_tointeger(L, -1), 777);
    lua_pop(L, 2);

    lua_pushvalue(L, -2);
    lua_getglobal(L, "rb");
    pushTbl();
    REQUIRE(lua_pcall(L, 2, 4, 0) == 0);
    CHECK_EQ(lua_tointeger(L, -4), 10);
    CHECK_EQ(lua_tointeger(L, -3), 3);
    CHECK_EQ(lua_tointeger(L, -2), 999);
    CHECK(std::string(lua_tostring(L, -1)) == "userdata");
    lua_pop(L, 4);

    lua_pushvalue(L, -1);
    lua_getglobal(L, "rb");
    REQUIRE(lua_pcall(L, 1, 2, 0) == 0);
    CHECK_EQ(lua_tointeger(L, -2), 10);
    CHECK_EQ(lua_tointeger(L, -1), 999);
    lua_pop(L, 2);

    lua_pop(L, 2);
    CHECK_EQ(lua_gettop(L), 0);
}

TEST_CASE("NaNTagLargeImmutableUserdataKeys")
{
    LuauStatePtr state = makeTestState();
    lua_State* L = state.get();
    registerVectorHelpers(L);

    static constexpr int kFastTag = 11;
    static constexpr int kExtraTag = 60;
    lua_setuserdatatagimmutable(L, kFastTag);
    lua_setuserdatatagcaps(L, kFastTag, LUA_UDATA_CAP_NO_MT);

    // Exhaust the 16 fast userdata slots so kExtraTag falls back to standard LUA_NANTAG_USERDATA
    for (int t = 40; t < 56; ++t)
        lua_setuserdatatagimmutable(L, t);
    lua_setuserdatatagimmutable(L, kExtraTag);
    lua_setuserdatatagcaps(L, kExtraTag, LUA_UDATA_CAP_NO_MT);

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            int tag = luaL_checkinteger(L, 1);
            int seed = luaL_checkinteger(L, 2);
            void* mem = lua_newuserdatatagged(L, 40960, tag);
            std::memset(mem, seed, 40960);
            return 1;
        },
        "makeLargeUdata"
    );
    lua_setglobal(L, "makeLargeUdata");

    const char* src = R"(
local uFast = makeLargeUdata(11, 1)
local uExtra = makeLargeUdata(60, 2)
local t = { [uFast] = "fast", [uExtra] = "extra" }
for i = 1, 24 do
    t["k" .. i] = i
end
assert(t[uFast] == "fast" and t[uExtra] == "extra")
collectgarbage()
assert(t[uFast] == "fast" and t[uExtra] == "extra")
local seen = {}
for k, v in pairs(t) do
    seen[k] = v
end
assert(seen[uFast] == "fast" and seen[uExtra] == "extra")
local c = table.clone(t)
assert(c[uFast] == "fast" and c[uExtra] == "extra")
collectgarbage()
return 1
)";
    runNanTagScript(L, "=LargeImmUdataKeys", src, /*enableCodegen=*/false);

    for (int tag : {kFastTag, kExtraTag})
    {
        lua_newuserdatatagged(L, 40960, tag);
        LuaNode node = {};
        setnodekey(L, &node, L->top - 1);
        CHECK(!ttisfathandle(&node.key));
        lua_pop(L, 1);
    }

    luaC_validate(L);
}

TEST_CASE("NaNTagFatHandleDeadKeyNextAndBarrier")
{
    LuauStatePtr state = makeTestState();
    lua_State* L = state.get();
    registerVectorHelpers(L);

    static constexpr int kFatKind = 2;
    lua_setfathandlename(L, kFatKind, "FatDeadKey");
    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            luaL_checktype(L, 1, LUA_TTABLE);
            uint32_t subid = uint32_t(luaL_checkunsigned(L, 2));
            lua_pushfathandle(L, 1, subid, kFatKind);
            return 1;
        },
        "makeFat"
    );
    lua_setglobal(L, "makeFat");

    const char* src = R"(
local owner = { tag = "owner" }
local fh1 = makeFat(owner, 1)
local fh2 = makeFat(owner, 2)
local fhWrong = makeFat(owner, 99)

local t = { [fh1] = "v1", [fh2] = "v2", [owner] = "raw" }
t[fh1] = nil
collectgarbage()

local kclone = table.clone(t)
t[owner] = "raw2"

local seen = {}
local okDead, dk, dv = pcall(next, t, fh1)
assert(okDead)
if dk ~= nil then
    assert((dk == fh2 and dv == "v2") or (dk == owner and dv == "raw2"))
end
for k, v in next, t do
    seen[k] = v
end
assert(seen[fh2] == "v2" and seen[owner] == "raw2" and seen[fh1] == nil)
local okWrong = pcall(next, t, fhWrong)
assert(not okWrong)

t = nil
collectgarbage()
local seenClone = {}
local okCloneDead, ck, cv = pcall(next, kclone, fh1)
assert(okCloneDead)
if ck ~= nil then
    assert((ck == fh2 and cv == "v2") or (ck == owner and cv == "raw"))
end
for k, v in next, kclone do
    seenClone[k] = v
end
assert(seenClone[fh2] == "v2" and seenClone[owner] == "raw" and seenClone[fh1] == nil)
local okCloneWrong = pcall(next, kclone, fhWrong)
assert(not okCloneWrong)

local t2 = { [fh1] = "only" }
t2[fh1] = nil
collectgarbage()
local okOnly, kOnly = pcall(next, t2, fh1)
assert(okOnly and kOnly == nil)
assert(not pcall(next, t2, fh2) and not pcall(next, t2, owner))

-- Resize a black weak-key table holding fat handles during incremental GC
local wk = setmetatable({}, { __mode = "k" })
local hold = makeFat(owner, 50)
wk[hold] = 1
for i = 1, 20 do
    wk[makeFat({ id = i }, 100 + i)] = i
    if i % 3 == 0 then
        gcstep()
    end
end
collectgarbage()
assert(wk[hold] == 1)
return 1
)";
    runNanTagScript(L, "=FatHandleDeadKey", src, /*enableCodegen=*/false);
    luaC_validate(L);
}

TEST_CASE("NaNTagSpecialKeyHashLookupAndValidation")
{
    LuauStatePtr state = makeTestState();
    lua_State* L = state.get();
    registerVectorHelpers(L);

    static constexpr int kLudTag = 5;
    static constexpr int kFatKind = 3;
    lua_setfathandlename(L, kFatKind, "SpecialKeyFat");

    lua_CFunction makeLud96Fn = [](lua_State* L) -> int
    {
        uint32_t words[3] = {
            uint32_t(luaL_checkunsigned(L, 1)),
            uint32_t(luaL_checkunsigned(L, 2)),
            uint32_t(luaL_checkunsigned(L, 3)),
        };
        lua_pushvaluetype(L, words, sizeof(words), kLudTag);
        return 1;
    };
    lua_pushcfunction(L, makeLud96Fn, "makeLud96");
    lua_setglobal(L, "makeLud96");

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            luaL_checktype(L, 1, LUA_TTABLE);
            uint32_t subid = uint32_t(luaL_checkunsigned(L, 2));
            lua_pushfathandle(L, 1, subid, kFatKind);
            return 1;
        },
        "makeFat"
    );
    lua_setglobal(L, "makeFat");

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            luaC_validate(L);
            return 0;
        },
        "validateHeap"
    );
    lua_setglobal(L, "validateHeap");

    const char* src = R"(
local owner = {}
local plain = { a = 1, b = 2, c = 3, d = 4 }
-- Lookups for vector, 96-bit value type, and fat handle on plain table must miss cleanly
assert(plain[vector.create(1, 2, 3)] == nil)
assert(plain[makeLud96(1, 2, 3)] == nil)
assert(plain[makeFat(owner, 42)] == nil)
validateHeap()

-- Mixed collision-heavy table exercising full-TValue keys, displacement, resize, clone, clear, and weak shrinking
local mixed = setmetatable({}, { __mode = "ks" })
local luds, fats, vecs = {}, {}, {}
for i = 1, 96 do
    local lk = makeLud96(i, i * 3 + 1, 0x1000 + (i % 5))
    local fk = makeFat(owner, i)
    local vk = vector.create(i, -i, i * 0.5)
    luds[i], fats[i], vecs[i] = lk, fk, vk
    mixed[lk] = i
    mixed[fk] = i + 1000
    mixed[vk] = i + 2000
    mixed["s" .. i] = i + 3000
end
validateHeap()

for i = 1, 96 do
    assert(mixed[luds[i]] == i)
    assert(mixed[fats[i]] == i + 1000)
    assert(mixed[vecs[i]] == i + 2000)
    assert(mixed["s" .. i] == i + 3000)
    assert(mixed[makeLud96(i, i * 3 + 1, 0x2000)] == nil)
    assert(mixed[makeFat(owner, i + 500)] == nil)
end

-- Delete half of each key kind, run GC to create dead fat-handle keys, clone, validate, and iterate with next()
for i = 1, 48 do
    mixed[luds[i]] = nil
    mixed[fats[i]] = nil
    mixed[vecs[i]] = nil
end
collectgarbage()
validateHeap()

local cloned = table.clone(mixed)
validateHeap()
for i = 1, 48 do
    assert(mixed[luds[i]] == nil and mixed[fats[i]] == nil and mixed[vecs[i]] == nil)
    assert(cloned[luds[i]] == nil and cloned[fats[i]] == nil and cloned[vecs[i]] == nil)
    assert(pcall(next, cloned, fats[i]))
end
for i = 49, 96 do
    assert(cloned[luds[i]] == i)
    assert(cloned[fats[i]] == i + 1000)
    assert(cloned[vecs[i]] == i + 2000)
end

-- Drop all special keys and trigger resize cleanly
for i = 49, 96 do
    cloned[luds[i]] = nil
    cloned[fats[i]] = nil
    cloned[vecs[i]] = nil
end
collectgarbage()
for i = 1, 200 do
    cloned["k" .. i] = i
end
validateHeap()

-- table.clear resets hash storage cleanly and allows immediate re-insertion
table.clear(mixed)
validateHeap()
mixed[fats[1]] = 777
assert(mixed[fats[1]] == 777)
validateHeap()
return 1
)";
    runNanTagScript(L, "=SpecialKeyHashValidate", src, /*enableCodegen=*/false);
    luaC_validate(L);
}

TEST_CASE("NaNTagHostApiReleaseGuardsAndLudVectorTm")
{
    LuauStatePtr state = makeTestState();
    lua_State* L = state.get();

    auto expectAssert = [](int expectedHits, auto&& fn)
    {
#ifdef LUAU_ASSERTENABLED
        ScopedNanTagAssertCatcher catcher;
        fn();
        CHECK_EQ(nanTagAssertHitCount, expectedHits);
#else
        (void)expectedHits;
        fn();
#endif
    };

    lua_pushnumber(L, 42);
    auto dummyDirectField = [](void*, void*) {};
    auto dummyFatHandleField = [](void*, uint32_t, void*) {};
    uint32_t dummyVal = 0x12345678u;

    expectAssert(
        1,
        [&]()
        {
            CHECK(lua_tovaluetype(L, 1, -1) == nullptr);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            CHECK(lua_tovaluetype(L, 1, LUA_LUTAG_FAST_LIMIT) == nullptr);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            CHECK_EQ(lua_tofathandle(L, 1, LUA_FATHANDLE_KIND_LIMIT, nullptr), 0);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            CHECK(lua_tofathandlebuffer(L, 1, LUA_FATHANDLE_KIND_LIMIT, nullptr, nullptr) == nullptr);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            CHECK(lua_tofathandleuserdata(L, 1, LUA_FATHANDLE_KIND_LIMIT, nullptr, nullptr) == nullptr);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            CHECK_EQ(lua_getuserdatatagfastslot(L, LUA_UTAG_LIMIT), -1);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            CHECK(lua_getfathandlename(L, LUA_FATHANDLE_KIND_LIMIT) == nullptr);
        }
    );

    expectAssert(
        1,
        [&]()
        {
            lua_getlightuserdatametatable(L, LUA_LUTAG_FAST_LIMIT);
            CHECK(lua_isnil(L, -1));
            lua_pop(L, 1);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            lua_getfathandlemetatable(L, LUA_FATHANDLE_KIND_LIMIT);
            CHECK(lua_isnil(L, -1));
            lua_pop(L, 1);
        }
    );

    expectAssert(
        1,
        [&]()
        {
            lua_pushvaluetype(L, &dummyVal, sizeof(dummyVal), LUA_LUTAG_FAST_LIMIT);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            lua_pushvaluetype(L, &dummyVal, 16, 0);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            lua_pushvaluetype(L, nullptr, sizeof(dummyVal), 0);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            lua_pushfathandle(L, 1, 1, 0);
        }
    );
    expectAssert(
        2,
        [&]()
        {
            lua_pushfathandle(L, 1, 1, LUA_FATHANDLE_KIND_LIMIT);
        }
    );
    CHECK_EQ(lua_gettop(L), 6);
    for (int i = 2; i <= 6; ++i)
        CHECK(lua_isnil(L, i));
    lua_settop(L, 1);

    void* badPtr = reinterpret_cast<void*>(std::uintptr_t(0xdeadbeef));
    for (int badTag : {-1, LUA_LUTAG_LIMIT})
    {
        int baseTop = lua_gettop(L);
        expectAssert(
            1,
            [&]()
            {
                lua_pushlightuserdatatagged(L, badPtr, badTag);
            }
        );
        CHECK_EQ(lua_gettop(L), baseTop + 1);
        CHECK(lua_isnil(L, -1));
        lua_pop(L, 1);

        lua_newtable(L);
        lua_pushinteger(L, 123);
        expectAssert(
            1,
            [&]()
            {
                lua_rawsetptagged(L, -2, badPtr, badTag);
            }
        );
        CHECK_EQ(lua_gettop(L), baseTop + 1);
        lua_pushnil(L);
        CHECK_EQ(lua_next(L, -2), 0);

        expectAssert(
            1,
            [&]()
            {
                int ty = lua_rawgetptagged(L, -1, badPtr, badTag);
                CHECK_EQ(ty, LUA_TNIL);
            }
        );
        CHECK_EQ(lua_gettop(L), baseTop + 2);
        CHECK(lua_isnil(L, -1));
        lua_pop(L, 2);
        CHECK_EQ(lua_gettop(L), baseTop);
    }

    expectAssert(
        1,
        [&]()
        {
            lua_newtable(L);
            lua_setlightuserdatametatable(L, LUA_LUTAG_FAST_LIMIT);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            lua_newtable(L);
            lua_setfathandlemetatable(L, LUA_FATHANDLE_KIND_LIMIT);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            lua_newtable(L);
            lua_setuserdatametatable(L, LUA_UTAG_LIMIT);
        }
    );
    CHECK_EQ(lua_gettop(L), 1);

    expectAssert(
        1,
        [&]()
        {
            lua_setfathandlename(L, LUA_FATHANDLE_KIND_LIMIT, "Bad");
        }
    );
    expectAssert(
        1,
        [&]()
        {
            lua_registerlightuserdatadirectfieldget(L, LUA_LUTAG_FAST_LIMIT, "f", dummyDirectField);
        }
    );
    expectAssert(
        2,
        [&]()
        {
            lua_registervaluetypefield(L, 0, "badOff", 10, LUA_DFIELD_I32);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            lua_registervaluetypefield(L, LUA_LUTAG_FAST_LIMIT, "badTag", 0, LUA_DFIELD_I32);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            lua_registervaluetypefield(L, 0, "overflowOff", INT_MAX - 1, LUA_DFIELD_U16);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            lua_registerfathandledirectfieldget(L, LUA_FATHANDLE_KIND_LIMIT, "f", dummyFatHandleField);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            lua_registerfathandlesubidfield(L, 0, "badBits", 28, 8, 0);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            lua_registerfathandlesubidfield(L, LUA_FATHANDLE_KIND_LIMIT, "badKind", 0, 4, 0);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            lua_registerfathandlesubidfield(L, 0, "overflowBits", 1, INT_MAX, 0);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            lua_registerfathandlesubidfield(L, 0, "minOffBits", INT_MIN, 4, 0);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            lua_registeruserdatadirectfieldget(L, LUA_UTAG_LIMIT, "f", dummyDirectField);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            lua_setuserdatatagimmutable(L, LUA_UTAG_LIMIT);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            lua_setuserdatatagcaps(L, LUA_UTAG_LIMIT, 0);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            lua_setuserdatatagcaps(L, 30, 0);
        }
    );
    CHECK(
        (L->global->ext == nullptr || (L->global->ext->inlinefieldcount == 0 && L->global->ext->luddirectfields[0] == nullptr &&
                                       L->global->ext->fathandledirectfields[0] == nullptr))
    );

    // Post-allocation immutability and capability updates must be rejected cleanly
    static constexpr int kMutTag = 31;
    static constexpr int kImmTag = 32;
    int* u1 = static_cast<int*>(lua_newuserdatatagged(L, sizeof(int), kMutTag));
    *u1 = 11;
    lua_pushvalue(L, -1);
    expectAssert(
        1,
        [&]()
        {
            lua_setuserdatatagimmutable(L, kMutTag);
        }
    );
    CHECK((!L->global->ext || L->global->ext->udataimmutable[kMutTag] == 0));
    int* u2 = static_cast<int*>(lua_newuserdatatagged(L, sizeof(int), kMutTag));
    *u2 = 22;
    CHECK(lua_touserdatatagged(L, -3, kMutTag) == u1);
    CHECK(lua_touserdatatagged(L, -1, kMutTag) == u2);
    CHECK_EQ(lua_rawequal(L, -3, -2), 1);

    lua_setuserdatatagimmutable(L, kImmTag);
    expectAssert(
        1,
        [&]()
        {
            lua_setuserdatatagcaps(L, kImmTag, 1u << 15);
        }
    );
    expectAssert(
        2,
        [&]()
        {
            lua_setuserdatatagcaps(L, kImmTag, LUA_UDATA_CAP_CANONICAL_MT | LUA_UDATA_CAP_NO_MT);
        }
    );
    expectAssert(
        1,
        [&]()
        {
            lua_setuserdatatagcaps(L, kImmTag, LUA_UDATA_CAP_CANONICAL_MT);
        }
    );
    int* u3 = static_cast<int*>(lua_newuserdatatagged(L, sizeof(int), kImmTag));
    *u3 = 33;
    expectAssert(
        1,
        [&]()
        {
            lua_setuserdatatagcaps(L, kImmTag, LUA_UDATA_CAP_NO_MT);
        }
    );
    CHECK_EQ(L->global->ext->udatacaps[kImmTag], 0);
    CHECK(lua_touserdatatagged(L, -1, kImmTag) == u3);
    luaC_validate(L);

#if LUA_VECTOR_DOUBLE == 1
    static constexpr int kLudTag = 5;
    for (bool enableCodegen : {false, true})
    {
        if (enableCodegen && !Luau::CodeGen::isSupported())
            continue;

        LuauStatePtr ludState = makeTestState();
        lua_State* L2 = ludState.get();
        registerVectorHelpers(L2);

        lua_newtable(L2);
        lua_pushvector3(L2, 1.0, 2.0, 3.0);
        lua_setfield(L2, -2, "__index");
        lua_pushvector3(L2, 4.0, 5.0, 6.0);
        lua_setfield(L2, -2, "__newindex");
        lua_pushvector3(L2, 7.0, 8.0, 9.0);
        lua_setfield(L2, -2, "__namecall");
        lua_pushvalue(L2, -1);
        lua_setglobal(L2, "ludmt");
        lua_setlightuserdatametatable(L2, kLudTag);

        auto directAccess = [](lua_State*, void* data, int, uint16_t*, int)
        {
            int* calls = nullptr;
            memcpy(&calls, data, sizeof(calls));
            (*calls)++;
        };
        auto directNamecall = [](lua_State*, void* data, int, uint16_t*, int) -> int
        {
            int* calls = nullptr;
            memcpy(&calls, data, sizeof(calls));
            (*calls)++;
            return 0;
        };
        REQUIRE(lua_registerlightuserdatadirectaccess(L2, kLudTag, directAccess, directAccess, directNamecall) == 1);

        CHECK(ttisnil(&L2->global->ext->luddirect[kLudTag].indextm));
        CHECK((L2->global->ext->luddirect[kLudTag].index == nullptr));
        CHECK(ttisnil(&L2->global->ext->luddirect[kLudTag].newindextm));
        CHECK((L2->global->ext->luddirect[kLudTag].newindex == nullptr));
        CHECK(ttisnil(&L2->global->ext->luddirect[kLudTag].namecalltm));
        CHECK((L2->global->ext->luddirect[kLudTag].namecall == nullptr));

        int ludCalls = 0;
        int* ludCallsPtr = &ludCalls;
        lua_pushvaluetype(L2, &ludCallsPtr, sizeof(ludCallsPtr), kLudTag);
        lua_setglobal(L2, "myval");

        const char* ludSrc = R"(
local function runChecks(v, mt)
    for i = 1, 200 do
        mt.__index = vector.create(i, i + 1, i + 2)
        mt.__newindex = vector.create(i + 3, i + 4, i + 5)
        mt.__namecall = vector.create(i + 6, i + 7, i + 8)
    end
    mt.__index = nil
    mt.__newindex = nil
    mt.__namecall = nil
    collectgarbage()

    local ok1 = pcall(function() return v.x end)
    local ok2 = pcall(function() v.x = 1 end)
    local ok3 = pcall(function() return v:foo() end)
    assert(not ok1 and not ok2 and not ok3)
end
runChecks(myval, ludmt)
return 1
)";
        loadNanTagScript(L2, "=LudDirectVecTm", ludSrc, enableCodegen);
        REQUIRE(lua_pcall(L2, 0, 1, 0) == 0);
        CHECK_EQ(lua_tonumber(L2, -1), 1.0);
        lua_pop(L2, 1);
        CHECK_EQ(ludCalls, 0);
        luaC_validate(L2);
    }

    // Verify userdata direct-field vector setter OOM unwinds cleanly with stacklanes == nullptr (interp & CodeGen)
    for (bool enableCodegen : {false, true})
    {
        if (enableCodegen && !Luau::CodeGen::isSupported())
            continue;

        OomAllocState st;
        {
            LuauStatePtr oomState = makeTestState(true, oomAlloc, &st);
            lua_State* L2 = oomState.get();
            REQUIRE(L2 != nullptr);

            lua_registeruserdatadirectfieldget(
                L2,
                kLudTag,
                "pos",
                [](void*, void* r)
                {
#if LUA_VECTOR_SIZE == 4
                    lua_userdatadirectfield_setvector(r, 1.0, 2.0, 3.0, 4.0);
#else
                    lua_userdatadirectfield_setvector(r, 1.0, 2.0, 3.0);
#endif
                }
            );

            lua_newuserdatatagged(L2, sizeof(int), kLudTag);
            lua_setglobal(L2, "u");
            REQUIRE((L2->stacklanes == nullptr));

            const char* src = R"(
local function getPos(u)
    return u.pos
end
return getPos
)";
            std::string bc = compileNanTagScript(src, /*optimizationLevel=*/2);
            loadNanTagBytecode(L2, "=DirectFieldVecOom", bc, enableCodegen);
            REQUIRE(lua_pcall(L2, 0, 1, 0) == 0); // returns getPos
            lua_getglobal(L2, "u");

            st.allocCalls = 0;
            st.failAt = 1;
            st.triggered = false;
            st.active = true;
            int status = lua_pcall(L2, 1, 1, 0);
            st.active = false;
            if (status != LUA_OK)
                lua_pop(L2, 1);

            CHECK_EQ(status, LUA_ERRMEM);
            CHECK(st.triggered);
            CHECK((L2->stacklanes == nullptr));
            luaC_validate(L2);
        }
        CHECK_EQ(st.liveBytes, 0u);
    }
#endif

    // Verify lua_pushvaluetype copies payload before ensure_stack may reallocate L->stack
    {
        LuauStatePtr reallocState = makeTestState(false);
        lua_State* Lr = reallocState.get();
        const uint32_t expected[3] = {0x11223344u, 0x55667788u, 0x99aabbcdu};
        lua_pushvaluetype(Lr, expected, sizeof(expected), 5);
        int fillCount = int(Lr->stack_last - Lr->top) - 1;
        REQUIRE(fillCount > 0);
        REQUIRE(lua_checkstack(Lr, fillCount) == 1);
        for (int i = 0; i < fillCount; ++i)
            lua_pushnil(Lr);
        REQUIRE(Lr->top == Lr->stack_last - 1);
        const TValue* oldStack = Lr->stack;
        const void* aliased = lua_tovaluetype(Lr, 1, 5);
        REQUIRE(aliased != nullptr);
        lua_pushvaluetype(Lr, aliased, sizeof(expected), 5);
        CHECK(Lr->stack != oldStack);
        const void* copied = lua_tovaluetype(Lr, -1, 5);
        REQUIRE(copied != nullptr);
        uint32_t actual[3] = {};
        memcpy(actual, copied, sizeof(actual));
        CHECK_EQ(actual[0], expected[0]);
        CHECK_EQ(actual[1], expected[1]);
        CHECK_EQ(actual[2], expected[2]);
    }
}

TEST_CASE("NaNTagFastObjectSlotsAndMembers")
{
    ScopedFastFlag sffs[] = {
        {FFlag::DebugLuauUserDefinedClasses, true},
        {FFlag::DebugLuauUserDefinedClassesRuntime, true},
    };

    LuauStatePtr state = makeTestState();
    lua_State* L = state.get();
    registerClassFastSlot(L);
    registerTestGc(L);

    // Chunk 1a: define open Point, inherited NamedPoint, and 6 padding classes (8 fast slots 0..7 total).
    const char* setupFastSource = R"(
open class Point
    public x: number
    public y: number
    public function __init(self, x: number, y: number)
        self.x = x
        self.y = y
    end
    public function __eq(self, other): boolean
        return self.x == other.x and self.y == other.y
    end
end

class NamedPoint extends Point
    public label: any
    public meta: any
    public function __init(self, x: number, y: number, label: any)
        self.x = x
        self.y = y
        self.label = label
        self.meta = nil
    end
end

class Pad3 public v: number end
class Pad4 public v: number end
class Pad5 public v: number end
class Pad6 public v: number end
class Pad7 public v: number end
class Pad8 public v: number end

_G.Point = Point
_G.NamedPoint = NamedPoint
_G.Pad8 = Pad8
)";

    // Chunk 1b: define overflow class beyond 8 fast slots (receives fastslot == -1).
    const char* setupOverflowSource = R"(
class OverflowPoint
    public x: number
    public y: number
    public function __init(self, x: number, y: number)
        self.x = x
        self.y = y
    end
end

_G.OverflowPoint = OverflowPoint
)";

    const char* testSource = R"(
local Point = _G.Point
local NamedPoint = _G.NamedPoint
local Pad8 = _G.Pad8
local OverflowPoint = _G.OverflowPoint

local function eqAny(a: any, b: any): boolean return a == b end
local function typeAny(x: any): string return type(x) end

local function readSumAny(p: any): number
    return p.x + p.y
end

local function writePointAny(p: any, x: number, y: number)
    p.x = x
    p.y = y
end

local function stepLoop(p: any, n: number): number
    local acc = 0
    for i = 1, n do
        p.x = p.x + 1
        p.y = p.y + 2
        acc += p.x + p.y
    end
    return acc
end

local function updateRefs(np: any, tag: number)
    np.label = "lbl_" .. tostring(tag)
    np.meta = { tag = tag }
end

local p = Point(1, 2)
local np = NamedPoint(10, 20, "init")
local npEq = NamedPoint(1, 2, "eq")
local npDiff = NamedPoint(99, 2, "diff")
local o8 = Pad8 { v = 8 }
local of = OverflowPoint(100, 200)
local tbl = { x = 7, y = 8 }

-- First 8 classes receive fast slots 0..7; classes beyond 8 seamlessly use generic LUA_NANTAG_OBJECT (-1)
assert(classFastSlot(Point) >= 0 and classFastSlot(Point) < 8)
assert(classFastSlot(p) == classFastSlot(Point))
assert(classFastSlot(np) == classFastSlot(NamedPoint))
assert(classFastSlot(p) ~= classFastSlot(np))
assert(classFastSlot(Pad8) >= 0 and classFastSlot(Pad8) < 8)
assert(classFastSlot(OverflowPoint) == -1 and classFastSlot(of) == -1)

-- type() and native type checks agree for both fast-slot and generic-slot objects
assert(type(p) == "object" and typeAny(p) == "object")
assert(type(np) == "object" and typeAny(np) == "object")
assert(type(of) == "object" and typeAny(of) == "object")

-- Cross-slot inherited __eq works in both interpreter and native CMP_ANY
assert(p == npEq and eqAny(p, npEq))
assert(npEq == p and eqAny(npEq, p))
assert(p ~= npDiff and not eqAny(p, npDiff))

-- Table keys preserve fast class slots across getnodekey, pairs(), and GC
local map = {}
map[p] = "point"
map[np] = "named"
map[o8] = "o8"
map[of] = "overflow"
collectgarbage()
assert(map[p] == "point" and map[np] == "named" and map[o8] == "o8" and map[of] == "overflow")
for k, v in pairs(map) do
    assert(typeAny(k) == "object")
    if v == "point" then
        assert(classFastSlot(k) == classFastSlot(Point))
    elseif v == "named" then
        assert(classFastSlot(k) == classFastSlot(NamedPoint))
    elseif v == "overflow" then
        assert(classFastSlot(k) == -1)
    end
end

-- Polymorphic GETTABLEKS across fast slot 0, fast slot 1 (inherited), generic overflow object, and table
assert(readSumAny(p) == 3)
assert(readSumAny(np) == 30)
assert(readSumAny(of) == 300)
assert(readSumAny(tbl) == 15)

-- Polymorphic SETTABLEKS across fast slot 0, fast slot 1, generic overflow object, and table
writePointAny(p, 5, 6)
writePointAny(np, 15, 25)
writePointAny(of, 150, 250)
writePointAny(tbl, 70, 80)
assert(readSumAny(p) == 11 and readSumAny(np) == 40 and readSumAny(of) == 400 and readSumAny(tbl) == 150)

-- Tight native read/write loop on fast slot 0
assert(stepLoop(p, 10) == 275)
assert(p.x == 15 and p.y == 26)

-- GC write-barrier stress on fast-slot object writes (BARRIER_OBJ)
for i = 1, 200 do
    updateRefs(np, i)
    if i % 25 == 0 then
        collectgarbage()
    end
    assert(np.label == "lbl_" .. tostring(i))
    assert(np.meta.tag == i)
end
collectgarbage()
assert(np.label == "lbl_200" and np.meta.tag == 200)
return 1
)";

    loadNanTagScript(L, "=setupFastClasses", setupFastSource, codegen);
    REQUIRE(lua_pcall(L, 0, 0, 0) == 0);
    loadNanTagScript(L, "=setupOverflowClasses", setupOverflowSource, codegen);
    REQUIRE(lua_pcall(L, 0, 0, 0) == 0);
    runNanTagScript(L, "=NaNTagFastObjectSlotsAndMembers", testSource, codegen, 2, true, false, false);

    // OOM on lazy LuauExtState leaves blank LuauClass initialized safely for later GC sweep
    OomAllocState oomSt;
    oomSt.poison = true;
    {
        LuauStatePtr oomState = makeTestState(true, oomAlloc, &oomSt);
        lua_State* OL = oomState.get();
        REQUIRE(OL != nullptr);
        REQUIRE(OL->global->ext == nullptr);

        struct NewClassCtx
        {
            TString* name;
            LuaTable* members;
        } ctx{luaS_newliteral(OL, "Foo"), luaH_new(OL, 0, 0)};

        uint32_t initialClassId = OL->global->lastclassid;
        uint8_t prevGcDisabled = OL->global->gcdisabled;
        OL->global->gcdisabled = 1;

        std::vector<void*> extDrain;
        oomSt.allocCalls = 0;
        oomSt.failAt = 1;
        oomSt.triggered = false;
        oomSt.active = true;
        while (void* p = luaM_trynew_(OL, sizeof(LuauExtState), 0))
            extDrain.push_back(p);
        oomSt.active = false;
        CHECK(oomSt.triggered);

        for (int failAt = 1; failAt <= 2; ++failAt)
        {
            oomSt.allocCalls = 0;
            oomSt.failAt = failAt;
            oomSt.triggered = false;
            oomSt.active = true;
            int oomStatus = luaD_rawrunprotected(
                OL,
                [](lua_State* L, void* ud)
                {
                    NewClassCtx* c = static_cast<NewClassCtx*>(ud);
                    luaR_newclass(L, c->name, c->members, nullptr, 0, 0, 0, 0, L->gt);
                },
                &ctx
            );
            oomSt.active = false;
            CHECK_EQ(oomStatus, LUA_ERRMEM);
            CHECK(oomSt.triggered);
            CHECK_EQ(OL->global->ext, nullptr);
            if (OL->global->lastclassid != initialClassId)
                break;
        }
        oomSt.failAt = -1;
        for (void* p : extDrain)
            luaM_free_(OL, p, sizeof(LuauExtState), 0);
        OL->global->gcdisabled = prevGcDisabled;
        CHECK_NE(OL->global->lastclassid, initialClassId);
        CHECK_EQ(OL->global->ext, nullptr);

        // Allocate ext afterwards so sweeps exercise luaR_freeclass with non-null L->global->ext
        loadNanTagScript(OL, "=RecoverClassExt", "class Bar end", false);
        REQUIRE(lua_pcall(OL, 0, 0, 0) == 0);
        CHECK(OL->global->ext != nullptr);
        lua_gc(OL, LUA_GCCOLLECT, 0);
        luaC_validate(OL);
    }
    CHECK_EQ(oomSt.liveBytes, 0u);

    // Missing-member error inside executeGETTABLEKS must refresh L->ci->savedpc before throwing.
    if (Luau::CodeGen::isSupported())
    {
        struct MissingMemberErrCtx
        {
            int line = -1;
            bool wasNative = false;
        } errCtx;

        lua_pushlightuserdata(L, &errCtx);
        lua_pushcclosure(
            L,
            [](lua_State* L1) -> int
            {
                MissingMemberErrCtx* ctx = static_cast<MissingMemberErrCtx*>(lua_touserdata(L1, lua_upvalueindex(1)));
                ctx->wasNative = (L1->ci[-1].flags & LUA_CALLINFO_NATIVE) != 0;
                lua_Debug ar = {};
                if (lua_getinfo(L1, 1, "l", &ar))
                    ctx->line = ar.currentline;
                return 1;
            },
            "missingMemberErr",
            1
        );
        int errFuncIdx = lua_gettop(L);

        const char* missingMemberSrc = "return function(obj, noop)\n"
                                       "    noop()\n"
                                       "    local x = 1\n"
                                       "    x += 1\n"
                                       "    return obj.noSuchMember\n"
                                       "end\n";
        loadNanTagScript(L, "=ObjectMissingMemberSavedPc", missingMemberSrc, /*enableCodegen=*/true);
        REQUIRE(lua_pcall(L, 0, 1, 0) == 0);

        lua_getglobal(L, "Point");
        lua_pushinteger(L, 1);
        lua_pushinteger(L, 2);
        REQUIRE(lua_pcall(L, 2, 1, 0) == 0); // Point(1, 2) instance
        lua_pushcfunction(
            L,
            [](lua_State*) -> int
            {
                return 0;
            },
            "noop"
        );
        int status = lua_pcall(L, 2, 1, errFuncIdx);
        CHECK_EQ(status, LUA_ERRRUN);
        CHECK(errCtx.wasNative);
        CHECK_EQ(errCtx.line, 5);
        lua_pop(L, 2); // error object + errfunc
        luaC_validate(L);
    }
}

TEST_CASE("NaNTagFastObjectPrivateFieldsNative")
{
    ScopedFastFlag sffs[] = {
        {FFlag::DebugLuauUserDefinedClasses, true},
        {FFlag::DebugLuauUserDefinedClassesRuntime, true},
    };

    LuauStatePtr state = makeTestState();
    lua_State* L = state.get();
    registerClassFastSlot(L);
    registerTestGc(L);

    // Chunk 1: define fast-slot classes (Base, Derived, BoxA, BoxB) before loading overflow padding classes
    const char* fastSource = R"(
-- 1. Fast-slot base and derived classes with public + private instance fields and private methods
open class Base
    public pub: number
    private _bx: number
    private _by: number
    private _tag: any
    private _dynFn: any

    public function __init(self, pub: number, bx: number, by: number)
        self.pub = pub
        self._bx = bx
        self._by = by
        self._tag = "base_init"
        self._dynFn = function(s, k)
            return s._bx * k + s._by
        end
    end

    private function _helper(self, scale: number): number
        return (self._bx + self._by) * scale
    end

    private function _staticMul(a: number, b: number): number
        return a * b + 1
    end

    public function stepBase(self, n: number): number
        local acc = 0
        for i = 1, n do
            self._bx = self._bx + 1
            self._by = self._by + 2
            acc += self._bx + self._by
        end
        return acc
    end

    public function callHelper(self, scale: number): number
        return self:_helper(scale)
    end

    public function callHelperAlias(self, scale: number): number
        -- Forces ra == rb aliasing on private namecall
        local r: any = self
        r = r:_helper(scale)
        return r
    end

    public function callDynField(self, k: number): number
        return self:_dynFn(k)
    end

    public function callStaticViaClass(): number
        return Base._staticMul(6, 7)
    end

    public function updateTag(self, v: any)
        self._tag = v
    end

    public function getTag(self): any
        return self._tag
    end

    public function getBaseSum(self): number
        return self._bx + self._by
    end
end

class Derived extends Base
    public dpub: number
    private _dx: number
    private _dy: number
    private _vec: vector

    public function __init(self, pub: number, bx: number, by: number, dpub: number, dx: number, dy: number)
        Base.__init(self, pub, bx, by)
        self.dpub = dpub
        self._dx = dx
        self._dy = dy
        self._vec = vector.create(dx, dy, 3)
    end

    private function _dhelper(self): number
        return self._dx * 10 + self._dy
    end

    public function stepDerived(self, n: number): number
        local acc = 0
        for i = 1, n do
            self._dx = self._dx + 3
            self._dy = self._dy + 1
            acc += self._dx + self._dy
        end
        return acc
    end

    public function getDerivedInfo(self): (number, number, number)
        return self:_dhelper(), self._vec.x + self._vec.y + self._vec.z, self:getBaseSum()
    end

    public function setVec(self, v: vector)
        self._vec = v
    end
end

-- 2. Factory classes sharing the exact same method Proto (inheriting BoxBase creates distinct LuauClass per call)
open class BoxBase end

local function makeBox(bias: number)
    class Box extends BoxBase
        private _v: number

        public function __init(self, v: number)
            self._v = v
        end

        public function get(self): number
            return self._v + bias
        end

        public function set(self, v: number)
            self._v = v
        end
    end
    return Box
end

_G.Base = Base
_G.Derived = Derived
_G.BoxA = makeBox(100)
_G.BoxB = makeBox(200)
)";

    // Chunk 2: exhaust remaining fast slots so OverflowBox uses fastslot == -1, then run full assertions
    const char* testSource = R"(
local Base = _G.Base
local Derived = _G.Derived
local BoxA = _G.BoxA
local BoxB = _G.BoxB

class Pad1 private _p: number end
class Pad2 private _p: number end
class Pad3 private _p: number end
class Pad4 private _p: number end
class Pad5 private _p: number end
class OverflowBox
    private _x: number
    private _y: any

    public function __init(self, x: number, y: any)
        self._x = x
        self._y = y
    end

    private function _sum(self, k: number): number
        return self._x + k
    end

    public function bump(self, k: number): number
        self._x = self._x + k
        return self:_sum(10)
    end

    public function setY(self, y: any)
        self._y = y
    end

    public function getY(self): any
        return self._y
    end
end

local b = Base(1, 2, 3)
local d = Derived(10, 20, 30, 40, 5, 6)
local a1 = BoxA(7)
local b1 = BoxB(9)
local ov = OverflowBox(50, "ov_init")

assert(classFastSlot(b) >= 0 and classFastSlot(b) < 8)
assert(classFastSlot(d) >= 0 and classFastSlot(d) < 8)
assert(classFastSlot(a1) >= 0 and classFastSlot(a1) < 8)
assert(classFastSlot(b1) >= 0 and classFastSlot(b1) < 8)
assert(classFastSlot(a1) ~= classFastSlot(b1))
assert(classFastSlot(ov) == -1)

-- Fast-slot private reads/writes, linearized CSE loop, private static & instance namecalls
assert(b:stepBase(10) == 215)
assert(b:getBaseSum() == 35)
assert(b:callHelper(3) == 105)
assert(b:callHelperAlias(4) == 140)
assert(b:callDynField(2) == 12 * 2 + 23)
assert(Base.callStaticViaClass() == 43)

-- GC barrier stress on private instance field writes (strings, tables, self-ref, nil)
for i = 1, 200 do
    b:updateTag({ id = i, s = "priv_" .. tostring(i) })
    if i % 25 == 0 then
        collectgarbage()
    end
    local t = b:getTag()
    assert(t.id == i and t.s == "priv_" .. tostring(i))
end
b:updateTag(b)
collectgarbage()
assert(b:getTag() == b)
b:updateTag(nil)
assert(b:getTag() == nil)

-- Derived class: ownprivatefieldsstart > 0 fast path + Base method fallback on Derived instance
assert(d:stepDerived(5) == 115) -- dx: 5->20, dy: 6->11, sum(15,19,23,27,31)=115
d:setVec(vector.create(7, 8, 9))
local dh, vsum, bsum = d:getDerivedInfo()
assert(dh == 211 and vsum == 24 and bsum == 50)
-- Base method on Derived hits fallback via luaR_isinstance and mutates Base's private fields without clobbering Derived's
assert(d:stepBase(4) == 230) -- bx: 20->24, by: 30->38, sum(53,56,59,62)=230
assert(d:callHelper(2) == 124)
assert(d.pub == 10 and d.dpub == 40)
local dh2, vsum2, bsum2 = d:getDerivedInfo()
assert(dh2 == 211 and vsum2 == 24 and bsum2 == 62)

-- Factory classes sharing same Proto: valid fast paths + cross-class illegal access rejection
assert(a1:get() == 107 and b1:get() == 209)
a1:set(17)
b1:set(19)
assert(a1:get() == 117 and b1:get() == 219)
local ok1, err1 = pcall(BoxB.get, a1)
assert(not ok1 and string.find(err1, "illegally access private field", 1, true) ~= nil)
local ok2, err2 = pcall(BoxB.set, a1, 99)
assert(not ok2 and string.find(err2, "different class", 1, true) ~= nil)

-- Wrong receiver types fall back and throw exact errors
local ok3 = pcall(Base.getBaseSum, nil)
local ok4 = pcall(Base.getBaseSum, { _bx = 1, _by = 2 })
local ok5 = pcall(Base.updateTag, 123, "x")
assert(not ok3 and not ok4 and not ok5)

-- Overflow class (fastslot == -1): falls back cleanly to VM path for reads, writes, private methods, GC
assert(ov:bump(5) == 65)
assert(ov:bump(10) == 75)
for i = 1, 50 do
    ov:setY({ k = i })
    if i % 10 == 0 then
        collectgarbage()
    end
    assert(ov:getY().k == i)
end
return 1
)";

    loadNanTagScript(L, "=NaNTagFastObjectPrivateFieldsSetup", fastSource, codegen);
    REQUIRE(lua_pcall(L, 0, 0, 0) == 0);
    runNanTagScript(L, "=NaNTagFastObjectPrivateFieldsNative", testSource, codegen, 2, true, false, false);
}

TEST_CASE("NaNTagFastObjectSharedCodeGenCrossVm")
{
    if (!Luau::CodeGen::isSupported())
        return;

    ScopedFastFlag sffs[] = {
        {FFlag::DebugLuauUserDefinedClasses, true},
        {FFlag::DebugLuauUserDefinedClassesRuntime, true},
    };

    Luau::CodeGen::UniqueSharedCodeGenContext shared = Luau::CodeGen::createSharedCodeGenContext();
    LuauStatePtr state1 = makeTestState();
    LuauStatePtr state2 = makeTestState();
    lua_State* L1 = state1.get();
    lua_State* L2 = state2.get();
    Luau::CodeGen::create(L1, shared.get());
    Luau::CodeGen::create(L2, shared.get());
    registerClassFastSlot(L1);
    registerClassFastSlot(L2);

    const char* setup1Src = R"(
class BoxA
    public a: number
    public b: number
    public function __init(self, a: number, b: number)
        self.a = a
        self.b = b
    end
end
local o = BoxA(10, 20)
assert(classFastSlot(BoxA) == 0 and classFastSlot(o) == 0)
_G.obj = o
)";
    const char* setup2Src = R"(
class BoxB
    public pad: number
    public a: number
    public b: number
    public function __init(self, pad: number, a: number, b: number)
        self.pad = pad
        self.a = a
        self.b = b
    end
end
local o = BoxB(999, 30, 40)
assert(classFastSlot(BoxB) == 0 and classFastSlot(o) == 0)
_G.obj = o
)";
    loadNanTagScript(L1, "=setupBoxA", setup1Src, /*enableCodegen=*/false);
    REQUIRE(lua_pcall(L1, 0, 0, 0) == 0);
    loadNanTagScript(L2, "=setupBoxB", setup2Src, /*enableCodegen=*/false);
    REQUIRE(lua_pcall(L2, 0, 0, 0) == 0);

    const char* moduleSrc = R"(
local function readAB(o)
    return o.a + o.b
end
local function incAB(o)
    o.a += 1
    o.b += 2
    return o.a + o.b
end
local o = _G.obj
local r1 = readAB(o)
local r2 = incAB(o)
return r1, r2, o.a, o.b
)";
    std::string moduleBc = compileNanTagScript(moduleSrc, /*optimizationLevel=*/2);

    const Luau::CodeGen::ModuleId moduleId = {0x51};
    Luau::CodeGen::CompilationOptions nativeOptions{Luau::CodeGen::CodeGen_ColdFunctions};

    REQUIRE(luau_load(L1, "=SharedObjectModule", moduleBc.data(), moduleBc.size(), 0) == 0);
    Luau::CodeGen::CompilationStats stats1 = {};
    Luau::CodeGen::CompilationResult res1 = Luau::CodeGen::compile(moduleId, L1, -1, nativeOptions, &stats1);
    REQUIRE(res1.result == Luau::CodeGen::CodeGenCompilationResult::Success);
    REQUIRE(stats1.functionsCompiled > 0);
    REQUIRE(lua_pcall(L1, 0, 4, 0) == 0);
    CHECK_EQ(lua_tonumber(L1, -4), 30.0);
    CHECK_EQ(lua_tonumber(L1, -3), 33.0);
    CHECK_EQ(lua_tonumber(L1, -2), 11.0);
    CHECK_EQ(lua_tonumber(L1, -1), 22.0);
    lua_pop(L1, 4);

    REQUIRE(luau_load(L2, "=SharedObjectModule", moduleBc.data(), moduleBc.size(), 0) == 0);
    Luau::CodeGen::CompilationStats stats2 = {};
    Luau::CodeGen::CompilationResult res2 = Luau::CodeGen::compile(moduleId, L2, -1, nativeOptions, &stats2);
    REQUIRE(res2.result == Luau::CodeGen::CodeGenCompilationResult::Success);
    CHECK_EQ(stats2.functionsCompiled, 0u);
    CHECK_GT(stats2.functionsBound, 0u);
    REQUIRE(lua_pcall(L2, 0, 4, 0) == 0);
    CHECK_EQ(lua_tonumber(L2, -4), 70.0);
    CHECK_EQ(lua_tonumber(L2, -3), 73.0);
    CHECK_EQ(lua_tonumber(L2, -2), 31.0);
    CHECK_EQ(lua_tonumber(L2, -1), 42.0);
    lua_pop(L2, 4);

    loadNanTagScript(L2, "=verifyBoxBPad", "assert(_G.obj.pad == 999)", /*enableCodegen=*/false);
    REQUIRE(lua_pcall(L2, 0, 0, 0) == 0);
}

#if LUA_VECTOR_DOUBLE == 0
#if LUA_VECTOR_SIZE == 4
TEST_CASE("NaNTagPayloadRoundTrip")
{
    ScopedFastFlag bufferVec{FFlag::LuauBufferVectorLibrary, true};
    ScopedFastFlag bufferVecFast{FFlag::LuauBufferVectorFastcalls, true};
    LuauStatePtr state = makeTestState();
    lua_State* L = state.get();

    // Pass raw f32 bits through the host API without widening a signaling NaN.
    for (uint32_t base : {0x7fbfff80u, 0xffbfff80u, 0x7fffff80u, 0xffffff80u})
    {
        for (uint32_t bits = base - 1; bits != base + 128; ++bits)
        {
            float f;
            memcpy(&f, &bits, sizeof(f));
            lua_pushvector(L, f, f, f, f);
            REQUIRE(lua_isvector(L, -1));
            uint32_t lanes[4];
            memcpy(lanes, lua_tovector(L, -1), sizeof(lanes));
            CHECK(lanes[0] == bits);
            CHECK(lanes[1] == bits);
            CHECK(lanes[2] == bits);
            CHECK(lanes[3] == (bits >= 0xffffff80u ? 0xffffff7fu : bits));
            lua_pop(L, 1);
        }
    }

    runNanTagScript(
        L,
        "=payload",
        R"(
local b = buffer.create(16)
local saved: any
local function capture(v: vector) saved = v end
local function pack(w: number): vector return vector.create(1, 2, 3, w) end
local function move(v: vector): vector return vector.create(1, 2, 3, v.x) end
local function write(v: vector): number
    buffer.writevectorf32x4(b, 0, v)
    return buffer.readu32(b, 12)
end
local function read(): vector return buffer.readvectorf32x4(b, 0) end
local function absolute(src: buffer): vector return vector.abs(buffer.readvectorf32x4(src, 0)) end
local function twice(v: vector): vector return -(-v) end
local function check(bits: number, expected: number)
    for i = 0, 12, 4 do buffer.writeu32(b, i, bits) end
    local v = read()
    local values = {v}
    capture(values[1])
    assert(write(saved) == expected and buffer.readu32(b, 0) == bits)
    assert(buffer.readu32(b, 4) == bits and buffer.readu32(b, 8) == bits)
end
for _, base in {0x7fbfff80, 0xffbfff80, 0x7fffff80, 0xffffff80} do
    check(base-1, base-1)
    for i = 0, 127 do
        local bits = base+i
        check(bits, if base == 0xffffff80 then 0xffffff7f else bits)
        local v = read()
        local scalar = buffer.readf32(b, 0)
        local quiet = bit32.bor(bits, 0x00400000)
        local expected = if quiet >= 0xffffff80 then 0xffffff7f else quiet
        assert(write(pack(scalar)) == expected)
        local moved = move(v)
        local movedBits = write(moved)
        assert(movedBits == expected or (movedBits == bits and movedBits < 0xffffff80))
        assert(write(moved + vector.create(0, 0, 0, 0)) == expected)
        if base == 0xffffff80 then
            buffer.writeu32(b, 12, bits)
            assert(write(absolute(b)) == 0x7fffff7f)
        elseif base == 0x7fffff80 then
            assert(write(twice(v)) == 0x7fffff7f)
        end
    end
end
for _, bits in {0, 0x80000000, 1, 0x80000001, 0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000} do
    check(bits, bits)
end
return 1
)",
        codegen,
        2,
        true,
        codegen
    );
}
#endif

TEST_CASE("NaNTagInlineVector")
{
    ScopedFastFlag bufferVec{FFlag::LuauBufferVectorLibrary, true};
    ScopedFastFlag bufferVecFast{FFlag::LuauBufferVectorFastcalls, true};

    LuauStatePtr state = makeTestState();
    lua_State* L = state.get();
    registerVectorHelpers(L);

    const char* source =
        R"(
local scratch = buffer.create(16)
local function makeDoubleFromF32Bits(bits: number): number
    buffer.writeu32(scratch, 0, bits)
    return buffer.readf32(scratch, 0)
end
local function guardAfterType(v: any): number return if type(v) == "vector" then v.x else -1 end
local function checkTruthy(v: any): number return (v and 1 or 2) + ((not v) and 10 or 0) end
local function eqAny(a: any, b: any): boolean return a == b end

-- Signed zero equality/hash and truthiness
local vpos0 = if vector_size == 4 then vector.create(1, 2, 3, 0) else vector.create(1, 2, 0)
local vneg0 = if vector_size == 4 then vector.create(1, 2, 3, -0.0) else vector.create(1, 2, -0.0)
assert(vpos0 == vneg0 and eqAny(vpos0, vneg0) and checkTruthy(vector.create(0, 0, 0)) == 1)

-- Colliding negative quiet-NaN scalars canonicalize through vector ops (*, /, //, lerp, min, max)
local function mulScalar(v: vector, s: number): vector return v * s end
local function divScalar(v: vector, s: number): vector return v / s end
local function idivScalar(v: vector, s: number): vector return v // s end
local function lerpScalar(a: vector, b: vector, t: number): vector return vector.lerp(a, b, t) end
local function minVec(a: vector, b: vector): vector return vector.min(a, b) end
local function maxVec(a: vector, b: vector): vector return vector.max(a, b) end

local base = vector.create(1, 2, 3)
local canonical = {}
for i = 0, 127 do
    local s = makeDoubleFromF32Bits(0xffffff80 + i)
    local vm = mulScalar(base, s)
    for _, v in { vm, divScalar(base, s), idivScalar(base, s), lerpScalar(base, vector.create(4, 5, 6), s), minVec(vm, base), maxVec(vm, base) } do
        assert(type(v) == "vector" and typeof(v) == "vector")
        assert(checkTruthy(v) == 1 and (guardAfterType(v) == v.x or v.x ~= v.x))
    end
    canonical[i + 1] = vm
end
collectgarbage()

-- Inline TValue vector keys: -0.0/NaN lookup+reject, rehash, mixed/presized tables, clone/clear, weak tables
local h = { [vpos0] = 123 }
assert(h[vneg0] == 123 and h[canonical[1]] == nil and not pcall(function() h[canonical[1]] = 1 end))
for i = 1, 500 do h[vector.create(i, i * 2, i * 3, i * 4)] = i end
for i = 1, 500 do assert(h[vector.create(i, i * 2, i * 3, i * 4)] == i) end

local mixed = { a = 1, b = 2, [1] = 10, [2] = 20 }
for i = 1, 64 do mixed[vector.create(i, -i, i * 0.5, i * 0.25)] = i + 100 end
assert(mixed.a == 1 and mixed.b == 2 and mixed[1] == 10 and mixed[2] == 20)
local mixedClone = table.clone(mixed)
table.clear(mixed)
assert(mixed.a == nil and mixed[vector.create(1, -1, 0.5, 0.25)] == nil)
for i = 1, 64 do assert(mixedClone[vector.create(i, -i, i * 0.5, i * 0.25)] == i + 100) end
local presized = table.create(0)
presized["seed"] = 9; presized[vector.create(9, 8, 7, 6)] = 42
assert(presized["seed"] == 9 and presized[vector.create(9, 8, 7, 6)] == 42)

local wk, wv = setmetatable({}, { __mode = "k" }), setmetatable({}, { __mode = "v" })
wk[vector.create(7, 8, 9, 10)] = 777
wv["e1"], wv["i1"] = canonical[70], vector.create(3, 4, 5, 6)
for _ = 1, 20 do
    local tmp = {}
    for j = 1, 128 do tmp[j] = canonical[j] end
    canonical[1] = tmp[1]
end
collectgarbage()
assert(wk[vector.create(7, 8, 9, 10)] == 777 and type(wv["e1"]) == "vector" and wv["i1"] == vector.create(3, 4, 5, 6))
)"
#if LUA_VECTOR_SIZE == 3
        R"(
-- Hidden lane w becoming NaN (0/0 from 4-lane SIMD divps/fdiv) must not break table keys or pairs()
local function divVec(a: vector, b: vector): vector return a / b end
local hiddenNanW = divVec(vector.create(1, 2, 3), vector.create(1, 1, 1))
assert(type(hiddenNanW) == "vector" and hiddenNanW == vector.create(1, 2, 3))
local hHidden = { [hiddenNanW] = 42 }
assert(hHidden[vector.create(1, 2, 3)] == 42 and hHidden[hiddenNanW] == 42)
local seen = 0
for k, v in pairs(hHidden) do
    seen += 1
    assert(type(k) == "vector" and k == vector.create(1, 2, 3) and v == 42)
end
assert(seen == 1)

-- 3-wide vector.create ignores extra 4th+ args without polluting hidden lane w
local extraArg: any = vector.create
assert(extraArg(1, 2, 3, "ignored") == vector.create(1, 2, 3))
assert(extraArg(4, 5, 6, makeDoubleFromF32Bits(0xffffffc5)) == vector.create(4, 5, 6))

local function vecLoop(n: number): vector
    local x, v = vector.create(0, 0, 0), vector.create(1, 2, 3)
    for _ = 1, n do x = vector.create(x.y, x.z, x.x) + v end
    return x
end
assert(vecLoop(30) == vector.create(60, 60, 60))
)"
#else
        R"(
local function makeVecBits(x: number, y: number, z: number, wbits: number): vector
    buffer.writef32(scratch, 0, x); buffer.writef32(scratch, 4, y); buffer.writef32(scratch, 8, z); buffer.writeu32(scratch, 12, wbits)
    return buffer.readvectorf32x4(scratch, 0)
end
local function readWBits(v: vector): number
    buffer.writevectorf32x4(scratch, 0, v)
    return buffer.readu32(scratch, 12)
end
local function addSelfAlias(a: vector, b: vector): vector a = a + b; return a end

-- All 128 colliding quiet-NaN w patterns (0xffffff80..0xffffffff) canonicalize to 0xffffff7f
local boundary = makeVecBits(7, 8, 9, 0xffffff7f)
assert(type(boundary) == "vector" and boundary.w ~= boundary.w and readWBits(boundary) == 0xffffff7f)
local canonical4 = {}
for i = 0, 127 do
    local ev = makeVecBits(i + 1, i + 2, i + 3, 0xffffff80 + i)
    assert(type(ev) == "vector" and typeof(ev) == "vector")
    assert(ev.x == i + 1 and ev.y == i + 2 and ev.z == i + 3 and ev.w ~= ev.w and readWBits(ev) == 0xffffff7f)
    assert(guardAfterType(ev) == i + 1 and checkTruthy(ev) == 1 and not eqAny(ev, ev) and not eqAny(ev, vpos0))
    local aliased = addSelfAlias(ev, vector.create(10, 20, 30, 0))
    assert(type(aliased) == "vector" and aliased.x == i + 11 and aliased.y == i + 22 and aliased.z == i + 33 and aliased.w ~= aliased.w)
    assert(readWBits(aliased) == 0xffffff7f)
    canonical4[i + 1] = ev
end
wv["e4"] = canonical4[70]
for _ = 1, 20 do
    local tmp = {}
    for j = 1, 128 do tmp[j] = canonical4[j] end
    canonical4[1] = tmp[1]
end
collectgarbage()
assert(readWBits(wv["e4"]) == 0xffffff7f and readWBits(canonical4[128]) == 0xffffff7f and readWBits(wv["e1"]) < 0xffffff80)

local upv: any = canonical4[1]
local function readUpv(): number return upv.x end
assert(readUpv() == 1)
upv = canonical4[128]; assert(readUpv() == 128)
upv = vector.create(42, 0, 0, 99); assert(readUpv() == 42)

local function vecLoop(n: number): vector
    local x, v = vector.create(0, 0, 0, 0), vector.create(1, 2, 3, 4)
    for _ = 1, n do x = vector.create(x.y, x.z, x.w, x.x) + v end
    return x
end
assert(vecLoop(40) == vector.create(100, 100, 100, 100))

local function forgeTag(a: vector): any
    local v1 = -a
    return vector.create(123456, 789012, 0, v1.w)
end
for _, posBits in { 0x7fffff80, 0x7fffffc5, 0x7fffffc6, 0x7fffffff } do
    local f = forgeTag(makeVecBits(4, 5, 6, posBits))
    assert(type(f) == "vector" and typeof(f) == "vector" and f.x == 123456 and f.w ~= f.w and readWBits(f) == 0xffffff7f)
end

local function checkIdiv(a: vector, b: vector, s: number)
    assert(a // b == vector.create(-4, 2, 4194304, 0))
    assert(a // s == vector.create(-4, 2, 8388608, -1) and a // 2 == vector.create(-4, 2, 8388608, -1))
    assert(s // b == vector.create(1, 0, 0, -2))
    local z = vector.create(0, -0, 1, -1) // vector.create(1, 1, 0, 0)
    assert(z.x == 0 and 1 / z.x > 0 and z.y == 0 and 1 / z.y < 0 and z.z == math.huge and z.w == -math.huge)
    local nanDiv = vector.create(0, 1, 2, 0) // vector.create(0, 1, 1, 0)
    assert(type(nanDiv) == "vector" and nanDiv.x ~= nanDiv.x and nanDiv.w ~= nanDiv.w and readWBits(nanDiv) < 0xffffff80)
end
checkIdiv(vector.create(-7, 5, 16777216, -0.5), vector.create(2, 2.5, 4, -1.5), 2)
)"
#endif
        R"(
-- Cold-compiled vector ops and ARM64 lazy partial-spill regression
local function coldVecArith(a: vector, b: vector)
    return a + b, a - b, a * b, a / b, vector.dot(a, b), vector.normalize(a)
end
local s, d, p, q, dot, u = coldVecArith(vector.create(0, 0, 6), vector.create(1, 2, 2))
assert(s == vector.create(1, 2, 8) and d == vector.create(-1, -2, 4) and p == vector.create(0, 0, 12))
assert(q.x == 0 and q.y == 0 and q.z == 3 and dot == 12 and u == vector.create(0, 0, 1))

local function checkLazySpillLen()
    local keep = {}
    local t = {}
    return #t, t, keep
end
for _ = 1, 2 do
    local len, t1, t2 = checkLazySpillLen()
    assert(len == 0 and type(t1) == "table" and type(t2) == "table" and t1 ~= t2)
end

-- Tagged lightuserdata preservation across equality, table keys, and pairs
local u0 = makeLightUserdata(1, 0)
local u7a = makeLightUserdata(1, 7)
local u7b = makeLightUserdata(1, 7)
local u7other = makeLightUserdata(2, 7)
local u127 = makeLightUserdata(1, 127)
assert(type(u0) == "userdata" and typeof(u7a) == "TagSeven" and typeof(u127) == "TagMax")
assert(u7a == u7b and eqAny(u7a, u7b) and u0 ~= u7a and u7a ~= u127 and u7a ~= u7other)
local lt = { [u0] = 10, [u7a] = 20, [u7other] = 30, [u127] = 40, [vector.create(1, 2, 3)] = 50, str = 60 }
assert(lt[u7b] == 20 and lt[u127] == 40 and lt[vector.create(1, 2, 3)] == 50)
local sum, count = 0, 0
for _, v in lt do
    sum += v
    count += 1
end
assert(count == 6 and sum == 210)
return 1
)";

    runNanTagScript(L, "=NaNTagInlineVector", source);

    // Interpreter float-vector // must match upstream double division + floor (e.g. 0.5 // 0.1 == 4, not 5).
    // Test literals at -O1 (AST ConstantFolding at -O2 still folds literal vec // float in float32) and dynamic -O2.
    runNanTagScript(
        L,
        "=NaNTagFloatVectorIdivPrecisionO1",
        R"(
local function dyn(a: vector, b: vector, s: number, n: number)
    return a // 0.1, a // s, a // b, n // b
end
local c1, c2, c3, c4 = dyn(vector.create(0.5, 0, 0), vector.create(0.1, 0.1, 0.1), 0.1, 0.5)
assert(c1.x == 4 and c2.x == 4 and c3.x == 4 and c4.x == 4)
assert((vector.create(0.5, 0, 0) // 0.1).x == 4)
assert((vector.create(0.5, 0, 0) // vector.create(0.1, 0.1, 0.1)).x == 4)
assert((0.5 // vector.create(0.1, 0.1, 0.1)).x == 4)
return 1
)",
        /*enableCodegen=*/false,
        /*optimizationLevel=*/1,
        /*checkResultOne=*/true,
        /*requireCodegen=*/false,
        /*sandbox=*/false
    );
    runNanTagScript(
        L,
        "=NaNTagFloatVectorIdivPrecisionO2",
        R"(
local nums = { 0.5, 0.1 }
local a = vector.create(nums[1], 0, 0)
local b = vector.create(nums[2], nums[2], nums[2])
assert((a // 0.1).x == 4 and (a // nums[2]).x == 4 and (a // b).x == 4 and (nums[1] // b).x == 4)
return 1
)",
        /*enableCodegen=*/false,
        /*optimizationLevel=*/2,
        /*checkResultOne=*/true,
        /*requireCodegen=*/false,
        /*sandbox=*/false
    );
}
#endif

#if LUA_VECTOR_DOUBLE == 1
TEST_CASE("NaNTagDoubleVectorOwnerLocal")
{
    LuauStatePtr state = makeTestState();
    lua_State* L = state.get();
    registerVectorHelpers(L);

    const char* source = R"(
local big = 2 ^ 40
local vSample = vector.create(big + 1, big + 2, big + 3)

local function truthyCheck(x: any, fallback: vector): (boolean, vector, string)
    return not x, if x then vector.create(1, 2, 3, 4) else fallback, type(x)
end
local fb = vector.create(9, 8, 7, 6)
for _, case in { {nil, true, fb, "nil"}, {false, true, fb, "boolean"}, {true, false, vector.create(1, 2, 3, 4), "boolean"}, {vSample, false, vector.create(1, 2, 3, 4), "vector"} } do
    local inv, sel, ty = truthyCheck(case[1], fb)
    assert(inv == case[2] and sel == case[3] and ty == case[4])
end

local t = { [vector.create(1, 2, 0, 0)] = "zero" }
assert(t[vector.create(1, 2, -0.0, -0.0)] == "zero")

local barrierTbl, upvalVec = {}, vector.create(0, 0, 0, 0)
local function storeIntoBarrier(i: number)
    local v = vector.create(i, i + 1, big + i, big + i)
    barrierTbl[i] = v
    upvalVec = v
end
collectgarbage()
for i = 1, 150 do
    if i % 10 == 0 then gcstep() end
    storeIntoBarrier(i)
end
collectgarbage()
for i = 1, 150 do assert(barrierTbl[i] == vector.create(i, i + 1, big + i, big + i)) end
assert(upvalVec == vector.create(150, 151, big + 150, big + 150))

local liveK, liveV = vector.create(7, 8, big + 42, big + 42), vector.create(11, 12, big + 99, big + 99)
local wk, wv, wkv = setmetatable({}, { __mode = "k" }), setmetatable({}, { __mode = "v" }), setmetatable({}, { __mode = "kv" })
wk[liveK], wv["keepV"], wkv[liveK] = "keepK", liveV, liveV
for i = 1, 64 do
    wk[vector.create(1, 2, big + 1000 + i, big + 1000 + i)] = i
    wv[i] = vector.create(4, 5, big + 2000 + i, big + 2000 + i)
    wkv[vector.create(7, 8, big + 3000 + i, big + 3000 + i)] = vector.create(10, 11, big + 4000 + i, big + 4000 + i)
end
wk[{}] = vector.create(1, 2, big + 9001, big + 9001)
wv[vector.create(1, 2, big + 9002, big + 9002)] = {}
collectgarbage()
assert(wk[liveK] == "keepK" and wv["keepV"] == liveV and wkv[liveK] == liveV)
local function countKeys(tbl) local n = 0; for _ in pairs(tbl) do n += 1 end; return n end
assert(countKeys(wk) == 65 and countKeys(wv) == 65 and countKeys(wkv) == 65)

local function checkLazySpillLen()
    local keep = {}
    local tbl = {}
    return #tbl, tbl, keep
end
for _ = 1, 2 do
    local len, t1, t2 = checkLazySpillLen()
    assert(len == 0 and type(t1) == "table" and type(t2) == "table" and t1 ~= t2)
end
return 1
)";

    runNanTagScript(L, "=NaNTagDoubleVectorOwnerLocal", source, codegen, 2, true, true);
}

TEST_CASE("OwnerLocalDoublesInvariantsAndScalarZeroCost")
{
    static_assert(sizeof(TValue) == 16, "Owner-local double TValue must remain 16 bytes");
    static_assert(sizeof(LuaNode) == 32, "Owner-local double LuaNode must remain 32 bytes");
    static_assert(sizeof(LuaTable) == 48, "Owner-local double LuaTable must remain 48 bytes");
    static_assert(sizeof(UpVal) == 40, "Owner-local double UpVal must remain 40 bytes");
    static_assert(LUA_TVECTOR == 4 && LUA_TVECTOR < LUA_TSTRING, "Owner-local double LUA_TVECTOR must be non-collectable tag 4");
    static_assert(LUA_NANTAG_DOUBLE_VEC == 0xffffff84u, "Double vector NaN-tag must be 0xffffff84");

    LuauStatePtr state = makeTestState(/*openLibs=*/false);
    lua_State* L = state.get();
    CHECK_EQ(L->stacklanes, nullptr);
    CHECK_EQ(L->global->hasdoublevectors, 0u);
    CHECK_EQ(L->global->upvallanereserve.reserved, 0u);
    CHECK_EQ(L->global->objlanes.count, 0u);

    luaL_openlibs(L);
    // luaopen_vector registers vector.zero/vector.one without allocating L->stacklanes or latching hasdoublevectors
    CHECK_EQ(L->stacklanes, nullptr);
    CHECK_EQ(L->global->hasdoublevectors, 0u);
    uint32_t baseObjLanes = L->global->objlanes.count;
    CHECK_EQ(baseObjLanes, 1u);

    luaL_sandbox(L);
    luaL_sandboxthread(L);
    CHECK_EQ(L->stacklanes, nullptr);
    CHECK_EQ(L->global->hasdoublevectors, 0u);
    CHECK_EQ(L->global->upvallanereserve.reserved, 0u);
    CHECK_EQ(L->global->objlanes.count, baseObjLanes);

    const char* scalarSrc = R"(
local function makeAdder(base: number)
    local acc = base
    return function(x: number)
        acc += x
        return acc
    end
end
local f = makeAdder(10)
local t = {}
for i = 1, 64 do
    t[i] = f(i)
end
table.sort(t, function(a, b) return a > b end)
table.move(t, 1, 32, 17)
local co = coroutine.create(function(n)
    local s = 0
    for i = 1, n do
        s += coroutine.yield(i)
    end
    return s
end)
local ok, v = coroutine.resume(co, 3)
assert(ok and v == 1)
ok, v = coroutine.resume(co, 10)
assert(ok and v == 2)
ok, v = coroutine.resume(co, 20)
assert(ok and v == 3)
ok, v = coroutine.resume(co, 30)
assert(ok and v == 60)
return t[1]
)";
    loadNanTagScript(L, "=ScalarZeroCost", scalarSrc, codegen);
    REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
    CHECK_EQ(L->stacklanes, nullptr);
    CHECK_EQ(L->global->hasdoublevectors, 0u);
    CHECK_EQ(L->global->upvallanereserve.reserved, 0u);
    CHECK_EQ(L->global->upvallanereserve.freecount, 0u);
    CHECK_EQ(L->global->objlanes.count, baseObjLanes);

    lua_State* co = lua_newthread(L);
    CHECK_EQ(co->stacklanes, nullptr);
    lua_pushvector3(co, 1.25, -2.5, 3.75);
    CHECK_EQ(L->global->hasdoublevectors, 1u);
    CHECK(co->stacklanes != nullptr);
    CHECK_EQ(L->stacklanes, nullptr);
#if LUA_VECTOR_SIZE == 3
    CHECK_EQ(vvalue(co->top - 1)[3], 0.0);
#endif
    lua_resetthread(co);
    CHECK_EQ(co->stacklanes, nullptr);
    CHECK_EQ(L->stacklanes, nullptr);

    luaC_validate(L);
}

TEST_CASE("OwnerLocalDoublesOomInjection")
{
    const char* scenarios[] = {
        // 1. ensureStackLanes with live open upvalue
        R"(
local x = 42
local function getX() return x end
local v = vector.create(1, 2, 3)
return v.x + getX()
)",
        // 2. luaF_findupval reserve allocation (> UPVAL_LANE_KEEP_FREE)
        R"(
local fns = {}
for i = 1, 22 do
    local v = vector.create(i, i + 1, i + 2)
    fns[i] = function() return v end
end
return fns[22]().x
)",
        // 3. luaV_prepareResizeTableLanes across array & hash vector values and vector keys
        R"(
local t = {}
for i = 1, 36 do
    t[i] = vector.create(i, i * 2, i * 3)
    t[vector.create(i, -i, 1)] = vector.create(0, i, 2)
end
return t[36].z
)",
        // 4. luaD_reallocstack with active stacklanes and live open vector upvalues
        R"(
local function rec(n, v)
    local cap = v + vector.create(1, 2, 3)
    local function readCap() return cap end
    if n <= 0 then
        return readCap().x
    end
    return rec(n - 1, cap) + readCap().y
end
return rec(32, vector.create(1, 1, 1))
)",
        // 5. luaV_clonetablelanes on array + hash double-vector table
        R"(
local src = {}
for i = 1, 16 do
    src[i] = vector.create(i, i + 0.5, i + 0.25)
    src[vector.create(i, 1, 2)] = vector.create(3, 4, i)
end
local dst = table.clone(src)
return dst[16].x
)",
        // 6. Closed upvalue first vector write
        R"(
local function makeBox()
    local u: any = 1
    return function(v)
        u = v
        return u
    end
end
local box = makeBox()
return box(vector.create(9, 8, 7)).x
)",
    };

    for (const char* src : scenarios)
    {
        std::string bc = compileNanTagScript(src);
        bool sawSuccess = false;

        for (int failAt = 1; failAt <= 64; ++failAt)
        {
            OomAllocState st;
            {
                LuauStatePtr state = makeTestState(true, oomAlloc, &st);
                lua_State* L = state.get();
                REQUIRE(L != nullptr);
                loadNanTagBytecode(L, "=OomScenario", bc, codegen);

                st.active = true;
                st.failAt = failAt;
                int status = lua_pcall(L, 0, 1, 0);
                st.active = false;

                if (status == LUA_OK)
                {
                    sawSuccess = true;
                }
                else
                {
                    CHECK_EQ(status, LUA_ERRMEM);
                    CHECK(st.triggered);
                }

                luaC_validate(L);
                lua_gc(L, LUA_GCCOLLECT, 0);
                luaC_validate(L);
            }
            CHECK_EQ(st.liveBytes, 0u);

            if (sawSuccess)
                break;
        }
        CHECK(sawSuccess);
    }

    // Full UpValLaneReserve and ObjLaneMap reclamation on clean GC sweep
    {
        OomAllocState st;
        {
            LuauStatePtr state = makeTestState(true, oomAlloc, &st);
            lua_State* L = state.get();
            uint32_t baseObjLanes = L->global->objlanes.count;
            const char* cleanupSrc = R"(
do
    local fns = {}
    local tbls = {}
    for i = 1, 24 do
        local v = vector.create(i, i + 1, i + 2)
        fns[i] = function() return v end
        tbls[i] = { v, [v] = v }
    end
    assert(fns[24]().x == 24 and tbls[24][1].z == 26)
end
)";
            loadNanTagScript(L, "=Cleanup", cleanupSrc, /*enableCodegen=*/false);
            REQUIRE(lua_pcall(L, 0, 0, 0) == 0);
            lua_gc(L, LUA_GCCOLLECT, 0);
            lua_gc(L, LUA_GCCOLLECT, 0);
            CHECK_EQ(L->global->upvallanereserve.reserved, 0u);
            CHECK(L->global->upvallanereserve.freecount <= UPVAL_LANE_KEEP_FREE);
            CHECK_EQ(L->global->objlanes.count, baseObjLanes);
        }
        CHECK_EQ(st.liveBytes, 0u);
    }
}

TEST_CASE("OwnerLocalDoublesOwnershipAndCodeGenStress")
{
    ScopedFastFlag sffClasses{FFlag::DebugLuauUserDefinedClasses, true};
    ScopedFastFlag sffClassesRt{FFlag::DebugLuauUserDefinedClassesRuntime, true};

    LuauStatePtr state = makeTestState();
    lua_State* L = state.get();

    lua_setlightuserdataname(L, 3, "Lud96_3");
    lua_setfathandlename(L, 1, "FatSlice1");

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            uint32_t words[3];
            words[0] = uint32_t(luaL_checkunsigned(L, 1));
            words[1] = 0x12345678u;
            words[2] = uint32_t(luaL_checkunsigned(L, 2));
            lua_pushvaluetype(L, words, sizeof(words), 3);
            return 1;
        },
        "makeLud96"
    );
    lua_setglobal(L, "makeLud96");

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            uint32_t sub = uint32_t(luaL_checkunsigned(L, 2));
            lua_pushfathandle(L, 1, sub, 1);
            return 1;
        },
        "makeFat"
    );
    lua_setglobal(L, "makeFat");

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            int n = luaL_checkinteger(L, 1);
            if (n == 0)
                return 0;
            for (int i = 0; i < n; ++i)
            {
#if LUA_VECTOR_SIZE == 4
                lua_pushvector(L, double(i + 1), double(i + 10), double(i + 100), double(i + 1000));
#else
                lua_pushvector(L, double(i + 1), double(i + 10), double(i + 100));
#endif
            }
            return n;
        },
        "cReturnVecs"
    );
    lua_setglobal(L, "cReturnVecs");

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            const double* v = lua_tovector(L, 1);
            if (!v)
                luaL_error(L, "expected vector");
#if LUA_VECTOR_SIZE == 3
            lua_pushboolean(L, v[3] == 0.0);
#else
            lua_pushboolean(L, true);
#endif
            return 1;
        },
        "checkHiddenWZero"
    );
    lua_setglobal(L, "checkHiddenWZero");

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            lua_gc(L, LUA_GCCOLLECT, 0);
            luaC_validate(L);
            return 0;
        },
        "gcAndValidate"
    );
    lua_setglobal(L, "gcAndValidate");

    const char* source = R"(
local big = 1099511627776 -- 2^40

-- 1. Loop-carried STORE_DOUBLE_VEC in-place overwrite must not alias copied locals
local function loopAliasing(n: number)
    local a = vector.create(1, 2, 3, 4)
    local b = a
    local step = vector.create(1, 2, 3, 4)
    for i = 1, n do
        a = a + step
    end
    return a, b
end
local a1, b1 = loopAliasing(200)
assert(b1 == vector.create(1, 2, 3, 4))
assert(a1 == vector.create(201, 402, 603, 804))
assert(checkHiddenWZero(a1) and checkHiddenWZero(b1))

-- 2. GETIMPORT constant safety (vector.zero / vector.one)
local function useImports()
    local z = vector.zero
    local o = vector.one
    z = z + vector.create(5, 6, 7)
    o = o * 10
    return z, o, vector.zero, vector.one
end
local iz, io, rz, ro = useImports()
assert(iz == vector.create(5, 6, 7) and io.x == 10 and io.y == 10 and io.z == 10)
assert(rz == vector.zero and rz.x == 0 and rz.y == 0 and rz.z == 0)
assert(ro == vector.one and ro.x == 1 and ro.y == 1 and ro.z == 1)

-- 3. FASTCALL3 aliased destination (vector.lerp / vector.clamp)
local function fastcallAlias()
    local a = vector.create(10, 20, 30)
    local b = vector.create(2, 4, 6)
    local savedA = a
    a = vector.lerp(b, a, 0.5)
    assert(savedA == vector.create(10, 20, 30))
    assert(a == vector.create(6, 12, 18))
    a = vector.clamp(a, vector.create(7, 0, 0), vector.create(100, 10, 100))
    assert(a == vector.create(7, 10, 18))
    a = vector.lerp(a, a, 0.25)
    assert(a == vector.create(7, 10, 18))
end
fastcallAlias()

-- 4. C-function 0, 1, and multi-result vector returns (tests C-epilog nresults==1 & callEpilogC)
local function testCCalls()
    local r0 = cReturnVecs(0)
    assert(r0 == nil)
    local r1 = cReturnVecs(1)
    assert(r1 == vector.create(1, 10, 100, 1000))
    local m1, m2, m3 = cReturnVecs(3)
    assert(m1 == vector.create(1, 10, 100, 1000))
    assert(m2 == vector.create(2, 11, 101, 1001))
    assert(m3 == vector.create(3, 12, 102, 1002))
end
testCCalls()

-- 5. SETLIST (fixed & MULTRET), FORGLOOP array iteration, table.move/sort/clone/clear/unpack/pack/select/varargs
local function multiVecs()
    return vector.create(10, 20, 30), vector.create(40, 50, 60), vector.create(70, 80, 90)
end
local fixedList = {
    vector.create(1, 2, 3),
    vector.create(4, 5, 6),
    vector.create(7, 8, 9),
    vector.create(10, 11, 12),
    vector.create(13, 14, 15),
    vector.create(16, 17, 18),
}
local multList = { vector.create(0, 0, 0), multiVecs() }
assert(#fixedList == 6 and fixedList[6] == vector.create(16, 17, 18))
assert(#multList == 4 and multList[4] == vector.create(70, 80, 90))

local sumX = 0
for i, v in pairs(fixedList) do
    sumX += v.x
    v = v + vector.create(999, 999, 999)
end
assert(sumX == 1 + 4 + 7 + 10 + 13 + 16)
assert(fixedList[1] == vector.create(1, 2, 3) and fixedList[6] == vector.create(16, 17, 18))

local arr = {}
for i = 1, 32 do
    arr[i] = vector.create(33 - i, big + i, i * 0.5)
end
local cloned = table.clone(arr)
table.move(arr, 1, 20, 5)
assert(arr[5] == cloned[1] and arr[24] == cloned[20])
table.move(arr, 5, 24, 1)
assert(arr[1] == cloned[1] and arr[20] == cloned[20])
table.sort(cloned, function(u, v) return u.x < v.x end)
for i = 1, 32 do
    assert(cloned[i].x == i and checkHiddenWZero(cloned[i]))
end
local u1, u2, u3 = table.unpack(cloned, 1, 3)
assert(u1.x == 1 and u2.x == 2 and u3.x == 3)
local packed = table.pack(u3, u2, u1)
assert(packed.n == 3 and packed[1].x == 3 and packed[3].x == 1)
assert(select(2, u1, u2, u3) == u2)
local function varargBounce(...)
    local t = { ... }
    return t[2], ...
end
local vb1, vb2, vb3 = varargBounce(u1, u2, u3)
assert(vb1 == u2 and vb2 == u1 and vb3 == u2)
table.clear(arr)
assert(#arr == 0 and arr[1] == nil)

-- 6. pcall / xpcall and coroutine yield/resume passing double vectors
local okP, pv = pcall(function(v) return v + vector.create(1, 2, 3) end, vector.create(10, 20, 30))
assert(okP and pv == vector.create(11, 22, 33))
local okX, xv = xpcall(function() return vector.create(5, 6, 7) end, function(e) return e end)
assert(okX and xv == vector.create(5, 6, 7))

-- 7. GC atomic() closing a dead coroutine's open vector upvalues
local escapedRead, escapedWrite
do
    local co = coroutine.create(function()
        local uv = vector.create(big + 7, 11, 13)
        escapedRead = function() return uv end
        escapedWrite = function(nv) uv = nv end
        coroutine.yield(uv)
        return uv
    end)
    local ok, yv = coroutine.resume(co)
    assert(ok and yv == vector.create(big + 7, 11, 13))
end
gcAndValidate()
assert(escapedRead() == vector.create(big + 7, 11, 13))
escapedWrite(vector.create(big + 99, 22, 33))
gcAndValidate()
assert(escapedRead() == vector.create(big + 99, 22, 33))

-- 8. Cross-coroutine open-upvalue vector writes (main -> co1 and co2 -> co1)
local writeToCo1
local co1 = coroutine.create(function()
    local uv = vector.create(1, 2, 3)
    writeToCo1 = function(nv) uv = nv end
    coroutine.yield(uv)
    local mid = uv
    coroutine.yield(mid)
    return uv
end)
local ok1, first1 = coroutine.resume(co1)
assert(ok1 and first1 == vector.create(1, 2, 3))
writeToCo1(vector.create(100, 200, 300))
local ok2, mid1 = coroutine.resume(co1)
assert(ok2 and mid1 == vector.create(100, 200, 300))
local co2 = coroutine.create(function()
    writeToCo1(vector.create(400, 500, 600))
    return true
end)
local ok3 = coroutine.resume(co2)
assert(ok3)
local ok4, final1 = coroutine.resume(co1)
assert(ok4 and final1 == vector.create(400, 500, 600))

-- 9. Inline 16B double-vector keys (TableLanes) + 96-bit fastlud + fat-handle coexistence in the same hash table across rehashes & clone
local ownerBuf = buffer.create(64)
local mixed = {}
local vecKeys = {}
local ludKeys = {}
local fatKeys = {}
for i = 1, 48 do
    local vk = vector.create(big + i, i * 1.5, -i)
    local lk = makeLud96(i * 17, i * 31)
    local fk = makeFat(ownerBuf, i)
    vecKeys[i] = vk
    ludKeys[i] = lk
    fatKeys[i] = fk
    mixed[vk] = vector.create(i, i + 1, i + 2)
    mixed[lk] = vector.create(i + 10, i + 20, i + 30)
    mixed[fk] = vector.create(i + 100, i + 200, i + 300)
end
gcAndValidate()
local mixedClone = table.clone(mixed)
for i = 1, 48 do
    assert(mixed[vecKeys[i]] == vector.create(i, i + 1, i + 2))
    assert(mixed[ludKeys[i]] == vector.create(i + 10, i + 20, i + 30))
    assert(mixed[fatKeys[i]] == vector.create(i + 100, i + 200, i + 300))
    assert(mixedClone[vecKeys[i]] == vector.create(i, i + 1, i + 2))
    assert(mixedClone[ludKeys[i]] == vector.create(i + 10, i + 20, i + 30))
    assert(mixedClone[fatKeys[i]] == vector.create(i + 100, i + 200, i + 300))
end
local countMixed = 0
for k, v in pairs(mixed) do
    countMixed += 1
    assert(type(v) == "vector" and checkHiddenWZero(v))
end
assert(countMixed == 48 * 3)
table.clear(mixed)
assert(next(mixed) == nil)
gcAndValidate()

-- 10. LuauClass / LuauObject private and public double-vector fields
class VecBody
    public pos: vector
    private _vel: vector

    public function __init(self, p: vector, v: vector)
        self.pos = p
        self._vel = v
    end

    public function step(self, dt: number)
        self.pos = self.pos + self._vel * dt
        self._vel = self._vel + vector.create(0, -1, 0) * dt
    end

    public function getVel(self): vector
        return self._vel
    end

    public function setVel(self, v: vector)
        self._vel = v
    end
end

local body = VecBody(vector.create(big + 1, 2, 3), vector.create(4, 5, 6))
for i = 1, 10 do
    body:step(0.5)
    if i == 5 then gcAndValidate() end
end
local finalVel = body:getVel()
assert(finalVel == vector.create(4, 0, 6))
body:setVel(vector.create(big + 50, 60, 70))
gcAndValidate()
assert(body:getVel() == vector.create(big + 50, 60, 70))
assert(checkHiddenWZero(body.pos) and checkHiddenWZero(body:getVel()))

-- 11. Zero-result MULTRET calls and generic FORGLOOP tail clobbers before vector overwrites
local function tailClobberVectors(t, n)
    local v = vector.create(1, 2, 3)
    local saved = v
    local packed = { vector.create(4, 5, 6), cReturnVecs(n) }
    v = vector.create(big + 7, 8, 9)
    for k, elem in next, t do
        if type(elem) == "vector" then
            packed[k] = elem + vector.create(1, 1, 1)
        end
    end
    local after = vector.create(10, 11, 12)
    return v, saved, after, packed
end
local tcSrc = { a = vector.create(2, 3, 4), b = 123 }
local tv1, tsaved, tafter, tpacked = tailClobberVectors(tcSrc, 0)
assert(tsaved == vector.create(1, 2, 3))
assert(tv1 == vector.create(big + 7, 8, 9) and tafter == vector.create(10, 11, 12))
assert(tpacked[1] == vector.create(4, 5, 6) and tpacked.a == vector.create(3, 4, 5))
gcAndValidate()

return 1
)";

    runNanTagScript(L, "=OwnerLocalDoublesStress", source, codegen, 2, true, false, false);

    if (codegen)
    {
        ScopedFastFlag limitRegs{FFlag::DebugCodegenLimitRegs, true};
        const char* fastcall3Stress = R"(
local bxor = bit32.bxor
local sub = string.sub
local lerp = vector.lerp

local function testFastcall3Spill(s: string, x: number, a: vector, b: vector): (string, number, vector, vector)
    local k1 = bxor(x, 0x11)
    local k2 = bxor(x, 0x22)
    local k3 = bxor(x, 0x33)
    local k4 = bxor(x, 0x44)
    local k5 = bxor(x, 0x55)
    local k6 = bxor(x, 0x66)
    local part = sub(s, 2, 4)
    local tbl = {}
    rawset(tbl, 1, a)
    local mixed = lerp(tbl[1], b, 0.5)
    return part, k1 + k2 + k3 + k4 + k5 + k6, mixed, tbl[1]
end

local p, sum, v, stored = testFastcall3Spill("abcdef", 7, vector.create(1, 3, 5), vector.create(3, 5, 7))
assert(p == "bcd")
assert(sum == (0x16 + 0x25 + 0x34 + 0x43 + 0x52 + 0x61))
assert(v == vector.create(2, 4, 6) and stored == vector.create(1, 3, 5))
return 1
)";
        runNanTagScript(L, "=OwnerLocalDoublesFastcall3Spill", fastcall3Stress, true, 2, true, true, false);
    }

    luaC_validate(L);
}

TEST_CASE("DualModeDoubleVectorLatch")
{
    auto runVectorCase = [&](const char* src, double expected, bool expectPreLoadLatch = false, bool constFolder = false)
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();
        CHECK_EQ(L->global->hasdoublevectors, 0u);
        loadNanTagScript(L, "=DualModeLatch", src, codegen, 2, false, constFolder);
        CHECK_EQ(L->global->hasdoublevectors, expectPreLoadLatch ? 1u : 0u);
        int status = lua_pcall(L, 0, 1, 0);
        if (status != 0)
            FAIL_CHECK(std::string(lua_tostring(L, -1)));
        REQUIRE(status == 0);
        CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(expected));
        CHECK_EQ(L->global->hasdoublevectors, 1u);
        luaC_validate(L);
    };

    // 1. vector.zero / vector.one read transitions across all direct-table and hash-node interpreter fast paths
    runVectorCase(
        "local function getZero(t) return t.zero end\n"
        "local v = getZero(vector)\n"
        "return v.x + v.y + v.z + (vector.one.x * 2)\n",
        2.0
    );
    runVectorCase(
        "local function sum(u, ...)\n"
        "    return u.x + u.y + u.z\n"
        "end\n"
        "local v = vector.one\n"
        "return sum(v)\n",
        3.0
    );
    runVectorCase(
        "local function args(...)\n"
        "    return ...\n"
        "end\n"
        "local k = args('one')\n"
        "local v = vector[k]\n"
        "return v.x + v.y + v.z\n",
        3.0
    );
    runVectorCase(
        "local v = rawget(vector, 'one')\n"
        "return v.x + v.y + v.z\n",
        3.0
    );
    runVectorCase(
        "local sum = 0\n"
        "for _, v in pairs(vector) do\n"
        "    if type(v) == 'vector' then\n"
        "        sum += v.x + v.y + v.z + 1\n"
        "    end\n"
        "end\n"
        "return sum\n",
        5.0
    );
    runVectorCase(
        "local t = table.clone(vector)\n"
        "local v = t.one\n"
        "return v.x + v.y\n",
        2.0
    );
    runVectorCase(
        "local function f() return zero + one end\n"
        "setfenv(f, vector)\n"
        "local v = f()\n"
        "return v.x + v.y + v.z\n",
        3.0
    );
    runVectorCase(
        "local t = { m = vector.one }\n"
        "local ok = pcall(function() return t:m() end)\n"
        "assert(not ok)\n"
        "return (t.m + vector.one).x\n",
        2.0
    );

    // 2. vector.create paths: FASTCALL3, indirect C call, pcall (FASTPCALL)
    runVectorCase(
        "local function args(...)\n"
        "    return ...\n"
        "end\n"
        "local x, y, z = args(1.5, 2.5, 3.5)\n"
        "return vector.create(x, y, z).y\n",
        2.5
    );
    runVectorCase(
        "local function args(...)\n"
        "    return ...\n"
        "end\n"
        "local c = args(vector.create)\n"
        "local x, y, z = args(4, 5, 6)\n"
        "local v = c(x, y, z)\n"
        "return v.z\n",
        6.0
    );
    runVectorCase(
        "local ok, v = pcall(vector.create, 7, 8, 9)\n"
        "assert(ok and type(v) == 'vector')\n"
        "return v.x + v.z\n",
        16.0
    );

    // 3. Bytecode vector constant sets hasdoublevectors at load time via luaV_setprotovec
    runVectorCase(
        "local function sumXZ(v, ...)\n"
        "    return v.x + v.z\n"
        "end\n"
        "local v = vector.create(10, 20, 30) + vector.create(1, 2, 3)\n"
        "return sumXZ(v)\n",
        44.0,
        /*expectPreLoadLatch=*/true,
        /*constFolder=*/true
    );

    // 4. C lua_pushvector: before luau_execute AND inside a C callback invoked from scalar interpreter
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();
        CHECK_EQ(L->global->hasdoublevectors, 0u);
        lua_pushvector3(L, 2.0, 4.0, 6.0);
        CHECK_EQ(L->global->hasdoublevectors, 1u);
        lua_setglobal(L, "cvec");
        loadNanTagScript(L, "=DualModeLatch", "return cvec.x + cvec.y + cvec.z\n", codegen);
        REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
        CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(12.0));
        luaC_validate(L);
    }
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();
        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                lua_pushvector3(L, 3.0, 5.0, 7.0);
                return 1;
            },
            "makeVec"
        );
        lua_setglobal(L, "makeVec");
        CHECK_EQ(L->global->hasdoublevectors, 0u);
        loadNanTagScript(L, "=DualModeLatch", "local v = makeVec(); return v.x + v.y + v.z\n", codegen);
        CHECK_EQ(L->global->hasdoublevectors, 0u);
        REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
        CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(15.0));
        CHECK_EQ(L->global->hasdoublevectors, 1u);
        luaC_validate(L);
    }

    // 5. Userdata and inline valuetype direct __index returning a vector (LOP_GETUDATAKS)
    for (bool isValuetype : {false, true})
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();
        lua_callbacks(L)->useratom = [](lua_State* L, const char* s, size_t l) -> int16_t
        {
            if (l == 3 && memcmp(s, "Vec", 3) == 0)
                return 21;
            return -1;
        };
        const int kTag = 3;
        lua_newtable(L);
        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                lua_pushvector3(L, 1.0, 2.0, 3.0);
                return 1;
            },
            "ud_index"
        );
        lua_setfield(L, -2, "__index");
        auto directGet = [](lua_State* L, void* data, int atom, uint16_t* cachedslot, int utag)
        {
            if (atom == 21)
            {
                *cachedslot = 1;
                lua_pushvector3(L, 9.0, 10.0, 11.0);
            }
            else
            {
                lua_pushnil(L);
            }
        };
        if (isValuetype)
        {
            lua_setlightuserdatametatable(L, kTag);
            REQUIRE(lua_registerlightuserdatadirectaccess(L, kTag, directGet, nullptr, nullptr) == 1);
            int payload = 1234;
            lua_pushvaluetype(L, &payload, sizeof(payload), kTag);
        }
        else
        {
            lua_setuserdatametatable(L, kTag);
            REQUIRE(lua_registeruserdatadirectaccess(L, kTag, directGet, nullptr, nullptr) == 1);
            lua_newuserdatatagged(L, sizeof(int), kTag);
        }
        lua_setglobal(L, "myud");
        CHECK_EQ(L->global->hasdoublevectors, 0u);
        loadNanTagScript(
            L,
            "=DualModeLatch",
            "local function readVec(u)\n"
            "    local s = 0\n"
            "    for i = 1, 3 do s += u.Vec.z end\n"
            "    return s\n"
            "end\n"
            "return readVec(myud)\n",
            codegen
        );
        CHECK_EQ(L->global->hasdoublevectors, 0u);
        REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
        CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(33.0));
        CHECK_EQ(L->global->hasdoublevectors, 1u);
        luaC_validate(L);
    }

    // 6. cb.interrupt pushing a vector mid-scalar-execution triggers seamless latch switch
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();
        static int intHits = 0;
        intHits = 0;
        lua_callbacks(L)->interrupt = [](lua_State* L, int gc)
        {
            if (gc < 0 && ++intHits == 3)
            {
                lua_pushvector3(L, 2.0, 3.0, 4.0);
                lua_pop(L, 1);
            }
        };
        CHECK_EQ(L->global->hasdoublevectors, 0u);
        loadNanTagScript(
            L,
            "=DualModeLatch",
            "local function limit(...)\n"
            "    return ...\n"
            "end\n"
            "local s = 0\n"
            "local n = limit(8)\n"
            "for i = 1, n do s += i end\n"
            "local v = vector.create(s, 1, 2)\n"
            "return v.x + v.y + v.z\n",
            codegen
        );
        CHECK_EQ(L->global->hasdoublevectors, 0u);
        REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
        CHECK(intHits >= 3);
        CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(39.0));
        CHECK_EQ(L->global->hasdoublevectors, 1u);
        luaC_validate(L);
    }

    // 7. LOP_BREAK debugbreak callback pushing a vector switches cleanly without firing debugbreak twice
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();
        static int breakHits = 0;
        breakHits = 0;
        lua_callbacks(L)->debugbreak = [](lua_State* L, lua_Debug* ar)
        {
            ++breakHits;
            lua_pushvector3(L, 5.0, 6.0, 7.0);
            lua_pop(L, 1);
        };
        loadNanTagScript(
            L,
            "=DualModeLatch",
            "local a = 10\n"
            "local b = 20\n"
            "local v = vector.create(a, b, 3)\n"
            "return v.x + v.y + v.z\n",
            /*enableCodegen=*/false
        );
        lua_breakpoint(L, -1, 2, true);
        CHECK_EQ(L->global->hasdoublevectors, 0u);
        REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
        CHECK_EQ(breakHits, 1);
        CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(33.0));
        CHECK_EQ(L->global->hasdoublevectors, 1u);
        luaC_validate(L);
    }

    // 7b. LOP_BREAK debugbreak latch must clear initialop before subsequent CALL reentry
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();
        static int breakHits = 0;
        breakHits = 0;
        lua_callbacks(L)->debugbreak = [](lua_State* L, lua_Debug* ar)
        {
            ++breakHits;
            lua_pushvector3(L, 5.0, 6.0, 7.0);
            lua_pop(L, 1);
        };
        loadNanTagScript(
            L,
            "=DualModeLatchReentry",
            "local function callee(x)\n"
            "    return x + 1\n"
            "end\n"
            "local y = 10\n"
            "return callee(y)\n",
            /*enableCodegen=*/false,
            /*optimizationLevel=*/1
        );
        CHECK_EQ(lua_breakpoint(L, -1, 5, true), 5);
        CHECK_EQ(L->global->hasdoublevectors, 0u);
        REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
        CHECK_EQ(breakHits, 1);
        CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(11.0));
        CHECK_EQ(L->global->hasdoublevectors, 1u);
        luaC_validate(L);
    }

    // 8. Native-to-interpreter reentry transition while caller started with hasdoublevectors == 0
    if (Luau::CodeGen::isSupported())
    {
        const char* nativeCalleeSrc = R"(
return function(flag: any)
    local base = flag and 10 or 0
    local v = vector.create(base, base * 2, base * 3)
    if flag == true then
        return v + vector.create(base / 10, base / 5, base * 0.3)
    end
    return v + flag
end
)";
        std::string calleeBc = compileNanTagScript(nativeCalleeSrc);

        {
            LuauStatePtr state = makeTestState();
            lua_State* L = state.get();
            CHECK_EQ(L->global->hasdoublevectors, 0u);
            loadNanTagBytecode(L, "=NativeCallee", calleeBc, /*enableCodegen=*/true);
            REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
            lua_setglobal(L, "nativeCallee");
            CHECK_EQ(L->global->hasdoublevectors, 0u);

            loadNanTagScript(
                L,
                "=DualModeLatch",
                "local x = 0\n"
                "for i = 1, 4 do x += i end\n"
                "local r = nativeCallee(true)\n"
                "return x + r.x + r.y + r.z\n",
                /*enableCodegen=*/false
            );
            CHECK_EQ(L->global->hasdoublevectors, 0u);
            REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
            CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(76.0));
            CHECK_EQ(L->global->hasdoublevectors, 1u);
            luaC_validate(L);
        }

        {
            LuauStatePtr state = makeTestState();
            lua_State* L = state.get();
            loadNanTagBytecode(L, "=NativeCallee", calleeBc, /*enableCodegen=*/true);
            REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
            lua_setglobal(L, "nativeCallee");
            loadNanTagScript(
                L,
                "=DualModeLatch",
                "local tbl = setmetatable({}, {\n"
                "    __add = function(a, b)\n"
                "        return a * 2\n"
                "    end\n"
                "})\n"
                "local x = 0\n"
                "for i = 1, 4 do x += i end\n"
                "local r = nativeCallee(tbl)\n"
                "return x + r.x + r.y + r.z\n",
                /*enableCodegen=*/false
            );
            CHECK_EQ(L->global->hasdoublevectors, 0u);
            REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
            CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(130.0));
            CHECK_EQ(L->global->hasdoublevectors, 1u);
            luaC_validate(L);
        }
    }

    // SingleStep debugstep hook latching hasdoublevectors 0 -> 1 mid-chunk
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();
        CHECK_EQ(L->global->hasdoublevectors, 0u);

        int stepCount = 0;
        lua_callbacks(L)->userdata = &stepCount;
        lua_callbacks(L)->debugstep = [](lua_State* cbL, lua_Debug*)
        {
            int* count = static_cast<int*>(lua_callbacks(cbL)->userdata);
            (*count)++;
            if (*count == 2)
            {
                lua_checkstack(cbL, 2);
#if LUA_VECTOR_SIZE == 4
                lua_pushvector(cbL, 1.5, 2.5, 3.5, 4.5);
#else
                lua_pushvector(cbL, 1.5, 2.5, 3.5);
#endif
                lua_setglobal(cbL, "injected");
            }
        };
        lua_singlestep(L, 1);

        loadNanTagScript(
            L,
            "=DualModeSingleStep",
            "local x = 1 + 2\n"
            "local y = x + 3\n"
            "local u = _G.injected\n"
            "local v = u + u\n"
            "return x + y, v\n",
            /*enableCodegen=*/false,
            /*optLevel=*/2,
            /*nativeRun=*/false,
            /*constFolder=*/false
        );
        CHECK_EQ(L->global->hasdoublevectors, 0u);
        REQUIRE(lua_pcall(L, 0, 2, 0) == 0);
        CHECK(stepCount > 2);
        CHECK_EQ(L->global->hasdoublevectors, 1u);
        CHECK_EQ(lua_tonumber(L, -2), doctest::Approx(9.0));
        const LUA_VECTOR_TYPE* v = lua_tovector(L, -1);
        REQUIRE(v != nullptr);
        CHECK_EQ(v[0], doctest::Approx(3.0));
        CHECK_EQ(v[1], doctest::Approx(5.0));
        CHECK_EQ(v[2], doctest::Approx(7.0));
#if LUA_VECTOR_SIZE == 4
        CHECK_EQ(v[3], doctest::Approx(9.0));
#endif
        luaC_validate(L);
    }

    // 9. Single-fire cb.interrupt(L, -1) across latch transitions on every interruptible opcode
    {
        auto hasOpcode = [](auto& self, const Proto* p, LuauOpcode op) -> bool
        {
            for (int i = 0; i < p->sizecode; ++i)
            {
                if (LUAU_INSN_OP(p->code[i]) == op)
                    return true;
            }
            for (int i = 0; i < p->sizep; ++i)
            {
                if (self(self, p->p[i], op))
                    return true;
            }
            return false;
        };

        auto verifyInterruptLatch = [&](const char* name,
                                        const char* src,
                                        int optLevel,
                                        double baseExpected,
                                        double latchedExpected,
                                        std::initializer_list<LuauOpcode> requiredOps)
        {
            std::string bc = compileNanTagScript(src, optLevel, /*vectorConstFolder=*/false);

            int baseHits = 0;
            {
                LuauStatePtr state = makeTestState();
                lua_State* L = state.get();
                luaL_sandbox(L);
                luaL_sandboxthread(L);
                lua_pushvalue(L, LUA_GLOBALSINDEX);
                lua_setglobal(L, "_G");
                loadNanTagBytecode(L, name, bc, /*enableCodegen=*/false);

                const Proto* root = clvalue(L->top - 1)->l.p;
                for (LuauOpcode op : requiredOps)
                    REQUIRE(hasOpcode(hasOpcode, root, op));

                lua_callbacks(L)->userdata = &baseHits;
                lua_callbacks(L)->interrupt = [](lua_State* cbL, int gc)
                {
                    if (gc < 0)
                        (*static_cast<int*>(lua_callbacks(cbL)->userdata))++;
                };

                CHECK_EQ(L->global->hasdoublevectors, 0u);
                REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
                REQUIRE(baseHits > 0);
                CHECK_EQ(L->global->hasdoublevectors, 0u);
                CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(baseExpected));
                lua_pop(L, 1);
                luaC_validate(L);
            }

            struct InterruptCtx
            {
                int hits = 0;
                int injectAt = 0;
            };

            for (int targetHit = 1; targetHit <= baseHits; ++targetHit)
            {
                LuauStatePtr state = makeTestState();
                lua_State* L = state.get();
                luaL_sandbox(L);
                luaL_sandboxthread(L);
                lua_pushvalue(L, LUA_GLOBALSINDEX);
                lua_setglobal(L, "_G");
                loadNanTagBytecode(L, name, bc, /*enableCodegen=*/false);

                InterruptCtx ctx{0, targetHit};
                lua_callbacks(L)->userdata = &ctx;
                lua_callbacks(L)->interrupt = [](lua_State* cbL, int gc)
                {
                    if (gc >= 0)
                        return;
                    InterruptCtx* c = static_cast<InterruptCtx*>(lua_callbacks(cbL)->userdata);
                    c->hits++;
                    if (c->hits == c->injectAt)
                    {
                        lua_checkstack(cbL, 2);
                        lua_pushvector3(cbL, 1.5, 2.5, 3.5);
                        lua_setglobal(cbL, "inj");
                    }
                };

                CHECK_EQ(L->global->hasdoublevectors, 0u);
                REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
                CHECK_EQ(ctx.hits, baseHits);
                CHECK_EQ(L->global->hasdoublevectors, 1u);
                double expected = targetHit < baseHits ? latchedExpected : baseExpected;
                CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(expected));
                lua_pop(L, 1);

                lua_getglobal(L, "inj");
                CHECK(lua_isvector(L, -1));
                lua_pop(L, 1);
                luaC_validate(L);
            }
        };

        verifyInterruptLatch(
            "=LatchCallRetFastpcall",
            "local function f(x)\n"
            "    return x + 1\n"
            "end\n"
            "local ok, a = pcall(f, 4)\n"
            "local b = f(5)\n"
            "local k = 'in' .. 'j'\n"
            "local v = _G[k]\n"
            "return (ok and a or 0) + b + (v and v.x + v.y + v.z or 0)\n",
            /*optLevel=*/2,
            11.0,
            18.5,
            {LOP_CALL, LOP_RETURN, LOP_FASTPCALL}
        );

        verifyInterruptLatch(
            "=LatchLoops",
            "local s = 0\n"
            "for i = 1, 5 do\n"
            "    s += i\n"
            "end\n"
            "local t = {10, 20}\n"
            "for _, x in ipairs(t) do\n"
            "    s += x\n"
            "end\n"
            "local n = 0\n"
            "while n < 5 do\n"
            "    n += 1\n"
            "    s += n\n"
            "end\n"
            "local k = 'in' .. 'j'\n"
            "local v = _G[k]\n"
            "return s + (v and v.x + v.y + v.z or 0)\n",
            /*optLevel=*/1,
            60.0,
            67.5,
            {LOP_FORNLOOP, LOP_FORGLOOP, LOP_JUMPBACK}
        );

        std::string jumpxSrc = "local s = 0\nlocal n = 0\nwhile n < 2 do\n    n += 1\n";
        for (int i = 0; i < 12000; ++i)
            jumpxSrc += "    if n < 0 then s += 1 end\n";
        jumpxSrc += "    s += n\nend\nlocal k = 'in' .. 'j'\nlocal v = _G[k]\nreturn s + (v and v.x + v.y + v.z or 0)\n";
        verifyInterruptLatch("=LatchJumpX", jumpxSrc.c_str(), /*optLevel=*/0, 3.0, 10.5, {LOP_JUMPX});
    }

    // 10. VM_CHECK_GC(L) GC-interrupt (gc >= 0) latch inside LOP_FORGLOOP without double-interrupt
    {
        struct GcLatchCtx
        {
            int negHits = 0;
            int gcHits = 0;
            bool injected = false;
        };

        const char* src = "gcTbl = {10, 20}\n"
                          "local sum = 0\n"
                          "armGc()\n"
                          "for i, v in ipairs(gcTbl) do\n"
                          "    if type(v) == 'vector' then\n"
                          "        sum += v.x + v.y + v.z\n"
                          "    else\n"
                          "        sum += v\n"
                          "    end\n"
                          "end\n"
                          "return sum\n";
        std::string bc = compileNanTagScript(src, /*optimizationLevel=*/2, /*vectorConstFolder=*/false);

        auto registerArmGc = [](lua_State* L)
        {
            lua_pushcfunction(
                L,
                [](lua_State* cL) -> int
                {
                    cL->global->GCthreshold = cL->global->totalbytes;
                    return 0;
                },
                "armGc"
            );
            lua_setglobal(L, "armGc");
        };

        int baseNeg = 0;
        {
            LuauStatePtr state = makeTestState();
            lua_State* L = state.get();
            luaL_sandbox(L);
            luaL_sandboxthread(L);
            lua_pushcfunction(
                L,
                [](lua_State*) -> int
                {
                    return 0;
                },
                "armGc"
            );
            lua_setglobal(L, "armGc");
            loadNanTagBytecode(L, "=GcLatchBaseline", bc, /*enableCodegen=*/false);
            lua_callbacks(L)->userdata = &baseNeg;
            lua_callbacks(L)->interrupt = [](lua_State* cbL, int gc)
            {
                if (gc < 0)
                    (*static_cast<int*>(lua_callbacks(cbL)->userdata))++;
            };
            REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
            CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(30.0));
            lua_pop(L, 1);
            luaC_validate(L);
        }

        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();
        luaL_sandbox(L);
        luaL_sandboxthread(L);
        registerArmGc(L);
        loadNanTagBytecode(L, "=GcLatchForgloop", bc, /*enableCodegen=*/false);

        GcLatchCtx ctx;
        lua_callbacks(L)->userdata = &ctx;
        lua_callbacks(L)->interrupt = [](lua_State* cbL, int gc)
        {
            GcLatchCtx* c = static_cast<GcLatchCtx*>(lua_callbacks(cbL)->userdata);
            if (gc < 0)
            {
                c->negHits++;
                return;
            }
            c->gcHits++;
            if (!c->injected)
            {
                c->injected = true;
                lua_checkstack(cbL, 3);
                lua_getglobal(cbL, "gcTbl");
                lua_pushvector3(cbL, 2.0, 4.0, 6.0);
                lua_rawseti(cbL, -2, 1);
                lua_pop(cbL, 1);
            }
        };

        CHECK_EQ(L->global->hasdoublevectors, 0u);
        REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
        CHECK(ctx.injected);
        CHECK(ctx.gcHits >= 1);
        CHECK_EQ(ctx.negHits, baseNeg);
        CHECK_EQ(L->global->hasdoublevectors, 1u);
        CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(32.0));
        lua_pop(L, 1);
        luaC_validate(L);
    }
}

TEST_CASE("OwnerLocalDoublesFreshSlotInit")
{
    // Part 1: C closure upvalues from lua_pushcclosurek + lua_setupvalue on freshly allocated CClosure slots
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();

        lua_pushvector3(L, 1.25, -2.5, 3.75);
        lua_pushvector3(L, -4.5, 5.125, -6.25);
        lua_pushvector3(L, 7.0, 8.5, 9.25);
        lua_pushcclosure(
            L,
            [](lua_State* L) -> int
            {
                const double* v1 = lua_tovector(L, lua_upvalueindex(1));
                const double* v2 = lua_tovector(L, lua_upvalueindex(2));
                const double* v3 = lua_tovector(L, lua_upvalueindex(3));
                REQUIRE(v1 != nullptr);
                REQUIRE(v2 != nullptr);
                REQUIRE(v3 != nullptr);
                lua_pushnumber(L, v1[0] + v2[1] + v3[2]);
                lua_pushnumber(L, v2[0]);
                return 2;
            },
            "vec_cclosure",
            3
        );

        lua_pushvalue(L, -1);
        REQUIRE(lua_pcall(L, 0, 2, 0) == 0);
        CHECK_EQ(lua_tonumber(L, -2), doctest::Approx(1.25 + 5.125 + 9.25));
        CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(-4.5));
        lua_pop(L, 2);

        lua_pushvector3(L, 100.5, -20.25, 3.5);
        REQUIRE(lua_setupvalue(L, -2, 2) != nullptr);
        luaC_fullgc(L);
        luaC_validate(L);

        REQUIRE(lua_pcall(L, 0, 2, 0) == 0);
        CHECK_EQ(lua_tonumber(L, -2), doctest::Approx(1.25 - 20.25 + 9.25));
        CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(100.5));
        lua_pop(L, 2);
        CHECK_EQ(lua_gettop(L), 0);
    }

    // Part 2: Inherited class + CONSTRUCT object partial initialization from double-vector shape constants
    {
        ScopedFastFlag sffs[] = {
            {FFlag::DebugLuauUserDefinedClasses, true},
            {FFlag::DebugLuauUserDefinedClassesRuntime, true},
        };

        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();

        const char* source = R"(
open class Base
    public v: any
    public function getBase(self)
        return self.v
    end
end

class Child extends Base
    public extra: any
end

local c = Child {
    v = vector.create(10.5, 20.25, -30.125),
    extra = vector.create(1.5, -2.5, 3.25),
}
local bv = c:getBase()
local ev = c.extra
c.v = vector.create(-1.25, 2.5, -3.75)
return bv, ev, c
)";
        loadNanTagScript(L, "=FreshClassSlots", source, Luau::CodeGen::isSupported(), /*optimizationLevel=*/2, false, /*vectorConstFolder=*/true);
        REQUIRE(lua_pcall(L, 0, 3, 0) == 0);

        luaC_fullgc(L);
        luaC_validate(L);

        const double* bv = lua_tovector(L, -3);
        const double* ev = lua_tovector(L, -2);
        REQUIRE(bv != nullptr);
        REQUIRE(ev != nullptr);
        CHECK_EQ(bv[0], 10.5);
        CHECK_EQ(bv[1], 20.25);
        CHECK_EQ(bv[2], -30.125);
        CHECK_EQ(ev[0], 1.5);
        CHECK_EQ(ev[1], -2.5);
        CHECK_EQ(ev[2], 3.25);
#if LUA_VECTOR_SIZE == 4
        CHECK_EQ(bv[3], 0.0);
        CHECK_EQ(ev[3], 0.0);
#endif

        lua_getfield(L, -1, "v");
        const double* uv = lua_tovector(L, -1);
        REQUIRE(uv != nullptr);
        CHECK_EQ(uv[0], -1.25);
        CHECK_EQ(uv[1], 2.5);
        CHECK_EQ(uv[2], -3.75);
        lua_pop(L, 4);
        CHECK_EQ(lua_gettop(L), 0);
    }
}

TEST_CASE("PackedTableLanesSweep")
{
    LuauStatePtr state = makeTestState();
    lua_State* L = state.get();

    const char* src = R"(
local t = {}
for iter = 1, 100000 do
    local k = (iter % 17) + 1
    local hk = "h" .. tostring(iter % 7)
    if iter % 3 == 0 then
        t[k] = vector.create(iter, -iter, 0.5, iter + 1)
        t[hk] = vector.create(iter * 2, 1, 2, 3)
    elseif iter % 3 == 1 then
        t[k] = nil
        t[hk] = nil
    else
        t[k] = iter * 0.25
        t[hk] = "str"
    end
end
t[1] = vector.create(7, 8, 9, 10)
return t
)";

    loadNanTagScript(L, "=PackedSweep", src, Luau::CodeGen::isSupported());
    REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
    REQUIRE(lua_istable(L, -1));
    const LuaTable* h = hvalue(L->top - 1);
    size_t laneBytes = luaV_tablelanebytes(L->global, h);
    CHECK(laneBytes <= 8192u);
    luaC_validate(L);
}

TEST_CASE("OwnerLocalDoublesSelectAliasAndResetOom")
{
    const char* src = R"(
local function selectAndMutate(gate1, gate2, flag, v, a, b)
    local old1 = (gate1 and v) or a
    v = -v
    local res1 = flag and old1.x or old1.y

    local old2 = gate2 and a or b
    a = -a
    b = -b
    local res2 = flag and old2.x or old2.z

    local old3 = (gate1 and (gate2 and v or b)) or a
    v = -v
    b = -b
    a = -a
    local res3 = old3.x + old3.y + old3.z
    return res1 + res2 + res3 + v.x + a.y + b.z
end

local function directAlias(v, flag)
    local old = v
    v = -v
    if flag then
        return old.x * 10 + v.x
    end
    return old.y * 10 + v.y
end

local function checkTagExit(n, x, v)
    local old = (n > 0) and v or vector.create(1, 2, 3)
    v = -v
    local inc = x + 1
    return inc + old.x * 10 + v.x
end

local function capturedAndUpvalAlias(gate, flag)
    local cap = vector.create(7, 8, 9)
    local function readCap()
        return cap
    end

    local s1 = gate and cap
    cap = -cap
    local a = flag and s1.x or s1.y

    local function inner(g)
        local s2 = cap
        cap = vector.create(11, 12, 13)
        if g then
            return s2.x + cap.x + readCap().x
        end
        return s2.y + cap.y + readCap().y
    end

    local b = inner(flag)
    return a + b + readCap().z
end

local function fieldCopySelectMutate(cond, t, other)
    local copy = t.f
    local picked = (cond and copy) or other
    t.f = -copy
    return picked.x * 10 + t.f.x
end

local function copySelectMutate(cond, v, other)
    local copy = v
    local picked = (cond and copy) or other
    v = -v
    return picked.x * 10 + v.x
end

local function tableCopySelectMutate(cond, t, other)
    local copy = t[1]
    local picked = (cond and copy) or other
    t[1] = -copy
    return picked.x * 10 + t[1].x
end

local v = vector.create(10, 20, 30)
local a = vector.create(1, 2, 3)
local b = vector.create(4, 5, 6)
assert(selectAndMutate(true, true, true, v, a, b) == 10 + 1 + (-60) + 10 + 2 + 6)
assert(selectAndMutate(true, false, false, v, a, b) == 20 + 6 + (-15) + 10 + 2 + 6)
assert(selectAndMutate(false, false, false, v, a, b) == 2 + 6 + (-6) + 10 + 2 + 6)
assert(directAlias(vector.create(3, 5, 7), true) == 27)
assert(directAlias(vector.create(3, 5, 7), false) == 45)
assert(checkTagExit(1, 10, vector.create(5, 6, 7)) == 11 + 50 - 5)
local mtNum = setmetatable({v = 10}, {
    __add = function(lhs, rhs)
        return lhs.v + rhs
    end,
})
assert(checkTagExit(1, mtNum, vector.create(5, 6, 7)) == 11 + 50 - 5)
assert(capturedAndUpvalAlias(true, true) == 7 + (-7 + 11 + 11) + 13)
assert(capturedAndUpvalAlias(true, false) == 8 + (-8 + 12 + 12) + 13)
assert(copySelectMutate(true, vector.create(3, 5, 7), vector.create(1, 2, 3)) == 30 - 3)
assert(copySelectMutate(false, vector.create(3, 5, 7), vector.create(1, 2, 3)) == 10 - 3)
local vt = { vector.create(4, 5, 6) }
assert(tableCopySelectMutate(true, vt, vector.create(2, 3, 4)) == 40 - 4)
vt[1] = vector.create(4, 5, 6)
assert(tableCopySelectMutate(false, vt, vector.create(2, 3, 4)) == 20 - 4)
local ft = { f = vector.create(4, 5, 6) }
assert(fieldCopySelectMutate(true, ft, vector.create(2, 3, 4)) == 40 - 4)
ft.f = vector.create(4, 5, 6)
assert(fieldCopySelectMutate(false, ft, vector.create(2, 3, 4)) == 20 - 4)
return 1
)";

    for (bool enableCodegen : {false, true})
    {
        if (enableCodegen && !Luau::CodeGen::isSupported())
            continue;
        LuauStatePtr state = makeTestState();
        runNanTagScript(state.get(), "=SelectAlias", src, enableCodegen);
        luaC_validate(state.get());
    }

    OomAllocState st;
    {
        LuauStatePtr state = makeTestState(true, oomAlloc, &st);
        lua_State* L = state.get();
        lua_State* co = lua_newthread(L);
        lua_checkstack(co, 128);
        REQUIRE(co->stacksize > BASIC_STACK_SIZE + EXTRA_STACK);
        for (int i = 0; i < 64; ++i)
            lua_pushvector3(co, i + 1.0, i + 2.0, i + 3.0);

        // Drain the cached BASIC_STACK_SIZE + EXTRA_STACK size-class pages so shrinking calls oomAlloc.
        std::vector<TValue*> heldStackBlocks;
        st.active = true;
        st.failAt = 0;
        st.allocCalls = 0;
        while (st.allocCalls == 0)
            heldStackBlocks.push_back(luaM_newarray(L, BASIC_STACK_SIZE + EXTRA_STACK, TValue, 0));
        int perPageRemainder = 0;
        while (st.allocCalls == 1)
        {
            heldStackBlocks.push_back(luaM_newarray(L, BASIC_STACK_SIZE + EXTRA_STACK, TValue, 0));
            ++perPageRemainder;
        }
        --perPageRemainder; // exclude the call that triggered allocCalls == 2
        for (int i = 0; i < perPageRemainder; ++i)
            heldStackBlocks.push_back(luaM_newarray(L, BASIC_STACK_SIZE + EXTRA_STACK, TValue, 0));
        REQUIRE_EQ(st.allocCalls, 2);

        st.allocCalls = 0;
        st.failAt = 1;
        int status = luaD_rawrunprotected(
            co,
            [](lua_State* T, void*)
            {
                lua_resetthread(T);
            },
            nullptr
        );
        st.active = false;
        CHECK_EQ(status, LUA_ERRMEM);
        CHECK(st.triggered);
        CHECK_EQ(co->stacklanes, nullptr);
        for (TValue* blk : heldStackBlocks)
            luaM_freearray(L, blk, BASIC_STACK_SIZE + EXTRA_STACK, TValue, 0);
        luaC_validate(L);
        lua_gc(L, LUA_GCCOLLECT, 0);
        luaC_validate(L);
    }
    CHECK_EQ(st.liveBytes, 0u);
}

TEST_CASE("OwnerLocalDoublesDirectAccessVectorTm")
{
    const int kTag = 12;
    for (bool enableCodegen : {false, true})
    {
        if (enableCodegen && !Luau::CodeGen::isSupported())
            continue;

        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();
        registerVectorHelpers(L);

        lua_newtable(L);
        lua_pushvector3(L, 1.0, 2.0, 3.0);
        lua_setfield(L, -2, "__index");
        lua_pushvector3(L, 4.0, 5.0, 6.0);
        lua_setfield(L, -2, "__newindex");
        lua_pushvector3(L, 7.0, 8.0, 9.0);
        lua_setfield(L, -2, "__namecall");
        lua_pushvalue(L, -1);
        lua_setglobal(L, "udmt");
        lua_setuserdatametatable(L, kTag);

        auto directAccess = [](lua_State*, void* data, int, uint16_t*, int)
        {
            (*static_cast<int*>(data))++;
        };
        auto directNamecall = [](lua_State*, void* data, int, uint16_t*, int) -> int
        {
            (*static_cast<int*>(data))++;
            return 0;
        };
        REQUIRE(lua_registeruserdatadirectaccess(L, kTag, directAccess, directAccess, directNamecall) == 1);

        CHECK(ttisnil(&L->global->udatadirect[kTag].indextm));
        CHECK((L->global->udatadirect[kTag].index == nullptr));
        CHECK(ttisnil(&L->global->udatadirect[kTag].newindextm));
        CHECK((L->global->udatadirect[kTag].newindex == nullptr));
        CHECK(ttisnil(&L->global->udatadirect[kTag].namecalltm));
        CHECK((L->global->udatadirect[kTag].namecall == nullptr));

        int* directCalls = static_cast<int*>(lua_newuserdatataggedwithmetatable(L, sizeof(int), kTag));
        *directCalls = 0;
        lua_setglobal(L, "myud");

        const char* src = R"(
local function runChecks(u, mt)
    for i = 1, 200 do
        mt.__index = vector.create(i, i + 1, i + 2)
        mt.__newindex = vector.create(i + 3, i + 4, i + 5)
        mt.__namecall = vector.create(i + 6, i + 7, i + 8)
    end
    mt.__index = nil
    mt.__newindex = nil
    mt.__namecall = nil
    collectgarbage()

    local ok1 = pcall(function() return u.x end)
    local ok2 = pcall(function() u.x = 1 end)
    local ok3 = pcall(function() return u:foo() end)
    assert(not ok1 and not ok2 and not ok3)
end
runChecks(myud, udmt)
return 1
)";
        loadNanTagScript(L, "=OwnerLocalDirectVecTm", src, enableCodegen);
        REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
        CHECK_EQ(lua_tonumber(L, -1), 1.0);
        lua_pop(L, 1);
        CHECK_EQ(*directCalls, 0);
        luaC_validate(L);
    }
}

TEST_CASE("OwnerLocalDoublesColdTableRegsBarrierAndXmoveOom")
{
    // 1. x64 live GPR (r10/r11) preservation across cold copyVec2Table (MRU-hit + MRU-miss)
    if (Luau::CodeGen::isSupported())
    {
        const char* src = R"(
local t1 = { flag = 1, 0, 0 }
local t2 = { flag = 2, 0, 0 }
local t3 = { flag = 3, 0, 0 }

local function storeMixed(iter, k1, k2, k3, k4, k5, k6, k7, k8, k9)
    local b1 = iter + k1
    local b2 = iter + k2
    local b3 = iter + k3
    local b4 = iter + k4
    local b5 = iter + k5
    local b6 = iter + k6
    local b7 = iter + k7
    local b8 = iter + k8
    local b9 = iter + k9

    -- First pass initializes non-vector array/hash slots via copyVec2Table while
    -- cycling >2 distinct tables so both MRU-hit and tableBumpMiss execute under high GPR pressure.
    t1[1] = vector.create(b1, b2, b3)
    t2[1] = vector.create(b4, b5, b6)
    t3[1] = vector.create(b7, b8, b9)
    t1.h = vector.create(b1 + 1, b2 + 1, b3 + 1)
    t2.h = vector.create(b4 + 1, b5 + 1, b6 + 1)
    t3.h = vector.create(b7 + 1, b8 + 1, b9 + 1)

    return b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9
end

local total = 0
for i = 1, 6 do
    -- Reset slot 1 back to number before each iteration to re-enter copyVec2Table / tableBumpMiss.
    t1[1] = 0
    t2[1] = 0
    t3[1] = 0
    t1.h = nil
    t2.h = nil
    t3.h = nil
    total += storeMixed(i, 10, 20, 30, 40, 50, 60, 70, 80, 90)
    assert(t1[1].x == i + 10 and t1[1].y == i + 20 and t1[1].z == i + 30)
    assert(t2[1].x == i + 40 and t2[1].y == i + 50 and t2[1].z == i + 60)
    assert(t3[1].x == i + 70 and t3[1].y == i + 80 and t3[1].z == i + 90)
    assert(t1.h.x == i + 11 and t2.h.y == i + 51 and t3.h.z == i + 91)
end
return total
)";
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();
        loadNanTagScript(L, "=ColdTableGprPreserve", src, /*enableCodegen=*/true);
        REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
        // sum_{i=1..6}(9*i + 450) = 9*21 + 2700 = 2889
        CHECK_EQ(lua_tonumber(L, -1), 2889.0);
        lua_pop(L, 1);
        luaC_validate(L);
    }

    // 1b. STORE_DOUBLE_VEC doubleVecComp forwarding must not survive across CALL
    if (Luau::CodeGen::isSupported())
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();
        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                volatile double scrub = 123.5;
                lua_pushnumber(L, scrub * 2.0);
                lua_pop(L, 1);
                return 0;
            },
            "clobberCall"
        );
        lua_setglobal(L, "clobberCall");

        const char* src = R"(
local function compute(g: () -> (), a: number, b: number, c: number): number
    local v = vector.create(a + 1, b + 2, c + 3)
    g()
    return v.x + v.y + v.z
end
return compute(clobberCall, 10, 20, 30)
)";
        loadNanTagScript(L, "=DoubleVecCompCall", src, /*enableCodegen=*/true);
        REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
        CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(66.0));
        lua_pop(L, 1);
        luaC_validate(L);
    }

    // 1c. Stack-backed vector pointers and open-upvalue caches must invalidate across CHECK_GC stack shrink
    if (Luau::CodeGen::isSupported())
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();

        struct ShrinkState
        {
            int prevStep = 0;
            int grownSize = 0;
            bool armed = false;
        };
        ShrinkState shrink;

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                lua_pushinteger(L, L->stacksize);
                return 1;
            },
            "stackSize"
        );
        lua_setglobal(L, "stackSize");

        lua_pushlightuserdata(L, &shrink);
        lua_pushcclosure(
            L,
            [](lua_State* L) -> int
            {
                ShrinkState* st = static_cast<ShrinkState*>(lua_touserdata(L, lua_upvalueindex(1)));
                REQUIRE((L->stacklanes != nullptr));
                REQUIRE_GT(L->stacksize, 2 * (BASIC_STACK_SIZE + EXTRA_STACK));
                st->grownSize = L->stacksize;
                L->global->GCthreshold = L->global->totalbytes;
                luaC_step(L, true);
                REQUIRE_EQ(L->global->gcstate, GCSpropagate);
                REQUIRE_EQ(L->stacksize, st->grownSize);
                st->prevStep = lua_gc(L, LUA_GCSETSTEPSIZE, 64);
                st->armed = true;
                L->global->GCthreshold = 0;
                return 0;
            },
            "armShrink",
            1
        );
        lua_setglobal(L, "armShrink");

        const char* src = R"(
local u: vector = vector.create(100, 200, 300)
local function touchU(delta: number)
    u = vector.create(u.x + delta, u.y + delta, u.z + delta)
end
local function grow(n: number): number
    if n > 0 then
        local a, b, c, d = n, n + 1, n + 2, n + 3
        return grow(n - 1) + a - d + 3
    end
    return stackSize()
end
local function probe(v: vector): (number, vector, any)
    local x = v.x
    local ux = u.x
    local t = {}
    local y = v.y
    local z = v.z
    local vcopy = v
    local ucopy = u
    return x + y + z + vcopy.z + ux + ucopy.y + u.z, vcopy, t
end
local grown = grow(120)
armShrink()
local sum, vcopy = probe(vector.create(10, 20, 30))
assert(vcopy == vector.create(10, 20, 30))
touchU(0)
return grown, stackSize(), sum
)";
        lua_gc(L, LUA_GCCOLLECT, 0);
        lua_gc(L, LUA_GCSTOP, 0);
        loadNanTagScript(L, "=CheckGcStackShrinkUaf", src, /*enableCodegen=*/true);
        int status = lua_pcall(L, 0, 3, 0);
        if (shrink.armed)
            lua_gc(L, LUA_GCSETSTEPSIZE, shrink.prevStep);
        REQUIRE(status == 0);
        CHECK_EQ(lua_tointeger(L, -3), shrink.grownSize);
        CHECK_LT(lua_tointeger(L, -2), shrink.grownSize);
        CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(690.0));
        lua_pop(L, 3);
        luaC_validate(L);
    }

    // 2. Black-table OOM GC barrier survival in table.move and LOP_SETLIST / executeSETLIST
    {
        auto driveBlack = +[](lua_State* L, LuaTable* target)
        {
            lua_gc(L, LUA_GCRESTART, 0);
            lua_gc(L, LUA_GCCOLLECT, 0);
            for (int step = 0; step < 5000 && !(L->global->gcstate == GCSpropagate && isblack(obj2gco(target))); ++step)
            {
                if (L->global->gcstate != GCSpropagate && step > 0)
                    lua_gc(L, LUA_GCCOLLECT, 0);
                lua_gc(L, LUA_GCSTEP, 0);
            }
            REQUIRE(L->global->gcstate == GCSpropagate);
            REQUIRE(isblack(obj2gco(target)));
            lua_gc(L, LUA_GCSTOP, 0);
        };

        auto finishCycleAndValidate = +[](lua_State* L)
        {
            luaC_validate(L);
            for (int step = 0; step < 5000 && L->global->gcstate != GCSpause; ++step)
                lua_gc(L, LUA_GCSTEP, 64);
            REQUIRE(L->global->gcstate == GCSpause);
            luaC_validate(L);
        };

        auto drainTableLanesSlab = +[](lua_State* L, OomAllocState& st, std::vector<void*>& held)
        {
            st.active = true;
            st.failAt = 0;
            st.allocCalls = 0;
            while (st.allocCalls == 0)
                held.push_back(luaM_trynew_(L, sizeof(TableLanes), 0));
            int perPageRemainder = 0;
            while (st.allocCalls == 1)
            {
                held.push_back(luaM_trynew_(L, sizeof(TableLanes), 0));
                ++perPageRemainder;
            }
            --perPageRemainder;
            for (int i = 0; i < perPageRemainder; ++i)
                held.push_back(luaM_trynew_(L, sizeof(TableLanes), 0));
            REQUIRE_EQ(st.allocCalls, 2);
            st.active = false;
        };

        auto freeTableLanesSlab = +[](lua_State* L, std::vector<void*>& held)
        {
            for (void* p : held)
                luaM_free_(L, p, sizeof(TableLanes), 0);
            held.clear();
        };

        // 2a. table.move black dst + white elem + TableLanes OOM
        {
            OomAllocState st;
            {
                LuauStatePtr state = makeTestState(true, oomAlloc, &st);
                lua_State* L = state.get();
                REQUIRE(L != nullptr);
                std::vector<void*> held;

                const char* setupSrc = R"(
keepalive = {}
for i = 1, 2048 do
    keepalive[i] = { i, { i + 1 } }
end
dst = { 1, 2 }
return 1
)";
                loadNanTagScript(L, "=MoveSetup", setupSrc, /*enableCodegen=*/false);
                REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
                lua_pop(L, 1);

                lua_getglobal(L, "dst");
                LuaTable* dstTbl = hvalue(L->top - 1);
                lua_pop(L, 1);
                REQUIRE((dstTbl->marked & MARK_VEC_TABLE_LANES) == 0);

                driveBlack(L, dstTbl);

                const char* movePrepSrc = R"(
src = { { marker = 12345 }, vector.create(1, 2, 3) }
return table.move, src, dst
)";
                loadNanTagScript(L, "=MovePrep", movePrepSrc, /*enableCodegen=*/false);
                REQUIRE(lua_pcall(L, 0, 3, 0) == 0); // stack: table.move, src, dst
                // Rearrange to: table.move(src, 1, 2, 1, dst)
                lua_pushvalue(L, -3); // table.move
                lua_pushvalue(L, -3); // src
                lua_pushinteger(L, 1);
                lua_pushinteger(L, 2);
                lua_pushinteger(L, 1);
                lua_pushvalue(L, -6); // dst

                drainTableLanesSlab(L, st, held);
                st.allocCalls = 0;
                st.failAt = 1;
                st.triggered = false;
                st.active = true;
                int status = lua_pcall(L, 5, 0, 0);
                st.active = false;
                if (status != LUA_OK)
                    lua_pop(L, 1);

                CHECK_EQ(status, LUA_ERRMEM);
                CHECK(st.triggered);
                lua_pop(L, 3); // pop initial table.move, src, dst

                finishCycleAndValidate(L);

                lua_getglobal(L, "dst");
                lua_rawgeti(L, -1, 1);
                REQUIRE(lua_istable(L, -1));
                lua_getfield(L, -1, "marker");
                CHECK_EQ(lua_tonumber(L, -1), 12345.0);
                lua_pop(L, 3);
                freeTableLanesSlab(L, held);
            }
            CHECK_EQ(st.liveBytes, 0u);
        }

        // 2b. LOP_SETLIST (interp) and executeSETLIST (codegen) black table + white elem + TableLanes OOM
        for (bool enableCodegen : {false, true})
        {
            if (enableCodegen && !Luau::CodeGen::isSupported())
                continue;

            OomAllocState st;
            {
                LuauStatePtr state = makeTestState(true, oomAlloc, &st);
                lua_State* L = state.get();
                REQUIRE(L != nullptr);
                std::vector<void*> held;

                const char* setupSrc = R"(
keepalive = {}
for i = 1, 2048 do
    keepalive[i] = { i, { i + 1 } }
end
return vector.create(7, 8, 9)
)";
                loadNanTagScript(L, "=SetlistSetup", setupSrc, /*enableCodegen=*/false);
                REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
                REQUIRE((L->stacklanes != nullptr));

                struct SetlistCtx
                {
                    OomAllocState* st;
                    void (*driveFn)(lua_State*, LuaTable*);
                    void (*drainFn)(lua_State*, OomAllocState&, std::vector<void*>&);
                    std::vector<void*>* held;
                };
                SetlistCtx ctx{&st, driveBlack, drainTableLanesSlab, &held};

                lua_pushlightuserdata(L, &ctx);
                lua_pushcclosure(
                    L,
                    [](lua_State* L) -> int
                    {
                        SetlistCtx* ctx = static_cast<SetlistCtx*>(lua_touserdata(L, lua_upvalueindex(1)));
                        LuaTable* found = nullptr;
                        for (StkId p = L->stack; p < L->top; ++p)
                        {
                            if (ttistable(p))
                            {
                                LuaTable* t = hvalue(p);
                                if (t->sizearray >= 18 && ttisnumber(&t->array[0]) && nvalue(&t->array[0]) == 987654321.0)
                                    found = t;
                            }
                        }
                        REQUIRE(found != nullptr);
                        REQUIRE((found->marked & MARK_VEC_TABLE_LANES) == 0);

                        lua_pushnil(L);
                        sethvalue(L, L->top - 1, found);
                        lua_setglobal(L, "captured_setlist_tbl");

                        (*ctx->driveFn)(L, found);

                        lua_newtable(L);
                        lua_pushinteger(L, 54321);
                        lua_setfield(L, -2, "marker");
                        return 1;
                    },
                    "blackenAndMakeWhite",
                    1
                );
                lua_setglobal(L, "blackenAndMakeWhite");

                // Upvalues for armOomAndReturnVec: [1] = preallocated vector, [2] = &ctx (zero allocation when invoked)
                lua_pushvalue(L, -1); // prealloc vector
                lua_pushlightuserdata(L, &ctx);
                lua_pushcclosure(
                    L,
                    [](lua_State* L) -> int
                    {
                        SetlistCtx* c = static_cast<SetlistCtx*>(lua_touserdata(L, lua_upvalueindex(2)));
                        lua_pushvalue(L, lua_upvalueindex(1));
                        (*c->drainFn)(L, *c->st, *c->held);
                        c->st->allocCalls = 0;
                        c->st->failAt = 1;
                        c->st->triggered = false;
                        c->st->active = true;
                        return 1;
                    },
                    "armOomAndReturnVec",
                    2
                );
                lua_setglobal(L, "armOomAndReturnVec");
                lua_pop(L, 1); // pop prealloc vector

                const char* setlistSrc = R"(
local function build(sentinel, mkWhite, mkVec)
    return {
        sentinel, 2, 3, 4, 5, 6, 7, 8,
        9, 10, 11, 12, 13, 14, 15, 16,
        mkWhite(),
        mkVec()
    }
end
return build(987654321, blackenAndMakeWhite, armOomAndReturnVec)
)";
                loadNanTagScript(L, "=SetlistOom", setlistSrc, enableCodegen);
                int status = lua_pcall(L, 0, 1, 0);
                st.active = false;
                if (status != LUA_OK)
                    lua_pop(L, 1);

                CHECK_EQ(status, LUA_ERRMEM);
                CHECK(st.triggered);

                finishCycleAndValidate(L);

                lua_getglobal(L, "captured_setlist_tbl");
                lua_rawgeti(L, -1, 17);
                REQUIRE(lua_istable(L, -1));
                lua_getfield(L, -1, "marker");
                CHECK_EQ(lua_tonumber(L, -1), 54321.0);
                lua_pop(L, 3);
                freeTableLanesSlab(L, held);
            }
            CHECK_EQ(st.liveBytes, 0u);
        }
    }

    // 3. Cross-thread lua_xmove and lua_xpush double-vector OOM throws on active caller L
    {
        // 3a. coroutine.resume -> auxresumefinish -> lua_xmove(co, L, 1) when L->stacklanes == nullptr
        {
            OomAllocState st;
            {
                LuauStatePtr state = makeTestState(true, oomAlloc, &st);
                lua_State* L = state.get();
                REQUIRE(L != nullptr);
                REQUIRE((L->stacklanes == nullptr));

                lua_pushlightuserdata(L, &st);
                lua_pushcclosure(
                    L,
                    [](lua_State* C) -> int
                    {
                        REQUIRE((C->stacklanes != nullptr));
                        OomAllocState* stp = static_cast<OomAllocState*>(lua_touserdata(C, lua_upvalueindex(1)));
                        stp->allocCalls = 0;
                        stp->failAt = 1;
                        stp->triggered = false;
                        stp->active = true;
                        return 0;
                    },
                    "armOom",
                    1
                );
                lua_setglobal(L, "armOom");

                const char* src = R"(
local co = coroutine.create(function(x)
    local v = vector.create(x, 2, 3)
    armOom(v)
    error(v)
end)
return coroutine.resume(co, 1)
)";
                loadNanTagScript(L, "=XmoveOom", src, /*enableCodegen=*/false);
                int status = lua_pcall(L, 0, LUA_MULTRET, 0);
                st.active = false;
                if (status != LUA_OK)
                    lua_pop(L, 1);
                CHECK_EQ(status, LUA_ERRMEM);
                CHECK(st.triggered);
                CHECK((L->stacklanes == nullptr));
                luaC_validate(L);
            }
            CHECK_EQ(st.liveBytes, 0u);
        }

        // 3b. Direct lua_xpush(co, L, -1) with inactive co (having vector) and active L (stacklanes == nullptr)
        {
            OomAllocState st;
            {
                LuauStatePtr state = makeTestState(true, oomAlloc, &st);
                lua_State* L = state.get();
                REQUIRE(L != nullptr);
                REQUIRE((L->stacklanes == nullptr));

                lua_State* co = lua_newthread(L);
                lua_pushvector3(co, 4.0, 5.0, 6.0);
                REQUIRE((co->stacklanes != nullptr));
                REQUIRE(!co->isactive);

                struct XpushCtx
                {
                    lua_State* co;
                    OomAllocState* st;
                };
                XpushCtx ctx{co, &st};
                lua_pushlightuserdata(L, &ctx);
                lua_pushcclosure(
                    L,
                    [](lua_State* dst) -> int
                    {
                        XpushCtx* c = static_cast<XpushCtx*>(lua_touserdata(dst, lua_upvalueindex(1)));
                        REQUIRE(dst->isactive);
                        REQUIRE(!c->co->isactive);
                        c->st->allocCalls = 0;
                        c->st->failAt = 1;
                        c->st->triggered = false;
                        c->st->active = true;
                        lua_xpush(c->co, dst, -1);
                        return 1;
                    },
                    "xpushOom",
                    1
                );
                lua_setglobal(L, "xpushOom");
                loadNanTagScript(L, "=XpushCaller", "return xpushOom()", /*enableCodegen=*/false);
                int status = lua_pcall(L, 0, 1, 0);
                st.active = false;
                if (status != LUA_OK)
                    lua_pop(L, 1);
                CHECK_EQ(status, LUA_ERRMEM);
                CHECK(st.triggered);
                CHECK((L->stacklanes == nullptr));
                lua_pop(L, 1); // pop co thread
                luaC_validate(L);
            }
            CHECK_EQ(st.liveBytes, 0u);
        }
    }

    // 4. Native cold vector stubs and FORGLOOP must refresh L->ci->savedpc before throwing OOM
    if (Luau::CodeGen::isSupported())
    {
        struct SavedPcCtx
        {
            OomAllocState* st = nullptr;
            int line = -1;
            bool wasNative = false;
        };

        enum class SavedPcTableMode
        {
            None,
            VecArray,
            VecIterMt,
        };

        auto runSavedPcOomCheck = [&](const char* chunkName, const char* src, SavedPcTableMode tableMode)
        {
            std::string bc = compileNanTagScript(src, /*optimizationLevel=*/2, /*vectorConstFolder=*/true);
            OomAllocState st;
            {
                LuauStatePtr state = makeTestState(true, oomAlloc, &st);
                lua_State* L = state.get();
                REQUIRE(L != nullptr);
                luaL_sandbox(L);
                luaL_sandboxthread(L);
                loadNanTagBytecode(L, chunkName, bc, /*enableCodegen=*/true);
                REQUIRE(lua_pcall(L, 0, 1, 0) == 0); // returns target closure `fn` on L's stack

                lua_State* co = lua_newthread(L);
                REQUIRE((co->stacklanes == nullptr));
                lua_insert(L, -2); // move `fn` to top above `co`

                SavedPcCtx errCtx{&st, -1, false};
                lua_pushlightuserdata(co, &errCtx);
                lua_pushcclosure(
                    co,
                    [](lua_State* L1) -> int
                    {
                        SavedPcCtx* ctx = static_cast<SavedPcCtx*>(lua_touserdata(L1, lua_upvalueindex(1)));
                        ctx->st->active = false;
                        ctx->wasNative = (L1->ci[-1].flags & LUA_CALLINFO_NATIVE) != 0;
                        lua_Debug ar = {};
                        if (lua_getinfo(L1, 1, "l", &ar))
                            ctx->line = ar.currentline;
                        return 1;
                    },
                    "oomErrHandler",
                    1
                ); // co[1] = errfunc

                lua_xmove(L, co, 1); // co[2] = fn

                int nargs = 0;
                if (tableMode != SavedPcTableMode::None)
                {
                    if (tableMode == SavedPcTableMode::VecArray)
                    {
                        lua_createtable(L, 1, 0);
                        lua_pushvector3(L, 1.0, 2.0, 3.0);
                        lua_rawseti(L, -2, 1);
                    }
                    else
                    {
                        lua_createtable(L, 0, 0);
                        lua_createtable(L, 0, 1);
                        lua_pushvector3(L, 1.0, 2.0, 3.0);
                        lua_setfield(L, -2, "__iter");
                        lua_setmetatable(L, -2);
                    }
                    lua_xmove(L, co, 1); // co[3] = t (vector allocated on L, co still has stacklanes == nullptr)
                    nargs++;
                }

                lua_pushlightuserdata(co, &st);
                lua_pushcclosure(
                    co,
                    [](lua_State* L1) -> int
                    {
                        OomAllocState* oom = static_cast<OomAllocState*>(lua_touserdata(L1, lua_upvalueindex(1)));
                        oom->allocCalls = 0;
                        oom->failAt = 1;
                        oom->triggered = false;
                        oom->active = true;
                        return 0;
                    },
                    "armOom",
                    1
                );
                nargs++;

                if (tableMode == SavedPcTableMode::None)
                {
                    lua_pushnumber(co, 1.0);
                    nargs++;
                }

                REQUIRE((co->stacklanes == nullptr));
                int status = lua_pcall(co, nargs, 1, 1);
                st.active = false;
                CHECK_EQ(status, LUA_ERRMEM);
                CHECK(st.triggered);
                CHECK(errCtx.wasNative);
                CHECK_EQ(errCtx.line, 5);
                CHECK((co->stacklanes == nullptr));
                lua_pop(L, 1); // pop co thread
                luaC_validate(L);
            }
            CHECK_EQ(st.liveBytes, 0u);
        };

        const char* srcVector = "return function(arm, n: number)\n"
                                "    arm()\n"
                                "    local a = n + 1\n"
                                "    local b = a + 2\n"
                                "    local v = vector.create(a, b, 3)\n"
                                "    return v\n"
                                "end\n";
        runSavedPcOomCheck("=SavedPcEnsureStackLanesOom", srcVector, SavedPcTableMode::None);

        const char* srcForG = "return function(t, arm)\n"
                              "    arm()\n"
                              "    local s = 0\n"
                              "    s += 1\n"
                              "    for k, v in t do\n"
                              "        s += k\n"
                              "    end\n"
                              "    return s\n"
                              "end\n";
        runSavedPcOomCheck("=SavedPcForgLoopOom", srcForG, SavedPcTableMode::VecArray);

        const char* srcForGPrep = "return function(t, arm)\n"
                                  "    arm()\n"
                                  "    local s = 0\n"
                                  "    s += 1\n"
                                  "    for k, v in t do\n"
                                  "        s += 1\n"
                                  "    end\n"
                                  "    return s\n"
                                  "end\n";
        runSavedPcOomCheck("=SavedPcForgPrepIterVecOom", srcForGPrep, SavedPcTableMode::VecIterMt);
    }

    // 5. Interpreter fast paths must lazily save L->ci->savedpc before throwing OOM on lane allocation
    {
        struct InterpSavedPcCtx
        {
            OomAllocState* st = nullptr;
            int line = -1;
            bool wasNative = false;
        };

        auto makeErrHandler = [](lua_State* co, InterpSavedPcCtx& errCtx)
        {
            lua_pushlightuserdata(co, &errCtx);
            lua_pushcclosure(
                co,
                [](lua_State* L1) -> int
                {
                    InterpSavedPcCtx* ctx = static_cast<InterpSavedPcCtx*>(lua_touserdata(L1, lua_upvalueindex(1)));
                    ctx->st->active = false;
                    ctx->wasNative = (L1->ci[-1].flags & LUA_CALLINFO_NATIVE) != 0;
                    lua_Debug ar = {};
                    if (lua_getinfo(L1, 1, "l", &ar))
                        ctx->line = ar.currentline;
                    return 1;
                },
                "interpOomErrHandler",
                1
            );
        };

        auto pushArmClosure = [](lua_State* targetL, OomAllocState& st)
        {
            lua_pushlightuserdata(targetL, &st);
            lua_pushcclosure(
                targetL,
                [](lua_State* L1) -> int
                {
                    OomAllocState* oom = static_cast<OomAllocState*>(lua_touserdata(L1, lua_upvalueindex(1)));
                    oom->allocCalls = 0;
                    oom->failAt = 1;
                    oom->triggered = false;
                    oom->active = true;
                    return 0;
                },
                "armInterpOom",
                1
            );
        };

        auto hasOpcode = [](auto& self, const Proto* p, LuauOpcode op) -> bool
        {
            for (int i = 0; i < p->sizecode; ++i)
            {
                if (LUAU_INSN_OP(p->code[i]) == op)
                    return true;
            }
            for (int i = 0; i < p->sizep; ++i)
            {
                if (self(self, p->p[i], op))
                    return true;
            }
            return false;
        };

        auto checkStackLanesOom = [&](const char* chunkName,
                                      const char* src,
                                      int optLevel,
                                      bool vconst,
                                      LuauOpcode requiredOp,
                                      int expectedLine,
                                      auto&& setupEnv,
                                      auto&& warmup,
                                      auto&& pushCallArgs)
        {
            std::string bc = compileNanTagScript(src, optLevel, vconst);
            OomAllocState st;
            {
                LuauStatePtr state = makeTestState(true, oomAlloc, &st);
                lua_State* L = state.get();
                REQUIRE(L != nullptr);
                setupEnv(L);

                loadNanTagBytecode(L, chunkName, bc, /*enableCodegen=*/false);
                REQUIRE(lua_pcall(L, 0, 1, 0) == 0); // fn on top of L
                REQUIRE(hasOpcode(hasOpcode, clvalue(L->top - 1)->l.p, requiredOp));

                warmup(L);

                lua_State* co = lua_newthread(L);
                REQUIRE((co->stacklanes == nullptr));

                InterpSavedPcCtx errCtx{&st, -1, false};
                makeErrHandler(co, errCtx); // co[1] = errfunc
                lua_pushvalue(L, -2);       // L has [fn, co]; copy fn
                lua_xmove(L, co, 1);        // co[2] = fn
                int nargs = pushCallArgs(L, co, pushArmClosure, st);

                REQUIRE((co->stacklanes == nullptr));
                int status = lua_pcall(co, nargs, 1, 1);
                st.active = false;
                CHECK_EQ(status, LUA_ERRMEM);
                CHECK(st.triggered);
                CHECK(!errCtx.wasNative);
                CHECK_EQ(errCtx.line, expectedLine);
                CHECK((co->stacklanes == nullptr));
                lua_settop(L, 0);
                luaC_validate(L);
            }
            CHECK_EQ(st.liveBytes, 0u);
        };

        struct ContainerArmState
        {
            OomAllocState* st = nullptr;
            lua_State* L = nullptr;
            size_t drainSize = 0;
            std::vector<void*> held;
        };

        auto pushContainerArmClosure = [](lua_State* targetL, ContainerArmState& cas)
        {
            lua_pushlightuserdata(targetL, &cas);
            lua_pushcclosure(
                targetL,
                [](lua_State* L1) -> int
                {
                    ContainerArmState* c = static_cast<ContainerArmState*>(lua_touserdata(L1, lua_upvalueindex(1)));
                    c->st->allocCalls = 0;
                    c->st->failAt = 1;
                    c->st->triggered = false;
                    c->st->active = true;
                    // Drain any remaining free blocks in the target small-page sizeclass so the next luaM_trynew_ hits frealloc.
                    while (void* blk = luaM_trynew_(c->L, c->drainSize, 0))
                        c->held.push_back(blk);
                    c->st->allocCalls = 0;
                    c->st->failAt = 1;
                    c->st->triggered = false;
                    c->st->active = true;
                    return 0;
                },
                "armContainerOom",
                1
            );
        };

        auto checkContainerOom = [&](const char* chunkName,
                                     const char* src,
                                     int optLevel,
                                     LuauOpcode requiredOp,
                                     int expectedLine,
                                     size_t drainSize,
                                     auto&& setupAndWarm,
                                     auto&& pushCallArgs)
        {
            std::string bc = compileNanTagScript(src, optLevel, /*vectorConstFolder=*/false);
            OomAllocState st;
            {
                LuauStatePtr state = makeTestState(true, oomAlloc, &st);
                lua_State* L = state.get();
                REQUIRE(L != nullptr);

                loadNanTagBytecode(L, chunkName, bc, /*enableCodegen=*/false);
                REQUIRE(lua_pcall(L, 0, 1, 0) == 0); // L[1] = fn
                REQUIRE(hasOpcode(hasOpcode, clvalue(L->top - 1)->l.p, requiredOp));

                setupAndWarm(L);

                InterpSavedPcCtx errCtx{&st, -1, false};
                makeErrHandler(L, errCtx); // errfunc
                int errIdx = lua_gettop(L);
                lua_pushvalue(L, 1); // fn copy
                ContainerArmState cas{&st, L, drainSize, {}};
                int nargs = pushCallArgs(L, pushContainerArmClosure, cas);
                REQUIRE((L->stacklanes != nullptr));

                int status = lua_pcall(L, nargs, 0, errIdx);
                st.active = false;
                for (void* blk : cas.held)
                    luaM_free_(L, blk, drainSize, 0);
                cas.held.clear();

                CHECK_EQ(status, LUA_ERRMEM);
                CHECK(st.triggered);
                CHECK(!errCtx.wasNative);
                CHECK_EQ(errCtx.line, expectedLine);
                lua_settop(L, 0);
                luaC_validate(L);
            }
            CHECK_EQ(st.liveBytes, 0u);
        };

        // 5a. Fresh coroutine OOM on LOP_LOADK
        checkStackLanesOom(
            "=InterpSavedPcLoadK",
            "return function(arm)\n"
            "    arm()\n"
            "    local x = 1\n"
            "    return vector.create(1, 2, 3), x\n"
            "end\n",
            2,
            true,
            LOP_LOADK,
            4,
            [](lua_State*) {},
            [](lua_State*) {},
            [](lua_State*, lua_State* co, auto& pushArm, OomAllocState& st)
            {
                pushArm(co, st);
                return 1;
            }
        );

        // 5b. Fresh coroutine OOM on LOP_GETGLOBAL (warmed cache, safeenv disabled via optLevel=0)
        checkStackLanesOom(
            "=InterpSavedPcGetGlobal",
            "return function(arm)\n"
            "    if arm then\n"
            "        arm()\n"
            "    end\n"
            "    local v = testGlobalVec\n"
            "    return v\n"
            "end\n",
            0,
            false,
            LOP_GETGLOBAL,
            5,
            [](lua_State* L)
            {
                lua_pushvector3(L, 1.0, 2.0, 3.0);
                lua_setglobal(L, "testGlobalVec");
            },
            [](lua_State* L)
            {
                lua_pushvalue(L, -1);
                lua_pushnil(L);
                REQUIRE(lua_pcall(L, 1, 1, 0) == 0);
                lua_pop(L, 1);
            },
            [](lua_State*, lua_State* co, auto& pushArm, OomAllocState& st)
            {
                pushArm(co, st);
                return 1;
            }
        );

        // 5c. Fresh coroutine OOM on LOP_GETTABLEKS (warmed slot cache)
        checkStackLanesOom(
            "=InterpSavedPcGetTableKS",
            "return function(tbl, arm)\n"
            "    if arm then\n"
            "        arm()\n"
            "    end\n"
            "    local v = tbl.pos\n"
            "    return v\n"
            "end\n",
            2,
            false,
            LOP_GETTABLEKS,
            5,
            [](lua_State* L)
            {
                lua_createtable(L, 0, 1);
                lua_pushvector3(L, 4.0, 5.0, 6.0);
                lua_setfield(L, -2, "pos");
                lua_setglobal(L, "cachedObj");
            },
            [](lua_State* L)
            {
                lua_pushvalue(L, -1);
                lua_getglobal(L, "cachedObj");
                lua_pushnil(L);
                REQUIRE(lua_pcall(L, 2, 1, 0) == 0);
                lua_pop(L, 1);
            },
            [](lua_State* L, lua_State* co, auto& pushArm, OomAllocState& st)
            {
                lua_getglobal(L, "cachedObj");
                lua_xmove(L, co, 1);
                pushArm(co, st);
                return 2;
            }
        );

        // 5d. Fresh coroutine OOM on LOP_GETUPVAL (closed upvalue holding double vector)
        checkStackLanesOom(
            "=InterpSavedPcGetUpval",
            "return function(initVec)\n"
            "    local uv = initVec\n"
            "    return function(arm)\n"
            "        arm()\n"
            "        local x = 1\n"
            "        local v = uv\n"
            "        return v\n"
            "    end\n"
            "end\n",
            2,
            false,
            LOP_GETUPVAL,
            6,
            [](lua_State*) {},
            [](lua_State* L)
            {
                lua_pushvector3(L, 7.0, 8.0, 9.0);
                REQUIRE(lua_pcall(L, 1, 1, 0) == 0); // replaces factory on L stack with inner closure
            },
            [](lua_State*, lua_State* co, auto& pushArm, OomAllocState& st)
            {
                pushArm(co, st);
                return 1;
            }
        );

        // 5e. Fresh coroutine OOM on LOP_FORGLOOP hash table iteration with double-vector key
        checkStackLanesOom(
            "=InterpSavedPcForGLoopVecKey",
            "return function(tbl, arm)\n"
            "    arm()\n"
            "    local s = 0\n"
            "    s += 1\n"
            "    for k, v in tbl do\n"
            "        s += v\n"
            "    end\n"
            "    return s\n"
            "end\n",
            2,
            false,
            LOP_FORGLOOP,
            5,
            [](lua_State* L)
            {
                lua_createtable(L, 0, 1);
                lua_pushvector3(L, 1.0, 2.0, 3.0);
                lua_pushinteger(L, 42);
                lua_settable(L, -3);
                lua_setglobal(L, "vecKeyTbl");
            },
            [](lua_State*) {},
            [](lua_State* L, lua_State* co, auto& pushArm, OomAllocState& st)
            {
                lua_getglobal(L, "vecKeyTbl");
                lua_xmove(L, co, 1);
                pushArm(co, st);
                return 2;
            }
        );

        // 5f. Active thread OOM on LOP_SETGLOBAL (warmed non-vector hash slot)
        checkContainerOom(
            "=InterpSavedPcSetGlobal",
            "return function(v, arm)\n"
            "    if arm then\n"
            "        arm()\n"
            "    end\n"
            "    gSlot = v\n"
            "end\n",
            0,
            LOP_SETGLOBAL,
            5,
            sizeof(TableLanes),
            [](lua_State* L)
            {
                lua_pushinteger(L, 0);
                lua_setglobal(L, "gSlot");
                lua_pushvalue(L, 1);
                lua_pushinteger(L, 1);
                lua_pushnil(L);
                REQUIRE(lua_pcall(L, 2, 0, 0) == 0);
            },
            [](lua_State* L, auto& pushArm, ContainerArmState& cas)
            {
                lua_pushvector3(L, 1.0, 2.0, 3.0);
                pushArm(L, cas);
                return 2;
            }
        );

        // 5g. Active thread OOM on LOP_SETTABLE (existing array slot holding non-vector)
        checkContainerOom(
            "=InterpSavedPcSetTable",
            "return function(tbl, idx, v, arm)\n"
            "    arm()\n"
            "    local x = idx\n"
            "    tbl[x] = v\n"
            "end\n",
            2,
            LOP_SETTABLE,
            4,
            sizeof(TableLanes),
            [](lua_State* L)
            {
                lua_createtable(L, 1, 0);
                lua_pushinteger(L, 0);
                lua_rawseti(L, -2, 1);
                lua_setglobal(L, "arrTbl");
            },
            [](lua_State* L, auto& pushArm, ContainerArmState& cas)
            {
                lua_getglobal(L, "arrTbl");
                lua_pushinteger(L, 1);
                lua_pushvector3(L, 1.0, 2.0, 3.0);
                pushArm(L, cas);
                return 4;
            }
        );

        // 5h. Active thread OOM on LOP_SETTABLEKS (warmed non-vector hash slot)
        checkContainerOom(
            "=InterpSavedPcSetTableKS",
            "return function(tbl, v, arm)\n"
            "    if arm then\n"
            "        arm()\n"
            "    end\n"
            "    tbl.pos = v\n"
            "end\n",
            2,
            LOP_SETTABLEKS,
            5,
            sizeof(TableLanes),
            [](lua_State* L)
            {
                lua_createtable(L, 0, 1);
                lua_pushinteger(L, 0);
                lua_setfield(L, -2, "pos");
                lua_setglobal(L, "objTbl");
                lua_pushvalue(L, 1);
                lua_getglobal(L, "objTbl");
                lua_pushinteger(L, 0);
                lua_pushnil(L);
                REQUIRE(lua_pcall(L, 3, 0, 0) == 0);
            },
            [](lua_State* L, auto& pushArm, ContainerArmState& cas)
            {
                lua_getglobal(L, "objTbl");
                lua_pushvector3(L, 1.0, 2.0, 3.0);
                pushArm(L, cas);
                return 3;
            }
        );

        // 5i. Active thread OOM on LOP_SETTABLEN (existing array slot holding non-vector)
        checkContainerOom(
            "=InterpSavedPcSetTableN",
            "return function(tbl, v, arm)\n"
            "    arm()\n"
            "    local x = 1\n"
            "    tbl[1] = v\n"
            "end\n",
            2,
            LOP_SETTABLEN,
            4,
            sizeof(TableLanes),
            [](lua_State* L)
            {
                lua_createtable(L, 1, 0);
                lua_pushinteger(L, 0);
                lua_rawseti(L, -2, 1);
                lua_setglobal(L, "arrTblN");
            },
            [](lua_State* L, auto& pushArm, ContainerArmState& cas)
            {
                lua_getglobal(L, "arrTblN");
                lua_pushvector3(L, 1.0, 2.0, 3.0);
                pushArm(L, cas);
                return 3;
            }
        );

        // 5j. Active thread OOM on LOP_SETUPVAL (closed non-vector upvalue)
        checkContainerOom(
            "=InterpSavedPcSetUpval",
            "return function()\n"
            "    local uv: any = 0\n"
            "    return function(v, arm)\n"
            "        arm()\n"
            "        local x = 1\n"
            "        uv = v\n"
            "    end\n"
            "end\n",
            2,
            LOP_SETUPVAL,
            6,
            sizeof(DoubleVectorLanes),
            [](lua_State* L)
            {
                REQUIRE(lua_pcall(L, 0, 1, 0) == 0); // L[1] = inner closure with closed uv
            },
            [](lua_State* L, auto& pushArm, ContainerArmState& cas)
            {
                lua_pushvector3(L, 1.0, 2.0, 3.0);
                pushArm(L, cas);
                return 2;
            }
        );
    }

    // 6. lua_replace(L, LUA_REGISTRYINDEX) accepts a table and ignores double vectors in Release
    {
        LuauStatePtr state = makeTestState(/*openLibs=*/false);
        lua_State* L = state.get();
        REQUIRE(L != nullptr);

        lua_newtable(L);
        lua_pushinteger(L, 42);
        lua_setfield(L, -2, "ok");
        lua_replace(L, LUA_REGISTRYINDEX);
        CHECK_EQ(lua_gettop(L), 0);
        lua_getfield(L, LUA_REGISTRYINDEX, "ok");
        CHECK_EQ(lua_tointeger(L, -1), 42);
        lua_pop(L, 1);
        luaC_validate(L);

#ifndef LUAU_ASSERTENABLED
        lua_pushvector3(L, 1.0, 2.0, 3.0);
        lua_replace(L, LUA_REGISTRYINDEX);
        CHECK_EQ(lua_gettop(L), 0);
        CHECK(ttistable(registry(L)));
        lua_getfield(L, LUA_REGISTRYINDEX, "ok");
        CHECK_EQ(lua_tointeger(L, -1), 42);
        lua_pop(L, 1);
        luaC_validate(L);
#endif
    }
}

TEST_CASE("DenseDoubleVectorArrays")
{
    auto runDenseCase = [](bool useCodegen)
    {
        if (useCodegen && !Luau::CodeGen::isSupported())
            return;

        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();

        const char* src = R"(
-- 1. Untyped array creation -> generic non-vector vs dense vector
local u1 = table.create(32)
assert(#u1 == 0 and u1[1] == nil and u1[32] == nil)
for _, _ in ipairs(u1) do assert(false) end
for _, _ in pairs(u1) do assert(false) end
u1[5] = 42
u1[6] = "hello"
assert(#u1 == 6 and u1[5] == 42 and u1[6] == "hello")

local u2 = table.create(32)
u2[1] = vector.create(1, 2, 3, 4)
u2[32] = vector.create(5, 6, 7, 8)
assert(#u2 == 32 and u2[1] == vector.create(1, 2, 3, 4) and u2[2] == nil and u2[32] == vector.create(5, 6, 7, 8))

local u3 = table.create(64)
u3.foo = 123
u3[1] = vector.create(9, 8, 7)
assert(u3.foo == 123 and #u3 == 1 and u3[1] == vector.create(9, 8, 7))
for i = 1, 5 do
    local t = {}
    t.pos = vector.create(i, i + 1, i + 2)
    t.vel = vector.create(i + 3, i + 4, i + 5)
    local u = table.create(64)
    u.pos = vector.create(i + 6, i + 7, i + 8)
    u.vel = vector.create(i + 9, i + 10, i + 11)
    assert(t.pos == vector.create(i, i + 1, i + 2) and t.vel == vector.create(i + 3, i + 4, i + 5))
    assert(u.pos == vector.create(i + 6, i + 7, i + 8) and u.vel == vector.create(i + 9, i + 10, i + 11))
end

-- 2. Filled dense vector creation, constant GETTABLEN/SETTABLEN, GETTABLE/SETTABLE, ipairs, pairs
local d = table.create(20, vector.create(1, 2, 3, 4))
assert(#d == 20)
d[1] = vector.create(10, 20, 30, 40)
d[2] = vector.create(11, 21, 31, 41)
d.label = "dense"
d[-1] = "neg"
d.hvec = vector.create(99, 98, 97, 96)
assert(d[1] == vector.create(10, 20, 30, 40) and d[2] == vector.create(11, 21, 31, 41) and d[20] == vector.create(1, 2, 3, 4))
assert(d.label == "dense" and d[-1] == "neg" and d.hvec == vector.create(99, 98, 97, 96))

local ipSum = 0
local ipCount = 0
for i, v in ipairs(d) do
    ipCount += 1
    ipSum += v.x
end
assert(ipCount == 20 and ipSum == 10 + 11 + 18 * 1)

-- 3. Holes, #t boundary, ipairs stop, pairs skip
d[5] = nil
assert(#d == 20)
local sh = table.create(8, vector.create(1, 2, 3, 4))
sh[8] = nil
assert(#sh == 7)
for i = 5, 7 do sh[i] = nil end
assert(#sh == 4)
local ipHole = 0
for i, v in ipairs(d) do
    ipHole += 1
    assert(i == ipHole)
end
assert(ipHole == 4)
local pairVecCount = 0
local pairHashCount = 0
for k, v in pairs(d) do
    if type(k) == "number" and k >= 1 then
        pairVecCount += 1
        assert(type(v) == "vector")
    else
        pairHashCount += 1
    end
end
assert(pairVecCount == 19 and pairHashCount == 3)
d[5] = vector.create(5, 5, 5, 5)
assert(#d == 20)

local coCnt, coSum = 0, 0
local co = coroutine.create(function(t)
    for _, v in ipairs(t) do
        coCnt += 1
        coSum += v.x
    end
end)
assert(coroutine.resume(co, d))
assert(coCnt == 20 and coSum == 10 + 11 + 5 + 17 * 1)

-- 4. Empty table {} promotion & doubling dense growth + table.insert/remove
local empty = {}
for i = 1, 25 do
    empty[i] = vector.create(i, i * 2, i * 3, i * 4)
end
assert(#empty == 25 and empty[25] == vector.create(25, 50, 75, 100))
table.insert(empty, vector.create(26, 52, 78, 104))
assert(#empty == 26 and empty[26].x == 26)
local rem = table.remove(empty, 2)
assert(rem == vector.create(2, 4, 6, 8) and #empty == 25 and empty[2] == vector.create(3, 6, 9, 12))

-- 5. table.clone, table.clear, table.move (dense-dense overlap/non-overlap, dense->untyped, dense->generic), unpack, find, maxn, sort, freeze
local cloned = table.clone(d)
assert(#cloned == 20 and cloned[1] == d[1] and cloned.label == "dense" and cloned.hvec == d.hvec)
cloned[1] = vector.create(0, 0, 0, 0)
assert(d[1] == vector.create(10, 20, 30, 40))

local dstMove = table.create(16)
table.move(empty, 1, 10, 1, dstMove)
assert(#dstMove == 10 and dstMove[10] == empty[10])
table.move(dstMove, 1, 5, 3, dstMove) -- overlap forward
assert(dstMove[7] == empty[5])
table.move(dstMove, 3, 7, 1, dstMove) -- overlap backward
assert(dstMove[1] == empty[1] and dstMove[5] == empty[5])

local a1, a2, a3, a4 = table.unpack(empty, 1, 4)
assert(a1 == empty[1] and a4 == empty[4])
assert(table.find(empty, vector.create(26, 52, 78, 104)) == 25)
assert(table.find(empty, vector.create(999, 0, 0, 0)) == nil)
assert(table.find(empty, vector.create(1, 2, 3, 4), 2) == nil)
assert(table.find(empty, vector.create(1, 2, 3, 4), 50) == nil)
local eqProxy = setmetatable({}, { __eq = function() return false end })
assert(table.find(empty, eqProxy) == nil)
assert(table.maxn(d) == 20)

table.clear(cloned)
assert(#cloned == 0 and cloned[1] == nil and cloned.label == nil)

local frozen = table.create(8, vector.create(2, 4, 6, 8))
table.freeze(frozen)
assert(frozen[1] == vector.create(2, 4, 6, 8))
local okWrite = pcall(function() frozen[1] = vector.create(0, 0, 0, 0) end)
local okSort = pcall(function() table.sort(frozen, function() return false end) end)
assert(not okWrite and not okSort)

-- 6. Metatables on DenseVec: __index on holes, __newindex ONLY on holes
local mtLog = {}
local mtab = table.create(8, vector.create(1, 1, 1, 1))
mtab[4] = nil
setmetatable(mtab, {
    __index = function(_, k)
        return "miss-" .. tostring(k)
    end,
    __newindex = function(t, k, v)
        table.insert(mtLog, tostring(k))
        rawset(t, k, v)
    end,
})
assert(mtab[1] == vector.create(1, 1, 1, 1) and mtab[4] == "miss-4" and mtab[12] == "miss-12")
mtab[1] = vector.create(2, 2, 2, 2) -- overwrite non-hole: must NOT fire __newindex
assert(#mtLog == 0 and mtab[1] == vector.create(2, 2, 2, 2))
mtab[4] = vector.create(4, 4, 4, 4) -- write hole: MUST fire __newindex
assert(#mtLog == 1 and mtLog[1] == "4" and mtab[4] == vector.create(4, 4, 4, 4))

-- Readonly table with metamethod skips metacache safely
local vecMt = table.create(4, vector.create(3, 3, 3, 3))
vecMt.__index = vecMt
table.freeze(vecMt)
local sub = setmetatable({}, vecMt)
assert(sub[1] == vector.create(3, 3, 3, 3))

-- 7. Demotion on non-vector write + bit-exact hole-sentinel NaN preservation
local demo = table.create(12, vector.create(3, 4, 5, 6))
demo.extra = vector.create(7, 8, 9, 10)
demo[5] = "demoted"
assert(#demo == 12 and demo[5] == "demoted" and demo[1] == vector.create(3, 4, 5, 6) and demo.extra == vector.create(7, 8, 9, 10))
table.sort(empty, function(lhs, rhs) return lhs.x > rhs.x end)
assert(empty[1].x >= empty[2].x)

local buf = buffer.create(8)
buffer.writeu32(buf, 0, 0x00000001)
buffer.writeu32(buf, 4, 0xfff80000)
local holeNan = buffer.readf64(buf, 0)
local nanVec = vector.create(holeNan, 2, 3, 4)
local nanArr = table.create(8, vector.create(1, 1, 1, 1))
nanArr[3] = nanVec
assert(nanArr[3] ~= nil)
local readBack = nanArr[3]
buffer.writef64(buf, 0, readBack.x)
assert(buffer.readu32(buf, 0) == 0x00000001 and buffer.readu32(buf, 4) == 0xfff80000)

local nanArr2 = table.create(8, nanVec)
assert(nanArr2[8] ~= nil)
buffer.writef64(buf, 0, nanArr2[8].x)
assert(buffer.readu32(buf, 0) == 0x00000001 and buffer.readu32(buf, 4) == 0xfff80000)

-- 7b. GET_DENSE_VEC overwrite-in-place tag/liveness (ra==rb / ra==rc on holes) and SET_DENSE_VEC reload
local function readAliasSelf(t, i, idx)
    local a = t
    a = a[i]
    local k = i
    k = t[k]
    local x = vector.create(1, 2, 3, 4)
    x = 1e300
    x = t[idx]
    local y = t[2]
    y = 2e300
    y = t[2]
    t[3] = vector.create(7, 8, 9, 10)
    local z = t[3]
    return a, k, x, y, z
end
local fillTbl = table.create(4, vector.create(5, 6, 7, 8))
local a1, k1, x1, y1, z1 = readAliasSelf(fillTbl, 1, 2)
assert(a1 == vector.create(5, 6, 7, 8) and k1 == a1 and x1 == a1 and y1 == a1 and z1 == vector.create(7, 8, 9, 10))
local holeTbl = table.create(4, vector.create(1, 2, 3, 4))
holeTbl[1] = nil
local a2, k2, x2, y2, z2 = readAliasSelf(holeTbl, 1, 1)
assert(a2 == nil and k2 == nil and x2 == nil and y2 == vector.create(1, 2, 3, 4) and z2 == vector.create(7, 8, 9, 10))

return d, u2
)";

        loadNanTagScript(L, "=DenseVecTest", src, useCodegen);

        int status = lua_pcall(L, 0, 2, 0);
        if (status != 0)
            FAIL_CHECK(std::string(lua_tostring(L, -1)));
        REQUIRE(status == 0);

        // 8. C API inspection & mutation on dense arrays (lua_rawgeti, lua_rawget, lua_rawseti, lua_rawset, lua_rawiter)
        REQUIRE(lua_istable(L, -2));
        REQUIRE(lua_istable(L, -1));
        CHECK(luai_isdensevecarray(hvalue(L->top - 2)));
        CHECK(luai_isdensevecarray(hvalue(L->top - 1)));

        int niter = 0;
        int iterCount = 0;
        while ((niter = lua_rawiter(L, -2, niter)) != -1)
        {
            iterCount++;
            lua_pop(L, 2);
        }
        CHECK_EQ(iterCount, 23); // 20 dense + label + -1 + hvec

        lua_rawgeti(L, -2, 1);
        CHECK_EQ(lua_type(L, -1), LUA_TVECTOR);
        lua_pop(L, 1);

        lua_pushnumber(L, 2);
        lua_rawget(L, -3);
        CHECK_EQ(lua_type(L, -1), LUA_TVECTOR);
        lua_pop(L, 1);

        lua_pushvector3(L, 12, 13, 14);
        lua_rawseti(L, -3, 3);
        CHECK(luai_isdensevecarray(hvalue(L->top - 2)));

        lua_pushnumber(L, 4);
        lua_pushstring(L, "c_demote");
        lua_rawset(L, -4);
        CHECK(!luai_isdensevecarray(hvalue(L->top - 2)));

        auto pushUntyped64 = [L]()
        {
            lua_getglobal(L, "table");
            lua_getfield(L, -1, "create");
            lua_pushinteger(L, 64);
            lua_call(L, 1, 1);
            lua_remove(L, -2);
            REQUIRE(luai_isuntypedarray(hvalue(L->top - 1)));
        };
        pushUntyped64();
        lua_pushinteger(L, 42);
        lua_rawsetfield(L, -2, "field");
        CHECK(!luai_isuntypedarray(hvalue(L->top - 1)));
        CHECK_EQ(hvalue(L->top - 1)->sizearray, 64);
        lua_pop(L, 1);

        pushUntyped64();
        lua_pushinteger(L, 77);
        lua_rawsetptagged(L, -2, reinterpret_cast<void*>(0x1234), 3);
        CHECK(!luai_isuntypedarray(hvalue(L->top - 1)));
        CHECK_EQ(hvalue(L->top - 1)->sizearray, 64);
        lua_pop(L, 1);

        pushUntyped64();
        luaH_resizehash(L, hvalue(L->top - 1), 8);
        CHECK(!luai_isuntypedarray(hvalue(L->top - 1)));
        CHECK_EQ(hvalue(L->top - 1)->sizearray, 64);
        lua_pushvector3(L, 1, 2, 3);
        lua_rawseti(L, -2, 64);
        lua_pop(L, 1);

        luaC_validate(L);
    };

    runDenseCase(false);
    runDenseCase(true);

    // 9. Exhaustive OOM injection across dense creation, untyped promotion, dense grow, and dense->TableLanes demotion
    const char* oomSrc = R"(
local a = table.create(64)
a[1] = vector.create(1, 2, 3, 4)
local b = table.create(64, vector.create(2, 3, 4, 5))
b.extra = vector.create(9, 8, 7, 6)
b[65] = vector.create(3, 4, 5, 6)
local c = {}
for i = 1, 20 do c[i] = vector.create(i, 0, 0, 0) end
b[1] = "demote"
c[2] = "demote"
local d = table.clone(a)
return d[1].x
)";
    std::string oomBc = compileNanTagScript(oomSrc, /*optimizationLevel=*/1);

    for (int k = 1;; ++k)
    {
        OomAllocState st;
        {
            LuauStatePtr state = makeTestState(true, oomAlloc, &st);
            lua_State* L = state.get();
            loadNanTagBytecode(L, "=DenseOom", oomBc, /*enableCodegen=*/false);
            st.failAt = k;
            st.active = true;
            int status = lua_pcall(L, 0, 1, 0);
            st.active = false;
            luaC_validate(L);
            if (!st.triggered)
                CHECK_EQ(status, 0);
        }
        CHECK_EQ(st.liveBytes, 0u);
        if (!st.triggered)
            break;
    }

    // 10. Fresh-thread (stacklanes == nullptr) OOM in dense LOP_GETTABLE / LOP_GETTABLEN / LOP_FORGLOOP
    for (const char* denseOpSrc : {
             "local t = dense; armOom(); local v = t[1]; return v",
             "local t, i = dense, 2; armOom(); local v = t[i]; return v",
             "local t = dense; armOom(); local s = 0; for _, v in ipairs(t) do s += v.x end; return s",
         })
    {
        OomAllocState st;
        {
            LuauStatePtr state = makeTestState(true, oomAlloc, &st);
            lua_State* L = state.get();
            REQUIRE(L != nullptr);

            lua_State* co = lua_newthread(L);
            loadNanTagScript(co, "=DenseSetup", "dense = table.create(4, vector.create(1, 2, 3, 4))", /*enableCodegen=*/false);
            REQUIRE(lua_pcall(co, 0, 0, 0) == 0);
            lua_pop(L, 1); // pop co thread
            REQUIRE((L->stacklanes == nullptr));
            REQUIRE(L->global->hasdoublevectors == 1);

            lua_pushlightuserdata(L, &st);
            lua_pushcclosure(
                L,
                [](lua_State* C) -> int
                {
                    OomAllocState* s = static_cast<OomAllocState*>(lua_touserdata(C, lua_upvalueindex(1)));
                    s->allocCalls = 0;
                    s->failAt = 1;
                    s->triggered = false;
                    s->active = true;
                    return 0;
                },
                "armOom",
                1
            );
            lua_setglobal(L, "armOom");

            std::string bc = compileNanTagScript(denseOpSrc, /*optimizationLevel=*/1);
            loadNanTagBytecode(L, "=DenseReadOom", bc, /*enableCodegen=*/false);
            int status = lua_pcall(L, 0, 1, 0);
            st.active = false;
            if (status != LUA_OK)
                lua_pop(L, 1);
            CHECK_EQ(status, LUA_ERRMEM);
            CHECK(st.triggered);
            CHECK((L->stacklanes == nullptr));
            luaC_validate(L);
        }
        CHECK_EQ(st.liveBytes, 0u);
    }

    // 11. Native GET_DENSE_VEC cold EnsureStackLanes OOM must refresh L->ci->savedpc
    if (Luau::CodeGen::isSupported())
    {
        struct DenseSavedPcCtx
        {
            OomAllocState* st = nullptr;
            int line = -1;
            bool wasNative = false;
        };

        const char* denseCodegenSrc = "return function(dense, arm)\n"
                                      "    arm()\n"
                                      "    local a = 1\n"
                                      "    local b = a + 1\n"
                                      "    local v = dense[1]\n"
                                      "    return v\n"
                                      "end\n";
        std::string bc = compileNanTagScript(denseCodegenSrc, /*optimizationLevel=*/2, /*vectorConstFolder=*/true);

        OomAllocState st;
        {
            LuauStatePtr state = makeTestState(true, oomAlloc, &st);
            lua_State* L = state.get();
            REQUIRE(L != nullptr);

            luaL_sandbox(L);
            luaL_sandboxthread(L);
            loadNanTagScript(L, "=DenseSavedPcSetup", "return table.create(4, vector.create(1, 2, 3, 4))", /*enableCodegen=*/false);
            REQUIRE(lua_pcall(L, 0, 1, 0) == 0); // L[1] = dense

            loadNanTagBytecode(L, "=DenseSavedPcOom", bc, /*enableCodegen=*/true);
            REQUIRE(lua_pcall(L, 0, 1, 0) == 0); // L[2] = fn

            lua_State* co = lua_newthread(L); // L[3] = co
            REQUIRE((co->stacklanes == nullptr));

            DenseSavedPcCtx errCtx{&st, -1, false};
            lua_pushlightuserdata(co, &errCtx);
            lua_pushcclosure(
                co,
                [](lua_State* L1) -> int
                {
                    DenseSavedPcCtx* ctx = static_cast<DenseSavedPcCtx*>(lua_touserdata(L1, lua_upvalueindex(1)));
                    ctx->st->active = false;
                    ctx->wasNative = (L1->ci[-1].flags & LUA_CALLINFO_NATIVE) != 0;
                    lua_Debug ar = {};
                    if (lua_getinfo(L1, 1, "l", &ar))
                        ctx->line = ar.currentline;
                    return 1;
                },
                "denseOomErrHandler",
                1
            ); // co[1] = errfunc

            lua_pushvalue(L, 2);
            lua_xmove(L, co, 1); // co[2] = fn
            lua_pushvalue(L, 1);
            lua_xmove(L, co, 1); // co[3] = dense

            lua_pushlightuserdata(co, &st);
            lua_pushcclosure(
                co,
                [](lua_State* L1) -> int
                {
                    OomAllocState* oom = static_cast<OomAllocState*>(lua_touserdata(L1, lua_upvalueindex(1)));
                    oom->allocCalls = 0;
                    oom->failAt = 1;
                    oom->triggered = false;
                    oom->active = true;
                    return 0;
                },
                "armDenseOom",
                1
            ); // co[4] = arm

            REQUIRE((co->stacklanes == nullptr));
            int status = lua_pcall(co, 2, 1, 1);
            st.active = false;
            CHECK_EQ(status, LUA_ERRMEM);
            CHECK(st.triggered);
            CHECK(errCtx.wasNative);
            CHECK_EQ(errCtx.line, 5);
            CHECK((co->stacklanes == nullptr));
            lua_pop(L, 3); // pop co, fn, dense
            luaC_validate(L);
        }
        CHECK_EQ(st.liveBytes, 0u);
    }

    // 12. lua_unref must demote a dense double-vector registry before luaH_getnum
    {
        LuauStatePtr state = makeTestState(/*openLibs=*/false);
        lua_State* L = state.get();
        REQUIRE(L != nullptr);

        lua_createtable(L, 0, 0);
        lua_pushvector3(L, 1.0, 2.0, 3.0);
        lua_rawseti(L, -2, 1);
        lua_pushvector3(L, 4.0, 5.0, 6.0);
        lua_rawseti(L, -2, 2);
        LuaTable* reg = hvalue(L->top - 1);
        REQUIRE(luai_isdensevecarray(reg));
        lua_replace(L, LUA_REGISTRYINDEX);

        lua_unref(L, 1);
        CHECK(!luai_isdensevecarray(reg));

        lua_rawgeti(L, LUA_REGISTRYINDEX, 2);
        const LUA_VECTOR_TYPE* v = lua_tovector(L, -1);
        REQUIRE(v != nullptr);
        CHECK_EQ(v[0], doctest::Approx(4.0));
        CHECK_EQ(v[1], doctest::Approx(5.0));
        CHECK_EQ(v[2], doctest::Approx(6.0));
        lua_pop(L, 1);

        lua_pushinteger(L, 99);
        int reused = lua_ref(L, -1);
        lua_pop(L, 1);
        CHECK_EQ(reused, 1);
        lua_getref(L, reused);
        CHECK_EQ(lua_tointeger(L, -1), 99);
        lua_pop(L, 1);
        luaC_validate(L);
    }

    // 13. SingleStep debugstep latch into dense FORGLOOP (ipairs and pairs)
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();
        CHECK_EQ(L->global->hasdoublevectors, 0u);

        int stepCount = 0;
        lua_callbacks(L)->userdata = &stepCount;
        lua_callbacks(L)->debugstep = [](lua_State* cbL, lua_Debug*)
        {
            int* count = static_cast<int*>(lua_callbacks(cbL)->userdata);
            (*count)++;
            if (*count == 2)
            {
                lua_checkstack(cbL, 4);
                lua_createtable(cbL, 0, 0);
                lua_pushvector3(cbL, 1.0, 2.0, 3.0);
                lua_rawseti(cbL, -2, 1);
                lua_pushvector3(cbL, 10.0, 20.0, 30.0);
                lua_rawseti(cbL, -2, 2);
                lua_pushvector3(cbL, 100.0, 200.0, 300.0);
                lua_rawseti(cbL, -2, 3);
                lua_setglobal(cbL, "denseArr");
            }
        };
        lua_singlestep(L, 1);

        loadNanTagScript(
            L,
            "=DenseSingleStepForgloop",
            "local a = 1 + 2\n"
            "local b = a + 3\n"
            "local sx, sy, sz = 0, 0, 0\n"
            "for i, v in ipairs(_G.denseArr) do\n"
            "    sx += v.x * i\n"
            "    sy += v.y\n"
            "    sz += v.z\n"
            "end\n"
            "local px = 0\n"
            "for _, v in pairs(_G.denseArr) do\n"
            "    px += v.x\n"
            "end\n"
            "return a + b, sx, sy, sz, px\n",
            /*enableCodegen=*/false,
            /*optLevel=*/2,
            /*nativeRun=*/false,
            /*constFolder=*/false
        );
        CHECK_EQ(L->global->hasdoublevectors, 0u);
        REQUIRE(lua_pcall(L, 0, 5, 0) == 0);
        CHECK(stepCount > 2);
        CHECK_EQ(L->global->hasdoublevectors, 1u);
        CHECK_EQ(lua_tonumber(L, -5), doctest::Approx(9.0));
        CHECK_EQ(lua_tonumber(L, -4), doctest::Approx(321.0));
        CHECK_EQ(lua_tonumber(L, -3), doctest::Approx(222.0));
        CHECK_EQ(lua_tonumber(L, -2), doctest::Approx(333.0));
        CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(111.0));
        lua_pop(L, 5);

        lua_getglobal(L, "denseArr");
        REQUIRE(lua_istable(L, -1));
        CHECK(luai_isdensevecarray(hvalue(L->top - 1)));
        lua_pop(L, 1);
        luaC_validate(L);
    }

    // 14. VM_CHECK_GC(L) GC-interrupt (gc >= 0) latch inside LOP_FORGLOOP promoting untyped table.create(16) to dense array
    {
        struct DenseGcLatchCtx
        {
            int negHits = 0;
            int gcHits = 0;
            bool promoted = false;
        };

        const char* src = "gcDenseArr = table.create(16)\n"
                          "local isx, isy, isz = 0, 0, 0\n"
                          "local px = 0\n"
                          "armGc()\n"
                          "for i, v in ipairs(gcDenseArr) do\n"
                          "    isx += v.x * i\n"
                          "    isy += v.y\n"
                          "    isz += v.z\n"
                          "end\n"
                          "for _, v in pairs(gcDenseArr) do\n"
                          "    px += v.x\n"
                          "end\n"
                          "return isx, isy, isz, px\n";
        std::string bc = compileNanTagScript(src, /*optimizationLevel=*/2, /*vectorConstFolder=*/false);

        int expectedNeg = 0;
        {
            LuauStatePtr state = makeTestState();
            lua_State* L = state.get();
            luaL_sandbox(L);
            luaL_sandboxthread(L);
            lua_pushcfunction(
                L,
                [](lua_State* cL) -> int
                {
                    lua_getglobal(cL, "gcDenseArr");
                    lua_pushvector3(cL, 1.0, 2.0, 3.0);
                    lua_rawseti(cL, -2, 1);
                    lua_pushvector3(cL, 10.0, 20.0, 30.0);
                    lua_rawseti(cL, -2, 2);
                    lua_pushvector3(cL, 100.0, 200.0, 300.0);
                    lua_rawseti(cL, -2, 3);
                    lua_pop(cL, 1);
                    return 0;
                },
                "armGc"
            );
            lua_setglobal(L, "armGc");
            loadNanTagBytecode(L, "=DenseGcPopulatedBaseline", bc, /*enableCodegen=*/false);
            lua_callbacks(L)->userdata = &expectedNeg;
            lua_callbacks(L)->interrupt = [](lua_State* cbL, int gc)
            {
                if (gc < 0)
                    (*static_cast<int*>(lua_callbacks(cbL)->userdata))++;
            };
            REQUIRE(lua_pcall(L, 0, 4, 0) == 0);
            CHECK_EQ(lua_tonumber(L, -4), doctest::Approx(321.0));
            lua_pop(L, 4);
            luaC_validate(L);
        }

        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();
        luaL_sandbox(L);
        luaL_sandboxthread(L);
        lua_pushcfunction(
            L,
            [](lua_State* cL) -> int
            {
                cL->global->GCthreshold = cL->global->totalbytes;
                return 0;
            },
            "armGc"
        );
        lua_setglobal(L, "armGc");
        loadNanTagBytecode(L, "=DenseGcLatchForgloop", bc, /*enableCodegen=*/false);

        DenseGcLatchCtx ctx;
        lua_callbacks(L)->userdata = &ctx;
        lua_callbacks(L)->interrupt = [](lua_State* cbL, int gc)
        {
            DenseGcLatchCtx* c = static_cast<DenseGcLatchCtx*>(lua_callbacks(cbL)->userdata);
            if (gc < 0)
            {
                c->negHits++;
                return;
            }
            c->gcHits++;
            if (!c->promoted)
            {
                c->promoted = true;
                lua_checkstack(cbL, 4);
                lua_getglobal(cbL, "gcDenseArr");
                lua_pushvector3(cbL, 1.0, 2.0, 3.0);
                lua_rawseti(cbL, -2, 1);
                lua_pushvector3(cbL, 10.0, 20.0, 30.0);
                lua_rawseti(cbL, -2, 2);
                lua_pushvector3(cbL, 100.0, 200.0, 300.0);
                lua_rawseti(cbL, -2, 3);
                lua_pop(cbL, 1);
            }
        };

        CHECK_EQ(L->global->hasdoublevectors, 0u);
        REQUIRE(lua_pcall(L, 0, 4, 0) == 0);
        CHECK(ctx.promoted);
        CHECK(ctx.gcHits >= 1);
        CHECK_EQ(ctx.negHits, expectedNeg);
        CHECK_EQ(L->global->hasdoublevectors, 1u);
        CHECK_EQ(lua_tonumber(L, -4), doctest::Approx(321.0));
        CHECK_EQ(lua_tonumber(L, -3), doctest::Approx(222.0));
        CHECK_EQ(lua_tonumber(L, -2), doctest::Approx(333.0));
        CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(111.0));
        lua_pop(L, 4);

        lua_getglobal(L, "gcDenseArr");
        REQUIRE(lua_istable(L, -1));
        CHECK(luai_isdensevecarray(hvalue(L->top - 1)));
        lua_pop(L, 1);
        luaC_validate(L);
    }
}

TEST_CASE("DenseDoubleVectorHardening")
{
    auto runReturn = [](lua_State* L, const char* name, const char* src, int nresults = 1)
    {
        Luau::CompileOptions opts;
        opts.optimizationLevel = 2;
        opts.vectorPrecision = LUA_VECTOR_DOUBLE;
        std::string bc = Luau::compile(src, opts);
        REQUIRE(luau_load(L, name, bc.data(), bc.size(), 0) == 0);
        if (codegen && Luau::CodeGen::isSupported())
        {
            if (L->global->ecb.context == nullptr)
                Luau::CodeGen::create(L);
            Luau::CodeGen::CompilationOptions nativeOptions{Luau::CodeGen::CodeGen_ColdFunctions};
            Luau::CodeGen::CompilationResult cr = Luau::CodeGen::compile(L, -1, nativeOptions);
            CHECK(cr.result == Luau::CodeGen::CodeGenCompilationResult::Success);
            CHECK(!cr.hasErrors());
        }
        int status = lua_pcall(L, 0, nresults, 0);
        std::string err = status != 0 && lua_tostring(L, -1) ? lua_tostring(L, -1) : "";
        REQUIRE_MESSAGE(status == 0, err);
    };

    // 1. table.sort with n <= 1 or invalid comparator does not demote densevec arrays.
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();

        const char* sortSrc = R"(
local empty = table.create(16, vector.zero)
table.clear(empty)
table.sort(empty)

local one = table.create(16)
one[1] = vector.create(1, 2, 3)
table.sort(one)
table.sort(one, function(a, b) return a.x < b.x end)

local multi = table.create(16, vector.create(1, 2, 3))
local ok = pcall(table.sort, multi, 123)
assert(not ok)
return empty, one, multi
)";
        runReturn(L, "=DenseSortNoDemote", sortSrc, 3);
        CHECK(luai_isdensevecarray(hvalue(L->top - 3)));
        CHECK(luai_isdensevecarray(hvalue(L->top - 2)));
        CHECK(luai_isdensevecarray(hvalue(L->top - 1)));
        lua_pop(L, 3);
        luaC_validate(L);
    }

    // 2. Densevec tables with unrelated string/non-positive hash keys promote and grow without demoting,
    //    and table.clear releases hash-side TableLanes while keeping densevec backing.
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();

        const char* hashGrowSrc = R"(
local function newEmpty()
    return {}
end
local pts = newEmpty()
for i = 1, 2 do
    pts[i] = vector.create(i, i * 2, i * 3)
end
pts.tag = "mesh"
pts[0] = vector.create(9, 8, 7)
pts.meta = vector.create(4, 5, 6)
for i = 3, 100 do
    pts[i] = vector.create(i, i * 2, i * 3)
end
assert(#pts == 100)
assert(pts.tag == "mesh")
assert(pts[0] == vector.create(9, 8, 7))
assert(pts.meta == vector.create(4, 5, 6))
for i = 1, 100 do
    assert(pts[i] == vector.create(i, i * 2, i * 3))
end

local pts2 = { tag = "prehashed" }
for i = 1, 100 do
    pts2[i] = vector.create(i, i + 1, i + 2)
end
assert(#pts2 == 100 and pts2.tag == "prehashed" and pts2[100] == vector.create(100, 101, 102))

-- Ensure positive integer key already in hash prevents densevec promotion
local sparse = {}
sparse[100] = 1
sparse[1] = vector.create(1, 2, 3)
assert(sparse[100] == 1 and sparse[1] == vector.create(1, 2, 3))
return pts, pts2, sparse
)";
        runReturn(L, "=DenseGrowWithHashKeys", hashGrowSrc, 3);
        LuaTable* pts = hvalue(L->top - 3);
        LuaTable* pts2 = hvalue(L->top - 2);
        LuaTable* sparse = hvalue(L->top - 1);
        CHECK(luai_isdensevecarray(pts));
        CHECK((pts->marked & MARK_VEC_TABLE_LANES) != 0);
        CHECK(luaV_tablelanebytes(L->global, pts) > 0);
        CHECK(luai_isdensevecarray(pts2));
        CHECK(!luai_isdensevecarray(sparse));

        lua_cleartable(L, -3);
        CHECK(luai_isdensevecarray(pts));
        CHECK_EQ((pts->marked & MARK_VEC_TABLE_LANES), 0u);
        CHECK_EQ(luaV_tablelanebytes(L->global, pts), 0u);
        lua_pop(L, 3);
        luaC_validate(L);
    }

    // 3. table.move(denseSrc, ...) onto untyped table.create(N) / table.create(M < N) / dense with hash keys
    //    takes the direct dense fast path with zero TableLanes allocation.
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();

        const char* moveSrc = R"(
local src = table.create(64)
for i = 1, 64 do
    src[i] = vector.create(i, i + 0.5, i * 2)
end

local dstExact = table.create(64)
table.move(src, 1, 64, 1, dstExact)

local dstGrow = table.create(24)
table.move(src, 1, 64, 1, dstGrow)

local dstHash = table.create(16, vector.zero)
dstHash.label = "keep"
table.move(src, 1, 64, 1, dstHash)

for i = 1, 64 do
    local expected = vector.create(i, i + 0.5, i * 2)
    assert(dstExact[i] == expected)
    assert(dstGrow[i] == expected)
    assert(dstHash[i] == expected)
end
assert(#dstExact == 64 and #dstGrow == 64 and #dstHash == 64 and dstHash.label == "keep")
return dstExact, dstGrow, dstHash
)";
        runReturn(L, "=DenseMoveUntypedAndHash", moveSrc, 3);
        LuaTable* dstExact = hvalue(L->top - 3);
        LuaTable* dstGrow = hvalue(L->top - 2);
        LuaTable* dstHash = hvalue(L->top - 1);
        CHECK(luai_isdensevecarray(dstExact));
        CHECK_EQ((dstExact->marked & MARK_VEC_TABLE_LANES), 0u);
        CHECK(luai_isdensevecarray(dstGrow));
        CHECK_EQ((dstGrow->marked & MARK_VEC_TABLE_LANES), 0u);
        CHECK(luai_isdensevecarray(dstHash));
        CHECK_EQ((dstHash->marked & MARK_VEC_TABLE_LANES), 0u);
        lua_pop(L, 3);
        luaC_validate(L);
    }
}
#endif

TEST_CASE("NaNTagTrailingNextWidths")
{
    std::unique_ptr<lua_State, void (*)(lua_State*)> globalState(luaL_newstate(), lua_close);
    lua_State* L = globalState.get();
    luaL_openlibs(L);
    luaL_sandbox(L);

    const bool codegen = Luau::CodeGen::isSupported();
    if (codegen)
        Luau::CodeGen::create(L);

    const char* source = R"(
local mt = {}
mt.__index = mt
function mt:ping(x)
    return (self.a or 0) + x
end

for _, n in {1, 4, 16, 255, 256, 257, 65536, 65537} do
    local t = setmetatable({}, mt)
    for i = 1, n do
        t["k" .. tostring(i)] = i
    end
    t.a = n
    assert(t["k1"] == 1 and t["k" .. tostring(n)] == n and t["missing_key"] == nil)
    local s = 0
    for j = 1, 8 do
        s += t:ping(j)
    end
    assert(s == 8 * n + 36)
    if n <= 257 then
        local c = table.clone(t)
        assert(c["k1"] == 1 and c["k" .. tostring(n)] == n)
        for i = 1, n, 2 do
            t["k" .. tostring(i)] = nil
        end
        for i = 1, n, 2 do
            assert(t["k" .. tostring(i)] == nil)
        end
        for i = 2, n, 2 do
            assert(t["k" .. tostring(i)] == i)
        end
        table.clear(t)
        assert(next(t) == nil)
    end
end
return 1
)";

    runNanTagScript(L, "=NaNTagTrailingNextWidths", source, codegen, 2, true, false);
}

TEST_CASE("NaNTagFastClassAtomicSweepAndTypedObjectGetTableKS")
{
    ScopedFastFlag sffs[] = {
        {FFlag::DebugLuauUserDefinedClasses, true},
        {FFlag::DebugLuauUserDefinedClassesRuntime, true},
    };

    std::unique_ptr<lua_State, void (*)(lua_State*)> globalState(luaL_newstate(), lua_close);
    lua_State* L = globalState.get();
    luaL_openlibs(L);
    luaL_sandbox(L);

    const bool codegen = Luau::CodeGen::isSupported();
    if (codegen)
        Luau::CodeGen::create(L);

    // 1. Typed LBC_TYPE_OBJECT GETTABLEKS must not leave an orphaned LOAD_TAG (IrBuilder.cpp:261 assert)
    const char* typedSrc = R"(
class FastVec2
    public x: number
    public y: number
    public function __init(self, x: number, y: number)
        self.x = x
        self.y = y
    end
end

local function readSum(o: FastVec2): number
    return o.x + o.y
end

local inst = FastVec2(10, 32)
local acc = 0
for i = 1, 20 do
    acc += readSum(inst)
end
assert(acc == 840)
return 1
)";
    runNanTagScript(L, "=NaNTagTypedObjectGetTableKS", typedSrc, codegen, 2, true, false);

    // Ensure GC starts from GCSpause so the upcoming incremental cycle sweeps EphemClass freshly.
    lua_gc(L, LUA_GCCOLLECT, 0);
    REQUIRE(L->global->gcstate == GCSpause);

    // 2. Create a temporary fast-slot class, drop all references, step GC into GCSsweep (past atomic()),
    // and verify ext->fastclasses[slot] is cleared immediately before sweeping completes and CodeGen compilation is safe.
    const char* ephemSrc = R"(
local class EphemClass
    public ephemField: number
    public function __init(self, v: number)
        self.ephemField = v
    end
end
do
    local e = EphemClass(7)
    assert(e.ephemField == 7)
end
return 1
)";
    runNanTagScript(L, "=NaNTagEphemClass", ephemSrc, codegen, 2, true, false);

    global_State* g = L->global;
    REQUIRE(g->ext != nullptr);
    int ephemSlot = -1;
    for (int i = 0; i < LUA_OBJECT_FAST_SLOTS; i++)
    {
        if (LuauClass* cls = g->ext->fastclasses[i])
        {
            if (cls->name && strcmp(getstr(cls->name), "EphemClass") == 0)
                ephemSlot = i;
        }
    }
    REQUIRE(ephemSlot >= 0);

    // Step incremental GC past the current state if needed and into GCSsweep (right after atomic()) without finishing the full sweep.
    int steps = 0;
    if (g->gcstate == GCSsweep)
    {
        while (g->gcstate != GCSpause && steps < 10000)
        {
            lua_gc(L, LUA_GCSTEP, 1);
            steps++;
        }
    }
    while (g->gcstate != GCSsweep && steps < 10000)
    {
        lua_gc(L, LUA_GCSTEP, 1);
        steps++;
    }
    REQUIRE(g->gcstate == GCSsweep);
    CHECK(g->ext->fastclasses[ephemSlot] == nullptr);

    // Compiling a new native function mid-GCSsweep must inspect ext->fastclasses safely.
    const char* compileDuringSweep = R"(
local function readField(t)
    return t.ephemField
end
assert(readField({ ephemField = 99 }) == 99)
return 1
)";
    runNanTagScript(L, "=NaNTagCompileDuringSweep", compileDuringSweep, codegen, 2, true, false);
    lua_gc(L, LUA_GCCOLLECT, 0);
}

TEST_CASE("NaNTagDeadFatHandleDecodesToDeadKey")
{
    CHECK(!luai_hasuniquenantag(LUA_TDEADKEY));
    for (uint32_t kind = 0; kind < LUA_NANTAG_FATHANDLE_COUNT; ++kind)
    {
        NaNTag tag;
        tag.bits = LUA_NANTAG_DEADFATHANDLE_BASE + kind;
        CHECK(int(tag) == LUA_TDEADKEY);
        CHECK(tag == LUA_TDEADKEY);
        CHECK(tag != LUA_TUSERDATA);
        CHECK(tag != LUA_TLIGHTUSERDATA);
        CHECK(tag.bits < LUA_NANTAG_COLLECTABLE_MIN);
    }
}

#if LUA_VECTOR_DOUBLE == 1
TEST_CASE("OwnerLocalDoublesLatchBypassViaVectorZeroMru")
{
    // Non-sandboxed fresh VM: luaopen_vector populates vector.zero/vector.one while hasdoublevectors == 0.
    // A native write `vector[1] = vector.zero` must NOT hit a pre-populated MRU table slot without setting
    // hasdoublevectors = 1, and subsequent interpreter reads via GETTABLEN/GETTABLE/FORGLOOP must latch safely.
    std::unique_ptr<lua_State, void (*)(lua_State*)> globalState(luaL_newstate(), lua_close);
    lua_State* L = globalState.get();
    luaL_openlibs(L);

    CHECK(L->global->hasdoublevectors == 0);
    CHECK(L->global->lastlanetable[0] == nullptr);
    CHECK(L->global->lastlanetable[1] == nullptr);

    // Unfreeze `vector` to exercise direct native writes into the same table populated by luaopen_vector.
    lua_getglobal(L, "vector");
    lua_setreadonly(L, -1, 0);
    lua_pop(L, 1);

    const bool codegen = Luau::CodeGen::isSupported();
    if (codegen)
        Luau::CodeGen::create(L);

    const char* nativeWriteSrc = R"(
vector[1] = 0
local function copyIntoVectorArr(t)
    t[1] = t.zero
end
copyIntoVectorArr(vector)
return 1
)";
    runNanTagScript(L, "=LatchNativeWrite", nativeWriteSrc, codegen, 2, true, false, false);
    CHECK(L->global->hasdoublevectors == 1);

    const char* interpReadSrc = R"(
local a = vector[1]
local idx = 1
local b = vector[idx]
local c = nil
for i, v in ipairs(vector) do
    if i == 1 then
        c = v
    end
end
assert(a == vector.zero and b == vector.zero and c == vector.zero)
return 1
)";
    runNanTagScript(L, "=LatchInterpRead", interpReadSrc, false, 2, true, false, false);
}

TEST_CASE("OwnerLocalDoublesHardening")
{
    auto runReturn = [](lua_State* L, const char* name, const char* src, int nresults = 1)
    {
        Luau::CompileOptions opts;
        opts.optimizationLevel = 2;
        opts.vectorPrecision = LUA_VECTOR_DOUBLE;
        std::string bc = Luau::compile(src, opts);
        REQUIRE(luau_load(L, name, bc.data(), bc.size(), 0) == 0);
        if (codegen && Luau::CodeGen::isSupported())
        {
            if (L->global->ecb.context == nullptr)
                Luau::CodeGen::create(L);
            Luau::CodeGen::CompilationOptions nativeOptions{Luau::CodeGen::CodeGen_ColdFunctions};
            Luau::CodeGen::CompilationResult cr = Luau::CodeGen::compile(L, -1, nativeOptions);
            CHECK(cr.result == Luau::CodeGen::CodeGenCompilationResult::Success);
            CHECK(!cr.hasErrors());
        }
        int status = lua_pcall(L, 0, nresults, 0);
        std::string err = status != 0 && lua_tostring(L, -1) ? lua_tostring(L, -1) : "";
        REQUIRE_MESSAGE(status == 0, err);
    };

    // 1. O(1) cross-coroutine open-upvalue double-vector writes via stack-prefix owner + UpVal::stackidx
    //    across stack reallocations (non-stacklanes and stacklanes-active), plus closed-upval lane reuse & GC cleanup.
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();

        const char* src = R"(
local setter, getter
local function growStack(n)
    if n <= 0 then
        coroutine.yield()
        return 0
    end
    local a, b, c, d = n, n + 1, n + 2, n + 3
    return growStack(n - 1) + a - b + c - d
end

local coA = coroutine.create(function()
    local x = nil
    setter = function(v) x = v end
    getter = function() return x end
    -- Grow coA's stack before stacklanes exists, yield, receive vector writes from coB, then grow again with stacklanes active.
    growStack(48)
    assert(x == vector.create(7, 8, 9))
    growStack(96)
    assert(x == vector.create(11, 12, 13))
    return x
end)
assert(coroutine.resume(coA))

local coB = coroutine.create(function()
    setter(vector.create(1, 2, 3))
    assert(getter() == vector.create(1, 2, 3))
    setter(vector.create(4, 5, 6))
    assert(getter() == vector.create(4, 5, 6))
    setter(nil)
    assert(getter() == nil)
    setter(vector.create(7, 8, 9))
    assert(getter() == vector.create(7, 8, 9))
end)
assert(coroutine.resume(coB))

assert(coroutine.resume(coA))
setter(vector.create(11, 12, 13))
assert(getter() == vector.create(11, 12, 13))

local ok, res = coroutine.resume(coA)
assert(ok and res == vector.create(11, 12, 13))
assert(getter() == vector.create(11, 12, 13))

-- Closed upvalue: vector -> scalar -> vector reuses owned lane block and releases cleanly on GC
setter(42)
assert(getter() == 42)
setter(vector.create(14, 15, 16))
assert(getter() == vector.create(14, 15, 16))
setter("done")
assert(getter() == "done")

-- Abandoned coroutine with live open upvalue collected by GC
do
    local coDead = coroutine.create(function()
        local y = vector.create(10, 20, 30)
        local f = function() return y end
        coroutine.yield(f)
    end)
    local ok2, f = coroutine.resume(coDead)
    assert(ok2 and f() == vector.create(10, 20, 30))
end
return 1
)";
        runNanTagScript(L, "=CrossCoroutineOpenUpval", src, codegen, 2, true, false, false);
        lua_gc(L, LUA_GCCOLLECT, 0);
        CHECK_EQ(L->global->upvallanereserve.reserved, 0u);
        luaC_validate(L);
    }

    // 2. table.clear immediately releases TableLanes; weak-table GC sweeps/releases TableLanes.
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();

        const char* src = R"(
local t = {}
for i = 1, 200 do
    t["k" .. i] = vector.create(i, i + 1, i + 2)
end
return t
)";
        runReturn(L, "=TableClearRelease", src);
        REQUIRE(lua_istable(L, -1));
        LuaTable* t = hvalue(L->top - 1);
        REQUIRE((t->marked & MARK_VEC_TABLE_LANES) != 0);
        REQUIRE(luaV_tablelanebytes(L->global, t) > 0);

        lua_cleartable(L, -1);
        CHECK_EQ((t->marked & MARK_VEC_TABLE_LANES), 0u);
        CHECK_EQ(luaV_tablelanebytes(L->global, t), 0u);
        lua_pop(L, 1);

        // Also exercise table.clear fastcall path in Luau
        const char* fastClearSrc = R"(
local t = {}
for i = 1, 200 do
    t["k" .. i] = vector.create(i, i + 1, i + 2)
end
table.clear(t)
return t
)";
        runReturn(L, "=TableClearFastcall", fastClearSrc);
        LuaTable* t2 = hvalue(L->top - 1);
        CHECK_EQ((t2->marked & MARK_VEC_TABLE_LANES), 0u);
        CHECK_EQ(luaV_tablelanebytes(L->global, t2), 0u);
        lua_pop(L, 1);

        // Weak-key table with double-vector values: full and partial collection reclaim TableLanes.
        const char* weakSrc = R"(
local wt = setmetatable({}, { __mode = "k" })
local keep = {}
local k1, k2 = {}, {}
wt[k1] = vector.create(11, 22, 33)
wt[k2] = vector.create(44, 55, 66)
keep[1], keep[2] = k1, k2
for i = 1, 200 do
    wt[{}] = vector.create(i, i * 2, i * 3)
end
return wt, keep
)";
        runReturn(L, "=WeakTableLanes", weakSrc, 2);
        LuaTable* wt = hvalue(L->top - 2);
        size_t beforeBytes = luaV_tablelanebytes(L->global, wt);
        REQUIRE(beforeBytes > 4096);

        lua_gc(L, LUA_GCCOLLECT, 0);
        size_t afterPartial = luaV_tablelanebytes(L->global, wt);
        CHECK(afterPartial < beforeBytes);
        CHECK(afterPartial > 0);

        // Drop kept keys and collect -> TableLanes freed down to 0 bytes.
        lua_pop(L, 1); // pop keep
        lua_gc(L, LUA_GCCOLLECT, 0);
        CHECK_EQ((wt->marked & MARK_VEC_TABLE_LANES), 0u);
        CHECK_EQ(luaV_tablelanebytes(L->global, wt), 0u);
        lua_pop(L, 1);
        luaC_validate(L);
    }

    // 3. Clamped TableLanes sweep threshold on large scalar table + >64-chunk heapsort sweep.
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();

        const char* toggleSrc = R"(
local t = {}
for i = 1, 9000 do
    t["s" .. i] = i
end
for i = 1, 6000 do
    t.v = nil
    t.v = vector.create(i, i + 1, i + 2)
end
assert(t.v == vector.create(6000, 6001, 6002))
return t
)";
        runReturn(L, "=ScalarTableVecToggle", toggleSrc);
        LuaTable* t = hvalue(L->top - 1);
        size_t bytes = luaV_tablelanebytes(L->global, t);
        // Clamped threshold caps dead slots well below 4096 * 32 (~131 KB) instead of 2 * sizenode * 32 (~1 MB).
        CHECK(bytes <= 4096u * sizeof(DoubleVectorLanes) + 8192u);
        lua_pop(L, 1);

        // >64 chunks (>4096 slots) to exercise heapspans + O(n log n) heapsort sweep.
        const char* heapSortSrc = R"(
local t = {}
for i = 1, 5000 do
    t["k" .. i] = vector.create(i, i * 2, i * 3)
end
for i = 1, 4500 do
    t["k" .. i] = nil
end
for i = 5001, 7000 do
    t["k" .. i] = vector.create(i, i * 2, i * 3)
end
for i = 4501, 7000 do
    local v = t["k" .. i]
    assert(v == vector.create(i, i * 2, i * 3))
end
return t
)";
        runReturn(L, "=HeapsortSweepChunks", heapSortSrc);
        LuaTable* big = hvalue(L->top - 1);
        CHECK(luaV_tablelanebytes(L->global, big) < 4000u * sizeof(DoubleVectorLanes));
        lua_pop(L, 1);
        luaC_validate(L);
    }

    // 4. ObjLaneMap shrinks after burst allocation + GC collection.
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();

        const char* burstSrc = R"(
local holder = {}
for i = 1, 200 do
    holder[i] = { v = vector.create(i, i + 1, i + 2) }
end
return holder
)";
        runReturn(L, "=ObjLaneMapBurst", burstSrc);
        CHECK(L->global->objlanes.capacity >= 256u);
        lua_pop(L, 1);
        lua_gc(L, LUA_GCCOLLECT, 0);
        CHECK(L->global->objlanes.capacity <= 16u);
        luaC_validate(L);
    }

    // 5. UpValLaneReserve trims when GC collects dead open upvalues (luaF_freeupval).
    {
        LuauStatePtr state = makeTestState();
        lua_State* L = state.get();

        const char* uvSrc = R"(
local dead = {}
for i = 1, 100 do
    local co = coroutine.create(function()
        local a = vector.create(i, 0, 0)
        local b = i + 1
        local f = function()
            a = vector.create(i + 1, 0, 0)
            b += 1
            return a, b
        end
        coroutine.yield(f)
    end)
    local ok, f = coroutine.resume(co)
    assert(ok)
    dead[i] = { co, f }
end
return dead
)";
        runReturn(L, "=UpValReserveGcTrim", uvSrc);
        CHECK(L->global->upvallanereserve.reserved >= 100u);
        lua_pop(L, 1);
        lua_gc(L, LUA_GCCOLLECT, 0);
        CHECK_EQ(L->global->upvallanereserve.reserved, 0u);
        CHECK(L->global->upvallanereserve.freecount <= UPVAL_LANE_KEEP_FREE);
        luaC_validate(L);
    }
}
#endif

#if LUA_VECTOR_DOUBLE == 0 && LUA_VECTOR_SIZE == 3
TEST_CASE("NaNTagFloat3Lane3ZeroInvariant")
{
    LuauStatePtr state = makeTestState();
    lua_State* L = state.get();

    // Pass runtime vector arguments so -O2 cannot constant-fold away the SIMD interpreter ops.
    const char* src = R"(
return function(a: vector, z: vector, b: vector)
    return -a, a / z, a // b, 2 / a
end
)";
    Luau::CompileOptions opts;
    opts.optimizationLevel = 2;
    std::string bytecode = Luau::compile(src, opts);
    REQUIRE(luau_load(L, "=NaNTagFloat3Lane3Zero", bytecode.data(), bytecode.size(), 0) == 0);
    REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
    lua_pushvector(L, 1.0f, 2.0f, 3.0f);
    lua_pushvector(L, 0.0f, 0.0f, 0.0f);
    lua_pushvector(L, 2.0f, 4.0f, 6.0f);
    REQUIRE(lua_pcall(L, 3, 4, 0) == 0);
    for (int i = 0; i < 4; ++i)
    {
        const TValue* tv = L->top - 4 + i;
        REQUIRE(ttisvector(tv));
        CHECK_EQ(tv->tt.bits, 0u);
    }
    lua_pop(L, 4);
}
#endif

TEST_SUITE_END();
