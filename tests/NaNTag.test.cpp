// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#include "Luau/CodeGen.h"
#include "Luau/Compiler.h"

#include "lua.h"
#include "lualib.h"
#include "lgc.h"
#include "lobject.h"
#include "lstate.h"

#include "ScopedFlags.h"
#include "doctest.h"

#include <cmath>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <string>

LUAU_FASTFLAG(LuauSandboxFreezesVectorMetatable)
LUAU_FASTFLAG(DebugLuauUserDefinedClasses)
LUAU_FASTFLAG(DebugLuauUserDefinedClassesRuntime)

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

#if LUA_VECTOR_DOUBLE == 1
struct OomAllocState
{
    size_t liveBytes = 0;
    int allocCalls = 0;
    int failAt = -1;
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
    if (ptr)
        st->liveBytes -= osize;
    st->liveBytes += nsize;
    return next;
}
#endif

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

        // Register 20 immutable userdata tags including high tags (> 31); first 16 get dynamic fast slots 0..15, rest get UDATA_EXTRA
        const int tags[20] = {127, 120, 115, 100, 90, 80, 70, 60, 50, 40, 35, 32, 25, 18, 12, 5, 125, 126, 44, 7};
        for (int i = 0; i < 20; ++i)
        {
            int tag = tags[i];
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

            lua_setuserdatatagimmutable(L, tag);
            int expectedSlot = i < LUA_UTAG_FAST_SLOTS ? i : -1;
            CHECK_EQ(lua_getuserdatatagfastslot(L, tag), expectedSlot);
        }

        // Configure capabilities on a high fast-slot tag (120), an UDATA_EXTRA tag (125), and a NO_MT UDATA_EXTRA tag (126)
        lua_setuserdatatagcaps(L, 120, LUA_UDATA_CAP_CANONICAL_MT | LUA_UDATA_CAP_NO_DIRECT_FIELDS);
        lua_setuserdatatagcaps(L, 125, LUA_UDATA_CAP_CANONICAL_MT | LUA_UDATA_CAP_NO_DIRECT_FIELDS);
        lua_setuserdatatagcaps(L, 126, LUA_UDATA_CAP_NO_MT | LUA_UDATA_CAP_NO_DIRECT_FIELDS);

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

-- Table key round-trip restores full NaNTag + extra descriptor via luaO_getspecialnodekey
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
    // Part 1: Fast lightuserdata (0..31) vs generic (32..127), 96-bit inline storage, equality, and table key sidecars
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

-- Stress resize + colliding keys + sidecar migration with 128 distinct 96-bit keys across multiple tags and hi patterns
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

-- table.clone must repoint sidecar slots cleanly and remain independent under mutation and GC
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

-- Delete all 96-bit keys and trigger resize (dropping sidecar), then re-insert cleanly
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

-- Table key support with sidecar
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
    // overflow immutable tags 40 (NO_MT) and 41 (__eq metatable) share LUA_NANTAG_UDATA_EXTRA; tag 50 is mutable with __eq.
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
-- Overflow UDATA_EXTRA NO_MT vs same/different/with-__eq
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

#if LUA_VECTOR_DOUBLE == 1
TEST_CASE("OwnerLocalDoublesInvariantsAndScalarZeroCost")
{
    static_assert(sizeof(TValue) == 16, "Owner-local double TValue must remain 16 bytes");
    static_assert(sizeof(LuaNode) == 32, "Owner-local double LuaNode must remain 32 bytes");
    static_assert(sizeof(LuaTable) == 48, "Owner-local double LuaTable must remain 48 bytes");
    static_assert(sizeof(UpVal) == 40, "Owner-local double UpVal must remain 40 bytes");
    static_assert(LUA_TVECTOR == 4 && LUA_TVECTOR < LUA_TSTRING, "Owner-local double LUA_TVECTOR must be non-collectable tag 4");
    static_assert(LUA_NANTAG_DOUBLE_VEC == 0xffffff84u, "Double vector NaN-tag must be 0xffffff84");

    lua_State* L = luaL_newstate();
    CHECK_EQ(L->stacklanes, nullptr);
    CHECK_EQ(L->global->hasdoublevectors, 0u);
    CHECK_EQ(L->global->upvallanepool.reserved, 0u);
    CHECK_EQ(L->global->objlanes.count, 0u);

    luaL_openlibs(L);
    // luaopen_vector registers vector.zero/vector.one in the stdlib vector table without allocating L->stacklanes or setting hasdoublevectors
    CHECK_EQ(L->stacklanes, nullptr);
    CHECK_EQ(L->global->hasdoublevectors, 0u);
    uint32_t baseObjLanes = L->global->objlanes.count;
    CHECK_EQ(baseObjLanes, 1u);

    // luaL_sandbox (with LuauSandboxFreezesVectorMetatable) and luaL_sandboxthread must preserve scalar zero-cost and metacache integrity
    {
        ScopedFastFlag freezeVecMt{FFlag::LuauSandboxFreezesVectorMetatable, true};
        luaL_sandbox(L);
    }
    luaL_sandboxthread(L);
    CHECK_EQ(L->stacklanes, nullptr);
    CHECK_EQ(L->global->hasdoublevectors, 0u);
    CHECK_EQ(L->global->upvallanepool.reserved, 0u);
    CHECK_EQ(L->global->objlanes.count, baseObjLanes);

    // Scalar code (no vectors) must leave stacklanes, UpValLanePool, and ObjLaneMap completely unallocated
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
    CHECK_EQ(L->global->upvallanepool.reserved, 0u);
    CHECK_EQ(L->global->upvallanepool.freecount, 0u);
    CHECK_EQ(L->global->objlanes.count, baseObjLanes);

    // Per-thread lazy stacklanes allocation and lua_resetthread teardown
    lua_State* co = lua_newthread(L);
    CHECK_EQ(co->stacklanes, nullptr);
    lua_pushvector3(co, 1.25, -2.5, 3.75);
    CHECK_EQ(L->global->hasdoublevectors, 1u);
    CHECK(co->stacklanes != nullptr);
    CHECK_EQ(L->stacklanes, nullptr);
#if LUA_VECTOR_SIZE == 3
    // Hidden 4th lane must remain 0.0 on 3-wide double builds
    CHECK_EQ(vvalue(co->top - 1)[3], 0.0);
#endif
    lua_resetthread(co);
    CHECK_EQ(co->stacklanes, nullptr);
    CHECK_EQ(L->stacklanes, nullptr);

    luaC_validate(L);
    lua_close(L);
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
        // 2. luaF_findupval chunk reservation (> 15-slot UpValLaneChunk)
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
            lua_State* L = lua_newstate(oomAlloc, &st);
            REQUIRE(L != nullptr);
            luaL_openlibs(L);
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
            lua_close(L);
            CHECK_EQ(st.liveBytes, 0u);

            if (sawSuccess)
                break;
        }
        CHECK(sawSuccess);
    }

    // Verify full UpValLanePool and ObjLaneMap reclamation on clean GC sweep
    {
        OomAllocState st;
        lua_State* L = lua_newstate(oomAlloc, &st);
        luaL_openlibs(L);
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
        CHECK_EQ(L->global->upvallanepool.reserved, 0u);
        CHECK_EQ(L->global->objlanes.count, baseObjLanes);
        lua_close(L);
        CHECK_EQ(st.liveBytes, 0u);
    }
}

TEST_CASE("OwnerLocalDoublesOwnershipAndCodeGenStress")
{
    ScopedFastFlag sffClasses{FFlag::DebugLuauUserDefinedClasses, true};
    ScopedFastFlag sffClassesRt{FFlag::DebugLuauUserDefinedClassesRuntime, true};

    lua_State* L = luaL_newstate();
    luaL_openlibs(L);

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

-- FORGLOOP over array of vectors + mutating loop var must not corrupt array
local sumX = 0
for i, v in pairs(fixedList) do
    sumX += v.x
    v = v + vector.create(999, 999, 999)
end
assert(sumX == 1 + 4 + 7 + 10 + 13 + 16)
assert(fixedList[1] == vector.create(1, 2, 3) and fixedList[6] == vector.create(16, 17, 18))

-- table.move overlapping forward & backward + table.sort + table.clone + table.clear + unpack + pack + select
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
    -- Drop reference to yielded coroutine while uv is still open on co's stack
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
-- Main thread writes into co1's open upvalue
writeToCo1(vector.create(100, 200, 300))
local ok2, mid1 = coroutine.resume(co1)
assert(ok2 and mid1 == vector.create(100, 200, 300))
-- Second coroutine writes into co1's open upvalue
local co2 = coroutine.create(function()
    writeToCo1(vector.create(400, 500, 600))
    return true
end)
local ok3 = coroutine.resume(co2)
assert(ok3)
local ok4, final1 = coroutine.resume(co1)
assert(ok4 and final1 == vector.create(400, 500, 600))

-- 9. 32B vector-key sidecar + 96-bit fastlud + fat-handle coexistence in the same hash table across rehashes & clone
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

return 1
)";

    runNanTagScript(L, "=OwnerLocalDoublesStress", source, codegen, 2, true, false, false);
    luaC_validate(L);
    lua_close(L);
}

TEST_CASE("DualModeDoubleVectorLatch")
{
    auto compileChunk = [](lua_State* L, const char* src, bool compileNative, bool constFolder = false)
    {
        loadNanTagScript(L, "=DualModeLatch", src, compileNative, 2, false, constFolder);
    };

    auto runVectorCase = [&](const char* src, double expected, bool expectPreLoadLatch = false, bool constFolder = false)
    {
        lua_State* L = luaL_newstate();
        luaL_openlibs(L);
        CHECK_EQ(L->global->hasdoublevectors, 0u);
        compileChunk(L, src, codegen, constFolder);
        CHECK_EQ(L->global->hasdoublevectors, expectPreLoadLatch ? 1u : 0u);
        int status = lua_pcall(L, 0, 1, 0);
        if (status != 0)
            FAIL_CHECK(std::string(lua_tostring(L, -1)));
        REQUIRE(status == 0);
        CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(expected));
        CHECK_EQ(L->global->hasdoublevectors, 1u);
        luaC_validate(L);
        lua_close(L);
    };

    // 1. vector.zero / vector.one read transitions across all direct-table and hash-node interpreter fast paths
    // GETTABLEKS
    runVectorCase(
        "local function getZero(t) return t.zero end\n"
        "local v = getZero(vector)\n"
        "return v.x + v.y + v.z + (vector.one.x * 2)\n",
        2.0
    );
    // GETIMPORT
    runVectorCase(
        "local function sum(u, ...)\n"
        "    return u.x + u.y + u.z\n"
        "end\n"
        "local v = vector.one\n"
        "return sum(v)\n",
        3.0
    );
    // GETTABLE
    runVectorCase(
        "local function args(...)\n"
        "    return ...\n"
        "end\n"
        "local k = args('one')\n"
        "local v = vector[k]\n"
        "return v.x + v.y + v.z\n",
        3.0
    );
    // rawget (FASTCALL)
    runVectorCase(
        "local v = rawget(vector, 'one')\n"
        "return v.x + v.y + v.z\n",
        3.0
    );
    // pairs / LOP_FORGLOOP hash-node traversal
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
    // table.clone (duplicates hash table entries without setting latch; subsequent read/use latches cleanly)
    runVectorCase(
        "local t = table.clone(vector)\n"
        "local v = t.one\n"
        "return v.x + v.y\n",
        2.0
    );
    // setfenv + GETGLOBAL
    runVectorCase(
        "local function f() return zero + one end\n"
        "setfenv(f, vector)\n"
        "local v = f()\n"
        "return v.x + v.y + v.z\n",
        3.0
    );
    // LOP_NAMECALL reading a vector stored in a table before invocation fails cleanly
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
        lua_State* L = luaL_newstate();
        luaL_openlibs(L);
        CHECK_EQ(L->global->hasdoublevectors, 0u);
        lua_pushvector3(L, 2.0, 4.0, 6.0);
        CHECK_EQ(L->global->hasdoublevectors, 1u);
        lua_setglobal(L, "cvec");
        compileChunk(L, "return cvec.x + cvec.y + cvec.z\n", codegen);
        REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
        CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(12.0));
        luaC_validate(L);
        lua_close(L);
    }
    {
        lua_State* L = luaL_newstate();
        luaL_openlibs(L);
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
        compileChunk(L, "local v = makeVec(); return v.x + v.y + v.z\n", codegen);
        CHECK_EQ(L->global->hasdoublevectors, 0u);
        REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
        CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(15.0));
        CHECK_EQ(L->global->hasdoublevectors, 1u);
        luaC_validate(L);
        lua_close(L);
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
        compileChunk(
            L,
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
        lua_State* L = luaL_newstate();
        luaL_openlibs(L);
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
        compileChunk(
            L,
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
        lua_close(L);
    }

    // 7. LOP_BREAK debugbreak callback pushing a vector switches cleanly without firing debugbreak twice
    {
        lua_State* L = luaL_newstate();
        luaL_openlibs(L);
        static int breakHits = 0;
        breakHits = 0;
        lua_callbacks(L)->debugbreak = [](lua_State* L, lua_Debug* ar)
        {
            ++breakHits;
            lua_pushvector3(L, 5.0, 6.0, 7.0);
            lua_pop(L, 1);
        };
        compileChunk(
            L,
            "local a = 10\n"
            "local b = 20\n"
            "local v = vector.create(a, b, 3)\n"
            "return v.x + v.y + v.z\n",
            /*compileNative=*/false
        );
        lua_breakpoint(L, -1, 2, true);
        CHECK_EQ(L->global->hasdoublevectors, 0u);
        REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
        CHECK_EQ(breakHits, 1);
        CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(33.0));
        CHECK_EQ(L->global->hasdoublevectors, 1u);
        luaC_validate(L);
        lua_close(L);
    }

    // 8. Native-to-interpreter reentry transition while caller started with hasdoublevectors == 0
    if (Luau::CodeGen::isSupported())
    {
        lua_State* L = luaL_newstate();
        luaL_openlibs(L);
        CHECK_EQ(L->global->hasdoublevectors, 0u);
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
        loadNanTagBytecode(L, "=NativeCallee", calleeBc, /*enableCodegen=*/true);
        REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
        lua_setglobal(L, "nativeCallee");
        CHECK_EQ(L->global->hasdoublevectors, 0u);

        // Caller runs interpreted (not natively compiled), calls nativeCallee(true), and receives vector on return
        compileChunk(
            L,
            "local x = 0\n"
            "for i = 1, 4 do x += i end\n"
            "local r = nativeCallee(true)\n"
            "return x + r.x + r.y + r.z\n",
            /*compileNative=*/false
        );
        CHECK_EQ(L->global->hasdoublevectors, 0u);
        REQUIRE(lua_pcall(L, 0, 1, 0) == 0);
        CHECK_EQ(lua_tonumber(L, -1), doctest::Approx(76.0));
        CHECK_EQ(L->global->hasdoublevectors, 1u);
        luaC_validate(L);
        lua_close(L);

        // Native-to-interpreter fallback inside nativeCallee (TM_ADD) while interpreted caller starts with hasdoublevectors == 0
        lua_State* L2 = luaL_newstate();
        luaL_openlibs(L2);
        loadNanTagBytecode(L2, "=NativeCallee", calleeBc, /*enableCodegen=*/true);
        REQUIRE(lua_pcall(L2, 0, 1, 0) == 0);
        lua_setglobal(L2, "nativeCallee");
        compileChunk(
            L2,
            "local tbl = setmetatable({}, {\n"
            "    __add = function(a, b)\n"
            "        return a * 2\n"
            "    end\n"
            "})\n"
            "local x = 0\n"
            "for i = 1, 4 do x += i end\n"
            "local r = nativeCallee(tbl)\n"
            "return x + r.x + r.y + r.z\n",
            /*compileNative=*/false
        );
        CHECK_EQ(L2->global->hasdoublevectors, 0u);
        REQUIRE(lua_pcall(L2, 0, 1, 0) == 0);
        CHECK_EQ(lua_tonumber(L2, -1), doctest::Approx(130.0));
        CHECK_EQ(L2->global->hasdoublevectors, 1u);
        luaC_validate(L2);
        lua_close(L2);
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
        lua_State* L = lua_newstate(oomAlloc, &st);
        luaL_openlibs(L);
        loadNanTagBytecode(L, "=DenseOom", oomBc, /*enableCodegen=*/false);
        st.failAt = k;
        st.active = true;
        int status = lua_pcall(L, 0, 1, 0);
        st.active = false;
        luaC_validate(L);
        lua_close(L);
        CHECK_EQ(st.liveBytes, 0u);
        if (!st.triggered)
        {
            CHECK_EQ(status, 0);
            break;
        }
    }
}
#endif

TEST_SUITE_END();
