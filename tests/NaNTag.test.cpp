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

-- 9. 32B vector-key sidecar across rehashes & clone
local mixed = {}
local vecKeys = {}
for i = 1, 48 do
    local vk = vector.create(big + i, i * 1.5, -i)
    vecKeys[i] = vk
    mixed[vk] = vector.create(i, i + 1, i + 2)
end
gcAndValidate()
local mixedClone = table.clone(mixed)
for i = 1, 48 do
    assert(mixed[vecKeys[i]] == vector.create(i, i + 1, i + 2))
    assert(mixedClone[vecKeys[i]] == vector.create(i, i + 1, i + 2))
end
local countMixed = 0
for k, v in pairs(mixed) do
    countMixed += 1
    assert(type(v) == "vector" and checkHiddenWZero(v))
end
assert(countMixed == 48)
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

    // 5. Userdata direct __index returning a vector (LOP_GETUDATAKS)
    {
        lua_State* L = luaL_newstate();
        luaL_openlibs(L);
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
        lua_setuserdatametatable(L, kTag);
        REQUIRE(
            lua_registeruserdatadirectaccess(
                L,
                kTag,
                [](lua_State* L, void* data, int atom, uint16_t* cachedslot, int utag)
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
                },
                nullptr,
                nullptr
            ) == 1
        );
        lua_newuserdatatagged(L, sizeof(int), kTag);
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
        lua_close(L);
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
#endif


TEST_SUITE_END();
