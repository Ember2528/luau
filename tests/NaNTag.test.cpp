// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#include "Luau/CodeGen.h"
#include "Luau/Compiler.h"

#include "lua.h"
#include "lualib.h"
#include "lgc.h"
#include "lobject.h"
#include "lstate.h"

#include "doctest.h"
#include "ScopedFlags.h"

#include <cstring>
#include <memory>
#include <string>

LUAU_FASTFLAG(LuauBufferVectorLibrary)
LUAU_FASTFLAG(LuauBufferVectorFastcalls)

extern bool codegen;

TEST_SUITE_BEGIN("Conformance");

using LuauStatePtr = std::unique_ptr<lua_State, void (*)(lua_State*)>;

static LuauStatePtr makeTestState(bool openLibs = true, lua_Alloc alloc = nullptr, void* ud = nullptr)
{
    lua_State* L = alloc ? lua_newstate(alloc, ud) : luaL_newstate();
    if (openLibs)
        luaL_openlibs(L);
    return LuauStatePtr(L, lua_close);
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

    Luau::CompileOptions opts;
    opts.optimizationLevel = optimizationLevel;
    opts.vectorPrecision = LUA_VECTOR_DOUBLE;
    std::string bytecode = Luau::compile(source, opts);
    REQUIRE(luau_load(L, chunkName, bytecode.data(), bytecode.size(), 0) == 0);

    if (enableCodegen)
    {
        if (requireCodegen)
            REQUIRE(Luau::CodeGen::isSupported());

        if (Luau::CodeGen::isSupported())
        {
            Luau::CodeGen::create(L);
            Luau::CodeGen::CompilationOptions nativeOptions{Luau::CodeGen::CodeGen_ColdFunctions};
            Luau::CodeGen::CompilationResult compileResult = Luau::CodeGen::compile(L, -1, nativeOptions);
            CHECK(compileResult.result == Luau::CodeGen::CodeGenCompilationResult::Success);
            CHECK(!compileResult.hasErrors());
        }
    }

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
TEST_CASE("NaNTagDoubleVectorGc")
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
collectgarbage()
assert(wk[liveK] == "keepK" and wv["keepV"] == liveV and wkv[liveK] == liveV)
local count = 0
for _ in pairs(wk) do count += 1 end
assert(count == 1)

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

    runNanTagScript(L, "=NaNTagDoubleVectorGc", source, codegen, 2, true, true);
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
