// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#include "Luau/Bytecode.h"
#include "Luau/CodeGen.h"
#include "Luau/Compiler.h"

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
