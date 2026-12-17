// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details

#include "Luau/CodeGen.h"
#include "Luau/Common.h"
#include "Luau/Compiler.h"

#include "ScopedFlags.h"
#include "lua.h"
#include "luacodegen.h"
#include "lualib.h"

#include "doctest.h"

#include <cstdint>
#include <cstring>
#include <memory>
#include <string>

// For ease of testing, this counter is static. Tests that use it should reset
// its value to 0 at startup and verify its value after code has run.
static int handlerHitCount = 0;

#ifdef LUAU_ASSERTENABLED
static int directFieldAssertHitCount = 0;

struct ScopedDirectFieldAssertCatcher
{
    static int handler(const char*, const char*, int, const char*)
    {
        directFieldAssertHitCount++;
        return 0;
    }

    ScopedDirectFieldAssertCatcher()
    {
        directFieldAssertHitCount = 0;
        prev = Luau::assertHandler();
        Luau::assertHandler() = handler;
    }

    ~ScopedDirectFieldAssertCatcher()
    {
        Luau::assertHandler() = prev;
    }

    Luau::AssertHandler prev = nullptr;
};
#endif

static constexpr int kTagVec2 = 42;
static constexpr int kTagOther = 43;

struct Vec2
{
    double x;
    double y;
};

static int lua_createVec2(lua_State* L)
{
    double x = luaL_checknumber(L, 1);
    double y = luaL_checknumber(L, 2);
    Vec2* p = static_cast<Vec2*>(lua_newuserdatatagged(L, sizeof(Vec2), kTagVec2));
    p->x = x;
    p->y = y;
    return 1;
}

static int lua_createOtherWithMt(lua_State* L)
{
    lua_newuserdatataggedwithmetatable(L, sizeof(Vec2), kTagOther);
    return 1;
}

static int lua_createOtherWithoutMt(lua_State* L)
{
    lua_newuserdatatagged(L, sizeof(Vec2), kTagOther);
    return 1;
}

static int runCode(lua_State* L, const std::string& source)
{
    std::string bytecode = Luau::compile(source, {});
    if (luau_load(L, "test", bytecode.data(), bytecode.size(), 0) != 0)
        return -1; // load failed

    return lua_pcall(L, 0, LUA_MULTRET, 0);
}

TEST_SUITE_BEGIN("DirectFieldAccess");

TEST_CASE("handler_setnumber_result")
{
    std::unique_ptr<lua_State, void (*)(lua_State*)> state(luaL_newstate(), lua_close);
    lua_State* L = state.get();

    lua_registeruserdatadirectfieldget(
        L,
        kTagVec2,
        "X",
        [](void* ud, void* res)
        {
            lua_userdatadirectfield_setnumber(res, static_cast<Vec2*>(ud)->x);
        }
    );

    lua_pushcfunction(L, lua_createVec2, "createVec2");
    lua_setglobal(L, "createVec2");

    int status = runCode(L, R"(
        local v = createVec2(3.5, 0)
        return v.X
    )");
    REQUIRE(status == LUA_OK);

    REQUIRE(lua_isnumber(L, -1));
    CHECK(lua_tonumber(L, -1) == 3.5);
}

TEST_CASE("handler_setboolean_result")
{
    std::unique_ptr<lua_State, void (*)(lua_State*)> state(luaL_newstate(), lua_close);
    lua_State* L = state.get();

    lua_registeruserdatadirectfieldget(
        L,
        kTagVec2,
        "NonZero",
        [](void* ud, void* r)
        {
            lua_userdatadirectfield_setboolean(r, static_cast<int>(static_cast<Vec2*>(ud)->x != 0 || static_cast<Vec2*>(ud)->y != 0));
        }
    );

    lua_pushcfunction(L, lua_createVec2, "createVec2");
    lua_setglobal(L, "createVec2");

    {
        int status = runCode(L, R"(
            local v = createVec2(1, 0)
            return v.NonZero
        )");
        REQUIRE(status == LUA_OK);
        REQUIRE(lua_isboolean(L, -1));
        CHECK(lua_toboolean(L, -1) == 1);
    }
    {
        int status = runCode(L, R"(
            local v = createVec2(0, 0)
            return v.NonZero
        )");
        REQUIRE(status == LUA_OK);
        REQUIRE(lua_isboolean(L, -1));
        CHECK(lua_toboolean(L, -1) == 0);
    }
}

TEST_CASE("repeated_access_handler_called_every_iteration")
{
    std::unique_ptr<lua_State, void (*)(lua_State*)> state(luaL_newstate(), lua_close);
    lua_State* L = state.get();

    handlerHitCount = 0;
    lua_registeruserdatadirectfieldget(
        L,
        kTagVec2,
        "X",
        [](void* ud, void* r)
        {
            handlerHitCount++;
            lua_userdatadirectfield_setnumber(r, static_cast<Vec2*>(ud)->x);
        }
    );

    lua_pushcfunction(L, lua_createVec2, "createVec2");
    lua_setglobal(L, "createVec2");

    int status = runCode(L, R"(
        local v = createVec2(7, 0)
        local sum = 0
        for i = 1, 5 do
            sum = sum + v.X
        end
        return sum
    )");
    REQUIRE(status == LUA_OK);
    REQUIRE(lua_isnumber(L, -1));
    CHECK(lua_tonumber(L, -1) == 35);

    CHECK(handlerHitCount == 5);
}

TEST_CASE("unregistered_tag_falls_through_to_index_metamethod")
{
    std::unique_ptr<lua_State, void (*)(lua_State*)> state(luaL_newstate(), lua_close);
    lua_State* L = state.get();
    luaL_openlibs(L);

    handlerHitCount = 0;
    lua_registeruserdatadirectfieldget(
        L,
        kTagVec2,
        "X",
        [](void* ud, void* r)
        {
            handlerHitCount++;
            lua_userdatadirectfield_setnumber(r, static_cast<Vec2*>(ud)->x);
        }
    );

    // Give kTagOther a metatable whose __index returns -1 for any field.
    luaL_newmetatable(L, "metaOther");
    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            lua_pushnumber(L, -1);
            return 1;
        },
        "__index"
    );
    lua_setfield(L, -2, "__index");
    lua_setuserdatametatable(L, kTagOther);

    lua_pushcfunction(L, lua_createVec2, "createVec2");
    lua_setglobal(L, "createVec2");
    lua_pushcfunction(L, lua_createOtherWithMt, "createOther");
    lua_setglobal(L, "createOther");

    int status = runCode(L, R"(
        local uds = {createVec2(1, 0), createOther()}
        local results = {}
        for _, v in uds do
            results[#results + 1] = v.X
        end
        return table.unpack(results)
    )");
    REQUIRE(status == LUA_OK);
    REQUIRE(lua_gettop(L) == 2);

    CHECK(lua_tonumber(L, -2) == 1);  // direct dispatch worked
    CHECK(lua_tonumber(L, -1) == -1); // kTagOther has no dispatch table, fell back to __index

    CHECK(handlerHitCount == 1); // handler was only hit for the Vec2
}

TEST_CASE("multiple_fields_same_type_dispatch_independently")
{
    std::unique_ptr<lua_State, void (*)(lua_State*)> state(luaL_newstate(), lua_close);
    lua_State* L = state.get();

    lua_registeruserdatadirectfieldget(
        L,
        kTagVec2,
        "X",
        [](void* ud, void* r)
        {
            lua_userdatadirectfield_setnumber(r, static_cast<Vec2*>(ud)->x);
        }
    );
    lua_registeruserdatadirectfieldget(
        L,
        kTagVec2,
        "Y",
        [](void* ud, void* r)
        {
            lua_userdatadirectfield_setnumber(r, static_cast<Vec2*>(ud)->y);
        }
    );

    lua_pushcfunction(L, lua_createVec2, "createVec2");
    lua_setglobal(L, "createVec2");

    int status = runCode(L, R"(
        local v = createVec2(1.5, 2.5)
        return v.X, v.Y
    )");
    REQUIRE(status == LUA_OK);
    REQUIRE(lua_gettop(L) == 2);

    CHECK(lua_tonumber(L, -2) == 1.5);
    CHECK(lua_tonumber(L, -1) == 2.5);
}

TEST_CASE("same_field_name_different_tags_dispatch_independently")
{
    std::unique_ptr<lua_State, void (*)(lua_State*)> state(luaL_newstate(), lua_close);
    lua_State* L = state.get();
    luaL_openlibs(L);

    handlerHitCount = 0;
    lua_registeruserdatadirectfieldget(
        L,
        kTagVec2,
        "X",
        [](void* ud, void* r)
        {
            lua_userdatadirectfield_setnumber(r, static_cast<Vec2*>(ud)->x);
            handlerHitCount++;
        }
    );
    lua_registeruserdatadirectfieldget(
        L,
        kTagOther,
        "X",
        [](void* ud, void* r)
        {
            lua_userdatadirectfield_setnumber(r, 999);
            handlerHitCount++;
        }
    );

    lua_pushcfunction(L, lua_createVec2, "createVec2");
    lua_setglobal(L, "createVec2");

    lua_pushcfunction(L, lua_createOtherWithoutMt, "createOther");
    lua_setglobal(L, "createOther");

    int status = runCode(L, R"(
        return createVec2(3, 0).X, createOther().X
    )");
    REQUIRE(status == LUA_OK);
    REQUIRE(lua_gettop(L) == 2);

    CHECK(lua_tonumber(L, -2) == 3);
    CHECK(lua_tonumber(L, -1) == 999);
    CHECK(handlerHitCount == 2);
}

TEST_CASE("handler_setvector_result")
{
    for (bool codegen : {false, true})
    {
        if (codegen && !luau_codegen_supported())
            continue;

        std::unique_ptr<lua_State, void (*)(lua_State*)> state(luaL_newstate(), lua_close);
        lua_State* L = state.get();
        luaL_openlibs(L);

#if LUA_VECTOR_SIZE == 4 && LUA_VECTOR_DOUBLE == 0
        static uint32_t laneWBits = 0x40800000u; // 4.0f
#endif
        lua_registeruserdatadirectfieldget(
            L,
            kTagVec2,
            "Vec",
            [](void* ud, void* r)
            {
                Vec2* v = static_cast<Vec2*>(ud);
#if LUA_VECTOR_SIZE == 4
#if LUA_VECTOR_DOUBLE == 0
                float w = 0.0f;
                memcpy(&w, &laneWBits, sizeof(w));
                lua_userdatadirectfield_setvector(r, float(v->x), float(v->y), 3.0f, w);
#else
                lua_userdatadirectfield_setvector(r, v->x, v->y, 3.0, 4.0);
#endif
#else
                lua_userdatadirectfield_setvector(r, LUA_VECTOR_TYPE(v->x), LUA_VECTOR_TYPE(v->y), LUA_VECTOR_TYPE(3.0));
#endif
            }
        );

        lua_pushcfunction(L, lua_createVec2, "createVec2");
        lua_setglobal(L, "createVec2");

        const char* source = R"(
            local function getVec(u)
                return u.Vec
            end
            return getVec(createVec2(1.5, 2.5))
        )";

        Luau::CompileOptions copts;
        copts.optimizationLevel = 2;
        copts.vectorPrecision = LUA_VECTOR_DOUBLE;
        std::string bytecode = Luau::compile(source, copts);

        if (codegen)
            luau_codegen_create(L);

        auto runOnce = [&]() -> const LUA_VECTOR_TYPE*
        {
            lua_settop(L, 0);
            REQUIRE(luau_load(L, "test", bytecode.data(), bytecode.size(), 0) == 0);
            if (codegen)
                luau_codegen_compile(L, -1);
            REQUIRE(lua_pcall(L, 0, 1, 0) == LUA_OK);
            REQUIRE(lua_isvector(L, -1));
            return lua_tovector(L, -1);
        };

#if LUA_VECTOR_SIZE == 4 && LUA_VECTOR_DOUBLE == 0
        laneWBits = 0x40800000u; // 4.0f
#endif
        const LUA_VECTOR_TYPE* fv = runOnce();
        REQUIRE(fv != nullptr);
        CHECK(fv[0] == LUA_VECTOR_TYPE(1.5));
        CHECK(fv[1] == LUA_VECTOR_TYPE(2.5));
        CHECK(fv[2] == LUA_VECTOR_TYPE(3.0));
#if LUA_VECTOR_SIZE == 4
        CHECK(fv[3] == LUA_VECTOR_TYPE(4.0));
#endif

#if LUA_VECTOR_DOUBLE == 0 && LUA_VECTOR_SIZE == 4
        // Colliding negative quiet-NaN lane-3 payloads must canonicalize to 0xffffff7f (never forge tags)
        for (uint32_t badBits : {0xffffff7fu, 0xffffff80u, 0xffffffc5u, 0xffffffffu})
        {
            laneWBits = badBits;
            const LUA_VECTOR_TYPE* nv = runOnce();
            REQUIRE(nv != nullptr);
            CHECK(nv[0] == 1.5f);
            CHECK(nv[1] == 2.5f);
            CHECK(nv[2] == 3.0f);
            uint32_t observedW = 0;
            memcpy(&observedW, &nv[3], sizeof(observedW));
            CHECK(observedW == 0xffffff7fu);
        }
#endif
    }
}

TEST_CASE("handler_fast_immutable_userdata_tag")
{
    constexpr int kFastTag = 5;

    for (bool codegen : {false, true})
    {
        if (codegen && !luau_codegen_supported())
            continue;

        std::unique_ptr<lua_State, void (*)(lua_State*)> state(luaL_newstate(), lua_close);
        lua_State* L = state.get();

        lua_setuserdatatagimmutable(L, kFastTag);

        lua_registeruserdatadirectfieldget(
            L,
            kFastTag,
            "Sum",
            [](void* ud, void* res)
            {
                const Vec2* v = static_cast<const Vec2*>(ud);
                lua_userdatadirectfield_setnumber(res, v->x + v->y);
            }
        );

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                Vec2* p = static_cast<Vec2*>(lua_newuserdatatagged(L, sizeof(Vec2), kFastTag));
                p->x = luaL_checknumber(L, 1);
                p->y = luaL_checknumber(L, 2);
                return 1;
            },
            "createFastVec2"
        );
        lua_setglobal(L, "createFastVec2");

        const char* source = R"(
            local function readSum(u)
                return u.Sum
            end
            local v = createFastVec2(12.5, 7.25)
            local total = 0
            for i = 1, 4 do
                total += readSum(v)
            end
            return total
        )";

        Luau::CompileOptions copts;
        copts.optimizationLevel = 2;
        std::string bytecode = Luau::compile(source, copts);

        if (codegen)
            luau_codegen_create(L);

        REQUIRE(luau_load(L, "test_fast_udata", bytecode.data(), bytecode.size(), 0) == 0);
        if (codegen)
            luau_codegen_compile(L, -1);
        REQUIRE(lua_pcall(L, 0, 1, 0) == LUA_OK);
        REQUIRE(lua_isnumber(L, -1));
        CHECK(lua_tonumber(L, -1) == 79.0);
    }
}

TEST_CASE("handler_valuetype_and_fathandle_direct_fields")
{
    struct InlinePair
    {
        float a, b, c;
    };
    constexpr int kValueTag = 9;
    constexpr int kFatKind = 3;

    for (bool codegen : {false, true})
    {
        if (codegen && !luau_codegen_supported())
            continue;

        std::unique_ptr<lua_State, void (*)(lua_State*)> state(luaL_newstate(), lua_close);
        lua_State* L = state.get();
        luaL_openlibs(L);

        lua_registerlightuserdatadirectfieldget(
            L,
            kValueTag,
            "Sum",
            [](void* ud, void* res)
            {
                const InlinePair* p = static_cast<const InlinePair*>(ud);
                lua_userdatadirectfield_setnumber(res, double(p->a) + double(p->b) + double(p->c));
            }
        );
        lua_registerlightuserdatadirectfieldget(
            L,
            kValueTag,
            "Doubled",
            [](void* ud, void* res)
            {
                const InlinePair* p = static_cast<const InlinePair*>(ud);
                InlinePair out{p->a * 2.0f, p->b * 2.0f, p->c * 2.0f};
                lua_userdatadirectfield_setvaluetype(res, &out, sizeof(out), kValueTag);
            }
        );

        lua_registerfathandledirectfieldget(
            L,
            kFatKind,
            "Byte",
            [](void* ownerdata, uint32_t subid, void* res)
            {
                const uint8_t* bytes = static_cast<const uint8_t*>(ownerdata);
                lua_userdatadirectfield_setnumber(res, double(bytes[subid]));
            }
        );

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                InlinePair p;
                p.a = float(luaL_checknumber(L, 1));
                p.b = float(luaL_checknumber(L, 2));
                p.c = float(luaL_checknumber(L, 3));
                lua_pushvaluetype(L, &p, sizeof(p), kValueTag);
                return 1;
            },
            "makePair"
        );
        lua_setglobal(L, "makePair");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                uint32_t off = uint32_t(luaL_checkinteger(L, 2));
                lua_pushfathandle(L, 1, off, kFatKind);
                return 1;
            },
            "makeByteView"
        );
        lua_setglobal(L, "makeByteView");

        const char* source = R"(
            local p = makePair(1, 2, 3)
            local p2 = p.Doubled
            local b = buffer.create(4)
            buffer.writeu8(b, 2, 55)
            local view = makeByteView(b, 2)
            local total = 0
            for i = 1, 4 do
                total += p2.Sum + view.Byte
            end
            return total
        )";

        Luau::CompileOptions copts;
        copts.optimizationLevel = 2;
        std::string bytecode = Luau::compile(source, copts);

        if (codegen)
            luau_codegen_create(L);

        REQUIRE(luau_load(L, "test_vt_fh_direct", bytecode.data(), bytecode.size(), 0) == 0);
        if (codegen)
            luau_codegen_compile(L, -1);
        REQUIRE(lua_pcall(L, 0, 1, 0) == LUA_OK);
        REQUIRE(lua_isnumber(L, -1));
        CHECK(lua_tonumber(L, -1) == 268.0);
    }
}

TEST_CASE("declarative_valuetype_and_fathandle_inline_fields")
{
    struct Color3Val
    {
        float r, g, b;
    };
    struct DoubleIntVal
    {
        double d;
        int32_t i;
    };
    struct PackedIntVal
    {
        uint32_t u32;
        uint16_t u16;
        uint8_t u8a;
        uint8_t u8b;
        uint8_t flag0;
        uint8_t flag1;
        uint16_t tail;
    };
    struct AltRVal
    {
        uint8_t pad;
        uint8_t r;
    };

    static_assert(sizeof(Color3Val) == 12);
    static_assert(sizeof(DoubleIntVal) == 12 || sizeof(DoubleIntVal) == 16);
    static_assert(sizeof(PackedIntVal) == 12);

    constexpr int kColorTag = 11;
    constexpr int kDoubleIntTag = 12;
    constexpr int kPackedTag = 13;
    constexpr int kAltRTag = 14;
    constexpr int kFatKind = 5;

    for (bool codegen : {false, true})
    {
        if (codegen && !luau_codegen_supported())
            continue;

        std::unique_ptr<lua_State, void (*)(lua_State*)> state(luaL_newstate(), lua_close);
        lua_State* L = state.get();
        luaL_openlibs(L);

        // Declarative fields covering all 7 LUA_DFIELD_* types + non-4-aligned offsets
        lua_registervaluetypefield(L, kColorTag, "r", 0, LUA_DFIELD_F32);
        lua_registervaluetypefield(L, kColorTag, "g", 4, LUA_DFIELD_F32);
        lua_registervaluetypefield(L, kColorTag, "b", 8, LUA_DFIELD_F32);
        // Declarative field later overridden by a callback to verify callback wins
        lua_registervaluetypefield(L, kColorTag, "dyn", 0, LUA_DFIELD_F32);
        lua_registerlightuserdatadirectfieldget(
            L,
            kColorTag,
            "dyn",
            [](void* ud, void* res)
            {
                const Color3Val* c = static_cast<const Color3Val*>(ud);
                lua_userdatadirectfield_setnumber(res, double(c->r) * 100.0 + double(c->b));
            }
        );

        lua_registervaluetypefield(L, kDoubleIntTag, "d", 0, LUA_DFIELD_F64);
        lua_registervaluetypefield(L, kDoubleIntTag, "i", 8, LUA_DFIELD_I32);

        lua_registervaluetypefield(L, kPackedTag, "u32", 0, LUA_DFIELD_U32);
        lua_registervaluetypefield(L, kPackedTag, "u16", 4, LUA_DFIELD_U16);
        lua_registervaluetypefield(L, kPackedTag, "u8a", 6, LUA_DFIELD_U8);
        lua_registervaluetypefield(L, kPackedTag, "u8b", 7, LUA_DFIELD_U8);
        lua_registervaluetypefield(L, kPackedTag, "flag0", 8, LUA_DFIELD_BOOL);
        lua_registervaluetypefield(L, kPackedTag, "flag1", 9, LUA_DFIELD_BOOL);
        lua_registervaluetypefield(L, kPackedTag, "tail", 10, LUA_DFIELD_U16);

        // Second value type sharing field name "r" with different type/offset (polymorphic dispatch)
        lua_registervaluetypefield(L, kAltRTag, "r", 1, LUA_DFIELD_U8);

        // Declarative fat-handle subid bitfields (byte-aligned, unaligned, signed, full 32-bit)
        lua_registerfathandlesubidfield(L, kFatKind, "off", 0, 16, 0);
        lua_registerfathandlesubidfield(L, kFatKind, "len", 16, 16, 0);
        lua_registerfathandlesubidfield(L, kFatKind, "mid", 5, 11, 0);
        lua_registerfathandlesubidfield(L, kFatKind, "sdelta", 16, 12, 1);
        lua_registerfathandlesubidfield(L, kFatKind, "fullu", 0, 32, 0);
        lua_registerfathandlesubidfield(L, kFatKind, "fulls", 0, 32, 1);

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                Color3Val c;
                c.r = float(luaL_checknumber(L, 1));
                c.g = float(luaL_checknumber(L, 2));
                c.b = float(luaL_checknumber(L, 3));
                lua_pushvaluetype(L, &c, sizeof(c), kColorTag);
                return 1;
            },
            "makeColor"
        );
        lua_setglobal(L, "makeColor");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                DoubleIntVal v;
                v.d = luaL_checknumber(L, 1);
                v.i = int32_t(luaL_checkinteger(L, 2));
                lua_pushvaluetype(L, &v, 12, kDoubleIntTag);
                return 1;
            },
            "makeDI"
        );
        lua_setglobal(L, "makeDI");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                PackedIntVal p;
                p.u32 = 0xF0000001u;
                p.u16 = uint16_t(65000);
                p.u8a = uint8_t(12);
                p.u8b = uint8_t(245);
                p.flag0 = uint8_t(0);
                p.flag1 = uint8_t(7);
                p.tail = uint16_t(43210);
                lua_pushvaluetype(L, &p, sizeof(p), kPackedTag);
                return 1;
            },
            "makePacked"
        );
        lua_setglobal(L, "makePacked");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                AltRVal v;
                v.pad = 0;
                v.r = uint8_t(luaL_checkinteger(L, 1));
                lua_pushvaluetype(L, &v, sizeof(v), kAltRTag);
                return 1;
            },
            "makeAltR"
        );
        lua_setglobal(L, "makeAltR");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                uint32_t subid = uint32_t(luaL_checkunsigned(L, 2));
                lua_pushfathandle(L, 1, subid, kFatKind);
                return 1;
            },
            "makeSlice"
        );
        lua_setglobal(L, "makeSlice");

        const char* source = R"(
            local function sumColor(c)
                return c.r + c.g + c.b
            end
            local function aliasRead(c)
                c = c.r
                return c
            end
            local function readR(x)
                return x.r
            end
            local function checkDI(v)
                return v.d, v.i
            end
            local function checkPacked(p)
                assert(p.u32 == 4026531841)
                assert(p.u16 == 65000)
                assert(p.u8a == 12)
                assert(p.u8b == 245)
                assert(p.flag0 == false)
                assert(p.flag1 == true)
                assert(p.tail == 43210)
                return p.u16 + p.u8a + p.u8b + p.tail
            end
            local function readSlice(s)
                return s.off, s.len, s.mid, s.sdelta, s.fullu, s.fulls
            end

            local c = makeColor(1.5, 2.25, 3.75)
            local total = 0
            for i = 1, 5 do
                total += sumColor(c)
            end
            assert(total == 37.5)
            assert(aliasRead(c) == 1.5)
            assert(c.dyn == 153.75)

            -- Polymorphic field name "r" across table, tag 11 (f32), and tag 14 (u8)
            local tbl = { r = 100 }
            local alt = makeAltR(77)
            assert(readR(tbl) == 100)
            assert(readR(c) == 1.5)
            assert(readR(alt) == 77)
            assert(readR(tbl) == 100)

            -- f64 + signed i32
            local di = makeDI(123.625, -987654)
            local d, iv = checkDI(di)
            assert(d == 123.625 and iv == -987654)

            -- u32 (>2^31), u16, u8 (unaligned), bool, u16@10
            local pk = makePacked()
            assert(checkPacked(pk) == 65000 + 12 + 245 + 43210)

            -- Fat handle subid bitfields: negative signed 12-bit (-5 = 0xffb) and positive (+123)
            local buf = buffer.create(16)
            local sNeg = makeSlice(buf, bit32.bor(bit32.lshift(0x8FFB, 16), 0x1234))
            local off, len, mid, sdelta, fullu, fulls = readSlice(sNeg)
            assert(off == 0x1234)
            assert(len == 0x8FFB)
            assert(mid == bit32.extract(0x1234, 5, 11))
            assert(sdelta == -5)
            assert(fullu == 0x8FFB1234)
            assert(fulls == 0x8FFB1234 - 0x100000000)

            local sPos = makeSlice(buf, bit32.bor(bit32.lshift(0x007B, 16), 0x0042))
            local off2, len2, mid2, sdelta2, fullu2, fulls2 = readSlice(sPos)
            assert(off2 == 0x0042 and len2 == 0x007B and mid2 == bit32.extract(0x0042, 5, 11))
            assert(sdelta2 == 123 and fullu2 == 0x007B0042 and fulls2 == 0x007B0042)
            return 1
        )";

        Luau::CompileOptions copts;
        copts.optimizationLevel = 2;
        std::string bytecode = Luau::compile(source, copts);

        if (codegen)
            Luau::CodeGen::create(L);

        REQUIRE(luau_load(L, "test_decl_inline_fields", bytecode.data(), bytecode.size(), 0) == 0);
        if (codegen)
        {
            Luau::CodeGen::CompilationOptions nativeOptions{Luau::CodeGen::CodeGen_ColdFunctions};
            Luau::CodeGen::compile(L, -1, nativeOptions);
        }
        int status = lua_pcall(L, 0, 1, 0);
        if (status != 0)
            FAIL_CHECK(std::string(lua_tostring(L, -1)));
        REQUIRE(status == LUA_OK);
        CHECK(lua_tonumber(L, -1) == 1.0);
    }
}

TEST_CASE("SharedCodeGenInlineFieldsCrossVm")
{
    if (!luau_codegen_supported())
        return;

    struct LayoutPair
    {
        float f;
        int32_t i;
    };
    static_assert(sizeof(LayoutPair) == 8);

    constexpr int kValTag = 6;
    constexpr int kFatKind = 2;

    Luau::CodeGen::UniqueSharedCodeGenContext shared = Luau::CodeGen::createSharedCodeGenContext();
    std::unique_ptr<lua_State, void (*)(lua_State*)> state1(luaL_newstate(), lua_close);
    std::unique_ptr<lua_State, void (*)(lua_State*)> state2(luaL_newstate(), lua_close);
    lua_State* L1 = state1.get();
    lua_State* L2 = state2.get();
    luaL_openlibs(L1);
    luaL_openlibs(L2);
    Luau::CodeGen::create(L1, shared.get());
    Luau::CodeGen::create(L2, shared.get());

    auto registerHelpers = [&](lua_State* L)
    {
        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                LayoutPair p;
                p.f = float(luaL_checknumber(L, 1));
                p.i = int32_t(luaL_checkinteger(L, 2));
                lua_pushvaluetype(L, &p, sizeof(p), kValTag);
                return 1;
            },
            "makeVal"
        );
        lua_setglobal(L, "makeVal");

        lua_pushcfunction(
            L,
            [](lua_State* L) -> int
            {
                luaL_checktype(L, 1, LUA_TBUFFER);
                uint32_t subid = uint32_t(luaL_checknumber(L, 2));
                lua_pushfathandle(L, 1, subid, kFatKind);
                return 1;
            },
            "makeHandle"
        );
        lua_setglobal(L, "makeHandle");
    };
    registerHelpers(L1);
    registerHelpers(L2);

    // Distinct inline field layouts for identical field names across the two VMs
    lua_registervaluetypefield(L1, kValTag, "x", 0, LUA_DFIELD_F32);
    lua_registerfathandlesubidfield(L1, kFatKind, "off", 0, 16, 0);

    lua_registervaluetypefield(L2, kValTag, "x", 4, LUA_DFIELD_I32);
    lua_registerfathandlesubidfield(L2, kFatKind, "off", 16, 16, 0);

    const char* source = R"(
        local function readBoth(v, h)
            return v.x, h.off
        end
        local b = buffer.create(8)
        local v = makeVal(2.5, 42)
        local h = makeHandle(b, 0x00110022)
        return readBoth(v, h)
    )";

    Luau::CompileOptions copts;
    copts.optimizationLevel = 2;
    std::string bytecode = Luau::compile(source, copts);

    const Luau::CodeGen::ModuleId moduleId = {0x61};
    Luau::CodeGen::CompilationOptions nativeOptions{Luau::CodeGen::CodeGen_ColdFunctions};

    REQUIRE(luau_load(L1, "=SharedInlineFields", bytecode.data(), bytecode.size(), 0) == 0);
    Luau::CodeGen::CompilationStats stats1 = {};
    Luau::CodeGen::CompilationResult res1 = Luau::CodeGen::compile(moduleId, L1, -1, nativeOptions, &stats1);
    REQUIRE(res1.result == Luau::CodeGen::CodeGenCompilationResult::Success);
    REQUIRE(stats1.functionsCompiled > 0);
    REQUIRE(lua_pcall(L1, 0, 2, 0) == LUA_OK);
    CHECK(lua_tonumber(L1, -2) == 2.5);
    CHECK(lua_tonumber(L1, -1) == double(0x0022));
    lua_pop(L1, 2);

    REQUIRE(luau_load(L2, "=SharedInlineFields", bytecode.data(), bytecode.size(), 0) == 0);
    Luau::CodeGen::CompilationStats stats2 = {};
    Luau::CodeGen::CompilationResult res2 = Luau::CodeGen::compile(moduleId, L2, -1, nativeOptions, &stats2);
    REQUIRE(res2.result == Luau::CodeGen::CodeGenCompilationResult::Success);
    CHECK(stats2.functionsCompiled == 0);
    CHECK(stats2.functionsBound > 0);
    REQUIRE(lua_pcall(L2, 0, 2, 0) == LUA_OK);
    CHECK(lua_tonumber(L2, -2) == 42.0);
    CHECK(lua_tonumber(L2, -1) == double(0x0011));
    lua_pop(L2, 2);
}

TEST_CASE("InlineFieldLockedAfterCodeGen")
{
    if (!luau_codegen_supported())
        return;

    struct PairVal
    {
        float x;
        float y;
    };
    static_assert(sizeof(PairVal) == 8);

    constexpr int kValTag = 6;
    constexpr int kFatKind = 2;

    std::unique_ptr<lua_State, void (*)(lua_State*)> state(luaL_newstate(), lua_close);
    lua_State* L = state.get();
    luaL_openlibs(L);
    Luau::CodeGen::create(L);

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            PairVal p;
            p.x = float(luaL_checknumber(L, 1));
            p.y = float(luaL_checknumber(L, 2));
            lua_pushvaluetype(L, &p, sizeof(p), kValTag);
            return 1;
        },
        "makeVal"
    );
    lua_setglobal(L, "makeVal");

    lua_pushcfunction(
        L,
        [](lua_State* L) -> int
        {
            luaL_checktype(L, 1, LUA_TBUFFER);
            uint32_t subid = uint32_t(luaL_checknumber(L, 2));
            lua_pushfathandle(L, 1, subid, kFatKind);
            return 1;
        },
        "makeHandle"
    );
    lua_setglobal(L, "makeHandle");

    lua_registervaluetypefield(L, kValTag, "x", 0, LUA_DFIELD_F32);
    lua_registervaluetypefield(L, kValTag, "y", 4, LUA_DFIELD_F32);
    lua_registerfathandlesubidfield(L, kFatKind, "off", 0, 16, 0);
    lua_registerfathandlesubidfield(L, kFatKind, "len", 16, 16, 0);

    const char* source = R"(
        local function readCompiled(v, h)
            return v.x, h.off
        end
        local b = buffer.create(8)
        _G.tv = makeVal(3.5, 7.25)
        _G.th = makeHandle(b, 0x56781234)
        _G.readCompiled = readCompiled
        return readCompiled(_G.tv, _G.th)
    )";

    Luau::CompileOptions copts;
    copts.optimizationLevel = 2;
    std::string bytecode = Luau::compile(source, copts);
    REQUIRE(luau_load(L, "=LockedInlineFields", bytecode.data(), bytecode.size(), 0) == 0);
    Luau::CodeGen::CompilationOptions nativeOptions{Luau::CodeGen::CodeGen_ColdFunctions};
    Luau::CodeGen::CompilationResult res = Luau::CodeGen::compile(L, -1, nativeOptions);
    REQUIRE(res.result == Luau::CodeGen::CodeGenCompilationResult::Success);
    REQUIRE(lua_pcall(L, 0, 2, 0) == LUA_OK);
    CHECK(lua_tonumber(L, -2) == 3.5);
    CHECK(lua_tonumber(L, -1) == double(0x1234));
    lua_pop(L, 2);

    // Identical re-registration of already-compiled fields must remain valid
#ifdef LUAU_ASSERTENABLED
    {
        ScopedDirectFieldAssertCatcher catcher;
        lua_registervaluetypefield(L, kValTag, "x", 0, LUA_DFIELD_F32);
        lua_registerfathandlesubidfield(L, kFatKind, "off", 0, 16, 0);
        CHECK(directFieldAssertHitCount == 0);
    }
#else
    lua_registervaluetypefield(L, kValTag, "x", 0, LUA_DFIELD_F32);
    lua_registerfathandlesubidfield(L, kFatKind, "off", 0, 16, 0);
#endif

    // Mutating or overriding compiled fields must trigger api_check and remain ignored
#ifdef LUAU_ASSERTENABLED
    {
        ScopedDirectFieldAssertCatcher catcher;
        lua_registervaluetypefield(L, kValTag, "x", 4, LUA_DFIELD_F32);
        CHECK(directFieldAssertHitCount == 1);
        lua_registerlightuserdatadirectfieldget(
            L,
            kValTag,
            "x",
            [](void*, void* res)
            {
                lua_userdatadirectfield_setnumber(res, 999.0);
            }
        );
        CHECK(directFieldAssertHitCount == 2);
        lua_registerfathandlesubidfield(L, kFatKind, "off", 16, 16, 0);
        CHECK(directFieldAssertHitCount == 3);
        lua_registerfathandledirectfieldget(
            L,
            kFatKind,
            "off",
            [](void*, uint32_t, void* res)
            {
                lua_userdatadirectfield_setnumber(res, 888.0);
            }
        );
        CHECK(directFieldAssertHitCount == 4);
    }
#else
    lua_registervaluetypefield(L, kValTag, "x", 4, LUA_DFIELD_F32);
    lua_registerlightuserdatadirectfieldget(
        L,
        kValTag,
        "x",
        [](void*, void* res)
        {
            lua_userdatadirectfield_setnumber(res, 999.0);
        }
    );
    lua_registerfathandlesubidfield(L, kFatKind, "off", 16, 16, 0);
    lua_registerfathandledirectfieldget(
        L,
        kFatKind,
        "off",
        [](void*, uint32_t, void* res)
        {
            lua_userdatadirectfield_setnumber(res, 888.0);
        }
    );
#endif

    // Uncompiled fields "y" and "len" must remain configurable/overridable
    lua_registerlightuserdatadirectfieldget(
        L,
        kValTag,
        "y",
        [](void*, void* res)
        {
            lua_userdatadirectfield_setnumber(res, 99.0);
        }
    );
    lua_registerfathandledirectfieldget(
        L,
        kFatKind,
        "len",
        [](void*, uint32_t, void* res)
        {
            lua_userdatadirectfield_setnumber(res, 77.0);
        }
    );

    const char* checkSrc = "local a, b = _G.readCompiled(_G.tv, _G.th) return a, b, _G.tv.x, _G.th.off, _G.tv.y, _G.th.len";
    std::string checkBc = Luau::compile(checkSrc, Luau::CompileOptions{});
    REQUIRE(luau_load(L, "=VerifyLocks", checkBc.data(), checkBc.size(), 0) == 0);
    REQUIRE(lua_pcall(L, 0, 6, 0) == LUA_OK);
    CHECK(lua_tonumber(L, -6) == 3.5);
    CHECK(lua_tonumber(L, -5) == double(0x1234));
    CHECK(lua_tonumber(L, -4) == 3.5);
    CHECK(lua_tonumber(L, -3) == double(0x1234));
    CHECK(lua_tonumber(L, -2) == 99.0);
    CHECK(lua_tonumber(L, -1) == 77.0);
    lua_pop(L, 6);
}

TEST_CASE("direct_fields_precede_getudataks_direct_access")
{
    static constexpr int kValTag = 5;

    for (bool useCodegen : {false, true})
    {
        if (useCodegen && !luau_codegen_supported())
            continue;

        std::unique_ptr<lua_State, void (*)(lua_State*)> state(luaL_newstate(), lua_close);
        lua_State* L = state.get();
        if (useCodegen)
            Luau::CodeGen::create(L);

        lua_callbacks(L)->useratom = [](lua_State*, const char* s, size_t len) -> int16_t
        {
            if (len == 6 && std::memcmp(s, "direct", 6) == 0)
                return 1;
            if (len == 8 && std::memcmp(s, "fallback", 8) == 0)
                return 2;
            if (len == 2 && std::memcmp(s, "cb", 2) == 0)
                return 3;
            return -1;
        };

        // Real userdata: __index metatable + directaccess + directfieldget("direct")
        lua_CFunction udMtIndexFn = [](lua_State* L) -> int
        {
            lua_pushnumber(L, -1);
            return 1;
        };
        lua_newtable(L);
        lua_pushcfunction(L, udMtIndexFn, "ud_mt_index");
        lua_setfield(L, -2, "__index");
        lua_setuserdatametatable(L, kTagVec2);

        REQUIRE(
            lua_registeruserdatadirectaccess(
                L,
                kTagVec2,
                [](lua_State* L, void* ud, int atom, uint16_t*, int)
                {
                    Vec2* v = static_cast<Vec2*>(ud);
                    lua_pushnumber(L, atom == 2 ? v->y * 100.0 : -999.0);
                },
                nullptr,
                nullptr
            ) == 1
        );

        lua_registeruserdatadirectfieldget(
            L,
            kTagVec2,
            "direct",
            [](void* ud, void* res)
            {
                lua_userdatadirectfield_setnumber(res, static_cast<Vec2*>(ud)->x * 10.0);
            }
        );

        // Inline 96-bit value type: ludmt __index + directaccess + valuetypefield("direct") + callback("cb")
        lua_CFunction ludMtIndexFn = [](lua_State* L) -> int
        {
            lua_pushnumber(L, -2);
            return 1;
        };
        lua_newtable(L);
        lua_pushcfunction(L, ludMtIndexFn, "lud_mt_index");
        lua_setfield(L, -2, "__index");
        lua_setlightuserdatametatable(L, kValTag);

        REQUIRE(
            lua_registerlightuserdatadirectaccess(
                L,
                kValTag,
                [](lua_State* L, void* ud, int atom, uint16_t*, int)
                {
                    float f = 0.0f;
                    std::memcpy(&f, ud, sizeof(f));
                    lua_pushnumber(L, atom == 2 ? double(f) * 100.0 : -888.0);
                },
                nullptr,
                nullptr
            ) == 1
        );

        lua_registervaluetypefield(L, kValTag, "direct", 0, LUA_DFIELD_F32);
        lua_registerlightuserdatadirectfieldget(
            L,
            kValTag,
            "cb",
            [](void* ud, void* res)
            {
                float vals[2] = {};
                std::memcpy(vals, ud, sizeof(vals));
                lua_userdatadirectfield_setnumber(res, double(vals[1]));
            }
        );

        lua_CFunction createVec2Fn = [](lua_State* L) -> int
        {
            double x = luaL_checknumber(L, 1);
            double y = luaL_checknumber(L, 2);
            Vec2* p = static_cast<Vec2*>(lua_newuserdatataggedwithmetatable(L, sizeof(Vec2), kTagVec2));
            p->x = x;
            p->y = y;
            return 1;
        };
        lua_pushcfunction(L, createVec2Fn, "createVec2");
        lua_setglobal(L, "createVec2");

        lua_CFunction makeValFn = [](lua_State* L) -> int
        {
            float vals[3] = {float(luaL_checknumber(L, 1)), float(luaL_checknumber(L, 2)), 0.0f};
            lua_pushvaluetype(L, vals, sizeof(vals), kValTag);
            return 1;
        };
        lua_pushcfunction(L, makeValFn, "makeVal");
        lua_setglobal(L, "makeVal");

        const char* source = R"(
local function readBoth(u, v)
    local ud = u.direct
    local uf = u.fallback
    local vd = v.direct
    local vf = v.fallback
    v = v.cb
    return ud, uf, vd, vf, v
end
return readBoth(createVec2(3, 7), makeVal(2.5, 9.5))
)";
        std::string bytecode = Luau::compile(source, Luau::CompileOptions{});
        REQUIRE(luau_load(L, "=DirectPrecedence", bytecode.data(), bytecode.size(), 0) == 0);
        if (useCodegen)
        {
            Luau::CodeGen::CompilationOptions nativeOptions{Luau::CodeGen::CodeGen_ColdFunctions};
            Luau::CodeGen::CompilationResult cr = Luau::CodeGen::compile(L, -1, nativeOptions);
            REQUIRE(cr.result == Luau::CodeGen::CodeGenCompilationResult::Success);
            REQUIRE(!cr.hasErrors());
        }
        REQUIRE(lua_pcall(L, 0, 5, 0) == LUA_OK);
        CHECK(lua_tonumber(L, -5) == 30.0);
        CHECK(lua_tonumber(L, -4) == 700.0);
        CHECK(lua_tonumber(L, -3) == 2.5);
        CHECK(lua_tonumber(L, -2) == 250.0);
        CHECK(lua_tonumber(L, -1) == 9.5);
        lua_pop(L, 5);
    }
}

TEST_SUITE_END();
