// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
// This code is based on Lua 5.x implementation licensed under MIT License; see lua_LICENSE.txt for details
#include "lobject.h"

#include "lstate.h"
#include "lstring.h"
#include "lgc.h"
#include "ldo.h"
#include "lnumutils.h"

#include <ctype.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <type_traits>

static_assert(std::is_trivially_copyable<TValue>::value, "NaN-tagged TValue must remain trivially copyable");
static_assert(std::is_standard_layout<TValue>::value, "NaN-tagged TValue must remain standard layout");
static_assert(offsetof(TValue, value) == 0 && offsetof(TValue, extra) == 8, "Inline 96-bit value types require contiguous 12-byte value+extra");
static_assert(TValue{}.tt.bits == luai_encodenantag(LUA_TNIL), "Default-initialized TValue must be nil");
static_assert(luai_encodenantag(LUA_TNUMBER) < LUA_NANTAG_COLLECTABLE_MIN, "Non-collectable tags must sit below LUA_NANTAG_COLLECTABLE_MIN");
static_assert(luai_encodenantag(LUA_TSTRING) >= LUA_NANTAG_COLLECTABLE_MIN, "Collectable tags must sit at or above LUA_NANTAG_COLLECTABLE_MIN");
static_assert(luai_decodenantag(luai_encodenantag(LUA_TNUMBER)) == LUA_TNUMBER, "Non-collectable NaNTag must round-trip");
static_assert(luai_decodenantag(luai_encodenantag(LUA_TSTRING)) == LUA_TSTRING, "Collectable NaNTag must round-trip");
static_assert(luai_decodenantag(luai_encodenantag(LUA_TUPVAL)) == LUA_TUPVAL, "Internal GC NaNTag must round-trip");
static_assert(
    LUA_NANTAG_FALSE == (LUA_NANTAG_BASE | 1u) && LUA_NANTAG_TRUE == (LUA_NANTAG_FALSE | LUA_NANTAG_SUB_BIT),
    "Split boolean NaNTag layout"
);
static_assert(LUA_NANTAG_TRUE < LUA_NANTAG_COLLECTABLE_MIN, "Boolean TRUE NaNTag must remain non-collectable");
static_assert(
    luai_decodenantag(LUA_NANTAG_FALSE) == LUA_TBOOLEAN && luai_decodenantag(LUA_NANTAG_TRUE) == LUA_TBOOLEAN,
    "Split boolean NaNTags must decode to LUA_TBOOLEAN"
);
static_assert(
    LUA_NANTAG_LCLOSURE == luai_encodenantag(LUA_TFUNCTION) && LUA_NANTAG_CCLOSURE == (LUA_NANTAG_LCLOSURE | LUA_NANTAG_SUB_BIT),
    "Split closure NaNTag layout"
);
static_assert(
    LUA_NANTAG_LCLOSURE >= LUA_NANTAG_COLLECTABLE_MIN && LUA_NANTAG_CCLOSURE >= LUA_NANTAG_COLLECTABLE_MIN,
    "Split closure NaNTags must remain collectable"
);
static_assert(
    luai_decodenantag(LUA_NANTAG_LCLOSURE) == LUA_TFUNCTION && luai_decodenantag(LUA_NANTAG_CCLOSURE) == LUA_TFUNCTION,
    "Split closure NaNTags must decode to LUA_TFUNCTION"
);
static_assert(
    LUA_NANTAG_UDATA_EXTRA == (LUA_NANTAG_USERDATA | LUA_NANTAG_SUB_BIT) && LUA_NANTAG_UDATA_EXTRA >= LUA_NANTAG_COLLECTABLE_MIN &&
        luai_decodenantag(LUA_NANTAG_UDATA_EXTRA) == LUA_TUSERDATA,
    "Immutable extra-descriptor Udata NaNTag must be collectable and decode to LUA_TUSERDATA"
);
static_assert(
    LUA_NANTAG_FAST_UDATA_BASE == 0xffffffe0u && LUA_NANTAG_FAST_UDATA_COUNT == LUA_UTAG_FAST_SLOTS,
    "Dynamic fast immutable Udata NaNTag range must occupy 0xffffffe0..0xffffffef"
);
static_assert(LUA_NANTAG_FAST_UDATA_BASE >= LUA_NANTAG_COLLECTABLE_MIN, "Fast Udata NaNTags must remain collectable");
static_assert(
    luai_decodenantag(LUA_NANTAG_FAST_UDATA_BASE) == LUA_TUSERDATA &&
        luai_decodenantag(LUA_NANTAG_FAST_UDATA_BASE | (LUA_NANTAG_FAST_UDATA_COUNT - 1u)) == LUA_TUSERDATA,
    "Fast Udata NaNTags must decode to LUA_TUSERDATA"
);
static_assert(
    LUA_NANTAG_FATHANDLE_BASE == 0xfffffff0u && LUA_NANTAG_FATHANDLE_COUNT == LUA_FATHANDLE_KIND_LIMIT &&
        LUA_NANTAG_FATHANDLE_BASE == LUA_NANTAG_FAST_UDATA_BASE + LUA_NANTAG_FAST_UDATA_COUNT,
    "GC-rooted fat handle NaNTag range must occupy 0xfffffff0..0xfffffff7 contiguously after fast Udata"
);
static_assert(
    LUA_NANTAG_FATHANDLE_BASE >= LUA_NANTAG_COLLECTABLE_MIN && luai_decodenantag(LUA_NANTAG_FATHANDLE_BASE) == LUA_TUSERDATA &&
        luai_decodenantag(LUA_NANTAG_FATHANDLE_BASE | (LUA_NANTAG_FATHANDLE_COUNT - 1u)) == LUA_TUSERDATA,
    "Fat handle NaNTags must remain collectable and decode to LUA_TUSERDATA"
);
static_assert(
    LUA_NANTAG_FAST_OBJECT_BASE == 0xfffffff8u && LUA_NANTAG_FAST_OBJECT_COUNT == LUA_OBJECT_FAST_SLOTS &&
        (LUA_NANTAG_FAST_OBJECT_BASE | (LUA_NANTAG_FAST_OBJECT_COUNT - 1u)) == 0xffffffffu,
    "Fast LuauObject class slots must occupy 0xfffffff8..0xffffffff"
);
static_assert(
    LUA_NANTAG_FAST_OBJECT_BASE >= LUA_NANTAG_COLLECTABLE_MIN && luai_decodenantag(LUA_NANTAG_FAST_OBJECT_BASE) == LUA_TOBJECT &&
        luai_decodenantag(LUA_NANTAG_FAST_OBJECT_BASE | (LUA_NANTAG_FAST_OBJECT_COUNT - 1u)) == LUA_TOBJECT,
    "Fast LuauObject NaNTags must remain collectable and decode to LUA_TOBJECT"
);
static_assert(
    LUA_NANTAG_FAST_LUD_BASE == 0xffffffa0u && LUA_NANTAG_FAST_LUD_COUNT == LUA_LUTAG_FAST_LIMIT,
    "Fast LightUserdata NaNTag range must occupy 0xffffffa0..0xffffffbf"
);
static_assert(
    (LUA_NANTAG_FAST_LUD_BASE | (LUA_NANTAG_FAST_LUD_COUNT - 1u)) < LUA_NANTAG_COLLECTABLE_MIN,
    "Fast LightUserdata NaNTags must remain non-collectable"
);
static_assert(
    luai_decodenantag(LUA_NANTAG_FAST_LUD_BASE) == LUA_TLIGHTUSERDATA &&
        luai_decodenantag(LUA_NANTAG_FAST_LUD_BASE | (LUA_NANTAG_FAST_LUD_COUNT - 1u)) == LUA_TLIGHTUSERDATA,
    "Fast LightUserdata NaNTags must decode to LUA_TLIGHTUSERDATA"
);
#if LUA_VECTOR_DOUBLE == 1
static_assert(
    LUA_NANTAG_DOUBLE_VEC == 0xffffff84u && luai_encodenantag(LUA_TVECTOR) == LUA_NANTAG_DOUBLE_VEC,
    "Owner-local double vector NaNTag must occupy 0xffffff84 (LUA_NANTAG_BASE | LUA_TVECTOR)"
);
static_assert(
    LUA_NANTAG_DOUBLE_VEC < LUA_NANTAG_COLLECTABLE_MIN && luai_decodenantag(LUA_NANTAG_DOUBLE_VEC) == LUA_TVECTOR,
    "Owner-local double vector NaNTag must be non-collectable and decode to LUA_TVECTOR"
);
#endif
const TValue luaO_nilobject_ = {};

#if LUA_VECTOR_DOUBLE == 0 && LUA_VECTOR_SIZE == 4
LUAU_NOINLINE void luaO_setnanveccanon(TValue* dest, float x, float y, float z)
{
    float lanes[4] = {x, y, z, 0.0f};
    uint32_t canon = LUA_NANTAG_MAX_INLINE_W;
    memcpy(&lanes[3], &canon, sizeof(canon));
    memcpy(dest, lanes, sizeof(lanes));
}
#endif

static constexpr uint32_t luai_fastnodekeytag(int tag)
{
    return (tag < LUA_T_COUNT && (((1u << uint32_t(tag)) & LUA_TKEY_SPECIAL_MASK) == 0)) ? luai_encodenantag(tag) : 0u;
}

alignas(64) const uint32_t luaO_keytt_fast_nantag[16] = {
    luai_fastnodekeytag(0),
    luai_fastnodekeytag(1),
    luai_fastnodekeytag(2),
    luai_fastnodekeytag(3),
    luai_fastnodekeytag(4),
    luai_fastnodekeytag(5),
    luai_fastnodekeytag(6),
    luai_fastnodekeytag(7),
    luai_fastnodekeytag(8),
    luai_fastnodekeytag(9),
    luai_fastnodekeytag(10),
    luai_fastnodekeytag(11),
    luai_fastnodekeytag(12),
    luai_fastnodekeytag(13),
    luai_fastnodekeytag(14),
    luai_fastnodekeytag(15),
};

static_assert(
    luai_fastnodekeytag(LUA_TSTRING) == luai_encodenantag(LUA_TSTRING) && luai_fastnodekeytag(LUA_TNUMBER) == luai_encodenantag(LUA_TNUMBER) &&
        luai_fastnodekeytag(LUA_TTABLE) == luai_encodenantag(LUA_TTABLE),
    "Common node key types must use fast NaNTag LUT"
);
static_assert(
    luai_fastnodekeytag(LUA_TBOOLEAN) == 0u && luai_fastnodekeytag(LUA_TLIGHTUSERDATA) == 0u && luai_fastnodekeytag(LUA_TFUNCTION) == 0u &&
        luai_fastnodekeytag(LUA_TUSERDATA) == 0u && luai_fastnodekeytag(LUA_TOBJECT) == 0u,
    "Special node key types must route to luaO_getspecialnodekey"
);
static_assert(luai_fastnodekeytag(LUA_TVECTOR) == 0u, "Vector node keys must route to luaO_getspecialnodekey");

LUAU_NOINLINE void luaO_getspecialnodekey(lua_State* L, TValue* out, const LuaNode* node)
{
    uint32_t tt = node->key.tt;
    if (tt == LUA_TVECTOR)
    {
#if LUA_VECTOR_DOUBLE == 0
        memcpy(out, node->key.value.p, sizeof(TValue));
#else
        luaV_copyvecptr2stack(L, out, static_cast<const double*>(node->key.value.p));
#endif
        return;
    }
    if (tt == LUA_TLIGHTUSERDATA)
    {
        if (node->key.extra < 0)
        {
            memcpy(out, node->key.value.p, sizeof(TValue));
            return;
        }
        out->value = node->key.value;
        if (unsigned(node->key.extra) < LUA_NANTAG_FAST_LUD_COUNT)
        {
            out->extra = 0;
            out->tt.bits = LUA_NANTAG_FAST_LUD_BASE | uint32_t(node->key.extra);
        }
        else
        {
            out->extra = node->key.extra;
            out->tt.bits = LUA_NANTAG_LUD;
        }
        return;
    }

    if (tt == LUA_TUSERDATA)
    {
        if (node->key.extra < 0)
        {
            memcpy(out, node->key.value.p, sizeof(TValue));
            return;
        }
        luai_setuvalue(L, out, &node->key.value.gc->u);
        return;
    }

    out->value = node->key.value;
    if (tt == LUA_TBOOLEAN)
    {
        out->tt.bits = node->key.value.b ? LUA_NANTAG_TRUE : LUA_NANTAG_FALSE;
    }
    else if (tt == LUA_TFUNCTION)
    {
        out->tt.bits = luai_closurenantag(&node->key.value.gc->cl);
    }
    else
    {
        LUAU_ASSERT(tt == LUA_TOBJECT);
        out->tt.bits = luai_objectnantag(&node->key.value.gc->lobject);
    }
}

int luaO_log2(unsigned int x)
{
    static const uint8_t log_2[256] = {0, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6,
                                       6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
                                       7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
                                       7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
                                       8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
                                       8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
                                       8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8};
    int l = -1;
    while (x >= 256)
    {
        l += 8;
        x >>= 8;
    }
    return l + log_2[x];
}

int luaO_rawequalObj(const TValue* t1, const TValue* t2)
{
    if (ttype(t1) != ttype(t2))
        return 0;
    else
        switch (ttype(t1))
        {
        case LUA_TNIL:
        case LUA_TBOOLEAN:
            return 1; // FALSE and TRUE occupy distinct NaNTag slots
        case LUA_TNUMBER:
            return luai_numeq(nvalue(t1), nvalue(t2));
        case LUA_TVECTOR:
            return luai_veceq(vvalue(t1), vvalue(t2));
        case LUA_TLIGHTUSERDATA:
            return luai_ludlo64(t1) == luai_ludlo64(t2) && t1->extra == t2->extra;
        case LUA_TUSERDATA:
            if (ttisfathandle(t1))
                return gcvalue(t1) == gcvalue(t2) && t1->extra == t2->extra;
            return gcvalue(t1) == gcvalue(t2);
        default:
            LUAU_ASSERT(iscollectable(t1));
            return gcvalue(t1) == gcvalue(t2);
        }
}

int luaO_rawequalKey(const TKey* t1, const TValue* t2)
{
    if (ttype(t1) != ttype(t2))
        return 0;
    else
        switch (ttype(t1))
        {
        case LUA_TNIL:
            return 1;
        case LUA_TNUMBER:
            return luai_numeq(nvalue(t1), nvalue(t2));
        case LUA_TVECTOR:
            return luai_veceq(vvalue(t1), vvalue(t2));
        case LUA_TBOOLEAN:
            return bvalue(t1) == bvalue(t2); // TKey::tt does not encode FALSE vs TRUE
        case LUA_TLIGHTUSERDATA:
            if (LUAU_UNLIKELY(t1->extra < 0))
            {
                const TValue* sv = static_cast<const TValue*>(t1->value.p);
                return sv->tt.bits == t2->tt.bits && luai_ludlo64(sv) == luai_ludlo64(t2) && sv->extra == t2->extra;
            }
            return t1->value.p == t2->value.p && t1->extra == lightuserdatatag(t2) && !luai_needslud96sidecar(t2);
        case LUA_TUSERDATA:
            if (LUAU_UNLIKELY(t1->extra < 0))
            {
                const TValue* sv = static_cast<const TValue*>(t1->value.p);
                return sv->tt.bits == t2->tt.bits && sv->value.gc == t2->value.gc && sv->extra == t2->extra;
            }
            return !ttisfathandle(t2) && gcvalue(t1) == gcvalue(t2);
        default:
            LUAU_ASSERT(iscollectable(t1));
            return gcvalue(t1) == gcvalue(t2);
        }
}

int luaO_str2d(const char* s, double* result)
{
    char* endptr;
    *result = luai_str2num(s, &endptr);
    if (endptr == s)
        return 0;                         // conversion failed
    if (*endptr == 'x' || *endptr == 'X') // maybe an hexadecimal constant?
        *result = cast_num(strtoul(s, &endptr, 16));
    if (*endptr == '\0')
        return 1; // most common case
    while (isspace(cast_to(unsigned char, *endptr)))
        endptr++;
    if (*endptr != '\0')
        return 0; // invalid trailing characters?
    return 1;
}

const char* luaO_pushvfstring(lua_State* L, const char* fmt, va_list argp)
{
    char result[LUA_BUFFERSIZE];
    vsnprintf(result, sizeof(result), fmt, argp);

    setsvalue(L, L->top, luaS_new(L, result));
    incr_top(L);
    return svalue(L->top - 1);
}

const char* luaO_pushfstring(lua_State* L, const char* fmt, ...)
{
    const char* msg;
    va_list argp;
    va_start(argp, fmt);
    msg = luaO_pushvfstring(L, fmt, argp);
    va_end(argp);
    return msg;
}

// Possible chunkname prefixes:
//
// '=' prefix: meant to represent custom chunknames. When truncation is needed,
// the beginning of the chunkname is kept.
//
// '@' prefix: meant to represent filepaths. When truncation is needed, the end
// of the filepath is kept, as this is more useful for identifying the file.
const char* luaO_chunkid(char* buf, size_t buflen, const char* source, size_t srclen)
{
    if (*source == '=')
    {
        if (srclen <= buflen)
            return source + 1;
        // truncate the part after =
        memcpy(buf, source + 1, buflen - 1);
        buf[buflen - 1] = '\0';
    }
    else if (*source == '@')
    {
        if (srclen <= buflen)
            return source + 1;
        // truncate the part after @
        memcpy(buf, "...", 3);
        memcpy(buf + 3, source + srclen - (buflen - 4), buflen - 4);
        buf[buflen - 1] = '\0';
    }
    else
    {                                         // buf = [string "string"]
        size_t len = strcspn(source, "\n\r"); // stop at first newline
        buflen -= sizeof("[string \"...\"]");
        if (len > buflen)
            len = buflen;
        strcpy(buf, "[string \"");
        if (source[len] != '\0')
        { // must truncate?
            strncat(buf, source, len);
            strcat(buf, "...");
        }
        else
            strcat(buf, source);
        strcat(buf, "\"]");
    }
    return buf;
}
