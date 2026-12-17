// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
// This code is based on Lua 5.x implementation licensed under MIT License; see lua_LICENSE.txt for details
#pragma once

#include "lua.h"
#include "lcommon.h"
#include "lbytecode.h"
#include "lowner.h"

#include <string.h>

/*
** Union of all collectible objects
*/
typedef union GCObject GCObject;

/*
** Common Header for all collectible objects (in macro form, to be included in other objects)
*/
// clang-format off
#define CommonHeader \
     uint8_t tt; uint8_t marked; uint8_t memcat
// clang-format on

/*
** Common header in struct form
*/
typedef struct GCheader
{
    CommonHeader;
} GCheader;

/*
** Union of all Lua values
*/
typedef union
{
    GCObject* gc;
    void* p;
    double n;
    int b;
#if LUA_VECTOR_DOUBLE == 1
    double* vptr; // points directly to owner-local DoubleVectorLanes::v[0]
#endif
    float v[2]; // v[0], v[1] live here; v[2] lives in TValue::extra
} Value;

/*
** Tagged Values
*/

// Top-of-uint32 NaN-tag encoding for 16-byte TValues (unified across 3-wide and 4-wide vectors):
//   Reserves the top 128 negative quiet-NaN bit patterns (0xffffff80..0xffffffff), fitting in
//   x86-64 signed imm8 (-128..-1) and ARM64 CMN/MOVN/UBFX, structured by bits [6:0]:
//     bit 6 (0x40): GC bit (0 = non-collectable 0xffffff80..0xffffffbf, 1 = collectable 0xffffffc0..0xffffffff)
//     bit 5 (0x20): fast-tag extension block bit (0 = base/subtype, 1 = 32-slot fast tag block)
//     bit 4 (0x10): built-in subtype bit for core base types (e.g. FALSE/TRUE, LCLOSURE/CCLOSURE)
//     bits [3:0]  : base lua_Type (0..15, matching TKey::tt : 4)
//   When LUA_VECTOR_DOUBLE == 0 (inline float vectors):
//     0x00000000 .. 0xffffff7f : raw IEEE-754 float32 lane 3 of an inline float vector (non-collectable;
//                                user-visible 'w' for LUA_VECTOR_SIZE == 4, hidden 0.0f for LUA_VECTOR_SIZE == 3)
//     The 128 colliding negative quiet-NaN lane-3 payloads (0xffffff80..0xffffffff) are canonicalized to
//     LUA_NANTAG_MAX_INLINE_W (0xffffff7f, still a negative quiet NaN) when constructing or storing vectors.
//   When LUA_VECTOR_DOUBLE == 1:
//     Every tag uses the split NaNTag encoding; LUA_TVECTOR == 4 (< LUA_TSTRING) is a non-collectable
//     value type encoded at LUA_NANTAG_DOUBLE_VEC (0xffffff84, -124) with value.vptr pointing to
//     owner-local DoubleVectorLanes::v[0].
#define LUA_NANTAG_BASE 0xffffff80u
#define LUA_NANTAG_SUB_BIT 0x10u
#define LUA_NANTAG_EXT_BIT 0x20u
#define LUA_NANTAG_GC_BIT 0x40u
#define LUA_NANTAG_GC_BASE (LUA_NANTAG_BASE | LUA_NANTAG_GC_BIT)
#define LUA_NANTAG_MAX_INLINE_W (LUA_NANTAG_BASE - 1u)
#define LUA_NANTAG_COLLECTABLE_MIN LUA_NANTAG_GC_BASE
#define LUA_NANTAG_DECODE_BITS 4
#define LUA_NANTAG_DECODE_MASK 0x0fu
#define LUA_NANTAG_FALSE (LUA_NANTAG_BASE | uint32_t(LUA_TBOOLEAN))
#define LUA_NANTAG_TRUE (LUA_NANTAG_FALSE | LUA_NANTAG_SUB_BIT)
#define LUA_NANTAG_LUD (LUA_NANTAG_BASE | uint32_t(LUA_TLIGHTUSERDATA))
#if LUA_VECTOR_DOUBLE == 1
#define LUA_NANTAG_DOUBLE_VEC (LUA_NANTAG_BASE | uint32_t(LUA_TVECTOR))
#endif
#define LUA_NANTAG_FAST_LUD_BASE (LUA_NANTAG_BASE | LUA_NANTAG_EXT_BIT)
#define LUA_NANTAG_FAST_LUD_COUNT 32u
#define LUA_NANTAG_LCLOSURE (LUA_NANTAG_GC_BASE | uint32_t(LUA_TFUNCTION))
#define LUA_NANTAG_CCLOSURE (LUA_NANTAG_LCLOSURE | LUA_NANTAG_SUB_BIT)
#define LUA_NANTAG_USERDATA (LUA_NANTAG_GC_BASE | uint32_t(LUA_TUSERDATA))
#define LUA_NANTAG_UDATA_EXTRA (LUA_NANTAG_USERDATA | LUA_NANTAG_SUB_BIT)
#define LUA_NANTAG_OBJECT (LUA_NANTAG_GC_BASE | uint32_t(LUA_TOBJECT))
#define LUA_NANTAG_FAST_UDATA_BASE (LUA_NANTAG_GC_BASE | LUA_NANTAG_EXT_BIT)
#define LUA_NANTAG_FAST_UDATA_COUNT 16u
#define LUA_NANTAG_FATHANDLE_BASE 0xfffffff0u
#define LUA_NANTAG_FATHANDLE_COUNT 8u
#define LUA_NANTAG_EXT_UDATA_COUNT (LUA_NANTAG_FAST_UDATA_COUNT + LUA_NANTAG_FATHANDLE_COUNT)
#define LUA_NANTAG_FAST_OBJECT_BASE 0xfffffff8u
#define LUA_NANTAG_FAST_OBJECT_COUNT 8u
// Reserved non-GC subtype slot (never assigned to any valid TValue) stored in LuauClass::fasttag for overflow classes.
#define LUA_NANTAG_INVALID_FAST_OBJECT 0xffffff9fu

static_assert(LUA_T_ALL <= 16 && LUA_TVECTOR < LUA_TSTRING, "NaN-tag layout assumes <= 16 base tags and non-collectable LUA_TVECTOR < LUA_TSTRING");

constexpr uint32_t luai_encodenantag(int tag)
{
#if LUA_VECTOR_DOUBLE == 0
    return tag == LUA_TVECTOR ? 0u : ((tag >= LUA_TSTRING ? LUA_NANTAG_GC_BASE : LUA_NANTAG_BASE) | uint32_t(tag));
#else
    return (tag >= LUA_TSTRING ? LUA_NANTAG_GC_BASE : LUA_NANTAG_BASE) | uint32_t(tag);
#endif
}

constexpr int luai_decodenantag(uint32_t bits)
{
#if LUA_VECTOR_DOUBLE == 0
    return bits < LUA_NANTAG_BASE ? int(LUA_TVECTOR)
                                  : ((bits & LUA_NANTAG_EXT_BIT)
                                         ? ((bits & LUA_NANTAG_GC_BIT) ? (bits >= LUA_NANTAG_FAST_OBJECT_BASE ? int(LUA_TOBJECT) : int(LUA_TUSERDATA))
                                                                       : int(LUA_TLIGHTUSERDATA))
                                         : int(bits & LUA_NANTAG_DECODE_MASK));
#else
    return (bits & LUA_NANTAG_EXT_BIT) ? ((bits & LUA_NANTAG_GC_BIT) ? (bits >= LUA_NANTAG_FAST_OBJECT_BASE ? int(LUA_TOBJECT) : int(LUA_TUSERDATA))
                                                                     : int(LUA_TLIGHTUSERDATA))
                                       : int(bits & LUA_NANTAG_DECODE_MASK);
#endif
}

struct NaNTag
{
    uint32_t bits;

    constexpr NaNTag()
        : bits(LUA_NANTAG_BASE | uint32_t(LUA_TNIL))
    {
    }

    operator int() const
    {
#if LUA_VECTOR_DOUBLE == 0
        if (bits < LUA_NANTAG_BASE)
            return int(LUA_TVECTOR);
#endif
        if (LUAU_UNLIKELY(bits & LUA_NANTAG_EXT_BIT))
            return (bits & LUA_NANTAG_GC_BIT) ? (bits >= LUA_NANTAG_FAST_OBJECT_BASE ? int(LUA_TOBJECT) : int(LUA_TUSERDATA))
                                              : int(LUA_TLIGHTUSERDATA);
        return int(bits & LUA_NANTAG_DECODE_MASK);
    }

    NaNTag& operator=(int tag)
    {
        bits = luai_encodenantag(tag);
        return *this;
    }

    bool operator==(int tag) const
    {
#if LUA_VECTOR_DOUBLE == 0
        if (tag == LUA_TVECTOR)
            return bits < LUA_NANTAG_BASE;
#endif
        if (tag == LUA_TBOOLEAN)
            return (bits & ~LUA_NANTAG_SUB_BIT) == LUA_NANTAG_FALSE;
        if (tag == LUA_TLIGHTUSERDATA)
            return bits == LUA_NANTAG_LUD || uint32_t(bits - LUA_NANTAG_FAST_LUD_BASE) < LUA_NANTAG_FAST_LUD_COUNT;
        if (tag == LUA_TFUNCTION)
            return (bits & ~LUA_NANTAG_SUB_BIT) == LUA_NANTAG_LCLOSURE;
        if (tag == LUA_TUSERDATA)
            return (bits & ~LUA_NANTAG_SUB_BIT) == LUA_NANTAG_USERDATA || uint32_t(bits - LUA_NANTAG_FAST_UDATA_BASE) < LUA_NANTAG_EXT_UDATA_COUNT;
        if (tag == LUA_TOBJECT)
            return bits == LUA_NANTAG_OBJECT || bits >= LUA_NANTAG_FAST_OBJECT_BASE;
        return bits == luai_encodenantag(tag);
    }

    bool operator!=(int tag) const
    {
        return !(*this == tag);
    }

    bool operator==(NaNTag other) const
    {
#if LUA_VECTOR_DOUBLE == 0
        if (bits == other.bits)
            return true;
        return bits < LUA_NANTAG_BASE && other.bits < LUA_NANTAG_BASE;
#else
        return bits == other.bits;
#endif
    }

    bool operator!=(NaNTag other) const
    {
        return !(*this == other);
    }
};

inline bool operator==(int tag, NaNTag t)
{
    return t == tag;
}

inline bool operator!=(int tag, NaNTag t)
{
    return t != tag;
}

inline bool operator==(unsigned int tag, NaNTag t)
{
    return t == int(tag);
}

inline bool operator!=(unsigned int tag, NaNTag t)
{
    return t != int(tag);
}

typedef struct lua_TValue
{
    Value value;
    int extra;
    NaNTag tt;
} TValue;

static_assert(sizeof(TValue) == 16, "TValue must remain 16 bytes");

#if LUA_VECTOR_SIZE == 4
#define condvector4(vec4expr, vec3expr) vec4expr
#else
#define condvector4(vec4expr, vec3expr) vec3expr
#endif

#if LUA_VECTOR_DOUBLE == 1
#define condvectordouble(vecdoubleexpr, vecfloatexpr) vecdoubleexpr
#else
#define condvectordouble(vecdoubleexpr, vecfloatexpr) vecfloatexpr
#endif

// Macros to test type
#define ttisnil(o) (ttype(o) == LUA_TNIL)
#define ttisnumber(o) (ttype(o) == LUA_TNUMBER)
#define ttisstring(o) (ttype(o) == LUA_TSTRING)
#define ttistable(o) (ttype(o) == LUA_TTABLE)
#define ttisfunction(o) (ttype(o) == LUA_TFUNCTION)
#define ttisboolean(o) (ttype(o) == LUA_TBOOLEAN)
#define ttisuserdata(o) (ttype(o) == LUA_TUSERDATA)
#define ttisthread(o) (ttype(o) == LUA_TTHREAD)
#define ttisbuffer(o) (ttype(o) == LUA_TBUFFER)
#define ttislightuserdata(o) (ttype(o) == LUA_TLIGHTUSERDATA)
#define ttisvector(o) (ttype(o) == LUA_TVECTOR)
#define ttisupval(o) (ttype(o) == LUA_TUPVAL)
#define ttisclass(o) (ttype(o) == LUA_TCLASS)
#define ttisobject(o) (ttype(o) == LUA_TOBJECT)

// Macros to access values
#define ttype(o) ((o)->tt)
struct TKey;
inline GCObject* luai_gcvalue(const TValue* o)
{
    return o->value.gc;
}
inline GCObject* luai_gcvalue(const TKey* k);
#define gcvalue(o) check_exp(iscollectable(o), luai_gcvalue(o))
#define pvalue(o) check_exp(ttislightuserdata(o), (o)->value.p)
#define nvalue(o) check_exp(ttisnumber(o), (o)->value.n)
inline bool luai_iscollectable(const TValue* o)
{
    return o->tt.bits >= LUA_NANTAG_COLLECTABLE_MIN;
}
inline bool luai_iscollectable(const TKey* k);
template<typename T>
inline bool luai_iscollectable(const T* o)
{
    return o->tt >= LUA_TSTRING;
}
#if LUA_VECTOR_DOUBLE == 0
inline float* luai_vectorptr(TValue* o);
inline const float* luai_vectorptr(const TValue* o);
inline const float* luai_vectorptr(const TKey* k);
#else
inline double* luai_vectorptr(TValue* o);
inline const double* luai_vectorptr(const TValue* o);
inline const double* luai_vectorptr(const TKey* k);
#endif
#define vvalue(o) check_exp(ttisvector(o), luai_vectorptr(o))
#define tsvalue(o) check_exp(ttisstring(o), &(o)->value.gc->ts)
#define ttisfathandle(o) (uint32_t((o)->tt.bits - LUA_NANTAG_FATHANDLE_BASE) < LUA_NANTAG_FATHANDLE_COUNT)
#define fathandlekind(o) check_exp(ttisfathandle(o), int((o)->tt.bits & (LUA_NANTAG_FATHANDLE_COUNT - 1u)))
#define fathandlesubid(o) check_exp(ttisfathandle(o), uint32_t((o)->extra))
#define ttisrealuserdata(o) (ttisuserdata(o) && !ttisfathandle(o))
#define uvalue(o) check_exp(ttisrealuserdata(o), &(o)->value.gc->u)
#define clvalue(o) check_exp(ttisfunction(o), &(o)->value.gc->cl)
#define hvalue(o) check_exp(ttistable(o), &(o)->value.gc->h)
#define bvalue(o) check_exp(ttisboolean(o), (o)->value.b)
#define thvalue(o) check_exp(ttisthread(o), &(o)->value.gc->th)
#define bufvalue(o) check_exp(ttisbuffer(o), &(o)->value.gc->buf)
#define upvalue(o) check_exp(ttisupval(o), &(o)->value.gc->uv)
#define classvalue(o) check_exp(ttisclass(o), &(o)->value.gc->lclass)
#define objectvalue(o) check_exp(ttisobject(o), &(o)->value.gc->lobject)

inline bool luai_sametype(const TValue* a, const TValue* b)
{
    return int(a->tt) == int(b->tt);
}

#define l_isfalse(o) (uint32_t((o)->tt.bits - LUA_NANTAG_BASE) <= 1u)

#define ttisfastuserdata(o) (uint32_t((o)->tt.bits - LUA_NANTAG_FAST_UDATA_BASE) < LUA_NANTAG_FAST_UDATA_COUNT)
#define ttisimmudata(o) ((o)->tt.bits == LUA_NANTAG_UDATA_EXTRA || ttisfastuserdata(o))
#define udataextratag(o) check_exp(ttisimmudata(o), int(uint8_t((o)->extra)))
#define udataextracaps(o) check_exp(ttisimmudata(o), uint8_t(uint32_t((o)->extra) >> 8))
#define udataextralen(o) check_exp(ttisimmudata(o), uint32_t((o)->extra) >> 16)
#define userdatatag(o) (ttisimmudata(o) ? udataextratag(o) : int(uvalue(o)->tag))

#define ttisfastlud(o) (uint32_t((o)->tt.bits - LUA_NANTAG_FAST_LUD_BASE) < LUA_NANTAG_FAST_LUD_COUNT)
#define fastludtag(o) check_exp(ttisfastlud(o), int((o)->tt.bits & (LUA_NANTAG_FAST_LUD_COUNT - 1u)))

#define ttisfastobject(o) ((o)->tt.bits >= LUA_NANTAG_FAST_OBJECT_BASE)
#define fastobjectslot(o) check_exp(ttisfastobject(o), int((o)->tt.bits & (LUA_NANTAG_FAST_OBJECT_COUNT - 1u)))

inline int luai_lightuserdatatag(const TValue* o)
{
    LUAU_ASSERT(ttislightuserdata(o));
    return ttisfastlud(o) ? fastludtag(o) : o->extra;
}
inline int luai_lightuserdatatag(const TKey* k);
#define lightuserdatatag(o) luai_lightuserdatatag(o)

inline uint64_t luai_ludlo64(const TValue* o)
{
    uint64_t lo;
    memcpy(&lo, &o->value, sizeof(lo));
    return lo;
}

inline bool luai_needslud96sidecar(const TValue* o)
{
    return ttisfastlud(o) && (o->extra != 0 || (sizeof(void*) < sizeof(uint64_t) && (luai_ludlo64(o) >> 32) != 0));
}

// Internal tags used by the VM
#define LU_TAG_ITERATOR LUA_LUTAG_LIMIT

/*
** for internal debug only
*/
inline bool luai_checktagmatch(const TValue* obj);
inline bool luai_checktagmatch(const TKey* k);

#define checkconsistency(obj) LUAU_ASSERT(!iscollectable(obj) || luai_checktagmatch(obj))

#define checkliveness(g, obj) LUAU_ASSERT(!iscollectable(obj) || (luai_checktagmatch(obj) && !isdead(g, luai_gcvalue(obj))))

// Macros to set values
#define setnilvalue(obj) ((obj)->tt = LUA_TNIL)

#define setnvalue(obj, x) \
    { \
        TValue* i_o = (obj); \
        i_o->value.n = (x); \
        i_o->tt = LUA_TNUMBER; \
    }

#if LUA_VECTOR_DOUBLE == 1
#define setvvalue(L, obj, x, y, z, w) luaV_setstackvec((L), (obj), double(x), double(y), double(z), condvector4(double(w), 0.0))
#elif LUA_VECTOR_SIZE == 4
LUAI_FUNC void luaO_setnanveccanon(TValue* dest, float x, float y, float z);
inline void luai_setnanvec(TValue* dest, float x, float y, float z, float w)
{
    float lanes[4] = {x, y, z, w};
    uint32_t wbits;
    memcpy(&wbits, &lanes[3], sizeof(wbits));
    if (LUAU_LIKELY(wbits < LUA_NANTAG_BASE))
        memcpy(dest, lanes, sizeof(lanes));
    else
        luaO_setnanveccanon(dest, x, y, z);
}
#define setvvalue(L, obj, x, y, z, w) ((void)(L), luai_setnanvec((obj), float(x), float(y), float(z), float(w)))
#else
// 3-wide inline float vector: lane 3 is always +0.0f (< LUA_NANTAG_BASE), never exposed to Lua.
inline void luai_setnanvec3(TValue* dest, float x, float y, float z)
{
    float lanes[4] = {x, y, z, 0.0f};
    memcpy(dest, lanes, sizeof(lanes));
}
#define setvvalue(L, obj, x, y, z, w) ((void)(L), luai_setnanvec3((obj), float(x), float(y), float(z)))
#endif

#define setpvalue(obj, x, tag) \
    { \
        TValue* i_o = (obj); \
        int i_tag = (tag); \
        if (sizeof(void*) < sizeof(uint64_t)) \
            i_o->value.n = 0; \
        i_o->value.p = (x); \
        if (unsigned(i_tag) < LUA_NANTAG_FAST_LUD_COUNT) \
        { \
            i_o->extra = 0; \
            i_o->tt.bits = LUA_NANTAG_FAST_LUD_BASE | uint32_t(i_tag); \
        } \
        else \
        { \
            i_o->extra = i_tag; \
            i_o->tt.bits = LUA_NANTAG_LUD; \
        } \
    }

inline void luai_setvaluetype(TValue* obj, const void* data, size_t size, int tag)
{
    LUAU_ASSERT(size <= 12 && unsigned(tag) < LUA_NANTAG_FAST_LUD_COUNT);
    uint8_t buf[12] = {};
    if (size != 0)
        memcpy(buf, data, size);
    memcpy(&obj->value, buf, 8);
    memcpy(&obj->extra, buf + 8, 4);
    obj->tt.bits = LUA_NANTAG_FAST_LUD_BASE | uint32_t(tag);
}

#define setbvalue(obj, x) \
    { \
        TValue* i_o = (obj); \
        int i_b = (x) ? 1 : 0; \
        i_o->value.b = i_b; \
        i_o->tt.bits = LUA_NANTAG_FALSE | (i_b ? LUA_NANTAG_SUB_BIT : 0u); \
    }

#define setsvalue(L, obj, x) \
    { \
        TValue* i_o = (obj); \
        i_o->value.gc = cast_to(GCObject*, (x)); \
        i_o->tt = LUA_TSTRING; \
        checkliveness(L->global, i_o); \
    }

struct Udata;
inline void luai_setuvalue(lua_State* L, TValue* obj, Udata* u);

#define setuvalue(L, obj, x) \
    { \
        TValue* i_o = (obj); \
        Udata* i_u = (x); \
        luai_setuvalue(L, i_o, i_u); \
        checkliveness(L->global, i_o); \
    }

#define setfhvalue(L, obj, owner, subid, kind) \
    { \
        TValue* i_o = (obj); \
        GCObject* i_gc = (owner); \
        LUAU_ASSERT(i_gc != NULL && unsigned(kind) < LUA_NANTAG_FATHANDLE_COUNT); \
        i_o->value.gc = i_gc; \
        i_o->extra = int(uint32_t(subid)); \
        i_o->tt.bits = LUA_NANTAG_FATHANDLE_BASE | uint32_t(kind); \
        checkliveness(L->global, i_o); \
    }

#define setthvalue(L, obj, x) \
    { \
        TValue* i_o = (obj); \
        i_o->value.gc = cast_to(GCObject*, (x)); \
        i_o->tt = LUA_TTHREAD; \
        checkliveness(L->global, i_o); \
    }

#define setbufvalue(L, obj, x) \
    { \
        TValue* i_o = (obj); \
        i_o->value.gc = cast_to(GCObject*, (x)); \
        i_o->tt = LUA_TBUFFER; \
        checkliveness(L->global, i_o); \
    }

struct Closure;
inline uint32_t luai_closurenantag(const Closure* cl);

#define setclvalue(L, obj, x) \
    { \
        TValue* i_o = (obj); \
        Closure* i_cl = (x); \
        i_o->value.gc = cast_to(GCObject*, i_cl); \
        i_o->tt.bits = luai_closurenantag(i_cl); \
        checkliveness(L->global, i_o); \
    }

#define sethvalue(L, obj, x) \
    { \
        TValue* i_o = (obj); \
        i_o->value.gc = cast_to(GCObject*, (x)); \
        i_o->tt = LUA_TTABLE; \
        checkliveness(L->global, i_o); \
    }

#define setptvalue(L, obj, x) \
    { \
        TValue* i_o = (obj); \
        i_o->value.gc = cast_to(GCObject*, (x)); \
        i_o->tt = LUA_TPROTO; \
        checkliveness(L->global, i_o); \
    }

#define setupvalue(L, obj, x) \
    { \
        TValue* i_o = (obj); \
        i_o->value.gc = cast_to(GCObject*, (x)); \
        i_o->tt = LUA_TUPVAL; \
        checkliveness(L->global, i_o); \
    }

#if LUA_VECTOR_DOUBLE == 1
#define setobj(L, obj1, obj2) \
    { \
        const TValue* o2 = (obj2); \
        TValue* o1 = (obj1); \
        LUAU_ASSERT(!ttisvector(o2)); \
        *o1 = *o2; \
        checkliveness((L)->global, o1); \
    }

// Transfer a TValue within the same LuaTable (retaining its TableLanes pointer without copying lanes).
#define setobj_sametable(L, obj1, obj2) \
    { \
        const TValue* o2 = (obj2); \
        TValue* o1 = (obj1); \
        *o1 = *o2; \
        checkliveness((L)->global, o1); \
    }
#else
#define setobj(L, obj1, obj2) \
    { \
        const TValue* o2 = (obj2); \
        TValue* o1 = (obj1); \
        *o1 = *o2; \
        checkliveness((L)->global, o1); \
    }

#define setobj_sametable(L, obj1, obj2) setobj(L, obj1, obj2)
#endif

#define setclassvalue(L, obj, x) \
    { \
        TValue* i_o = (obj); \
        i_o->value.gc = cast_to(GCObject*, (x)); \
        i_o->tt = LUA_TCLASS; \
        checkliveness(L->global, i_o); \
    }


struct LuauObject;
inline uint32_t luai_objectnantag(const LuauObject* o);

#define setobjectvalue(L, obj, x) \
    { \
        TValue* i_o = (obj); \
        LuauObject* i_obj = (x); \
        i_o->value.gc = cast_to(GCObject*, i_obj); \
        i_o->tt.bits = luai_objectnantag(i_obj); \
        checkliveness(L->global, i_o); \
    }

/*
** different types of sets, according to destination
*/

#if LUA_VECTOR_DOUBLE == 1
// Stack-allocated temporary TValue with inline owner-local double lanes
struct TValueTemp
{
    TValue tv;
    DoubleVectorLanes lanes;
};

#define setobj2temp(L, tmp, obj2) \
    do \
    { \
        TValueTemp* i_tmp = (tmp); \
        const TValue* o2 = (obj2); \
        if (LUAU_UNLIKELY(ttisvector(o2))) \
        { \
            memcpy(i_tmp->lanes.v, o2->value.vptr, sizeof(DoubleVectorLanes)); \
            i_tmp->tv.value.vptr = i_tmp->lanes.v; \
            i_tmp->tv.tt.bits = LUA_NANTAG_DOUBLE_VEC; \
        } \
        else \
        { \
            i_tmp->tv = *o2; \
        } \
        checkliveness((L)->global, &i_tmp->tv); \
    } while (0)

LUAU_FORCEINLINE bool luau_try_overwrite_vec(TValue* dst, const TValue* src)
{
    LUAU_ASSERT(ttisvector(src));
#ifdef LUAU_ASSERTENABLED
    (void)dst;
    (void)src;
    return false;
#else
    if (LUAU_LIKELY(ttisvector(dst)))
    {
        double* d = dst->value.vptr;
        const double* s = src->value.vptr;
        if (d != s)
            memcpy(d, s, sizeof(DoubleVectorLanes));
        return true;
    }
    return false;
#endif
}

// to stack
#define setobj2s(L, obj1, obj2) \
    do \
    { \
        const TValue* o2 = (obj2); \
        TValue* o1 = (obj1); \
        LUAU_ASSERT(o1 >= (L)->stack && o1 < (L)->stack + (L)->stacksize); \
        if (LUAU_UNLIKELY(ttisvector(o2))) \
        { \
            if (!luau_try_overwrite_vec(o1, o2)) \
                luaV_copyvec2stack((L), o1, o2); \
        } \
        else \
            *o1 = *o2; \
        checkliveness((L)->global, o1); \
    } while (0)

// to stack when source is known non-vector (e.g. hoisted L->stacklanes == nullptr loops)
#define setobj2s_novec(L, obj1, obj2) \
    do \
    { \
        const TValue* o2 = (obj2); \
        TValue* o1 = (obj1); \
        LUAU_ASSERT(o1 >= (L)->stack && o1 < (L)->stack + (L)->stacksize); \
        LUAU_ASSERT(!ttisvector(o2)); \
        *o1 = *o2; \
        checkliveness((L)->global, o1); \
    } while (0)

// cross-thread stack copy where OOM throws on errl
#define setobj2stack_err(errl, dstl, obj1, obj2) \
    do \
    { \
        const TValue* o2 = (obj2); \
        TValue* o1 = (obj1); \
        LUAU_ASSERT(o1 >= (dstl)->stack && o1 < (dstl)->stack + (dstl)->stacksize); \
        if (LUAU_UNLIKELY(ttisvector(o2))) \
        { \
            if (!luau_try_overwrite_vec(o1, o2)) \
                luaV_copyvec2stack_err((errl), (dstl), o1, o2); \
        } \
        else \
            *o1 = *o2; \
        checkliveness((dstl)->global, o1); \
    } while (0)

// to table (array or node slot)
#define setobj2table(L, t, obj1, obj2) \
    do \
    { \
        const TValue* o2 = (obj2); \
        TValue* o1 = (obj1); \
        if (LUAU_UNLIKELY(ttisvector(o2))) \
        { \
            if (!luau_try_overwrite_vec(o1, o2)) \
                luaV_copyvec2table((L), (t), o1, o2); \
        } \
        else \
            *o1 = *o2; \
        checkliveness((L)->global, o1); \
    } while (0)

// to known table array slot
#define setobj2tablearr(L, t, idx, obj2) \
    do \
    { \
        const TValue* o2 = (obj2); \
        int i_idx = (idx); \
        LuaTable* i_t = (t); \
        if (LUAU_UNLIKELY(ttisvector(o2))) \
        { \
            if (!luau_try_overwrite_vec(&i_t->array[i_idx], o2)) \
                luaV_copyvec2tablearr((L), i_t, i_idx, o2); \
        } \
        else \
            i_t->array[i_idx] = *o2; \
        checkliveness((L)->global, &i_t->array[i_idx]); \
    } while (0)

// to known table hash node value slot
#define setobj2tablenode(L, t, obj1, obj2) \
    do \
    { \
        const TValue* o2 = (obj2); \
        TValue* o1 = (obj1); \
        if (LUAU_UNLIKELY(ttisvector(o2))) \
        { \
            if (!luau_try_overwrite_vec(o1, o2)) \
                luaV_copyvec2tablenode((L), (t), o1, o2); \
        } \
        else \
            *o1 = *o2; \
        checkliveness((L)->global, o1); \
    } while (0)

// to upvalue (open or closed)
#define setobj2upval(L, uv, obj2) \
    do \
    { \
        const TValue* o2 = (obj2); \
        UpVal* i_uv = (uv); \
        if (LUAU_UNLIKELY(ttisvector(o2))) \
            luaV_copyvec2upval((L), i_uv, o2); \
        else \
            *i_uv->v = *o2; \
        checkliveness((L)->global, i_uv->v); \
    } while (0)

// to closure upref/upval slot
#define setobj2closure(L, cl, obj1, obj2) \
    do \
    { \
        const TValue* o2 = (obj2); \
        TValue* o1 = (obj1); \
        if (LUAU_UNLIKELY(ttisvector(o2))) \
            luaV_copyvec2closure((L), (cl), o1, o2); \
        else \
            *o1 = *o2; \
        checkliveness((L)->global, o1); \
    } while (0)

// to proto constant slot
#define setobj2proto(L, p, idx, obj2) \
    do \
    { \
        const TValue* o2 = (obj2); \
        Proto* i_p = (p); \
        int i_idx = (idx); \
        if (LUAU_UNLIKELY(ttisvector(o2))) \
            luaV_copyvec2proto((L), i_p, i_idx, o2); \
        else \
            i_p->k[i_idx] = *o2; \
        checkliveness((L)->global, &i_p->k[i_idx]); \
    } while (0)

// to class static member slot
#define setobj2class(L, cls, obj1, obj2) \
    do \
    { \
        const TValue* o2 = (obj2); \
        TValue* o1 = (obj1); \
        if (LUAU_UNLIKELY(ttisvector(o2))) \
            luaV_copyvec2class((L), (cls), o1, o2); \
        else \
            *o1 = *o2; \
        checkliveness((L)->global, o1); \
    } while (0)

// to class instance member slot
#define setobj2object(L, obj, obj1, obj2) \
    do \
    { \
        const TValue* o2 = (obj2); \
        TValue* o1 = (obj1); \
        if (LUAU_UNLIKELY(ttisvector(o2))) \
            luaV_copyvec2object((L), (obj), o1, o2); \
        else \
            *o1 = *o2; \
        checkliveness((L)->global, o1); \
    } while (0)
#else
struct TValueTemp
{
    TValue tv;
};

#define setobj2temp(L, tmp, obj2) \
    do \
    { \
        setobj((L), &(tmp)->tv, (obj2)); \
    } while (0)
#define setobj2s(L, obj1, obj2) \
    do \
    { \
        setobj((L), (obj1), (obj2)); \
    } while (0)
#define setobj2s_novec(L, obj1, obj2) \
    do \
    { \
        setobj((L), (obj1), (obj2)); \
    } while (0)
#define setobj2stack_err(errl, dstl, obj1, obj2) \
    do \
    { \
        (void)(errl); \
        setobj((dstl), (obj1), (obj2)); \
    } while (0)
#define setobj2table(L, t, obj1, obj2) \
    do \
    { \
        (void)(t); \
        setobj((L), (obj1), (obj2)); \
    } while (0)
#define setobj2tablearr(L, t, idx, obj2) \
    do \
    { \
        setobj((L), &(t)->array[(idx)], (obj2)); \
    } while (0)
#define setobj2tablenode(L, t, obj1, obj2) \
    do \
    { \
        (void)(t); \
        setobj((L), (obj1), (obj2)); \
    } while (0)
#define setobj2upval(L, uv, obj2) \
    do \
    { \
        setobj((L), (uv)->v, (obj2)); \
    } while (0)
#define setobj2closure(L, cl, obj1, obj2) \
    do \
    { \
        (void)(cl); \
        setobj((L), (obj1), (obj2)); \
    } while (0)
#define setobj2proto(L, p, idx, obj2) \
    do \
    { \
        setobj((L), &(p)->k[(idx)], (obj2)); \
    } while (0)
#define setobj2class(L, cls, obj1, obj2) \
    do \
    { \
        (void)(cls); \
        setobj((L), (obj1), (obj2)); \
    } while (0)
#define setobj2object(L, obj, obj1, obj2) \
    do \
    { \
        (void)(obj); \
        setobj((L), (obj1), (obj2)); \
    } while (0)
#endif

#define setttype(obj, tt) (ttype(obj) = (tt))

#define iscollectable(o) luai_iscollectable(o)

// wrapper for returning userdata properties directly
struct DirectFieldResult
{
    lua_State* L;
    TValue* slot;
};

typedef TValue* StkId; // index to stack elements

/*
** String headers for string table
*/
typedef struct TString
{
    CommonHeader;
    // 1 byte padding

    int16_t atom;

    // 2 byte padding

    TString* next; // next string in the hash table bucket

    unsigned int hash;
    unsigned int len;

    char data[1]; // string data is allocated right after the header
} TString;

#define getstr(ts) (ts)->data
#define svalue(o) getstr(tsvalue(o))

typedef struct Udata
{
    CommonHeader;

    uint8_t tag;

    int len;

    struct LuaTable* metatable;

    // userdata is allocated right after the header
    // while the alignment is only 8 here, for sizes starting at 16 bytes, 16 byte alignment is provided
    alignas(8) char data[1];
} Udata;

// Udata-only metadata bit stored in the upper unused bits of Udata::marked
// (GC only uses bits 0..3: WHITE0BIT, WHITE1BIT, BLACKBIT, FIXEDBIT).
#define UDATA_IMMUTABLE_BIT 4
#define UDATA_IMMUTABLE_MASK (1u << UDATA_IMMUTABLE_BIT)

typedef struct LuauBuffer
{
    CommonHeader;

    unsigned int len;

    alignas(8) char data[1];
} Buffer;

enum FeedbackVectorSlotKind
{
    CALL_TARGET,
    CONSTRUCT,
};

enum LuauClassConstructMatch
{
    LCM_MISMATCH,
    LCM_MATCH,
    LCM_MATCH_ZEROED,
};

struct FeedbackVectorSlot
{
    FeedbackVectorSlotKind kind;

    union
    {
        struct
        {
            uint32_t pc;
            uint32_t proto;
            uint32_t hits;
        } call_target;

        struct
        {
            uint32_t shape;
            uint32_t classid;
            LuauClassConstructMatch match;
        } construct;
    };
};

enum ProtoExecFlag
{
    PEF_EXECLOCKED = 1 << 0,  // function will no longer be examined by custom execution
    PEF_DEBUGLOCKED = 1 << 1, // bytecode can have breakpoints in it
};

/*
** Function Prototypes
*/
// clang-format off
typedef struct Proto
{
    CommonHeader;

    uint8_t nups; // number of upvalues
    uint8_t numparams;
    uint8_t is_vararg;
    uint8_t maxstacksize;
    uint8_t flags;

    TValue* k;              // constants used by the function
    Instruction* code;      // function bytecode
    struct Proto** p;       // functions defined inside the function
    const Instruction* codeentry;

    void* execdata;
    uintptr_t exectarget;

    uint32_t execcount;
    uint8_t execflags;

    uint8_t* lineinfo;      // for each instruction, line number as a delta from baseline
    int* abslineinfo;       // baseline line info, one entry for each 1<<linegaplog2 instructions; allocated after lineinfo
    struct LocVar* locvars; // information about local variables
    TString** upvalues;     // upvalue names
    TString* source;

    TString* debugname;
    uint8_t* debuginsn; // a copy of code[] array with just opcodes

    uint8_t* typeinfo;

    void* userdata;

    GCObject* gclist;

    int sizecode;
    int sizep;
    int sizelocvars;
    int sizeupvalues;
    int sizek;
    int sizelineinfo;
    int linegaplog2;
    int linedefined;
    int bytecodeid;
    int sizetypeinfo;

    FeedbackVectorSlot* feedbackvec;
    uint32_t feedbackvecsize;
    uint32_t funid;
    Proto* optimized;
    Proto* deoptimized;
    uint64_t cost;

    // Set while the proto is a lazy-load stub (luau_loadlazy)
    struct LuauLazyChunk* lazychunk;

#if LUA_VECTOR_DOUBLE == 1
    struct DoubleVectorLanes* klanes; // lazily allocated (NULL if no double vector constants); length == sizek
#endif
} Proto;
// clang-format on

static const uint32_t userdataTypeLimit = LBC_TYPE_TAGGED_USERDATA_END - LBC_TYPE_TAGGED_USERDATA_BASE;

// The bytecode of a luau_loadlazy chunk, shared by all of its stubs
typedef struct LuauLazyChunk
{
    const char* data;
    size_t size;
    void* owner;
    void (*release)(void* owner);

    uint32_t refs; // the load, every stub and every build in progress

    struct LuaTable* envt;
    struct LuaTable* importenv;

    uint8_t memcat;
    uint8_t version;
    uint8_t typesversion;
    uint8_t userdataRemapping[userdataTypeLimit];

    uint32_t* stringOffsets; // offset of each string's length
    uint32_t stringCount;
    uint32_t* protoOffsets; // offset of each function's maxstacksize byte
    uint32_t protoCount;
} LuauLazyChunk;

typedef struct LocVar
{
    TString* varname;
    int startpc; // first point where variable is active
    int endpc;   // first point where variable is dead
    uint8_t reg; // register slot, relative to base, where variable is stored
} LocVar;

/*
** Upvalues
*/

typedef struct UpVal
{
    CommonHeader;
    uint8_t markedopen; // set if reachable from an alive thread (only valid during atomic)

#if LUA_VECTOR_DOUBLE == 1
    uint32_t laneslot; // slot index in u.closed.lanechunk when closed and (marked & MARK_UPVAL_LANE)
#endif

    TValue* v; // points to stack or to its own value
    union
    {
#if LUA_VECTOR_DOUBLE == 1
        struct
        {
            TValue value; // the value (when closed)
            struct UpValLaneChunk* lanechunk;
        } closed;
#else
        TValue value; // the value (when closed)
#endif
        struct
        {
            // global double linked list (when open)
            struct UpVal* prev;
            struct UpVal* next;

            // thread linked list (when open)
            struct UpVal* threadnext;
        } open = {};
    } u;
} UpVal;

#if LUA_VECTOR_DOUBLE == 1
static_assert(sizeof(void*) != 8 || sizeof(UpVal) == 40, "UpVal must remain 40 bytes on 64-bit");
#define upvalvalue(up) (&(up)->u.closed.value)
#else
#define upvalvalue(up) (&(up)->u.value)
#endif

#define upisopen(up) ((up)->v != upvalvalue(up))

/*
** Closures
*/

typedef struct Closure
{
    CommonHeader;

    uint8_t isC;
    uint8_t nupvalues;
    uint8_t stacksize;
    uint8_t preload;

    GCObject* gclist;
    struct LuaTable* env;

    union
    {
        struct
        {
            lua_CFunction f;
            lua_Continuation cont;
            TString* debugname;
            TValue upvals[1];
        } c;

        struct
        {
            struct Proto* p;
            TValue uprefs[1];
        } l;
    };
} Closure;

inline uint32_t luai_closurenantag(const Closure* cl)
{
    return LUA_NANTAG_LCLOSURE | (cl->isC ? LUA_NANTAG_SUB_BIT : 0u);
}

#define iscfunction(o) ((o)->tt.bits == LUA_NANTAG_CCLOSURE)
#define isLfunction(o) ((o)->tt.bits == LUA_NANTAG_LCLOSURE)

/*
** Tables
*/

typedef struct TKey
{
    ::Value value;
    int extra;
    unsigned tt : 4;
    int next : 28; // for chaining
} TKey;

typedef struct LuaNode
{
    TValue val;
    TKey key;
} LuaNode;

static_assert(sizeof(TKey) == 16 && sizeof(LuaNode) == 32, "TKey must remain 16 bytes and LuaNode must remain 32 bytes");

inline bool luai_iscollectable(const TKey* k)
{
    return k->tt >= LUA_TSTRING;
}

// Sidecar-backed 96-bit fast lightuserdata keys set bit 31 of TKey::extra (normal LUD tags are 0..128 >= 0).
// Sidecar-backed GC-rooted fat handle keys set bit 31 of TKey::extra on LUA_TUSERDATA keys (normal Udata keys have extra == 0).
#define LUA_TKEY_LUD96_BIT 0x80000000u
#define LUA_TKEY_FATHANDLE_BIT 0x80000000u
#define issidecarludkey(k) (ttislightuserdata(k) && (k)->extra < 0)
#define issidecarfathandlekey(k) (ttisuserdata(k) && (k)->extra < 0)

inline GCObject* luai_gcvalue(const TKey* k)
{
    return LUAU_UNLIKELY(issidecarfathandlekey(k)) ? static_cast<const TValue*>(k->value.p)->value.gc : k->value.gc;
}

inline bool issidecarkey(const TKey* k)
{
    return k->tt == LUA_TVECTOR || issidecarludkey(k) || issidecarfathandlekey(k);
}

inline int luai_lightuserdatatag(const TKey* k)
{
    LUAU_ASSERT(ttislightuserdata(k));
    return k->extra < 0 ? int(uint32_t(k->extra) & (LUA_NANTAG_FAST_LUD_COUNT - 1u)) : k->extra;
}

struct LuauVectorKeySlot
{
#if LUA_VECTOR_DOUBLE == 1
    alignas(TValue) double v[4];
#else
    alignas(TValue) float v[4];
#endif
};
#if LUA_VECTOR_DOUBLE == 1
static_assert(sizeof(LuauVectorKeySlot) == 32 && sizeof(LuauVectorKeySlot) >= sizeof(TValue), "Double LuauVectorKeySlot must be 32 bytes");
#else
static_assert(sizeof(LuauVectorKeySlot) == sizeof(TValue) && sizeof(LuauVectorKeySlot) == 16, "LuauVectorKeySlot must be 16 bytes");
#endif

// Table-only metadata bit stored in the upper unused bits of LuaTable::marked
// (GC only uses bits 0..3: WHITE0BIT, WHITE1BIT, BLACKBIT, FIXEDBIT).
// Used lazily when a table holds vector keys, 96-bit fast lightuserdata keys (extra != 0), or fat handle keys.
#define VECKEYSIDECARBIT 4
#define VECKEYSIDECARMASK (1u << VECKEYSIDECARBIT)

inline LuauVectorKeySlot* luai_veckeysidecar(LuaNode* node, size_t count)
{
    return reinterpret_cast<LuauVectorKeySlot*>(node + count);
}
inline const LuauVectorKeySlot* luai_veckeysidecar(const LuaNode* node, size_t count)
{
    return reinterpret_cast<const LuauVectorKeySlot*>(node + count);
}

#if LUA_VECTOR_DOUBLE == 0
inline float* luai_vectorptr(TValue* o)
{
    return reinterpret_cast<float*>(o);
}
inline const float* luai_vectorptr(const TValue* o)
{
    return reinterpret_cast<const float*>(o);
}
inline const float* luai_vectorptr(const TKey* k)
{
    return static_cast<const float*>(k->value.p);
}
#else
inline double* luai_vectorptr(TValue* o)
{
    return o->value.vptr;
}
inline const double* luai_vectorptr(const TValue* o)
{
    return o->value.vptr;
}
inline const double* luai_vectorptr(const TKey* k)
{
    return static_cast<const double*>(k->value.p);
}
#endif

inline size_t luai_nodestoragebytes(size_t count, bool sidecar = false)
{
    return count * (sizeof(LuaNode) + (sidecar ? sizeof(LuauVectorKeySlot) : 0));
}

// copy a value into a key
// Vector keys, 96-bit fast lightuserdata keys (hi != 0), and fat handle keys live in the table's lazy key sidecar,
// keeping sizeof(TKey) == 16 and sizeof(LuaNode) == 32; those insertions are handled directly in ltable.cpp.
#define setnodekey(L, node, obj) \
    { \
        LuaNode* n_ = (node); \
        const TValue* i_o = (obj); \
        LUAU_ASSERT(!ttisvector(i_o)); \
        LUAU_ASSERT(!luai_needslud96sidecar(i_o)); \
        LUAU_ASSERT(!ttisfathandle(i_o)); \
        n_->key.value = i_o->value; \
        n_->key.extra = ttislightuserdata(i_o) ? lightuserdatatag(i_o) : 0; \
        n_->key.tt = unsigned(int(i_o->tt)); \
        checkliveness(L->global, i_o); \
    }

#define LUA_TKEY_SPECIAL_MASK \
    ((1u << LUA_TBOOLEAN) | (1u << LUA_TLIGHTUSERDATA) | (1u << LUA_TVECTOR) | (1u << LUA_TFUNCTION) | (1u << LUA_TUSERDATA) | (1u << LUA_TOBJECT))

LUAI_DATA const uint32_t luaO_keytt_fast_nantag[16];
LUAI_FUNC void luaO_getspecialnodekey(lua_State* L, TValue* out, const LuaNode* node);

// copy a value from a key (never allocates: sidecar-backed keys live in the table sidecar)
#define getnodekey(L, obj, node) \
    { \
        TValue* i_o = (obj); \
        const LuaNode* n_ = (node); \
        uint32_t i_bits = luaO_keytt_fast_nantag[n_->key.tt]; \
        if (LUAU_LIKELY(i_bits != 0)) \
        { \
            i_o->value = n_->key.value; \
            i_o->tt.bits = i_bits; \
        } \
        else \
        { \
            luaO_getspecialnodekey(L, i_o, n_); \
        } \
        checkliveness(L->global, i_o); \
    }

// clang-format off
typedef struct LuaTable
{
    CommonHeader;

    uint8_t tmcache;    // 1<<p means tagmethod(p) is not present
    uint8_t readonly;   // bit 0 - prohibit writes to table, bit 1 - array contains a metamethod cache
    uint8_t safeenv;    // environment doesn't share globals with other scripts
    uint8_t lsizenode;  // log2 of size of `node' array
    uint8_t nodemask8;  // (1<<lsizenode)-1, truncated to 8 bits

    int sizearray; // size of `array' array
    union
    {
        int lastfree;  // any free position is before this position
        int aboundary; // negated 'boundary' of `array' array; iff aboundary < 0
    };

    struct LuaTable* metatable;
    TValue* array;  // array part
    LuaNode* node;
    GCObject* gclist;
} LuaTable;
// clang-format on

inline bool luai_hasveckeysidecar(const LuaTable* t)
{
    return (t->marked & VECKEYSIDECARMASK) != 0;
}

inline void luai_setveckeysidecar(LuaTable* t, bool owned)
{
    t->marked = uint8_t((t->marked & ~VECKEYSIDECARMASK) | (owned ? VECKEYSIDECARMASK : 0));
}

#if LUA_VECTOR_DOUBLE == 1
static_assert(
    sizeof(DenseVecArrayHeader) == 32 && sizeof(DenseVecArrayHeader) == sizeof(DoubleVectorLanes),
    "DenseVecArrayHeader must be 32 bytes to align trailing DoubleVectorLanes slots"
);

inline size_t luai_densevecarraybytes(int capacity)
{
    return sizeof(DenseVecArrayHeader) + size_t(capacity) * sizeof(DoubleVectorLanes);
}

LUAU_FORCEINLINE bool luai_isuntypedarray(const LuaTable* t)
{
    return (t->marked & MARK_VEC_UNTYPED_ARRAY) != 0;
}

LUAU_FORCEINLINE bool luai_isdensevecarray(const LuaTable* t)
{
    return (t->marked & MARK_VEC_DENSE_ARRAY) != 0;
}

LUAU_FORCEINLINE bool luai_hasdensevecstate(const LuaTable* t)
{
    return (t->marked & MARK_VEC_ARRAY_STATE) != 0;
}

LUAU_FORCEINLINE DenseVecArrayHeader* luai_densevechdr(const LuaTable* t)
{
    return reinterpret_cast<DenseVecArrayHeader*>(t->array);
}

LUAU_FORCEINLINE DoubleVectorLanes* luai_denseveclanes(const LuaTable* t)
{
    return reinterpret_cast<DoubleVectorLanes*>(luai_densevechdr(t) + 1);
}

LUAU_FORCEINLINE int luai_denseveccap(const LuaTable* t)
{
    return luai_densevechdr(t)->capacity;
}

LUAU_FORCEINLINE bool luai_isdenseholeval(const double* v)
{
    uint64_t bits;
    memcpy(&bits, v, sizeof(bits));
    return bits == DENSE_DOUBLE_HOLE_BITS;
}

LUAU_FORCEINLINE bool luai_isdensehole(const DoubleVectorLanes* slot)
{
    return luai_isdenseholeval(slot->v);
}

LUAU_FORCEINLINE void luai_setdensehole(DoubleVectorLanes* slot)
{
    uint64_t bits = DENSE_DOUBLE_HOLE_BITS;
    memcpy(slot->v, &bits, sizeof(bits));
}
#endif

typedef struct LuauClass
{
    CommonHeader;

    GCObject* gclist;

    TString* name;

    // Used to match feedback vector construction slots
    uint32_t id;

    // The superclass of this class. NULL if this class doesn't inherit.
    LuauClass* super;

    // Mapping from offset to static members (only methods for now). Private members at the end.
    TValue* staticmembers;
    // We store a pointer to the private static members separately as an optimization to avoid computing an overall offset into static members.
    TValue* privatestaticmembers;

    // Mapping from public member name to offset.
    // For static members, subtracting numberofinstancemembers from the offset gives the actual index into staticmembers.
    LuaTable* memberstooffset;

    // Mapping from offset to member name. Instance member offsets are stored before static member offsets. Offsets corresponding to private
    // fields are NULL, and there are no entries for private static members.
    TString** offsettomember;

    // Metatable for this *class object*. At time of writing this only contains __call
    LuaTable* metatable;

    // Metatable for instances of this class. NULL until the first metamethod
    // is added via luaR_addclassmember.
    LuaTable* instancemetatable;

    // Number of public and private instance members that we expect instances of this class object to have.
    uint32_t numberofinstancemembers;

    // Total number of members that we expect this class object to have between instance and static members.
    //
    // We store this number as an optimization. It's pretty rare that we need
    // to reference the specific number of static members, but it's very common
    // to reference the total number of members (for validating hot paths in
    // the interpreter) and the number of instance members (branching on
    // instance or static members, creating class instances).
    uint32_t numberofmembers;

    uint32_t numberofprivatefields;
    // If this class inherits, its ancestors' private fields come before this class's, so we track where its own private fields start.
    uint32_t ownprivatefieldsstart;

    uint8_t numberofprivatestaticmembers;

    // Can this class be extended?
    bool isopen;

    // True if this class or any of its ancestors defines an __init method.
    // If a class's ancestors define an __init method, it must itself also define an __init method.
    // We cannot determine this statically, so we track it here to error at runtime if the invariant is violated.
    // The default constructor errors if this is true, which works because the default constructor is overridden if a class defines an __init method.
    bool hasuserinitinchain;

    // Monotonic fast NaNTag class slot (0..LUA_OBJECT_FAST_SLOTS-1), or -1 if using generic LUA_NANTAG_OBJECT.
    // Along with fasttag, fits in existing struct tail padding (zero size increase on 64-bit).
    int8_t fastslot;
    uint32_t fasttag;
} LuauClass;

typedef struct LuauObject
{
    CommonHeader;

    GCObject* gclist;

    // The class object that this value is an instance of.
    LuauClass* lclass;

    // The number of members that this instance contains. We need these in order to free ourselves if we get swept in the same GC cycle as our class
    // pointer.
    uint32_t numberofmembers;

    // The fields of this instance. Members are ordered according to inheritance chain, with base classes coming first. For each class, public members
    // come first, then privates.
    TValue* members;
} LuauObject;

inline uint32_t luai_objectnantag(const LuauObject* o)
{
    int8_t slot = o->lclass->fastslot;
    return slot >= 0 ? (LUA_NANTAG_FAST_OBJECT_BASE | uint32_t(slot)) : LUA_NANTAG_OBJECT;
}

/*
** `module' operation for hashing (size is always a power of 2)
*/
#define lmod(s, size) (check_exp((size & (size - 1)) == 0, (cast_to(int, (s) & ((size) - 1)))))

#define twoto(x) ((int)(1 << (x)))
#define sizenode(t) (twoto((t)->lsizenode))
#define hasmetacache(t) (((t)->readonly & 2) != 0)
#define getmetacache(t, event) ((t)->array - (1 + (event)))

#define luaO_nilobject (&luaO_nilobject_)

LUAI_DATA const TValue luaO_nilobject_;

#define ceillog2(x) (luaO_log2((x) - 1) + 1)

LUAI_FUNC int luaO_log2(unsigned int x);
LUAI_FUNC int luaO_rawequalObj(const TValue* t1, const TValue* t2);
LUAI_FUNC int luaO_rawequalKey(const TKey* t1, const TValue* t2);
LUAI_FUNC int luaO_str2d(const char* s, double* result);
LUAI_FUNC const char* luaO_pushvfstring(lua_State* L, const char* fmt, va_list argp);
LUAI_FUNC const char* luaO_pushfstring(lua_State* L, const char* fmt, ...);
LUAI_FUNC const char* luaO_chunkid(char* buf, size_t buflen, const char* source, size_t srclen);
