// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#pragma once

#include "lcommon.h"

#include <stddef.h>
#include <stdint.h>

struct lua_State;
struct global_State;
struct lua_TValue;
struct LuaNode;
struct LuaTable;
struct Closure;
struct UpVal;
struct Proto;
struct LuauClass;
struct LuauObject;
struct TValueTemp;

#if LUA_VECTOR_DOUBLE == 1

// GC-preserved high bits of CommonHeader::marked (GC only uses bits 0..3: WHITE0BIT, WHITE1BIT, BLACKBIT, FIXEDBIT).
// Bit 4 on LuaTable is already reserved by VECKEYSIDECARMASK (trailing contiguous vector/lud96/fathandle key sidecar).
// Zero struct bloat on LuaTable, Closure, LuauClass, LuauObject, and UpVal; scalar containers never set these.
#define MARK_VEC_TABLE_LANES (1u << 5)
#define MARK_VEC_UNTYPED_ARRAY (1u << 6)
#define MARK_VEC_DENSE_ARRAY (1u << 7)
#define MARK_VEC_ARRAY_STATE (MARK_VEC_UNTYPED_ARRAY | MARK_VEC_DENSE_ARRAY)

static const int DENSE_UNTYPED_MIN_SIZE = 16;
static const uint64_t DENSE_DOUBLE_HOLE_BITS = 0xfff8000000000001ULL;

struct DenseVecArrayHeader
{
    int capacity;
    int boundary;
    uint64_t pad[3];
};

// Closure / LuauClass / LuauObject owner-local lane presence bit.
#define MARK_OBJ_LANES (1u << 5)

// UpVal owner-local lane state bits (disjoint from GC bits 0..3):
//   MARK_UPVAL_LANE  : closed UpVal owns a slot in UpValLanePool (u.value.chunk / laneslot valid)
//   MARK_UV_RESERVED : open UpVal on a stacklanes-active thread has 1 reserved slot in UpValLanePool
#define MARK_UPVAL_LANE (1u << 4)
#define MARK_UV_RESERVED (1u << 5)

struct DoubleVectorLanes
{
    double v[4];
};

static_assert(
    sizeof(DoubleVectorLanes) == 32 && alignof(DoubleVectorLanes) <= 8,
    "DoubleVectorLanes must be 32-byte double[4] without over-aligning luaM_new_ slabs"
);

// 15 * 32 B slots + 24 B header = 504 B (fits Luau's 512 B small-page allocator size class).
enum
{
    UPVAL_LANE_CHUNK_SLOTS = 15
};

struct UpValLaneChunk
{
    UpValLaneChunk* prev;
    UpValLaneChunk* next;
    uint16_t usedcount;
    uint16_t capacity;
    uint32_t freehead;
    union Slot
    {
        DoubleVectorLanes lanes;
        uint32_t nextfree;
    } slots[UPVAL_LANE_CHUNK_SLOTS];
};

static_assert(sizeof(UpValLaneChunk) == 504, "UpValLaneChunk must fit inside 512-byte small-page size class");

// Infallible reservation-backed lane pool keeping sizeof(UpVal) == 40.
// Invariant at every safe point: freecount >= reserved, where reserved == count of live open UpVals with MARK_UV_RESERVED.
struct UpValLanePool
{
    UpValLaneChunk* nonfullchunks;
    uint32_t freecount;
    uint32_t reserved;
};

struct ObjLaneEntry
{
    const void* key;
    void* data;
};

struct ObjLaneMap
{
    ObjLaneEntry* entries;
    uint32_t capacity;
    uint32_t count;
    uint32_t tombstones;
};

// Chunked packed lane pool for LuaTable array and hash-node vector values (keys live in trailing VECKEYSIDECARMASK sidecar).
// Head chunk (tl->chunks) is bumped sequentially up to tl->bumpend without updating a per-chunk count; all older chunks are full.
enum
{
    TABLE_LANE_MAX_CHUNK_SLOTS = 64
};

struct TableLaneChunk
{
    TableLaneChunk* next;
    uint32_t capacity;
    uint32_t pad;
    uint64_t markbits;
    DoubleVectorLanes slots[1];
};

inline size_t tablelanechunkbytes(uint32_t capacity)
{
    return offsetof(TableLaneChunk, slots) + size_t(capacity) * sizeof(DoubleVectorLanes);
}

static_assert(
    offsetof(TableLaneChunk, slots) == 24 && sizeof(DoubleVectorLanes) == 32,
    "TableLaneChunk::slots must start cleanly before 32-byte DoubleVectorLanes slots"
);

// Bump-allocated chunked lane storage for LuaTable (CodeGen reads bumpcur at +0 and bumpend at +sizeof(void*)).
struct TableLanes
{
    DoubleVectorLanes* bumpcur;
    DoubleVectorLanes* bumpend;
    void* freelist;
    TableLaneChunk* chunks;
    uint32_t totalslots;
    uint32_t sweepthreshold;
    uint32_t chunkcount;
    uint16_t nextchunkslots;
};

static_assert(
    offsetof(TableLanes, bumpcur) == 0 && offsetof(TableLanes, bumpend) == sizeof(void*),
    "CodeGen requires TableLanes::bumpcur at offset 0 and bumpend after it"
);

// Standalone pool & map primitives
LUAI_FUNC bool luaV_upvallanepoolreserve(lua_State* L, UpValLanePool& pool, uint32_t extra);
LUAI_FUNC void luaV_upvallanepooltrim(lua_State* L, UpValLanePool& pool);
LUAI_FUNC double* luaV_upvallanepoolacquirereserved(UpValLanePool& pool, UpValLaneChunk** outchunk, uint32_t* outslot);
LUAI_FUNC double* luaV_upvallanepoolacquire(lua_State* L, UpValLanePool& pool, UpValLaneChunk** outchunk, uint32_t* outslot);
LUAI_FUNC void luaV_upvallanepoolrelease(lua_State* L, UpValLanePool& pool, UpValLaneChunk* chunk, uint32_t slot);
LUAI_FUNC void luaV_upvallanepoolfreeall(lua_State* L, UpValLanePool& pool);

LUAI_FUNC void* luaV_objlanemapfind(const ObjLaneMap& map, const void* key);
LUAI_FUNC bool luaV_objlanemapinsert(lua_State* L, ObjLaneMap& map, const void* key, void* data);
LUAI_FUNC void* luaV_objlanemaperase(ObjLaneMap& map, const void* key);
LUAI_FUNC void luaV_objlanemapfreeall(lua_State* L, ObjLaneMap& map);

// Stack owner-local lane operations
LUAI_FUNC DoubleVectorLanes* luaV_ensurestacklanes(lua_State* L, lua_State* owner);
LUAI_FUNC double* luaV_preparestackvec(lua_State* L, lua_TValue* dst);
LUAI_FUNC double* luaV_preparestackvec_err(lua_State* errl, lua_State* dstl, lua_TValue* dst);
LUAI_FUNC void luaV_setstackvec(lua_State* L, lua_TValue* dst, double x, double y, double z, double w);
LUAI_FUNC void luaV_copyvec2stack(lua_State* L, lua_TValue* dst, const lua_TValue* src);
LUAI_FUNC void luaV_copyvec2stack_err(lua_State* errl, lua_State* dstl, lua_TValue* dst, const lua_TValue* src);
LUAI_FUNC void luaV_copyvecptr2stack(lua_State* L, lua_TValue* dst, const double* srcptr);
LUAI_FUNC void luaV_freestacklanes(lua_State* L, lua_State* L1);

// Table owner-local lane operations
LUAI_FUNC TableLanes* luaV_findtablelanes(lua_State* L, const LuaTable* t);
LUAI_FUNC TableLanes* luaV_gettablelanes(lua_State* L, LuaTable* t);
LUAI_FUNC void luaV_copyvec2table(lua_State* L, LuaTable* t, lua_TValue* dst, const lua_TValue* src);
LUAI_FUNC void luaV_copyvec2tablearr(lua_State* L, LuaTable* t, int idx, const lua_TValue* src);
LUAI_FUNC void luaV_copyvec2tablenode(lua_State* L, LuaTable* t, lua_TValue* dst, const lua_TValue* src);
LUAI_FUNC void luaV_filltablearrvec(lua_State* L, LuaTable* t, int count, const lua_TValue* src);
LUAI_FUNC void luaV_clonetablelanes(lua_State* L, LuaTable* dst, const LuaTable* src);
LUAI_FUNC void luaV_demotedensevectable(lua_State* L, LuaTable* t);
LUAI_FUNC void luaV_freetablelanes(lua_State* L, LuaTable* t);
LUAI_FUNC size_t luaV_tablelanebytes(const global_State* g, const LuaTable* t);
LUAI_FUNC void luaV_settabledoublevec(lua_State* L, LuaTable* t, const char* field, double x, double y, double z, double w);
LUAI_FUNC void luaV_setvectormetatable(lua_State* L, LuaTable* mt);

// UpVal owner-local lane operations (40-byte UpVal + infallible close via reservation theorem)
LUAI_FUNC void luaV_copyvec2upval(lua_State* L, UpVal* uv, const lua_TValue* src);
LUAI_FUNC void luaV_closeupvalvec(lua_State* L, UpVal* uv);
LUAI_FUNC void luaV_freeupvallane(lua_State* L, UpVal* uv);

// Closure, Proto, LuauClass, and LuauObject owner-local lane operations
LUAI_FUNC void luaV_copyvec2closure(lua_State* L, Closure* cl, lua_TValue* dst, const lua_TValue* src);
LUAI_FUNC void luaV_freeclosurelanes(lua_State* L, Closure* cl);

LUAI_FUNC void luaV_setprotovec(lua_State* L, Proto* p, int idx, double x, double y, double z, double w);
LUAI_FUNC void luaV_copyvec2proto(lua_State* L, Proto* p, int idx, const lua_TValue* src);
LUAI_FUNC void luaV_cloneprotolanes(lua_State* L, Proto* dst, const Proto* src);
LUAI_FUNC void luaV_freeprotolanes(lua_State* L, Proto* p);

LUAI_FUNC void luaV_copyvec2class(lua_State* L, LuauClass* cls, lua_TValue* dst, const lua_TValue* src);
LUAI_FUNC void luaV_freeclasslanes(lua_State* L, LuauClass* cls);

LUAI_FUNC void luaV_copyvec2object(lua_State* L, LuauObject* obj, lua_TValue* dst, const lua_TValue* src);
LUAI_FUNC void luaV_freeobjectlanes(lua_State* L, LuauObject* obj);

// Global teardown
LUAI_FUNC void luaV_freelanemap(lua_State* L);

#endif // LUA_VECTOR_DOUBLE == 1
