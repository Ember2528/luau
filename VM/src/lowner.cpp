// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#include "lowner.h"

#if LUA_VECTOR_DOUBLE == 1

#include "ldo.h"
#include "lgc.h"
#include "lmem.h"
#include "lobject.h"
#include "lstate.h"
#include "lstring.h"
#include "ltable.h"

#include <string.h>

static const void* const LANE_TOMBSTONE = reinterpret_cast<const void*>(uintptr_t(1));

static uint32_t lanehashptr(const void* ptr)
{
    uint64_t x = uint64_t(uintptr_t(ptr)) >> 4;
    x ^= x >> 33;
    x *= UINT64_C(0xff51afd7ed558ccd);
    x ^= x >> 33;
    return uint32_t(x);
}

bool luaV_upvallanereserve(lua_State* L, UpValLaneReserve& r, uint32_t extra)
{
    uint64_t target = uint64_t(r.reserved) + extra;
    while (r.freecount < target)
    {
        void* blk = luaM_trynew_(L, sizeof(DoubleVectorLanes), 0);
        if (!blk)
            return false;
        memcpy(blk, &r.freelist, sizeof(r.freelist));
        r.freelist = blk;
        r.freecount++;
    }
    return true;
}

void luaV_upvallanetrim(lua_State* L, UpValLaneReserve& r)
{
    uint64_t limit = uint64_t(r.reserved) + UPVAL_LANE_KEEP_FREE;
    while (r.freecount > limit)
    {
        void* blk = r.freelist;
        LUAU_ASSERT(blk != nullptr);
        memcpy(&r.freelist, blk, sizeof(r.freelist));
        r.freecount--;
        luaM_free_(L, blk, sizeof(DoubleVectorLanes), 0);
    }
}

DoubleVectorLanes* luaV_upvallanepop(UpValLaneReserve& r)
{
    void* blk = r.freelist;
    LUAU_ASSERT(blk != nullptr && r.freecount > 0);
    memcpy(&r.freelist, blk, sizeof(r.freelist));
    r.freecount--;
    return static_cast<DoubleVectorLanes*>(blk);
}

DoubleVectorLanes* luaV_upvallaneacquire(lua_State* L, UpValLaneReserve& r)
{
    if (r.freecount > r.reserved)
        return luaV_upvallanepop(r);
    return static_cast<DoubleVectorLanes*>(luaM_trynew_(L, sizeof(DoubleVectorLanes), 0));
}

void luaV_upvallanerelease(lua_State* L, UpValLaneReserve& r, DoubleVectorLanes* lanes)
{
    LUAU_ASSERT(lanes != nullptr);
    if (r.freecount < uint64_t(r.reserved) + UPVAL_LANE_KEEP_FREE)
    {
        memcpy(lanes, &r.freelist, sizeof(r.freelist));
        r.freelist = lanes;
        r.freecount++;
    }
    else
    {
        luaM_free_(L, lanes, sizeof(DoubleVectorLanes), 0);
    }
}

void luaV_upvallanefreeall(lua_State* L, UpValLaneReserve& r)
{
    LUAU_ASSERT(r.reserved == 0);
    while (r.freelist)
    {
        void* blk = r.freelist;
        LUAU_ASSERT(r.freecount > 0);
        memcpy(&r.freelist, blk, sizeof(r.freelist));
        r.freecount--;
        luaM_free_(L, blk, sizeof(DoubleVectorLanes), 0);
    }
    LUAU_ASSERT(r.freecount == 0);
}

void* luaV_objlanemapfind(const ObjLaneMap& map, const void* key)
{
    if (map.capacity == 0)
        return nullptr;

    uint32_t mask = map.capacity - 1;
    uint32_t idx = lanehashptr(key) & mask;
    for (;;)
    {
        const ObjLaneEntry& e = map.entries[idx];
        if (e.key == key)
            return e.data;
        if (e.key == nullptr)
            return nullptr;
        idx = (idx + 1) & mask;
    }
}

static bool objlanemaprehash(lua_State* L, ObjLaneMap& map, uint32_t newcap)
{
    ObjLaneEntry* newentries = static_cast<ObjLaneEntry*>(luaM_trynew_(L, size_t(newcap) * sizeof(ObjLaneEntry), 0));
    if (!newentries)
        return false;

    memset(newentries, 0, size_t(newcap) * sizeof(ObjLaneEntry));
    uint32_t mask = newcap - 1;

    for (uint32_t i = 0; i < map.capacity; ++i)
    {
        const ObjLaneEntry& old = map.entries[i];
        if (old.key && old.key != LANE_TOMBSTONE)
        {
            uint32_t idx = lanehashptr(old.key) & mask;
            while (newentries[idx].key != nullptr)
                idx = (idx + 1) & mask;
            newentries[idx] = old;
        }
    }

    if (map.entries)
        luaM_free_(L, map.entries, size_t(map.capacity) * sizeof(ObjLaneEntry), 0);

    map.entries = newentries;
    map.capacity = newcap;
    map.tombstones = 0;
    return true;
}

bool luaV_objlanemapinsert(lua_State* L, ObjLaneMap& map, const void* key, void* data)
{
    if (map.capacity == 0 || uint64_t(map.count + map.tombstones + 1) * 10 >= uint64_t(map.capacity) * 7)
    {
        uint32_t newcap;
        if (map.capacity == 0)
        {
            newcap = 16;
        }
        else if (uint64_t(map.count) * 2 >= map.capacity)
        {
            if (map.capacity > (UINT32_MAX >> 1))
                return false;
            newcap = map.capacity * 2;
        }
        else
        {
            newcap = map.capacity;
            while (newcap > 16 && uint64_t(map.count) * 4 < newcap)
                newcap >>= 1;
        }
        if (!objlanemaprehash(L, map, newcap))
            return false;
    }

    uint32_t mask = map.capacity - 1;
    uint32_t idx = lanehashptr(key) & mask;
    uint32_t firsttomb = UINT32_MAX;

    for (;;)
    {
        ObjLaneEntry& e = map.entries[idx];
        if (e.key == key)
        {
            e.data = data;
            return true;
        }
        if (e.key == LANE_TOMBSTONE)
        {
            if (firsttomb == UINT32_MAX)
                firsttomb = idx;
        }
        else if (e.key == nullptr)
        {
            if (firsttomb != UINT32_MAX)
            {
                map.entries[firsttomb].key = key;
                map.entries[firsttomb].data = data;
                map.tombstones--;
            }
            else
            {
                e.key = key;
                e.data = data;
            }
            map.count++;
            return true;
        }
        idx = (idx + 1) & mask;
    }
}

void* luaV_objlanemaperase(lua_State* L, ObjLaneMap& map, const void* key)
{
    if (map.capacity == 0)
        return nullptr;

    uint32_t mask = map.capacity - 1;
    uint32_t idx = lanehashptr(key) & mask;
    for (;;)
    {
        ObjLaneEntry& e = map.entries[idx];
        if (e.key == key)
        {
            void* data = e.data;
            e.key = LANE_TOMBSTONE;
            e.data = nullptr;
            map.count--;
            map.tombstones++;

            // Best-effort shrink & tombstone cleanup (infallible on OOM during GC/teardown).
            if (map.capacity > 16 && (uint64_t(map.count) * 8 <= map.capacity || uint64_t(map.tombstones) * 2 >= map.capacity))
            {
                uint32_t newcap = map.capacity;
                while (newcap > 16 && uint64_t(map.count) * 4 < newcap)
                    newcap >>= 1;
                (void)objlanemaprehash(L, map, newcap);
            }
            return data;
        }
        if (e.key == nullptr)
            return nullptr;
        idx = (idx + 1) & mask;
    }
}

void luaV_objlanemapfreeall(lua_State* L, ObjLaneMap& map)
{
    LUAU_ASSERT(map.count == 0);
    if (map.entries)
    {
        luaM_free_(L, map.entries, size_t(map.capacity) * sizeof(ObjLaneEntry), 0);
        map.entries = nullptr;
        map.capacity = 0;
        map.count = 0;
        map.tombstones = 0;
    }
}

// ============================================================================
// Stack owner-local lane operations
// ============================================================================

DoubleVectorLanes* luaV_ensurestacklanes(lua_State* L, lua_State* owner)
{
    if (owner->stacklanes != nullptr)
        return owner->stacklanes;

    global_State* g = L->global;
    uint32_t needreserve = 0;
    for (UpVal* uv = owner->openupval; uv != nullptr; uv = uv->u.open.threadnext)
    {
        if ((uv->marked & MARK_UV_RESERVED) == 0)
            needreserve++;
    }

    if (needreserve != 0 && !luaV_upvallanereserve(L, g->upvallanereserve, needreserve))
    {
        luaV_upvallanetrim(L, g->upvallanereserve);
        luaD_throw(L, LUA_ERRMEM);
    }

    DoubleVectorLanes* lanes = luaM_trynewarray(L, owner->stacksize, DoubleVectorLanes, owner->memcat);
    if (lanes == nullptr)
    {
        if (needreserve != 0)
            luaV_upvallanetrim(L, g->upvallanereserve);
        luaD_throw(L, LUA_ERRMEM);
    }

    // Both allocations succeeded; commit atomically without throwing.
    owner->stacklanes = lanes;
    g->hasdoublevectors = 1;
    if (needreserve != 0)
    {
        for (UpVal* uv = owner->openupval; uv != nullptr; uv = uv->u.open.threadnext)
        {
            if ((uv->marked & MARK_UV_RESERVED) == 0)
            {
                uv->marked |= MARK_UV_RESERVED;
                g->upvallanereserve.reserved++;
            }
        }
        LUAU_ASSERT(g->upvallanereserve.freecount >= g->upvallanereserve.reserved);
    }

    return lanes;
}

double* luaV_preparestackvec_err(lua_State* errl, lua_State* dstl, TValue* dst)
{
    DoubleVectorLanes* lanes = dstl->stacklanes;
    if (LUAU_UNLIKELY(lanes == nullptr))
        lanes = luaV_ensurestacklanes(errl, dstl);
    else
        dstl->global->hasdoublevectors = 1;

    ptrdiff_t idx = dst - dstl->stack;
    LUAU_ASSERT(idx >= 0 && idx < dstl->stacksize);
    double* dstptr = lanes[idx].v;
    dst->value.vptr = dstptr;
    dst->tt.bits = LUA_NANTAG_DOUBLE_VEC;
    return dstptr;
}

double* luaV_preparestackvec(lua_State* L, TValue* dst)
{
    return luaV_preparestackvec_err(L, L, dst);
}

void luaV_setstackvec(lua_State* L, TValue* dst, double x, double y, double z, double w)
{
    LUAU_ASSERT(dst >= L->stack && dst < L->stack + L->stacksize);
    double* dstptr;
    if (ttisvector(dst))
    {
        dstptr = dst->value.vptr;
        LUAU_ASSERT(L->stacklanes != nullptr && dstptr == L->stacklanes[dst - L->stack].v);
    }
    else
    {
        dstptr = luaV_preparestackvec(L, dst);
    }

    dstptr[0] = x;
    dstptr[1] = y;
    dstptr[2] = z;
    dstptr[3] = condvector4(w, 0.0);
}

void luaV_copyvec2stack_err(lua_State* errl, lua_State* dstl, TValue* dst, const TValue* src)
{
    LUAU_ASSERT(ttisvector(src));
    LUAU_ASSERT(dst >= dstl->stack && dst < dstl->stack + dstl->stacksize);
    dstl->global->hasdoublevectors = 1;

    const double* srcptr = src->value.vptr;
    double* dstptr;
    if (ttisvector(dst))
    {
        dstptr = dst->value.vptr;
        LUAU_ASSERT(dstl->stacklanes != nullptr && dstptr == dstl->stacklanes[dst - dstl->stack].v);
    }
    else
    {
        dstptr = luaV_preparestackvec_err(errl, dstl, dst);
    }

    if (dstptr != srcptr)
        memcpy(dstptr, srcptr, sizeof(DoubleVectorLanes));
}

void luaV_copyvec2stack(lua_State* L, TValue* dst, const TValue* src)
{
    luaV_copyvec2stack_err(L, L, dst, src);
}

void luaV_copyvecptr2stack(lua_State* L, TValue* dst, const double* srcptr)
{
    LUAU_ASSERT(srcptr != nullptr);
    LUAU_ASSERT(dst >= L->stack && dst < L->stack + L->stacksize);
    L->global->hasdoublevectors = 1;

    double* dstptr;
    if (ttisvector(dst))
    {
        dstptr = dst->value.vptr;
        LUAU_ASSERT(L->stacklanes != nullptr && dstptr == L->stacklanes[dst - L->stack].v);
    }
    else
    {
        dstptr = luaV_preparestackvec(L, dst);
    }

    if (dstptr != srcptr)
        memcpy(dstptr, srcptr, sizeof(DoubleVectorLanes));
}

void luaV_freestacklanes(lua_State* L, lua_State* L1)
{
    if (L1->stacklanes != nullptr)
    {
        luaM_freearray(L, L1->stacklanes, L1->stacksize, DoubleVectorLanes, L1->memcat);
        L1->stacklanes = nullptr;
    }
}

// ============================================================================
// Table owner-local lane operations (with 2-slot MRU cache)
// ============================================================================

static LUAU_FORCEINLINE void mruinvalidatetable(global_State* g, const LuaTable* t)
{
    if (g->lastlanetable[0] == t)
    {
        g->lastlanetable[0] = nullptr;
        g->lasttablelanes[0] = nullptr;
    }
    if (g->lastlanetable[1] == t)
    {
        g->lastlanetable[1] = nullptr;
        g->lasttablelanes[1] = nullptr;
    }
}

static LUAU_FORCEINLINE void mruputtable(global_State* g, const LuaTable* t, TableLanes* tl)
{
    // Never populate MRU table lanes while hasdoublevectors == 0, so native copyVec2Table cannot bypass the latch.
    if (!g->hasdoublevectors)
        return;

    if (g->lastlanetable[0] != t)
    {
        g->lastlanetable[1] = g->lastlanetable[0];
        g->lasttablelanes[1] = g->lasttablelanes[0];
        g->lastlanetable[0] = t;
        g->lasttablelanes[0] = tl;
    }
    else
    {
        g->lasttablelanes[0] = tl;
    }
}

TableLanes* luaV_findtablelanes(lua_State* L, const LuaTable* t)
{
    global_State* g = L->global;
    if (g->lastlanetable[0] == t)
        return g->lasttablelanes[0];

    if (g->lastlanetable[1] == t)
    {
        const LuaTable* prevt = g->lastlanetable[0];
        TableLanes* prevl = g->lasttablelanes[0];
        TableLanes* hit = g->lasttablelanes[1];
        g->lastlanetable[0] = t;
        g->lasttablelanes[0] = hit;
        g->lastlanetable[1] = prevt;
        g->lasttablelanes[1] = prevl;
        return hit;
    }

    TableLanes* tl = static_cast<TableLanes*>(luaV_objlanemapfind(g->objlanes, t));
    if (tl != nullptr)
        mruputtable(g, t, tl);
    return tl;
}

static uint32_t tablelanesminthresh(const LuaTable* t)
{
    uint32_t tblcap = uint32_t(t->sizearray) + uint32_t(t->node != &luaH_dummynode ? sizenode(t) : 0);
    uint32_t thresh = tblcap / 8u;
    if (thresh < 64u)
        thresh = 64u;
    if (thresh > 4096u)
        thresh = 4096u;
    return thresh;
}

static TableLanes* getorcreatetablelanes(lua_State* L, LuaTable* t, bool* outcreated)
{
    if (TableLanes* existing = luaV_findtablelanes(L, t))
    {
        *outcreated = false;
        return existing;
    }

    TableLanes* tl = static_cast<TableLanes*>(luaM_trynew_(L, sizeof(TableLanes), t->memcat));
    if (tl == nullptr)
        luaD_throw(L, LUA_ERRMEM);

    tl->bumpcur = nullptr;
    tl->bumpend = nullptr;
    tl->freelist = nullptr;
    tl->chunks = nullptr;
    tl->totalslots = 0;
    tl->sweepthreshold = tablelanesminthresh(t);
    tl->nextchunkslots = uint16_t(t->sizearray >= 64 ? 15 : 3);
    tl->chunkcount = 0;

    if (!luaV_objlanemapinsert(L, L->global->objlanes, t, tl))
    {
        luaM_free_(L, tl, sizeof(TableLanes), t->memcat);
        luaD_throw(L, LUA_ERRMEM);
    }

    mruputtable(L->global, t, tl);
    *outcreated = true;
    return tl;
}

static void rollbackemptytablelanes(lua_State* L, LuaTable* t, TableLanes* tl)
{
    mruinvalidatetable(L->global, t);
    luaV_objlanemaperase(L, L->global->objlanes, t);
    luaM_free_(L, tl, sizeof(TableLanes), t->memcat);
}

static TableLaneChunk* alloctablelanechunk(lua_State* L, const LuaTable* t, TableLanes* tl, uint32_t cap)
{
    LUAU_ASSERT(cap > 0 && cap <= TABLE_LANE_MAX_CHUNK_SLOTS);
    TableLaneChunk* chunk = static_cast<TableLaneChunk*>(luaM_trynew_(L, tablelanechunkbytes(cap), t->memcat));
    if (chunk == nullptr)
        return nullptr;

    chunk->next = tl->chunks;
    chunk->capacity = cap;
    chunk->pad = 0;
    chunk->markbits = 0;

    tl->chunks = chunk;
    tl->bumpcur = chunk->slots;
    tl->bumpend = chunk->slots + cap;
    tl->totalslots += cap;
    tl->chunkcount++;

    uint32_t nextcap = cap < 31u ? (cap * 2u + 1u) : uint32_t(TABLE_LANE_MAX_CHUNK_SLOTS);
    tl->nextchunkslots = uint16_t(nextcap);
    return chunk;
}

static LUAU_FORCEINLINE double* poptablelanefreelist(TableLanes* tl)
{
    void* node = tl->freelist;
    void* next = nullptr;
    memcpy(&next, node, sizeof(void*));
    tl->freelist = next;
    return static_cast<double*>(node);
}

static LUAU_FORCEINLINE void pushtablelanefreelist(TableLanes* tl, DoubleVectorLanes* slot)
{
    void* node = slot->v;
    memcpy(node, &tl->freelist, sizeof(void*));
    tl->freelist = node;
}

struct ChunkSpan
{
    uintptr_t start;
    uintptr_t end;
    TableLaneChunk* chunk;
};

static void siftdownchunkspan(ChunkSpan* spans, uint32_t root, uint32_t count)
{
    ChunkSpan val = spans[root];
    for (;;)
    {
        uint32_t child = root * 2u + 1u;
        if (child >= count)
            break;
        if (child + 1u < count && spans[child + 1u].start > spans[child].start)
            child++;
        if (val.start >= spans[child].start)
            break;
        spans[root] = spans[child];
        root = child;
    }
    spans[root] = val;
}

static void sortchunkspans(ChunkSpan* spans, uint32_t n)
{
    if (n <= 1)
        return;

    for (uint32_t i = n / 2u; i > 0; --i)
        siftdownchunkspan(spans, i - 1u, n);

    for (uint32_t end = n - 1u; end > 0; --end)
    {
        ChunkSpan tmp = spans[0];
        spans[0] = spans[end];
        spans[end] = tmp;
        siftdownchunkspan(spans, 0, end);
    }
}

static uint32_t sweepdeadtablelanes(lua_State* L, LuaTable* t, TableLanes* tl)
{
    if (tl->chunkcount == 0)
        return 0;

    TableLaneChunk* head = tl->chunks;
    for (TableLaneChunk* c = head; c != nullptr; c = c->next)
        c->markbits = 0;

    ChunkSpan stackspans[64];
    ChunkSpan* spans = stackspans;
    ChunkSpan* heapspans = nullptr;
    uint32_t spancount = tl->chunkcount;

    if (spancount > 64)
    {
        heapspans = luaM_trynewarray(L, int(spancount), ChunkSpan, t->memcat);
        spans = heapspans;
    }

    if (spans != nullptr)
    {
        uint32_t idx = 0;
        for (TableLaneChunk* c = head; c != nullptr; c = c->next)
        {
            uint32_t used = (c == head) ? uint32_t(tl->bumpcur - c->slots) : c->capacity;
            spans[idx].start = uintptr_t(c->slots);
            spans[idx].end = uintptr_t(c->slots + used);
            spans[idx].chunk = c;
            idx++;
        }
        LUAU_ASSERT(idx == spancount);
        if (spancount > 1)
            sortchunkspans(spans, spancount);
    }

    auto markptr = [&](const double* ptr)
    {
        uintptr_t p = uintptr_t(ptr);
        TableLaneChunk* ownerchunk = nullptr;
        uintptr_t baseaddr = 0;

        if (spans != nullptr)
        {
            uint32_t lo = 0;
            uint32_t hi = spancount;
            while (lo < hi)
            {
                uint32_t mid = lo + (hi - lo) / 2;
                if (spans[mid].start <= p)
                    lo = mid + 1;
                else
                    hi = mid;
            }
            if (lo > 0)
            {
                const ChunkSpan& sp = spans[lo - 1];
                if (p < sp.end)
                {
                    ownerchunk = sp.chunk;
                    baseaddr = sp.start;
                }
            }
        }
        else
        {
            for (TableLaneChunk* c = head; c != nullptr; c = c->next)
            {
                uint32_t used = (c == head) ? uint32_t(tl->bumpcur - c->slots) : c->capacity;
                uintptr_t start = uintptr_t(c->slots);
                uintptr_t end = start + size_t(used) * sizeof(DoubleVectorLanes);
                if (p >= start && p < end)
                {
                    ownerchunk = c;
                    baseaddr = start;
                    break;
                }
            }
        }

        LUAU_ASSERT(ownerchunk != nullptr && ((p - baseaddr) % sizeof(DoubleVectorLanes)) == 0);
        if (ownerchunk != nullptr)
        {
            uint32_t slotidx = uint32_t((p - baseaddr) / sizeof(DoubleVectorLanes));
            ownerchunk->markbits |= (uint64_t(1) << slotidx);
        }
    };

    auto markval = [&](const TValue* tv)
    {
        if (ttisvector(tv))
            markptr(tv->value.vptr);
    };

    for (int i = 0; i < t->sizearray; ++i)
        markval(&t->array[i]);

    if (t->node != &luaH_dummynode)
    {
        int nsize = sizenode(t);
        for (int i = 0; i < nsize; ++i)
        {
            const LuaNode* n = &t->node[i];
            markval(gval(n));
            if (n->key.tt == LUA_TVECTOR)
                markptr(static_cast<const double*>(n->key.value.p));
        }
    }

    if (heapspans != nullptr)
        luaM_freearray(L, heapspans, int(spancount), ChunkSpan, t->memcat);

    tl->freelist = nullptr;
    uint32_t reclaimed = 0;
    TableLaneChunk** prevnext = &tl->chunks;

    for (TableLaneChunk* c = head; c != nullptr;)
    {
        TableLaneChunk* next = c->next;
        uint32_t used = (c == head) ? uint32_t(tl->bumpcur - c->slots) : c->capacity;
        if (c != head && c->markbits == 0)
        {
            *prevnext = next;
            tl->totalslots -= c->capacity;
            tl->chunkcount--;
            reclaimed += c->capacity;
            luaM_free_(L, c, tablelanechunkbytes(c->capacity), t->memcat);
            c = next;
            continue;
        }
        if (c == head && c->markbits == 0)
        {
            reclaimed += used;
            tl->bumpcur = c->slots;
        }
        else
        {
            for (uint32_t i = 0; i < used; ++i)
            {
                if ((c->markbits & (uint64_t(1) << i)) == 0)
                {
                    pushtablelanefreelist(tl, &c->slots[i]);
                    reclaimed++;
                }
            }
        }
        prevnext = &c->next;
        c = next;
    }

    return reclaimed;
}

static double* allocfromtablelanes(lua_State* L, LuaTable* t, TableLanes* tl, bool created)
{
    if (tl->bumpcur < tl->bumpend)
        return (tl->bumpcur++)->v;

    if (tl->freelist != nullptr)
        return poptablelanefreelist(tl);

    uint32_t minthresh = tablelanesminthresh(t);
    if (tl->totalslots >= tl->sweepthreshold && tl->totalslots >= minthresh)
    {
        uint32_t pretotal = tl->totalslots;
        uint32_t reclaimed = sweepdeadtablelanes(L, t, tl);
        uint32_t live = pretotal >= reclaimed ? pretotal - reclaimed : 0;

        if (reclaimed * 4u < pretotal)
        {
            uint32_t step = live / 2u;
            if (minthresh > step)
                step = minthresh;
            tl->sweepthreshold = tl->totalslots + step;
        }
        else
        {
            uint32_t nextthresh = tl->totalslots;
            if (minthresh > nextthresh)
                nextthresh = minthresh;
            tl->sweepthreshold = nextthresh;
        }

        if (tl->bumpcur < tl->bumpend)
            return (tl->bumpcur++)->v;
        if (tl->freelist != nullptr)
            return poptablelanefreelist(tl);
    }

    if (alloctablelanechunk(L, t, tl, tl->nextchunkslots) == nullptr)
    {
        if (created)
            rollbackemptytablelanes(L, t, tl);
        luaD_throw(L, LUA_ERRMEM);
    }

    return (tl->bumpcur++)->v;
}

#ifdef LUAU_ASSERTENABLED
static bool tablelanesownsptr(const TableLanes* tl, const double* ptr)
{
    if (tl == nullptr || ptr == nullptr)
        return false;

    uintptr_t p = uintptr_t(ptr);
    for (const TableLaneChunk* c = tl->chunks; c != nullptr; c = c->next)
    {
        uint32_t used = (c == tl->chunks) ? uint32_t(tl->bumpcur - c->slots) : c->capacity;
        uintptr_t start = uintptr_t(c->slots);
        uintptr_t end = start + size_t(used) * sizeof(DoubleVectorLanes);
        if (p >= start && p < end)
            return ((p - start) % sizeof(DoubleVectorLanes)) == 0;
    }
    return false;
}

bool luaV_tablelanesowns(const global_State* g, const LuaTable* t, const double* ptr)
{
    if ((t->marked & MARK_VEC_TABLE_LANES) == 0)
        return false;
    const TableLanes* tl = static_cast<const TableLanes*>(luaV_objlanemapfind(g->objlanes, t));
    return tablelanesownsptr(tl, ptr);
}
#define LUAU_ASSERT_TABLE_LANES_OWNS(L, t, ptr) LUAU_ASSERT(tablelanesownsptr(luaV_findtablelanes((L), (t)), (ptr)))
#else
#define LUAU_ASSERT_TABLE_LANES_OWNS(L, t, ptr) ((void)0)
#endif

TableLanes* luaV_gettablelanes(lua_State* L, LuaTable* t)
{
    bool created = false;
    TableLanes* tl = getorcreatetablelanes(L, t, &created);

    if (tl->chunks == nullptr)
    {
        if (alloctablelanechunk(L, t, tl, tl->nextchunkslots) == nullptr)
        {
            if (created)
                rollbackemptytablelanes(L, t, tl);
            luaD_throw(L, LUA_ERRMEM);
        }
    }

    t->marked |= MARK_VEC_TABLE_LANES;
    return tl;
}

static double* alloctablevecslot(lua_State* L, LuaTable* t)
{
    bool created = false;
    TableLanes* tl = getorcreatetablelanes(L, t, &created);
    double* ptr = allocfromtablelanes(L, t, tl, created);
    t->marked |= MARK_VEC_TABLE_LANES;
    return ptr;
}

double* luaV_alloctablekeylane(lua_State* L, LuaTable* t, const double* src)
{
    L->global->hasdoublevectors = 1;
    double* dstptr = alloctablevecslot(L, t);
    if (dstptr != src)
        memcpy(dstptr, src, sizeof(DoubleVectorLanes));
    return dstptr;
}

void luaV_copyvec2tablearr(lua_State* L, LuaTable* t, int idx, const TValue* src)
{
    LUAU_ASSERT(idx >= 0 && idx < t->sizearray);
    LUAU_ASSERT(ttisvector(src));
    L->global->hasdoublevectors = 1;

    TValue* dst = &t->array[idx];
    const double* srcptr = src->value.vptr;

    if (ttisvector(dst))
    {
        double* dstptr = dst->value.vptr;
        LUAU_ASSERT_TABLE_LANES_OWNS(L, t, dstptr);
        if (dstptr != srcptr)
            memcpy(dstptr, srcptr, sizeof(DoubleVectorLanes));
        return;
    }

    double* dstptr = alloctablevecslot(L, t);
    if (dstptr != srcptr)
        memcpy(dstptr, srcptr, sizeof(DoubleVectorLanes));
    dst->value.vptr = dstptr;
    dst->tt.bits = LUA_NANTAG_DOUBLE_VEC;
}

void luaV_copyvec2tablenode(lua_State* L, LuaTable* t, TValue* dst, const TValue* src)
{
    LUAU_ASSERT(ttisvector(src));
    LUAU_ASSERT(t->node != &luaH_dummynode);
    L->global->hasdoublevectors = 1;
    ptrdiff_t idx = cast_to(LuaNode*, dst) - t->node;
    LUAU_ASSERT(idx >= 0 && idx < sizenode(t) && &t->node[idx].val == dst);

    const double* srcptr = src->value.vptr;
    if (ttisvector(dst))
    {
        double* dstptr = dst->value.vptr;
        LUAU_ASSERT_TABLE_LANES_OWNS(L, t, dstptr);
        if (dstptr != srcptr)
            memcpy(dstptr, srcptr, sizeof(DoubleVectorLanes));
        return;
    }

    double* dstptr = alloctablevecslot(L, t);
    if (dstptr != srcptr)
        memcpy(dstptr, srcptr, sizeof(DoubleVectorLanes));
    dst->value.vptr = dstptr;
    dst->tt.bits = LUA_NANTAG_DOUBLE_VEC;
}

void luaV_copyvec2table(lua_State* L, LuaTable* t, TValue* dst, const TValue* src)
{
    LUAU_ASSERT(ttisvector(src));
    L->global->hasdoublevectors = 1;

    const double* srcptr = src->value.vptr;
    if (ttisvector(dst))
    {
        double* dstptr = dst->value.vptr;
        LUAU_ASSERT_TABLE_LANES_OWNS(L, t, dstptr);
        if (dstptr != srcptr)
            memcpy(dstptr, srcptr, sizeof(DoubleVectorLanes));
        return;
    }

    double* dstptr = alloctablevecslot(L, t);
    if (dstptr != srcptr)
        memcpy(dstptr, srcptr, sizeof(DoubleVectorLanes));
    dst->value.vptr = dstptr;
    dst->tt.bits = LUA_NANTAG_DOUBLE_VEC;
}

void luaV_filltablearrvec(lua_State* L, LuaTable* t, int count, const TValue* src)
{
    LUAU_ASSERT(ttisvector(src));
    LUAU_ASSERT(count >= 0 && count <= t->sizearray);
    if (count == 0)
        return;

    L->global->hasdoublevectors = 1;
    DoubleVectorLanes lanes;
    memcpy(lanes.v, src->value.vptr, sizeof(DoubleVectorLanes));

    bool created = false;
    TableLanes* tl = getorcreatetablelanes(L, t, &created);

    // Pre-allocate exact full-array chunk(s) on fresh tables to minimize chunk metadata overhead.
    TValue* tarr = t->array;
    int i = 0;
    while (i < count)
    {
        if (tl->bumpcur >= tl->bumpend)
        {
            uint32_t rem = uint32_t(count - i);
            uint32_t cap = rem < uint32_t(TABLE_LANE_MAX_CHUNK_SLOTS) ? rem : uint32_t(TABLE_LANE_MAX_CHUNK_SLOTS);
            if (alloctablelanechunk(L, t, tl, cap) == nullptr)
            {
                if (i == 0 && created)
                    rollbackemptytablelanes(L, t, tl);
                else
                {
                    for (int j = i; j < count; ++j)
                        setnilvalue(&tarr[j]);
                    t->marked |= MARK_VEC_TABLE_LANES;
                }
                luaD_throw(L, LUA_ERRMEM);
            }
        }

        double* dstptr = (tl->bumpcur++)->v;
        memcpy(dstptr, lanes.v, sizeof(DoubleVectorLanes));
        tarr[i].value.vptr = dstptr;
        tarr[i].tt.bits = LUA_NANTAG_DOUBLE_VEC;
        ++i;
    }

    t->marked |= MARK_VEC_TABLE_LANES;
}

static void freechunkchain(lua_State* L, uint8_t memcat, TableLaneChunk* c)
{
    while (c != nullptr)
    {
        TableLaneChunk* next = c->next;
        luaM_free_(L, c, tablelanechunkbytes(c->capacity), memcat);
        c = next;
    }
}

void luaV_clonetablelanes(lua_State* L, LuaTable* dst, const LuaTable* src)
{
    LUAU_ASSERT((src->marked & MARK_VEC_TABLE_LANES) != 0);
    (void)luaV_findtablelanes(L, src);

    uint32_t livevecs = 0;
    for (int i = 0; i < dst->sizearray; ++i)
    {
        if (ttisvector(&dst->array[i]))
            livevecs++;
    }
    int nsize = dst->node != &luaH_dummynode ? sizenode(dst) : 0;
    for (int i = 0; i < nsize; ++i)
    {
        if (ttisvector(&dst->node[i].val))
            livevecs++;
        if (dst->node[i].key.tt == LUA_TVECTOR)
            livevecs++;
    }

    if (livevecs == 0)
        return;

    TableLanes* dsttl = static_cast<TableLanes*>(luaM_trynew_(L, sizeof(TableLanes), dst->memcat));
    if (dsttl == nullptr)
    {
        luaH_clear(L, dst);
        luaD_throw(L, LUA_ERRMEM);
    }

    uint32_t minthresh = tablelanesminthresh(dst);
    uint32_t step = livevecs / 2u;
    if (minthresh > step)
        step = minthresh;

    dsttl->bumpcur = nullptr;
    dsttl->bumpend = nullptr;
    dsttl->freelist = nullptr;
    dsttl->chunks = nullptr;
    dsttl->totalslots = 0;
    dsttl->sweepthreshold = livevecs + step;
    dsttl->nextchunkslots = TABLE_LANE_MAX_CHUNK_SLOTS;
    dsttl->chunkcount = 0;

    uint32_t rem = livevecs;
    while (rem > 0)
    {
        uint32_t cap = rem > uint32_t(TABLE_LANE_MAX_CHUNK_SLOTS) ? uint32_t(TABLE_LANE_MAX_CHUNK_SLOTS) : rem;
        TableLaneChunk* chunk = static_cast<TableLaneChunk*>(luaM_trynew_(L, tablelanechunkbytes(cap), dst->memcat));
        if (chunk == nullptr)
        {
            freechunkchain(L, dst->memcat, dsttl->chunks);
            luaM_free_(L, dsttl, sizeof(TableLanes), dst->memcat);
            luaH_clear(L, dst);
            luaD_throw(L, LUA_ERRMEM);
        }
        chunk->next = dsttl->chunks;
        chunk->capacity = cap;
        chunk->pad = 0;
        chunk->markbits = 0;
        dsttl->chunks = chunk;
        dsttl->totalslots += cap;
        dsttl->chunkcount++;
        rem -= cap;
    }

    if (!luaV_objlanemapinsert(L, L->global->objlanes, dst, dsttl))
    {
        freechunkchain(L, dst->memcat, dsttl->chunks);
        luaM_free_(L, dsttl, sizeof(TableLanes), dst->memcat);
        luaH_clear(L, dst);
        luaD_throw(L, LUA_ERRMEM);
    }
    L->global->hasdoublevectors = 1;

    // Fill older full chunks first; make head chunk last so only dsttl->chunks may be partially bumped.
    TableLaneChunk* head = dsttl->chunks;
    TableLaneChunk* fillchunk = head->next ? head->next : head;
    uint32_t fillidx = 0;

    auto alloccloneptr = [&](const double* srcptr) -> double*
    {
        if (fillidx >= fillchunk->capacity)
        {
            fillchunk = fillchunk->next ? fillchunk->next : head;
            fillidx = 0;
        }
        double* newptr = fillchunk->slots[fillidx++].v;
        memcpy(newptr, srcptr, sizeof(DoubleVectorLanes));
        return newptr;
    };

    for (int i = 0; i < dst->sizearray; ++i)
    {
        if (ttisvector(&dst->array[i]))
            dst->array[i].value.vptr = alloccloneptr(dst->array[i].value.vptr);
    }
    for (int i = 0; i < nsize; ++i)
    {
        if (ttisvector(&dst->node[i].val))
            dst->node[i].val.value.vptr = alloccloneptr(dst->node[i].val.value.vptr);
        if (dst->node[i].key.tt == LUA_TVECTOR)
            dst->node[i].key.value.p = alloccloneptr(static_cast<const double*>(dst->node[i].key.value.p));
    }

    LUAU_ASSERT(fillchunk == head && fillidx == head->capacity);
    dsttl->bumpcur = head->slots + head->capacity;
    dsttl->bumpend = head->slots + head->capacity;

    dst->marked |= MARK_VEC_TABLE_LANES;
    mruputtable(L->global, dst, dsttl);
}

void luaV_sweeptablelanes(lua_State* L, LuaTable* t)
{
    if ((t->marked & MARK_VEC_TABLE_LANES) == 0)
        return;

    TableLanes* tl = luaV_findtablelanes(L, t);
    LUAU_ASSERT(tl != nullptr);

    uint32_t pretotal = tl->totalslots;
    uint32_t reclaimed = sweepdeadtablelanes(L, t, tl);

    if (tl->chunkcount == 0 || (tl->chunkcount == 1 && tl->chunks->markbits == 0))
    {
        luaV_freetablelanes(L, t);
        return;
    }

    uint32_t live = pretotal >= reclaimed ? pretotal - reclaimed : 0;
    uint32_t minthresh = tablelanesminthresh(t);
    uint32_t step = live / 2u;
    if (minthresh > step)
        step = minthresh;
    tl->sweepthreshold = tl->totalslots + step;
}

void luaV_demotedensevectable(lua_State* L, LuaTable* t)
{
    LUAU_ASSERT(luai_isdensevecarray(t) && t->sizearray == 0);

    DenseVecArrayHeader* hdr = luai_densevechdr(t);
    int cap = hdr->capacity;
    int oldboundary = hdr->boundary;
    const DoubleVectorLanes* srclanes = reinterpret_cast<const DoubleVectorLanes*>(hdr + 1);

    int livevecs = 0;
    for (int i = 0; i < cap; ++i)
    {
        if (!luai_isdensehole(&srclanes[i]))
            livevecs++;
    }

    TValue* newarray = luaM_newarray(L, cap, TValue, t->memcat);

    if (livevecs == 0)
    {
        for (int i = 0; i < cap; ++i)
            setnilvalue(&newarray[i]);

        t->array = newarray;
        t->sizearray = cap;
        t->marked &= uint8_t(~MARK_VEC_DENSE_ARRAY);
        if (t->node == &luaH_dummynode && t->aboundary <= 0)
            t->aboundary = 0;

        luaM_free_(L, hdr, luai_densevecarraybytes(cap), t->memcat);
        return;
    }

    TableLaneChunk* newhead = nullptr;
    TableLaneChunk* newtail = nullptr;
    uint32_t newchunkcount = 0;
    uint32_t rem = uint32_t(livevecs);

    while (rem > 0)
    {
        uint32_t chunkcap = rem > uint32_t(TABLE_LANE_MAX_CHUNK_SLOTS) ? uint32_t(TABLE_LANE_MAX_CHUNK_SLOTS) : rem;
        TableLaneChunk* chunk = static_cast<TableLaneChunk*>(luaM_trynew_(L, tablelanechunkbytes(chunkcap), t->memcat));
        if (chunk == nullptr)
        {
            freechunkchain(L, t->memcat, newhead);
            luaM_freearray(L, newarray, cap, TValue, t->memcat);
            luaD_throw(L, LUA_ERRMEM);
        }

        chunk->next = newhead;
        chunk->capacity = chunkcap;
        chunk->pad = 0;
        chunk->markbits = 0;
        if (newtail == nullptr)
            newtail = chunk;
        newhead = chunk;
        newchunkcount++;
        rem -= chunkcap;
    }

    TableLanes* existingtl = (t->marked & MARK_VEC_TABLE_LANES) ? luaV_findtablelanes(L, t) : nullptr;
    TableLanes* tl = existingtl;
    uint32_t sizenodetbl = uint32_t(t->node != &luaH_dummynode ? sizenode(t) : 0);
    uint32_t minthresh = (uint32_t(cap) + sizenodetbl) / 8u;
    if (minthresh < 64u)
        minthresh = 64u;
    if (minthresh > 4096u)
        minthresh = 4096u;

    if (existingtl == nullptr)
    {
        tl = static_cast<TableLanes*>(luaM_trynew_(L, sizeof(TableLanes), t->memcat));
        if (tl == nullptr || !luaV_objlanemapinsert(L, L->global->objlanes, t, tl))
        {
            if (tl != nullptr)
                luaM_free_(L, tl, sizeof(TableLanes), t->memcat);
            freechunkchain(L, t->memcat, newhead);
            luaM_freearray(L, newarray, cap, TValue, t->memcat);
            luaD_throw(L, LUA_ERRMEM);
        }

        uint32_t step = uint32_t(livevecs) / 2u;
        if (minthresh > step)
            step = minthresh;

        tl->bumpcur = newhead->slots + newhead->capacity;
        tl->bumpend = tl->bumpcur;
        tl->freelist = nullptr;
        tl->chunks = newhead;
        tl->totalslots = uint32_t(livevecs);
        tl->sweepthreshold = uint32_t(livevecs) + step;
        tl->chunkcount = newchunkcount;
        tl->nextchunkslots = TABLE_LANE_MAX_CHUNK_SLOTS;
        mruputtable(L->global, t, tl);
    }
    else
    {
        if (existingtl->chunks == nullptr)
        {
            existingtl->chunks = newhead;
            existingtl->bumpcur = newhead->slots + newhead->capacity;
            existingtl->bumpend = existingtl->bumpcur;
        }
        else
        {
            newtail->next = existingtl->chunks->next;
            existingtl->chunks->next = newhead;
        }
        existingtl->totalslots += uint32_t(livevecs);
        existingtl->chunkcount += newchunkcount;

        uint32_t step = existingtl->totalslots / 2u;
        if (minthresh > step)
            step = minthresh;
        uint32_t nextthresh = existingtl->totalslots + step;
        if (nextthresh > existingtl->sweepthreshold)
            existingtl->sweepthreshold = nextthresh;
    }

    TableLaneChunk* fillchunk = newhead;
    uint32_t fillidx = 0;

    for (int i = 0; i < cap; ++i)
    {
        if (luai_isdensehole(&srclanes[i]))
        {
            setnilvalue(&newarray[i]);
            continue;
        }

        if (fillidx >= fillchunk->capacity)
        {
            fillchunk = fillchunk->next;
            fillidx = 0;
        }

        double* newptr = fillchunk->slots[fillidx++].v;
        memcpy(newptr, srclanes[i].v, sizeof(DoubleVectorLanes));
        newarray[i].value.vptr = newptr;
        newarray[i].tt.bits = LUA_NANTAG_DOUBLE_VEC;
    }

    LUAU_ASSERT(fillchunk == newtail && fillidx == newtail->capacity);

    t->array = newarray;
    t->sizearray = cap;
    t->marked = uint8_t((t->marked & ~MARK_VEC_DENSE_ARRAY) | MARK_VEC_TABLE_LANES);
    if (t->node == &luaH_dummynode && t->aboundary <= 0)
        t->aboundary = -int(oldboundary);

    L->global->hasdoublevectors = 1;
    luaM_free_(L, hdr, luai_densevecarraybytes(cap), t->memcat);
}

void luaV_freetablelanes(lua_State* L, LuaTable* t)
{
    LUAU_ASSERT((t->marked & MARK_VEC_TABLE_LANES) != 0);
    mruinvalidatetable(L->global, t);

    TableLanes* tl = static_cast<TableLanes*>(luaV_objlanemaperase(L, L->global->objlanes, t));
    LUAU_ASSERT(tl != nullptr);

    freechunkchain(L, t->memcat, tl->chunks);
    luaM_free_(L, tl, sizeof(TableLanes), t->memcat);
    t->marked &= uint8_t(~MARK_VEC_TABLE_LANES);
}

size_t luaV_tablelanebytes(const global_State* g, const LuaTable* t)
{
    if ((t->marked & MARK_VEC_TABLE_LANES) == 0)
        return 0;

    const TableLanes* tl = static_cast<const TableLanes*>(luaV_objlanemapfind(g->objlanes, t));
    if (tl == nullptr)
        return 0;

    size_t bytes = sizeof(TableLanes);
    for (const TableLaneChunk* c = tl->chunks; c != nullptr; c = c->next)
        bytes += tablelanechunkbytes(c->capacity);
    return bytes;
}

void luaV_settabledoublevec(lua_State* L, LuaTable* t, const char* field, double x, double y, double z, double w)
{
    TValue* slot = luaH_setstr(L, t, luaS_new(L, field));
    if (ttisvector(slot))
    {
        double* dstptr = slot->value.vptr;
        LUAU_ASSERT_TABLE_LANES_OWNS(L, t, dstptr);
        dstptr[0] = x;
        dstptr[1] = y;
        dstptr[2] = z;
        dstptr[3] = condvector4(w, 0.0);
        return;
    }

    double* dstptr = alloctablevecslot(L, t);
    dstptr[0] = x;
    dstptr[1] = y;
    dstptr[2] = z;
    dstptr[3] = condvector4(w, 0.0);
    slot->value.vptr = dstptr;
    slot->tt.bits = LUA_NANTAG_DOUBLE_VEC;
}

void luaV_setvectormetatable(lua_State* L, LuaTable* mt)
{
    L->global->mt[LUA_TVECTOR] = mt;
}

// ============================================================================
// UpVal owner-local lane operations
// ============================================================================

void luaV_copyvec2upval(lua_State* L, UpVal* uv, const TValue* src)
{
    LUAU_ASSERT(ttisvector(src));
    L->global->hasdoublevectors = 1;

    if (upisopen(uv))
    {
        TValue* stackbase = uv->v - uv->stackidx;
        lua_State* owner = luaV_getstackowner(stackbase);
        LUAU_ASSERT(owner != nullptr && owner->stack == stackbase && uv->v >= owner->stack && uv->v < owner->stack + owner->stacksize);
        luaV_copyvec2stack_err(L, owner, uv->v, src);
        return;
    }

    const double* srcptr = src->value.vptr;
    DoubleVectorLanes* lanes = uv->u.closed.lanes;
    if (lanes == nullptr)
    {
        lanes = luaV_upvallaneacquire(L, L->global->upvallanereserve);
        if (lanes == nullptr)
            luaD_throw(L, LUA_ERRMEM);
        uv->u.closed.lanes = lanes;
    }

    double* dstptr = lanes->v;
    if (dstptr != srcptr)
        memcpy(dstptr, srcptr, sizeof(DoubleVectorLanes));
    uv->u.closed.value.value.vptr = dstptr;
    uv->u.closed.value.tt.bits = LUA_NANTAG_DOUBLE_VEC;
}

void luaV_closeupvalvec(lua_State* L, UpVal* uv)
{
    // Infallible close: reservation theorem guarantees freecount >= reserved + 1 after unreserving uv.
    LUAU_ASSERT(ttisvector(uv->v));
    LUAU_ASSERT((uv->marked & MARK_UV_RESERVED) == 0);

    const double* srcptr = uv->v->value.vptr;
    DoubleVectorLanes* lanes = luaV_upvallanepop(L->global->upvallanereserve);

    memcpy(lanes->v, srcptr, sizeof(DoubleVectorLanes));
    uv->u.closed.value.value.vptr = lanes->v;
    uv->u.closed.value.tt.bits = LUA_NANTAG_DOUBLE_VEC;
    uv->u.closed.lanes = lanes;
    uv->v = &uv->u.closed.value;
}

// ============================================================================
// Closure, Proto, LuauClass, and LuauObject owner-local lane operations
// ============================================================================

static DoubleVectorLanes* getorcreateobjlanearray(lua_State* L, const void* obj, uint8_t* marked, int count, uint8_t memcat)
{
    LUAU_ASSERT(count > 0);
    if ((*marked & MARK_OBJ_LANES) != 0)
    {
        DoubleVectorLanes* existing = static_cast<DoubleVectorLanes*>(luaV_objlanemapfind(L->global->objlanes, obj));
        LUAU_ASSERT(existing != nullptr);
        return existing;
    }

    DoubleVectorLanes* arr = luaM_trynewarray(L, count, DoubleVectorLanes, memcat);
    if (arr == nullptr)
        luaD_throw(L, LUA_ERRMEM);

    if (!luaV_objlanemapinsert(L, L->global->objlanes, obj, arr))
    {
        luaM_free_(L, arr, size_t(count) * sizeof(DoubleVectorLanes), memcat);
        luaD_throw(L, LUA_ERRMEM);
    }

    *marked |= MARK_OBJ_LANES;
    return arr;
}

static void freeobjlanearray(lua_State* L, const void* obj, uint8_t* marked, int count, uint8_t memcat)
{
    LUAU_ASSERT((*marked & MARK_OBJ_LANES) != 0);
    DoubleVectorLanes* arr = static_cast<DoubleVectorLanes*>(luaV_objlanemaperase(L, L->global->objlanes, obj));
    LUAU_ASSERT(arr != nullptr);
    luaM_freearray(L, arr, count, DoubleVectorLanes, memcat);
    *marked &= uint8_t(~MARK_OBJ_LANES);
}

void luaV_copyvec2closure(lua_State* L, Closure* cl, TValue* dst, const TValue* src)
{
    LUAU_ASSERT(ttisvector(src));
    L->global->hasdoublevectors = 1;
    TValue* base = cl->isC ? cl->c.upvals : cl->l.uprefs;
    ptrdiff_t idx = dst - base;
    LUAU_ASSERT(idx >= 0 && idx < cl->nupvalues);

    const double* srcptr = src->value.vptr;
    if ((cl->marked & MARK_OBJ_LANES) != 0 && ttisvector(dst))
    {
        double* dstptr = dst->value.vptr;
        LUAU_ASSERT(dstptr == static_cast<DoubleVectorLanes*>(luaV_objlanemapfind(L->global->objlanes, cl))[idx].v);
        if (dstptr != srcptr)
            memcpy(dstptr, srcptr, sizeof(DoubleVectorLanes));
        return;
    }

    DoubleVectorLanes* arr = getorcreateobjlanearray(L, cl, &cl->marked, cl->nupvalues, cl->memcat);
    double* dstptr = arr[idx].v;
    if (dstptr != srcptr)
        memcpy(dstptr, srcptr, sizeof(DoubleVectorLanes));
    dst->value.vptr = dstptr;
    dst->tt.bits = LUA_NANTAG_DOUBLE_VEC;
}

void luaV_freeclosurelanes(lua_State* L, Closure* cl)
{
    freeobjlanearray(L, cl, &cl->marked, cl->nupvalues, cl->memcat);
}

static DoubleVectorLanes* ensureprotolanes(lua_State* L, Proto* p)
{
    if (p->klanes == nullptr)
    {
        LUAU_ASSERT(p->sizek > 0);
        p->klanes = luaM_newarray(L, p->sizek, DoubleVectorLanes, p->memcat);
    }
    return p->klanes;
}

void luaV_setprotovec(lua_State* L, Proto* p, int idx, double x, double y, double z, double w)
{
    LUAU_ASSERT(idx >= 0 && idx < p->sizek);
    DoubleVectorLanes* lanes = ensureprotolanes(L, p);
    L->global->hasdoublevectors = 1;
    double* dstptr = lanes[idx].v;
    dstptr[0] = x;
    dstptr[1] = y;
    dstptr[2] = z;
    dstptr[3] = condvector4(w, 0.0);
    p->k[idx].value.vptr = dstptr;
    p->k[idx].tt.bits = LUA_NANTAG_DOUBLE_VEC;
}

void luaV_copyvec2proto(lua_State* L, Proto* p, int idx, const TValue* src)
{
    LUAU_ASSERT(idx >= 0 && idx < p->sizek && ttisvector(src));
    DoubleVectorLanes* lanes = ensureprotolanes(L, p);
    L->global->hasdoublevectors = 1;
    double* dstptr = lanes[idx].v;
    const double* srcptr = src->value.vptr;
    if (dstptr != srcptr)
        memcpy(dstptr, srcptr, sizeof(DoubleVectorLanes));
    p->k[idx].value.vptr = dstptr;
    p->k[idx].tt.bits = LUA_NANTAG_DOUBLE_VEC;
}

void luaV_cloneprotolanes(lua_State* L, Proto* dst, const Proto* src)
{
    LUAU_ASSERT(src->klanes != nullptr && dst->sizek == src->sizek);
    dst->klanes = luaM_newarray(L, dst->sizek, DoubleVectorLanes, dst->memcat);
    L->global->hasdoublevectors = 1;
    memcpy(dst->klanes, src->klanes, size_t(dst->sizek) * sizeof(DoubleVectorLanes));
    for (int i = 0; i < dst->sizek; ++i)
    {
        if (ttisvector(&dst->k[i]))
        {
            LUAU_ASSERT(dst->k[i].value.vptr == src->klanes[i].v);
            dst->k[i].value.vptr = dst->klanes[i].v;
        }
    }
}

void luaV_freeprotolanes(lua_State* L, Proto* p)
{
    if (p->klanes != nullptr)
    {
        luaM_freearray(L, p->klanes, p->sizek, DoubleVectorLanes, p->memcat);
        p->klanes = nullptr;
    }
}

void luaV_copyvec2class(lua_State* L, LuauClass* cls, TValue* dst, const TValue* src)
{
    LUAU_ASSERT(ttisvector(src));
    L->global->hasdoublevectors = 1;
    uint32_t numstatic = cls->numberofmembers - cls->numberofinstancemembers;
    ptrdiff_t idx = dst - cls->staticmembers;
    LUAU_ASSERT(idx >= 0 && uint32_t(idx) < numstatic);

    const double* srcptr = src->value.vptr;
    if ((cls->marked & MARK_OBJ_LANES) != 0 && ttisvector(dst))
    {
        double* dstptr = dst->value.vptr;
        LUAU_ASSERT(dstptr == static_cast<DoubleVectorLanes*>(luaV_objlanemapfind(L->global->objlanes, cls))[idx].v);
        if (dstptr != srcptr)
            memcpy(dstptr, srcptr, sizeof(DoubleVectorLanes));
        return;
    }

    DoubleVectorLanes* arr = getorcreateobjlanearray(L, cls, &cls->marked, int(numstatic), cls->memcat);
    double* dstptr = arr[idx].v;
    if (dstptr != srcptr)
        memcpy(dstptr, srcptr, sizeof(DoubleVectorLanes));
    dst->value.vptr = dstptr;
    dst->tt.bits = LUA_NANTAG_DOUBLE_VEC;
}

void luaV_freeclasslanes(lua_State* L, LuauClass* cls)
{
    uint32_t numstatic = cls->numberofmembers - cls->numberofinstancemembers;
    freeobjlanearray(L, cls, &cls->marked, int(numstatic), cls->memcat);
}

void luaV_copyvec2object(lua_State* L, LuauObject* obj, TValue* dst, const TValue* src)
{
    LUAU_ASSERT(ttisvector(src));
    L->global->hasdoublevectors = 1;
    ptrdiff_t idx = dst - obj->members;
    LUAU_ASSERT(idx >= 0 && uint32_t(idx) < obj->numberofmembers);

    const double* srcptr = src->value.vptr;
    if ((obj->marked & MARK_OBJ_LANES) != 0 && ttisvector(dst))
    {
        double* dstptr = dst->value.vptr;
        LUAU_ASSERT(dstptr == static_cast<DoubleVectorLanes*>(luaV_objlanemapfind(L->global->objlanes, obj))[idx].v);
        if (dstptr != srcptr)
            memcpy(dstptr, srcptr, sizeof(DoubleVectorLanes));
        return;
    }

    DoubleVectorLanes* arr = getorcreateobjlanearray(L, obj, &obj->marked, int(obj->numberofmembers), obj->memcat);
    double* dstptr = arr[idx].v;
    if (dstptr != srcptr)
        memcpy(dstptr, srcptr, sizeof(DoubleVectorLanes));
    dst->value.vptr = dstptr;
    dst->tt.bits = LUA_NANTAG_DOUBLE_VEC;
}

void luaV_freeobjectlanes(lua_State* L, LuauObject* obj)
{
    freeobjlanearray(L, obj, &obj->marked, int(obj->numberofmembers), obj->memcat);
}

void luaV_freelanemap(lua_State* L)
{
    global_State* g = L->global;
    g->lastlanetable[0] = nullptr;
    g->lastlanetable[1] = nullptr;
    g->lasttablelanes[0] = nullptr;
    g->lasttablelanes[1] = nullptr;
    luaV_objlanemapfreeall(L, g->objlanes);
    luaV_upvallanefreeall(L, g->upvallanereserve);
}

#endif // LUA_VECTOR_DOUBLE == 1
