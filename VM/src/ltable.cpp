// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
// This code is based on Lua 5.x implementation licensed under MIT License; see lua_LICENSE.txt for details

/*
 * Implementation of tables (aka arrays, objects, or hash tables).
 *
 * Tables keep the elements in two parts: an array part and a hash part.
 * Integer keys >=1 are all candidates to be kept in the array part. The actual size of the array is the
 * largest n such that at least half the slots between 0 and n are in use.
 * Hash uses a mix of chained scatter table with Brent's variation.
 *
 * A main invariant of these tables is that, if an element is not in its main position (i.e. the original
 * position that its hash gives to it), then the colliding element is in its own main position.
 * Hence even when the load factor reaches 100%, performance remains good.
 *
 * Table keys can be arbitrary values unless they contain NaN. Keys are hashed and compared using raw equality,
 * so even if the key is a userdata with an overridden __eq, it's not used during hash lookups.
 *
 * Each table has a "boundary", defined as the index k where t[k] ~= nil and t[k+1] == nil. The boundary can be
 * computed using a binary search and can be adjusted when the table is modified; crucially, Luau enforces an
 * invariant where the boundary must be in the array part - this enforces a consistent iteration order through the
 * prefix of the table when using pairs(), and allows to implement algorithms that access elements in 1..#t range
 * more efficiently.
 */

#include "ltable.h"

#include "lobject.h"
#include "ldebug.h"
#include "lgc.h"
#include "lmem.h"
#include "lnumutils.h"
#include "ltm.h"

#include <string.h>

// Set this to 1 to change the hash function to something different (and possibly trivial). Useful
// for checking if a Lua program's behavior depends on the hash function.
#define ALT_HASH_FUNCTION (0)

// max size of both array and hash part is 2^MAXBITS
#define MAXBITS 26
#define MAXSIZE (1 << MAXBITS)

LUAU_FASTFLAGVARIABLE(LuauFastTableClear)

static_assert((VECKEYSIDECARMASK & (WHITEBITS | bitmask(BLACKBIT) | bitmask(FIXEDBIT))) == 0, "key sidecar flag overlaps collector metadata");

static_assert(offsetof(LuaNode, val) == 0, "Unexpected Node memory layout, pointer cast in gval2slot is incorrect");

// TKey is bitpacked for memory efficiency so we need to validate bit counts for worst case
static_assert(TKey{{NULL}, 0, LUA_TDEADKEY, 0}.tt == LUA_TDEADKEY, "not enough bits for tt");
static_assert(TKey{{NULL}, 0, LUA_TNIL, MAXSIZE - 1}.next == MAXSIZE - 1, "not enough bits for next");
static_assert(TKey{{NULL}, 0, LUA_TNIL, -(MAXSIZE - 1)}.next == -(MAXSIZE - 1), "not enough bits for next");

// empty hash data points to dummynode so that we can always dereference it
const LuaNode luaH_dummynode = {
    {},                      // value (default-initialized NaNTag = LUA_TNIL)
    {{NULL}, 0, LUA_TNIL, 0} // key
};

#define dummynode (&luaH_dummynode)

// hash is always reduced mod 2^k
#define hashpow2(t, n) (gnode(t, lmod((n), sizenode(t))))

#define hashstr(t, str) hashpow2(t, (ALT_HASH_FUNCTION ? 0x87654321 : 0) ^ (str)->hash)
#define hashboolean(t, p) hashpow2(t, (ALT_HASH_FUNCTION ? 0x87654321 : 0) ^ p)

static LuaNode* hashpointer(const LuaTable* t, const void* p)
{
    // we discard the high 32-bit portion of the pointer on 64-bit platforms as it doesn't carry much entropy anyway
    unsigned int h = unsigned(uintptr_t(p));

    // MurmurHash3 32-bit finalizer
    if (!ALT_HASH_FUNCTION)
    {
        h ^= h >> 16;
        h *= 0x85ebca6bu;
        h ^= h >> 13;
        h *= 0xc2b2ae35u;
        h ^= h >> 16;
    }

    return hashpow2(t, h);
}

static LuaNode* hashpointer96(const LuaTable* t, uint64_t lo, uint32_t hi)
{
    unsigned int h = unsigned(lo) ^ unsigned(lo >> 32) ^ (hi * 0x9e3779b1u);

    if (!ALT_HASH_FUNCTION)
    {
        h ^= h >> 16;
        h *= 0x85ebca6bu;
        h ^= h >> 13;
        h *= 0xc2b2ae35u;
        h ^= h >> 16;
    }

    return hashpow2(t, h);
}

static LuaNode* hashnum(const LuaTable* t, double n)
{
    static_assert(sizeof(double) == sizeof(unsigned int) * 2, "expected a 8-byte double");
    unsigned int i[2];
    memcpy(i, &n, sizeof(i));

    // mask out sign bit to make sure -0 and 0 hash to the same value
    uint32_t h1 = i[0];
    uint32_t h2 = i[1] & 0x7fffffff;

    // finalizer from MurmurHash64B
    const uint32_t m = 0x5bd1e995;

    if (!ALT_HASH_FUNCTION)
    {
        h1 ^= h2 >> 18;
        h1 *= m;
        h2 ^= h1 >> 22;
        h2 *= m;
        h1 ^= h2 >> 17;
        h1 *= m;
        h2 ^= h1 >> 19;
        h2 *= m;
    }

    // ... truncated to 32-bit output (normally hash is equal to (uint64_t(h1) << 32) | h2, but we only really need the lower 32-bit half)
    return hashpow2(t, h2);
}

LUAU_MAYBE_UNUSED static unsigned int vectorhashfloat(const float* v)
{
    uint32_t i0, i1, i2;
    memcpy(&i0, v + 0, sizeof(i0));
    memcpy(&i1, v + 1, sizeof(i1));
    memcpy(&i2, v + 2, sizeof(i2));

    // convert -0 to 0 to make sure they hash to the same value
    i0 = (i0 == 0x80000000) ? 0 : i0;
    i1 = (i1 == 0x80000000) ? 0 : i1;
    i2 = (i2 == 0x80000000) ? 0 : i2;

    // scramble bits to make sure that integer coordinates have entropy in lower bits
    if (!ALT_HASH_FUNCTION)
    {
        i0 ^= i0 >> 17;
        i1 ^= i1 >> 17;
        i2 ^= i2 >> 17;
    }

    // Optimized Spatial Hashing for Collision Detection of Deformable Objects
    unsigned int h = (i0 * 73856093) ^ (i1 * 19349663) ^ (i2 * 83492791);

#if LUA_VECTOR_SIZE == 4
    uint32_t i3;
    memcpy(&i3, v + 3, sizeof(i3));
    i3 = (i3 == 0x80000000) ? 0 : i3;
    i3 ^= i3 >> 17;
    h ^= i3 * 39916801;
#endif

    return h;
}

static LUAU_MAYBE_UNUSED LuaNode* hashvec(const LuaTable* t, const float* v)
{
    return hashpow2(t, vectorhashfloat(v));
}

LUAU_MAYBE_UNUSED static unsigned int vectorhashdouble(const double* v)
{
    uint64_t i0, i1, i2;
    memcpy(&i0, v + 0, sizeof(i0));
    memcpy(&i1, v + 1, sizeof(i1));
    memcpy(&i2, v + 2, sizeof(i2));

    // convert -0 to 0 to make sure they hash to the same value
    i0 = (i0 == 0x8000000000000000ull) ? 0 : i0;
    i1 = (i1 == 0x8000000000000000ull) ? 0 : i1;
    i2 = (i2 == 0x8000000000000000ull) ? 0 : i2;

    // scramble bits to make sure that integer coordinates have entropy in lower bits
    if (!ALT_HASH_FUNCTION)
    {
        i0 ^= i0 >> 32;
        i1 ^= i1 >> 32;
        i2 ^= i2 >> 32;
    }

    // Optimized Spatial Hashing for Collision Detection of Deformable Objects
    unsigned int h = uint32_t(i0 * 73856093) ^ uint32_t(i1 * 19349663) ^ uint32_t(i2 * 83492791);

#if LUA_VECTOR_SIZE == 4
    uint64_t i3;
    memcpy(&i3, v + 3, sizeof(i3));
    i3 = (i3 == 0x8000000000000000ull) ? 0 : i3;
    i3 ^= i3 >> 32;
    h ^= uint32_t(i3 * 39916801);
#endif

    return h;
}

static LUAU_FORCEINLINE unsigned int vectorhash(const LUA_VECTOR_TYPE* v)
{
#if LUA_VECTOR_DOUBLE == 0
    return vectorhashfloat(v);
#else
    return vectorhashdouble(v);
#endif
}

static LUAU_MAYBE_UNUSED LuaNode* hashvec(const LuaTable* t, const double* v)
{
    return hashpow2(t, vectorhashdouble(v));
}

/*
** returns the `main' position of an element in a table (that is, the index
** of its hash value)
*/
static LuaNode* mainposition(const LuaTable* t, const TValue* key)
{
    switch (ttype(key))
    {
    case LUA_TNUMBER:
        return hashnum(t, nvalue(key));
    case LUA_TVECTOR:
        return hashvec(t, vvalue(key));
    case LUA_TSTRING:
        return hashstr(t, tsvalue(key));
    case LUA_TBOOLEAN:
        return hashboolean(t, bvalue(key));
    case LUA_TLIGHTUSERDATA:
        return luai_needslud96sidecar(key) ? hashpointer96(t, luai_ludlo64(key), uint32_t(key->extra)) : hashpointer(t, pvalue(key));
    default:
        if (LUAU_UNLIKELY(ttisfathandle(key)))
            return hashpointer96(t, uint64_t(uintptr_t(gcvalue(key))), uint32_t(key->extra));
        return hashpointer(t, gcvalue(key));
    }
}

static const int LUA_TGCO = -1; // Marker for template dispatch into a generic GCObject* version of a function (not for LUA_TSTRING!)

// For static mainposition dispatch on a known tag (or GCO)
template<int Tag, typename T>
static LUAU_FORCEINLINE LuaNode* mainpositiontagged(const LuaTable* t, T key) = delete;

template<>
LUAU_FORCEINLINE LuaNode* mainpositiontagged<LUA_TBOOLEAN>(const LuaTable* t, int key)
{
    return hashboolean(t, key);
}

template<>
LUAU_FORCEINLINE LuaNode* mainpositiontagged<LUA_TLIGHTUSERDATA>(const LuaTable* t, void* key)
{
    return hashpointer(t, key);
}

template<>
LUAU_FORCEINLINE LuaNode* mainpositiontagged<LUA_TNUMBER>(const LuaTable* t, double key)
{
    return hashnum(t, key);
}

template<>
LUAU_FORCEINLINE LuaNode* mainpositiontagged<LUA_TSTRING>(const LuaTable* t, TString* key)
{
    return hashstr(t, key);
}

template<>
LUAU_FORCEINLINE LuaNode* mainpositiontagged<LUA_TGCO>(const LuaTable* t, GCObject* key)
{
    return hashpointer(t, key);
}

// For static raw equality dispatch on a known tag
template<typename Obj, typename T>
LUAU_FORCEINLINE int rawequalvalue(const Obj* lhs, T rhs) = delete;

template<typename Obj>
LUAU_FORCEINLINE int rawequalvalue(const Obj* lhs, int rhs)
{
    return bvalue(lhs) == rhs;
}

template<typename Obj>
LUAU_FORCEINLINE int rawequalvalue(const Obj* lhs, double rhs)
{
    return luai_numeq(nvalue(lhs), rhs);
}

struct LightUserdataVal
{
    uint64_t lo;
    int extra;
    uint32_t ttbits;
};

template<typename Obj>
LUAU_FORCEINLINE int rawequalvalue(const Obj* lhs, LightUserdataVal rhs)
{
    return lhs->tt.bits == rhs.ttbits && luai_ludlo64(lhs) == rhs.lo && lhs->extra == rhs.extra;
}

struct FatHandleVal
{
    GCObject* gc;
    uint32_t subid;
    uint32_t ttbits;
};

template<typename Obj>
LUAU_FORCEINLINE int rawequalvalue(const Obj* lhs, FatHandleVal rhs)
{
    return lhs->tt.bits == rhs.ttbits && lhs->value.gc == rhs.gc && uint32_t(lhs->extra) == rhs.subid;
}

template<typename Obj>
LUAU_FORCEINLINE int rawequalvalue(const Obj* lhs, const LUA_VECTOR_TYPE* rhs)
{
    return luai_veceq(vvalue(lhs), rhs);
}

LUAU_FORCEINLINE int rawequalvalue(const TValue* lhs, GCObject* rhs)
{
    return !ttisfathandle(lhs) && gcvalue(lhs) == rhs;
}

LUAU_FORCEINLINE int rawequalvalue(const TKey* lhs, GCObject* rhs)
{
    return !issidecarfathandlekey(lhs) && lhs->value.gc == rhs;
}

// Lookup a node in the main position of the key or look through the node chain
template<int Tag, typename T>
static LUAU_FORCEINLINE const TValue* chainsearchtagged(const LuaTable* t, T key, int keytag)
{
    LuaNode* n = mainpositiontagged<Tag>(t, key);

    // check whether `key' is somewhere in the chain
    for (;;)
    {
        if (ttype(gkey(n)) == keytag && rawequalvalue(gkey(n), key))
            return gval(n);

        if (gnext(n) == 0)
            break;
        n += gnext(n);
    }

    return luaO_nilobject;
}

template<typename T>
static int rawfindarray(const LuaTable* t, int startpos, T value, int valuetag)
{
    LUAU_ASSERT(startpos >= 1);

    for (int i = startpos - 1; i < t->sizearray; ++i)
    {
        const TValue* e = &t->array[i];

        if (ttisnil(e))
            break;

        if (ttype(e) == valuetag && rawequalvalue(e, value))
            return i + 1;
    }

    return 0;
}

static LUAU_NOINLINE int rawfindnode(const LuaTable* t, int startpos, const TValue* value)
{
    for (int i = startpos;; i++)
    {
        const TValue* e = chainsearchtagged<LUA_TNUMBER>(t, cast_num(i), LUA_TNUMBER);

        if (ttisnil(e))
            return 0;

        if (luaO_rawequalObj(e, value))
            return i;
    }

    return 0;
}

/*
** returns the index for `key' if `key' is an appropriate key to live in
** the array part of the table, -1 otherwise.
*/
static int arrayindex(double key)
{
    int i;
    luai_num2int(i, key);

    return luai_numeq(cast_num(i), key) ? i : -1;
}

/*
** returns the index of a `key' for table traversals. First goes all
** elements in the array part, then elements in the hash part. The
** beginning of a traversal is signalled by -1.
*/
static int findindex(lua_State* L, LuaTable* t, StkId key)
{
    int i;
    if (ttisnil(key))
        return -1; // first iteration
    int arrsize = t->sizearray;
#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_UNLIKELY(luai_isdensevecarray(t)))
        arrsize = luai_denseveccap(t);
#endif
    i = ttisnumber(key) ? arrayindex(nvalue(key)) : -1;
    if (0 < i && i <= arrsize) // is `key' inside array part?
        return i - 1;          // yes; that's the index (corrected to C)
    else
    {
        LuaNode* n = mainposition(t, key);
        for (;;)
        { // check whether `key' is somewhere in the chain
            // key may be dead already, but it is ok to use it in `next'
            const TKey* nk = gkey(n);
            bool deadmatch = false;
            if (ttype(nk) == LUA_TDEADKEY)
            {
                if (nk->extra < 0)
                {
                    if (ttisfathandle(key))
                    {
                        const TValue* sv = static_cast<const TValue*>(nk->value.p);
                        deadmatch = sv->tt.bits == key->tt.bits && sv->value.gc == key->value.gc && sv->extra == key->extra;
                    }
                }
                else if (iscollectable(key) && !ttisfathandle(key))
                {
                    deadmatch = (nk->value.gc == gcvalue(key));
                }
            }
            if (luaO_rawequalKey(nk, key) || deadmatch)
            {
                i = cast_int(n - gnode(t, 0)); // key index in hash table
                // hash elements are numbered after array ones
                return i + arrsize;
            }
            if (gnext(n) == 0)
                break;
            n += gnext(n);
        }
        luaG_runerror(L, "invalid key to 'next'"); // key not found
    }
}

int luaH_next(lua_State* L, LuaTable* t, StkId key)
{
    int i = findindex(L, t, key); // find original element
#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_UNLIKELY(luai_isdensevecarray(t)))
    {
        const DoubleVectorLanes* lanes = luai_denseveclanes(t);
        int cap = luai_denseveccap(t);
        for (i++; i < cap; i++)
        {
            if (!luai_isdensehole(&lanes[i]))
            {
                setnvalue(key, cast_num(i + 1));
                luaV_copyvecptr2stack(L, key + 1, lanes[i].v);
                return 1;
            }
        }
        for (i -= cap; i < sizenode(t); i++)
        {
            if (!ttisnil(gval(gnode(t, i))))
            {
                getnodekey(L, key, gnode(t, i));
                setobj2s(L, key + 1, gval(gnode(t, i)));
                return 1;
            }
        }
        return 0;
    }
#endif
    for (i++; i < t->sizearray; i++)
    { // try first array part
        if (!ttisnil(&t->array[i]))
        { // a non-nil value?
            setnvalue(key, cast_num(i + 1));
            setobj2s(L, key + 1, &t->array[i]);
            return 1;
        }
    }
    for (i -= t->sizearray; i < sizenode(t); i++)
    { // then hash part
        if (!ttisnil(gval(gnode(t, i))))
        { // a non-nil value?
            getnodekey(L, key, gnode(t, i));
            setobj2s(L, key + 1, gval(gnode(t, i)));
            return 1;
        }
    }
    return 0; // no more elements
}

int luaH_rawfind(LuaTable* t, int startpos, StkId value)
{
#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_UNLIKELY(luai_isdensevecarray(t)))
    {
        int cap = luai_denseveccap(t);
        if (LUAU_UNLIKELY(unsigned(startpos) - 1 >= unsigned(cap)))
        {
            if (t->node == dummynode || startpos < 1)
                return 0;

            return rawfindnode(t, startpos, value);
        }

        if (!ttisvector(value))
            return 0;

        const DoubleVectorLanes* lanes = luai_denseveclanes(t);
        const double* target = vvalue(value);
        for (int i = startpos - 1; i < cap; ++i)
        {
            if (luai_isdensehole(&lanes[i]))
                break;
            if (luai_veceq(lanes[i].v, target))
                return i + 1;
        }
        return 0;
    }
#endif
    // If we start outside the array part, we only need to check the hash part
    if (LUAU_UNLIKELY(unsigned(startpos) - 1 >= unsigned(t->sizearray)))
    {
        if (t->node == dummynode || startpos < 1)
            return 0;

        return rawfindnode(t, startpos, value);
    }

    int index = 0;

    switch (ttype(value))
    {
    case LUA_TNIL:
        break;
    case LUA_TBOOLEAN:
        index = rawfindarray(t, startpos, bvalue(value), LUA_TBOOLEAN);
        break;
    case LUA_TLIGHTUSERDATA:
        index = rawfindarray(t, startpos, LightUserdataVal{luai_ludlo64(value), value->extra, value->tt.bits}, LUA_TLIGHTUSERDATA);
        break;
    case LUA_TNUMBER:
        index = rawfindarray(t, startpos, nvalue(value), LUA_TNUMBER);
        break;
    case LUA_TVECTOR:
        index = rawfindarray(t, startpos, (const LUA_VECTOR_TYPE*)vvalue(value), LUA_TVECTOR);
        break;
    case LUA_TUSERDATA:
        if (ttisfathandle(value))
            index = rawfindarray(t, startpos, FatHandleVal{gcvalue(value), uint32_t(value->extra), value->tt.bits}, LUA_TUSERDATA);
        else
            index = rawfindarray(t, startpos, gcvalue(value), LUA_TUSERDATA);
        break;
    default:
        index = rawfindarray(t, startpos, gcvalue(value), ttype(value));
        break;
    }

    // If we started inside the array part, boundary invariant ensures that key was inside or not in the table at all
    return index;
}

/*
** {=============================================================
** Rehash
** ==============================================================
*/

#define maybesetaboundary(t, boundary) \
    { \
        if (t->aboundary <= 0) \
            t->aboundary = -int(boundary); \
    }

#define getaboundary(t) (t->aboundary < 0 ? -t->aboundary : t->sizearray)

static int computesizes(int nums[], int* narray)
{
    int i;
    int twotoi; // 2^i
    int a = 0;  // number of elements smaller than 2^i
    int na = 0; // number of elements to go to array part
    int n = 0;  // optimal size for array part
    for (i = 0, twotoi = 1; twotoi / 2 < *narray; i++, twotoi *= 2)
    {
        if (nums[i] > 0)
        {
            a += nums[i];
            if (a > twotoi / 2)
            {               // more than half elements present?
                n = twotoi; // optimal size (till now)
                na = a;     // all elements smaller than n will go to array part
            }
        }
        if (a == *narray)
            break; // all elements already counted
    }
    *narray = n;
    LUAU_ASSERT(*narray / 2 <= na && na <= *narray);
    return na;
}

static int countint(double key, int* nums)
{
    int k = arrayindex(key);
    if (0 < k && k <= MAXSIZE)
    {                        // is `key' an appropriate array index?
        nums[ceillog2(k)]++; // count as such
        return 1;
    }
    else
        return 0;
}

static int numusearray(const LuaTable* t, int* nums)
{
    int lg;
    int ttlg;     // 2^lg
    int ause = 0; // summation of `nums'
    int i = 1;    // count to traverse all array keys
    for (lg = 0, ttlg = 1; lg <= MAXBITS; lg++, ttlg *= 2)
    {               // for each slice
        int lc = 0; // counter
        int lim = ttlg;
        if (lim > t->sizearray)
        {
            lim = t->sizearray; // adjust upper limit
            if (i > lim)
                break; // no more elements to count
        }
        // count elements in range (2^(lg-1), 2^lg]
        for (; i <= lim; i++)
        {
            if (!ttisnil(&t->array[i - 1]))
                lc++;
        }
        nums[lg] += lc;
        ause += lc;
    }
    return ause;
}

static int numusehash(const LuaTable* t, int* nums, int* pnasize)
{
    int totaluse = 0; // total number of elements
    int ause = 0;     // summation of `nums'
    int i = sizenode(t);
    while (i--)
    {
        LuaNode* n = &t->node[i];
        if (!ttisnil(gval(n)))
        {
            if (ttisnumber(gkey(n)))
                ause += countint(nvalue(gkey(n)), nums);
            totaluse++;
        }
    }
    *pnasize += ause;
    return totaluse;
}

static int hashslotsused(const LuaTable* t)
{
    int totaluse = 0;
    int i = sizenode(t);

    while (i--)
        totaluse += !ttisnil(gval(&t->node[i]));

    return totaluse;
}

static void setarrayvector(lua_State* L, LuaTable* t, int size)
{
    if (size > MAXSIZE)
        luaG_runerror(L, "table overflow");
    luaM_reallocarray(L, t->array, t->sizearray, size, TValue, t->memcat);
    TValue* array = t->array;
    for (int i = t->sizearray; i < size; i++)
        setnilvalue(&array[i]);
    t->sizearray = size;
}

static void setnodevector(lua_State* L, LuaTable* t, int size)
{
    int lsize;
    if (size == 0)
    {                                           // no elements to hash part?
        t->node = cast_to(LuaNode*, dummynode); // use common `dummynode'
        lsize = 0;
    }
    else
    {
        int i;
        lsize = ceillog2(size);
        if (lsize > MAXBITS)
            luaG_runerror(L, "table overflow");
        size = twoto(lsize);
        t->node = luaM_newarray(L, size, LuaNode, t->memcat);
        for (i = 0; i < size; i++)
        {
            LuaNode* n = gnode(t, i);
            gnext(n) = 0;
            setnilvalue(gkey(n));
            setnilvalue(gval(n));
        }
    }
    t->lsizenode = cast_byte(lsize);
    t->nodemask8 = cast_byte((1 << lsize) - 1);
    t->lastfree = size; // all positions are free
    luai_setveckeysidecar(t, false);
}

static TValue* reinsertnumkey(lua_State* L, LuaTable* t, double n);
static TValue* reinsertoldkey(lua_State* L, LuaTable* t, const LuaNode* old);
static LUAU_NOINLINE void reinsertsidecarhash(lua_State* L, LuaTable* t, const LuaNode* oldnode, int oldsizenode, LuauVectorKeySlot* destsidecar);

#if LUA_VECTOR_DOUBLE == 1
static LUAU_NOINLINE void preparespecialarrayforkey(lua_State* L, LuaTable* t, const TValue* key)
{
    if (luai_isuntypedarray(t))
        luaH_materializeuntyped(L, t);
    else if (luai_isdensevecarray(t) && ttisnumber(key))
    {
        int k;
        double n = nvalue(key);
        luai_num2int(k, n);
        if (luai_numeq(cast_num(k), n) && k >= 1)
            luaH_demotedensevec(L, t);
    }
}

static LUAU_NOINLINE void preparespecialarrayfornum(lua_State* L, LuaTable* t, int key)
{
    if (luai_isuntypedarray(t))
        luaH_materializeuntyped(L, t);
    else if (key >= 1 && luai_isdensevecarray(t))
        luaH_demotedensevec(L, t);
}

static LUAU_NOINLINE void preparespecialarrayforresize(lua_State* L, LuaTable* t, bool demotedense)
{
    if (luai_isuntypedarray(t))
        luaH_materializeuntyped(L, t);
    else if (demotedense && luai_isdensevecarray(t))
        luaH_demotedensevec(L, t);
}
#endif

static void resize(lua_State* L, LuaTable* t, int nasize, int nhsize, bool wantsidecar = false)
{
    LUAU_ASSERT(!hasmetacache(t));

#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_UNLIKELY((t->marked & MARK_VEC_ARRAY_STATE) != 0))
        preparespecialarrayforresize(L, t, nasize != 0);
#endif

    if (nasize > MAXSIZE || nhsize > MAXSIZE)
        luaG_runerror(L, "table overflow");

    // check for node size bit mask overflow and round up requested hash size
    int lsizenode = 0;

    LUAU_ASSERT(nhsize >= 0);
    if (nhsize != 0)
    {
        lsizenode = ceillog2(nhsize);
        if (lsizenode > MAXBITS)
            luaG_runerror(L, "table overflow");

        nhsize = twoto(lsizenode);
    }

    int oldsizearray = t->sizearray;
    int oldsizenode = twoto(t->lsizenode);
    TValue* oldarray = t->array;
    LuaNode* oldnode = t->node;
    bool oldsidecar = luai_hasveckeysidecar(t);
    bool newsidecar = wantsidecar;
    if (!newsidecar && oldsidecar)
    {
        for (int i = 0; i < oldsizenode; ++i)
        {
            if (!ttisnil(gval(oldnode + i)))
            {
                const TKey* k = gkey(oldnode + i);
                if (issidecarkey(k))
                {
                    newsidecar = true;
                    break;
                }
            }
        }
    }

    TValue* newarray = t->array;

    if (nasize != oldsizearray)
    {
        newarray = luaM_newarray(L, nasize, TValue, t->memcat);

        if (nasize < oldsizearray)
        {
            // copy elements from remaining slice
            if (nasize != 0)
                memcpy(newarray, oldarray, nasize * sizeof(TValue));
        }
        else
        {
            // copy old elements
            if (oldsizearray != 0)
                memcpy(newarray, oldarray, oldsizearray * sizeof(TValue));

            // clear new elements
            for (int i = oldsizearray; i < nasize; i++)
                setnilvalue(&newarray[i]);
        }
    }

    LuaNode* newnode = cast_to(LuaNode*, dummynode);

    if (nhsize != 0)
    {
        size_t nodebytes = luaM_arraysize_(L, size_t(nhsize), luai_nodestoragebytes(1, newsidecar));
        // if we allocated a new array part, we have to be careful with hash part allocation failure
        if (oldarray != newarray)
        {
            newnode = static_cast<LuaNode*>(luaM_trynew_(L, nodebytes, t->memcat));

            if (newnode == nullptr)
            {
                luaM_freearray(L, newarray, nasize, TValue, t->memcat);
                luaD_throw(L, LUA_ERRMEM);
            }
        }
        else
        {
            newnode = static_cast<LuaNode*>(luaM_new_(L, nodebytes, t->memcat));
        }

        for (int i = 0; i < nhsize; i++)
        {
            LuaNode* n = &newnode[i];
            gnext(n) = 0;
            setnilvalue(gkey(n));
            setnilvalue(gval(n));
        }
    }

    // update table structure now that all allocations succeeded
    t->array = newarray;
    t->sizearray = nasize;

    t->node = newnode;
    luai_setveckeysidecar(t, nhsize != 0 && newsidecar);
    LuauVectorKeySlot* destsidecar = nhsize && newsidecar ? luai_veckeysidecar(newnode, nhsize) : nullptr;
    t->lsizenode = cast_byte(lsizenode);
    t->nodemask8 = cast_byte((1 << lsizenode) - 1);
    t->lastfree = nhsize; // all positions are free

    // re-insert elements from vanishing array slice
    for (int i = nasize; i < oldsizearray; i++)
    {
        if (!ttisnil(&oldarray[i]))
        {
            // integer number keys from a shrinking slice cannot get into the new array part
            setobj_sametable(L, reinsertnumkey(L, t, cast_num(i + 1)), &oldarray[i]);
        }
    }

    // re-insert elements from hash part
    if (LUAU_UNLIKELY(oldsidecar))
    {
        reinsertsidecarhash(L, t, oldnode, oldsizenode, destsidecar);
    }
    else
    {
        for (int i = oldsizenode - 1; i >= 0; i--)
        {
            LuaNode* old = oldnode + i;
            if (!ttisnil(gval(old)))
            {
                LUAU_ASSERT(!issidecarkey(&old->key));
                setobj_sametable(L, reinsertoldkey(L, t, old), gval(old));
            }
        }
    }

    // make sure we haven't recursively rehashed during element migration
    LUAU_ASSERT(newnode == t->node);
    LUAU_ASSERT(newarray == t->array);

    // free old array
    if (nasize != oldsizearray)
        luaM_freearray(L, oldarray, oldsizearray, TValue, t->memcat);

    // free old node
    if (oldnode != dummynode)
        luaM_free_(L, oldnode, luai_nodestoragebytes(oldsizenode, oldsidecar), t->memcat);
}

// When we already know that new key is an integer number
static int adjustasize(LuaTable* t, int size, int extraintkey)
{
    bool tbound = t->node != dummynode || size < t->sizearray;
    // move the array size up until the boundary is guaranteed to be inside the array part
    while (size + 1 == extraintkey || (tbound && !ttisnil(luaH_getnum(t, size + 1))))
        size++;
    return size;
}

void luaH_resizearray(lua_State* L, LuaTable* t, int nasize)
{
    if (nasize > MAXSIZE)
        luaG_runerror(L, "table overflow");

#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_UNLIKELY((t->marked & MARK_VEC_ARRAY_STATE) != 0))
        preparespecialarrayforresize(L, t, true);
#endif

    int nsize = (t->node == dummynode) ? 0 : sizenode(t);
    int asize = adjustasize(t, nasize, -1);
    resize(L, t, asize, nsize);
}

void luaH_resizehash(lua_State* L, LuaTable* t, int nhsize)
{
#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_UNLIKELY(luai_isuntypedarray(t)))
        luaH_materializeuntyped(L, t);
#endif
    resize(L, t, t->sizearray, nhsize);
}

template<bool IsIntKey>
static void rehash(lua_State* L, LuaTable* t, int newintkey)
{
#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_UNLIKELY((t->marked & MARK_VEC_ARRAY_STATE) != 0))
        preparespecialarrayforresize(L, t, IsIntKey);
#endif
    // insertions of keys that are not integer numbers do not have to rehash the array part
    // this can mean that such key insert will not cause the sparse array/node rebalance, but this is actually less surprising
    if (!IsIntKey)
    {
        int nh = hashslotsused(t) + 1;
        resize(L, t, t->sizearray, nh);
        return;
    }

    // nums[i] = number of keys between 2^(i-1) and 2^i
    int nums[MAXBITS + 1];
    for (int i = 0; i <= MAXBITS; i++)
        nums[i] = 0;

    int nasize = 0;
    int totaluse = 0;

    if (t->sizearray != 0)
    {
        nasize = numusearray(t, nums); // count keys in array part
        totaluse = nasize;             // all those keys are integer keys
    }

    if (t->node != dummynode)
        totaluse += numusehash(t, nums, &nasize); // count keys in hash part

    // count extra key
    if (IsIntKey && 0 < newintkey && newintkey <= MAXSIZE)
    {
        nums[ceillog2(newintkey)]++;
        nasize++;
    }

    totaluse++;

    // compute new size for array part
    int na = computesizes(nums, &nasize);
    int nh = totaluse - na;

    // enforce the boundary invariant; for performance, only do hash lookups if we must
    int nadjusted = adjustasize(t, nasize, newintkey);

    // count how many extra elements belong to array part instead of hash part
    int aextra = nadjusted - nasize;

    if (aextra != 0)
    {
        // we no longer need to store those extra array elements in hash part
        nh -= aextra;

        // because hash nodes are twice as large as array nodes, the memory we saved for hash parts can be used by array part
        // this follows the general sparse array part optimization where array is allocated when 50% occupation is reached
        nasize = nadjusted + aextra;

        // since the size was changed, it's again important to enforce the boundary invariant at the new size
        nasize = adjustasize(t, nasize, newintkey);
    }

    // resize the table to new computed sizes
    resize(L, t, nasize, nh);
}

/*
** }=============================================================
*/

LuaTable* luaH_new(lua_State* L, int narray, int nhash)
{
    LuaTable* t = luaM_newgco(L, LuaTable, sizeof(LuaTable), L->activememcat, LUA_TTABLE);
    luaC_init(L, t, LUA_TTABLE);
    t->metatable = NULL;
    t->tmcache = cast_byte(~0);
    t->array = NULL;
    t->sizearray = 0;
    t->lastfree = 0;
    t->lsizenode = 0;
    t->readonly = 0;
    t->safeenv = 0;
    t->nodemask8 = 0;
    t->node = cast_to(LuaNode*, dummynode);
    if (narray > 0)
        setarrayvector(L, t, narray);
    if (nhash > 0)
        setnodevector(L, t, nhash);
    return t;
}

void luaH_free(lua_State* L, LuaTable* t, lua_Page* page)
{
#if LUA_VECTOR_DOUBLE == 1
    if (t->marked & MARK_VEC_TABLE_LANES)
        luaV_freetablelanes(L, t);
#endif
    if (t->node != dummynode)
        luaM_free_(L, t->node, luai_nodestoragebytes(sizenode(t), luai_hasveckeysidecar(t)), t->memcat);

    if (t->array)
    {
#if LUA_VECTOR_DOUBLE == 1
        if (luai_isdensevecarray(t))
            luaM_free_(L, t->array, luai_densevecarraybytes(luai_denseveccap(t)), t->memcat);
        else if (luai_isuntypedarray(t))
            luaM_freearray(L, t->array, t->aboundary, TValue, t->memcat);
        else
#endif
            if (hasmetacache(t))
            luaM_freearray(L, t->array - TM_N, t->sizearray + TM_N, TValue, t->memcat);
        else
            luaM_freearray(L, t->array, t->sizearray, TValue, t->memcat);
    }

    luaM_freegco(L, t, sizeof(LuaTable), t->memcat, page);
}

static LuaNode* getfreepos(LuaTable* t)
{
#if LUA_VECTOR_DOUBLE == 1
    LUAU_ASSERT(!luai_isuntypedarray(t));
#endif
    while (t->lastfree > 0)
    {
        t->lastfree--;

        LuaNode* n = gnode(t, t->lastfree);
        if (ttisnil(gkey(n)))
            return n;
    }
    return NULL; // could not find a free place
}

static LUAU_FORCEINLINE LuaNode* mainpositionkey(const LuaTable* t, const LuaNode* mp)
{
    const TKey* k = gkey(mp);
    switch (k->tt)
    {
    case LUA_TNUMBER:
        return hashnum(t, nvalue(k));
    case LUA_TVECTOR:
        return hashpow2(t, uint32_t(k->extra));
    case LUA_TSTRING:
        return hashstr(t, tsvalue(k));
    case LUA_TBOOLEAN:
        return hashboolean(t, bvalue(k));
    case LUA_TLIGHTUSERDATA:
        if (LUAU_UNLIKELY(k->extra < 0))
        {
            const TValue* sv = static_cast<const TValue*>(k->value.p);
            return hashpointer96(t, luai_ludlo64(sv), uint32_t(sv->extra));
        }
        return hashpointer(t, pvalue(k));
    case LUA_TUSERDATA:
        if (LUAU_UNLIKELY(k->extra < 0))
        {
            const TValue* sv = static_cast<const TValue*>(k->value.p);
            return hashpointer96(t, uint64_t(uintptr_t(sv->value.gc)), uint32_t(sv->extra));
        }
        return hashpointer(t, gcvalue(k));
    default:
        return hashpointer(t, gcvalue(k));
    }
}

static LuaNode* newcollidingkey(lua_State* L, LuaTable* t, LuaNode* mp, LuaNode* n)
{
    LUAU_ASSERT(n != dummynode);

    LuaNode* othern = mainpositionkey(t, mp);

    // is colliding node out of its main position?
    if (othern != mp)
    {
        // yes, move colliding node into free position
        while (othern + gnext(othern) != mp)
            othern += gnext(othern); // find previous

        gnext(othern) = cast_int(n - othern); // redo the chain with `n' in place of `mp'
        *n = *mp;                             // copy colliding node into free pos. (mp->next also goes)
        if (issidecarkey(&mp->key))
        {
            LUAU_ASSERT(luai_hasveckeysidecar(t));
            LuauVectorKeySlot* sidecar = luai_veckeysidecar(t->node, sizenode(t));
            ptrdiff_t newidx = n - t->node;
            memcpy(sidecar[newidx].v, mp->key.value.p, sizeof(LuauVectorKeySlot));
            n->key.value.p = sidecar[newidx].v;
        }

        if (gnext(mp) != 0)
        {
            gnext(n) += cast_int(mp - n); // correct 'next'
            gnext(mp) = 0;                // now 'mp' is free
        }

        setnilvalue(gval(mp));
        return mp;
    }
    else
    {
        // colliding node is in its own main position
        // new node will go into free position
        if (gnext(mp) != 0)
            gnext(n) = cast_int((mp + gnext(mp)) - n); // chain new position
        else
            LUAU_ASSERT(gnext(n) == 0);
        gnext(mp) = cast_int(n - mp);
        return n;
    }
}

static LUAU_FORCEINLINE void setvectorkey(LuaTable* t, LuaNode* node, LuauVectorKeySlot* sidecar, const LUA_VECTOR_TYPE* src, uint32_t h)
{
    ptrdiff_t slot = node - t->node;
    memcpy(sidecar[slot].v, src, sizeof(LuauVectorKeySlot));
    node->key.value.p = sidecar[slot].v;
    node->key.extra = int(h);
    node->key.tt = LUA_TVECTOR;
}

static LUAU_NOINLINE TValue* newvectorkey(lua_State* L, LuaTable* t, const LUA_VECTOR_TYPE* v)
{
    // Copy lanes onto stack before any resize in case v aliases a table or VM stack slot.
    LUA_VECTOR_TYPE vcopy[4];
    memcpy(vcopy, v, sizeof(vcopy));
    uint32_t h = vectorhash(vcopy);

    if (LUAU_UNLIKELY(!luai_hasveckeysidecar(t)))
    {
        int used = t->node == dummynode ? 0 : hashslotsused(t);
        int nh = t->node == dummynode ? 1 : (sizenode(t) > used ? sizenode(t) : used + 1);
        resize(L, t, t->sizearray, nh, true);
    }

    LuaNode* mp = hashpow2(t, h);
    if (!ttisnil(gval(mp)))
    {
        LuaNode* n = getfreepos(t);
        if (n == nullptr)
        {
            resize(L, t, t->sizearray, hashslotsused(t) + 1, true);
            mp = hashpow2(t, h);
            if (!ttisnil(gval(mp)))
                mp = newcollidingkey(L, t, mp, getfreepos(t));
        }
        else
        {
            mp = newcollidingkey(L, t, mp, n);
        }
    }

    setvectorkey(t, mp, luai_veckeysidecar(t->node, sizenode(t)), vcopy, h);
    LUAU_ASSERT(ttisnil(gval(mp)));
    return gval(mp);
}

static LUAU_FORCEINLINE void setlud96key(LuaTable* t, LuaNode* node, LuauVectorKeySlot* sidecar, const TValue* src)
{
    LUAU_ASSERT(luai_needslud96sidecar(src));
    ptrdiff_t slot = node - t->node;
    memcpy(sidecar[slot].v, src, sizeof(TValue));
    node->key.value.p = sidecar[slot].v;
    node->key.extra = int(LUA_TKEY_LUD96_BIT | uint32_t(fastludtag(src)));
    node->key.tt = LUA_TLIGHTUSERDATA;
}

static LUAU_NOINLINE TValue* newlud96key(lua_State* L, LuaTable* t, const TValue* key)
{
    // Copy TValue onto stack before any resize in case key aliases a table or VM stack slot.
    TValue kcopy = *key;

    if (LUAU_UNLIKELY(!luai_hasveckeysidecar(t)))
    {
        int used = t->node == dummynode ? 0 : hashslotsused(t);
        int nh = t->node == dummynode ? 1 : (sizenode(t) > used ? sizenode(t) : used + 1);
        resize(L, t, t->sizearray, nh, true);
    }

    LuaNode* mp = hashpointer96(t, luai_ludlo64(&kcopy), uint32_t(kcopy.extra));
    if (!ttisnil(gval(mp)))
    {
        LuaNode* n = getfreepos(t);
        if (n == nullptr)
        {
            resize(L, t, t->sizearray, hashslotsused(t) + 1, true);
            mp = hashpointer96(t, luai_ludlo64(&kcopy), uint32_t(kcopy.extra));
            if (!ttisnil(gval(mp)))
                mp = newcollidingkey(L, t, mp, getfreepos(t));
        }
        else
        {
            mp = newcollidingkey(L, t, mp, n);
        }
    }

    setlud96key(t, mp, luai_veckeysidecar(t->node, sizenode(t)), &kcopy);
    LUAU_ASSERT(ttisnil(gval(mp)));
    return gval(mp);
}

static LUAU_FORCEINLINE void setfathandlekey(LuaTable* t, LuaNode* node, LuauVectorKeySlot* sidecar, const TValue* src)
{
    LUAU_ASSERT(ttisfathandle(src));
    ptrdiff_t slot = node - t->node;
    memcpy(sidecar[slot].v, src, sizeof(TValue));
    node->key.value.p = sidecar[slot].v;
    node->key.extra = int(LUA_TKEY_FATHANDLE_BIT | uint32_t(fathandlekind(src)));
    node->key.tt = LUA_TUSERDATA;
}

static LUAU_NOINLINE TValue* newfathandlekey(lua_State* L, LuaTable* t, const TValue* key)
{
    // Copy TValue onto stack before any resize in case key aliases a table or VM stack slot.
    TValue kcopy = *key;

    if (LUAU_UNLIKELY(!luai_hasveckeysidecar(t)))
    {
        int used = t->node == dummynode ? 0 : hashslotsused(t);
        int nh = t->node == dummynode ? 1 : (sizenode(t) > used ? sizenode(t) : used + 1);
        resize(L, t, t->sizearray, nh, true);
    }

    LuaNode* mp = hashpointer96(t, uint64_t(uintptr_t(kcopy.value.gc)), uint32_t(kcopy.extra));
    if (!ttisnil(gval(mp)))
    {
        LuaNode* n = getfreepos(t);
        if (n == nullptr)
        {
            resize(L, t, t->sizearray, hashslotsused(t) + 1, true);
            mp = hashpointer96(t, uint64_t(uintptr_t(kcopy.value.gc)), uint32_t(kcopy.extra));
            if (!ttisnil(gval(mp)))
                mp = newcollidingkey(L, t, mp, getfreepos(t));
        }
        else
        {
            mp = newcollidingkey(L, t, mp, n);
        }
    }

    setfathandlekey(t, mp, luai_veckeysidecar(t->node, sizenode(t)), &kcopy);
    checkliveness(L->global, &kcopy);
    luaC_barriert(L, t, &kcopy);
    LUAU_ASSERT(ttisnil(gval(mp)));
    return gval(mp);
}

/*
** inserts a new key into a hash table; first, check whether key's main
** position is free. If not, check whether colliding node is in its main
** position or not: if it is not, move colliding node to an empty place and
** put new key in its main position; otherwise (colliding node is in its main
** position), new key goes to an empty position.
*/
template<int Tag, bool IsIntKey, typename Key>
static LUAU_NOINLINE TValue* newkeytagged(lua_State* L, LuaTable* t, const TValue* key, Key hashkey, int newintkey)
{
    // enforce boundary invariant
    if (IsIntKey && newintkey == t->sizearray + 1)
    {
        rehash<IsIntKey>(L, t, newintkey); // grow table

        if (unsigned(newintkey) - 1 < unsigned(t->sizearray))
            return &t->array[newintkey - 1];

        // after rehash, numeric keys might be located in the new array part, but won't be found in the node part
        return newkeytagged<Tag, IsIntKey>(L, t, key, hashkey, newintkey);
    }

    LuaNode* mp = mainpositiontagged<Tag>(t, hashkey);

    if (!ttisnil(gval(mp)) || mp == dummynode)
    {
        LuaNode* n = getfreepos(t); // get a free place

        // cannot find a free place?
        if (n == nullptr)
        {
            rehash<IsIntKey>(L, t, newintkey); // grow table

            if (IsIntKey && unsigned(newintkey) - 1 < unsigned(t->sizearray))
                return &t->array[newintkey - 1];

            // after rehash, numeric keys might be located in the new array part, but won't be found in the node part
            return newkeytagged<Tag, IsIntKey>(L, t, key, hashkey, newintkey);
        }

        mp = newcollidingkey(L, t, mp, n);
    }

    if (Tag == LUA_TLIGHTUSERDATA)
    {
        LUAU_ASSERT(!luai_needslud96sidecar(key));
        mp->key.value = key->value;
        mp->key.extra = lightuserdatatag(key);
        mp->key.tt = LUA_TLIGHTUSERDATA;
    }
    else if (Tag != LUA_TGCO)
    {
        mp->key.value = key->value;
        mp->key.extra = 0;
        mp->key.tt = unsigned(Tag) & 0x0fu;
        checkliveness(L->global, key);
    }
    else
    {
        mp->key.value = key->value;
        mp->key.extra = 0;
        mp->key.tt = unsigned(int(key->tt));
        checkliveness(L->global, key);
    }

    if (Tag >= LUA_TSTRING || Tag == LUA_TGCO)
        luaC_barriert(L, t, key);

    LUAU_ASSERT(ttisnil(gval(mp)));
    return gval(mp);
}

// for the table rehash path, we cannot trigger nested rehashing
static TValue* reinsertnumkey(lua_State* L, LuaTable* t, double n)
{
    LuaNode* mp = hashnum(t, n);

    if (!ttisnil(gval(mp)) || mp == dummynode)
        mp = newcollidingkey(L, t, mp, getfreepos(t));

    mp->key.value.n = n;
    mp->key.extra = 0;
    mp->key.tt = LUA_TNUMBER;
    LUAU_ASSERT(ttisnil(gval(mp)));
    return gval(mp);
}

static LUAU_FORCEINLINE TValue* reinsertoldkey(lua_State* L, LuaTable* t, const LuaNode* old)
{
    const TKey* k = &old->key;
    LUAU_ASSERT(!issidecarfathandlekey(k));
    if (k->tt == LUA_TNUMBER)
    {
        int ik;
        double n = nvalue(k);
        luai_num2int(ik, n);
        if (luai_numeq(cast_num(ik), n) && unsigned(ik) - 1 < unsigned(t->sizearray))
            return &t->array[ik - 1];
    }

    LuaNode* mp = mainpositionkey(t, old);

    if (!ttisnil(gval(mp)) || mp == dummynode)
        mp = newcollidingkey(L, t, mp, getfreepos(t));

    mp->key.value = k->value;
    mp->key.extra = k->extra;
    mp->key.tt = k->tt;
    checkliveness(L->global, k);
    if (iscollectable(k) && isblack(obj2gco(t)) && iswhite(k->value.gc))
        luaC_barriertable(L, t, k->value.gc);
    LUAU_ASSERT(ttisnil(gval(mp)));
    return gval(mp);
}

static LUAU_FORCEINLINE TValue* reinsertvectorkey(lua_State* L, LuaTable* t, const LuaNode* old, LuauVectorKeySlot* destsidecar)
{
    LUAU_ASSERT(old->key.tt == LUA_TVECTOR && t->node != dummynode && destsidecar != nullptr);
    uint32_t h = uint32_t(old->key.extra);
    LuaNode* mp = hashpow2(t, h);
    if (!ttisnil(gval(mp)))
        mp = newcollidingkey(L, t, mp, getfreepos(t));

    setvectorkey(t, mp, destsidecar, static_cast<const LUA_VECTOR_TYPE*>(old->key.value.p), h);
    LUAU_ASSERT(ttisnil(gval(mp)));
    return gval(mp);
}

static LUAU_NOINLINE TValue* reinsertlud96key(lua_State* L, LuaTable* t, const LuaNode* old, LuauVectorKeySlot* destsidecar)
{
    LUAU_ASSERT(issidecarludkey(&old->key) && t->node != dummynode && destsidecar != nullptr);
    const TValue* sv = static_cast<const TValue*>(old->key.value.p);
    LuaNode* mp = hashpointer96(t, luai_ludlo64(sv), uint32_t(sv->extra));
    if (!ttisnil(gval(mp)))
        mp = newcollidingkey(L, t, mp, getfreepos(t));

    setlud96key(t, mp, destsidecar, sv);
    LUAU_ASSERT(ttisnil(gval(mp)));
    return gval(mp);
}

static LUAU_NOINLINE TValue* reinsertfathandlekey(lua_State* L, LuaTable* t, const LuaNode* old, LuauVectorKeySlot* destsidecar)
{
    LUAU_ASSERT(issidecarfathandlekey(&old->key) && t->node != dummynode && destsidecar != nullptr);
    const TValue* sv = static_cast<const TValue*>(old->key.value.p);
    LuaNode* mp = hashpointer96(t, uint64_t(uintptr_t(sv->value.gc)), uint32_t(sv->extra));
    if (!ttisnil(gval(mp)))
        mp = newcollidingkey(L, t, mp, getfreepos(t));

    setfathandlekey(t, mp, destsidecar, sv);
    checkliveness(L->global, sv);
    if (isblack(obj2gco(t)) && iswhite(sv->value.gc))
        luaC_barriertable(L, t, sv->value.gc);
    LUAU_ASSERT(ttisnil(gval(mp)));
    return gval(mp);
}

static LUAU_NOINLINE void reinsertsidecarhash(lua_State* L, LuaTable* t, const LuaNode* oldnode, int oldsizenode, LuauVectorKeySlot* destsidecar)
{
    for (int i = oldsizenode - 1; i >= 0; i--)
    {
        const LuaNode* old = oldnode + i;
        if (!ttisnil(gval(old)))
        {
            if (old->key.tt == LUA_TVECTOR)
            {
                // Migrate vector keys in the sidecar with zero allocation and cached hash reuse.
                setobj_sametable(L, reinsertvectorkey(L, t, old, destsidecar), gval(old));
                continue;
            }
            if (LUAU_UNLIKELY(issidecarludkey(&old->key)))
            {
                setobj_sametable(L, reinsertlud96key(L, t, old, destsidecar), gval(old));
                continue;
            }
            if (LUAU_UNLIKELY(issidecarfathandlekey(&old->key)))
            {
                setobj_sametable(L, reinsertfathandlekey(L, t, old, destsidecar), gval(old));
                continue;
            }
            setobj_sametable(L, reinsertoldkey(L, t, old), gval(old));
        }
    }
}

/*
** search function for integers
*/
const TValue* luaH_getnum(LuaTable* t, int key)
{
#if LUA_VECTOR_DOUBLE == 1
    LUAU_ASSERT(!luai_isdensevecarray(t) || unsigned(key) - 1 >= unsigned(luai_denseveccap(t)));
#endif
    // (1 <= key && key <= t->sizearray)
    if (unsigned(key) - 1 < unsigned(t->sizearray))
        return &t->array[key - 1];
    else if (t->node != dummynode)
    {
        double nk = cast_num(key);
        LuaNode* n = hashnum(t, nk);
        for (;;)
        { // check whether `key' is somewhere in the chain
            if (ttisnumber(gkey(n)) && luai_numeq(nvalue(gkey(n)), nk))
                return gval(n); // that's it
            if (gnext(n) == 0)
                break;
            n += gnext(n);
        }
        return luaO_nilobject;
    }
    else
        return luaO_nilobject;
}

/*
** search function for strings
*/
const TValue* luaH_getstr(LuaTable* t, TString* key)
{
    LuaNode* n = hashstr(t, key);
    for (;;)
    { // check whether `key' is somewhere in the chain
        if (ttisstring(gkey(n)) && tsvalue(gkey(n)) == key)
            return gval(n); // that's it
        if (gnext(n) == 0)
            break;
        n += gnext(n);
    }
    return luaO_nilobject;
}

/*
** search function for lightuserdata
*/
const TValue* luaH_getp(LuaTable* t, void* key, int tag)
{
    LuaNode* n = hashpointer(t, key);
    for (;;)
    { // check whether `key' is somewhere in the chain
        const TKey* nk = gkey(n);
        if (ttislightuserdata(nk) && nk->extra >= 0 && pvalue(nk) == key && nk->extra == tag)
            return gval(n); // that's it
        if (gnext(n) == 0)
            break;
        n += gnext(n);
    }
    return luaO_nilobject;
}

static LUAU_NOINLINE const TValue* luaH_getp96(LuaTable* t, const TValue* key)
{
    uint64_t lo = luai_ludlo64(key);
    LuaNode* n = hashpointer96(t, lo, uint32_t(key->extra));
    for (;;)
    {
        const TKey* nk = gkey(n);
        if (issidecarludkey(nk))
        {
            const TValue* sv = static_cast<const TValue*>(nk->value.p);
            if (sv->tt.bits == key->tt.bits && luai_ludlo64(sv) == lo && sv->extra == key->extra)
                return gval(n);
        }
        if (gnext(n) == 0)
            break;
        n += gnext(n);
    }
    return luaO_nilobject;
}

static LUAU_NOINLINE const TValue* luaH_getfathandle(LuaTable* t, const TValue* key)
{
    GCObject* owner = gcvalue(key);
    LuaNode* n = hashpointer96(t, uint64_t(uintptr_t(owner)), uint32_t(key->extra));
    for (;;)
    {
        const TKey* nk = gkey(n);
        if (issidecarfathandlekey(nk))
        {
            const TValue* sv = static_cast<const TValue*>(nk->value.p);
            if (sv->tt.bits == key->tt.bits && sv->value.gc == owner && sv->extra == key->extra)
                return gval(n);
        }
        if (gnext(n) == 0)
            break;
        n += gnext(n);
    }
    return luaO_nilobject;
}

const TValue* luaH_getvectorinline(const LuaTable* t, const LUA_VECTOR_TYPE* v)
{
    uint32_t h = vectorhash(v);
    LuaNode* node = hashpow2(t, h);
    for (;;)
    {
        if (node->key.tt == LUA_TVECTOR && uint32_t(node->key.extra) == h && luai_veceq(static_cast<const LUA_VECTOR_TYPE*>(node->key.value.p), v))
            return gval(node);
        int next = gnext(node);
        if (next == 0)
            return luaO_nilobject;
        node += next;
    }
}

/*
** main search function
*/
static LUAU_FORCEINLINE const TValue* getimpl(LuaTable* t, const TValue* key)
{
    if (ttisvector(key))
        return luaH_getvectorinline(t, vvalue(key));
    if (ttisstring(key))
        return luaH_getstr(t, tsvalue(key));

    if (ttisnumber(key))
    {
        int k;
        double n = nvalue(key);
        luai_num2int(k, n);
        if (luai_numeq(cast_num(k), n)) // index is int?
            return luaH_getnum(t, k);   // use specialized version

        return chainsearchtagged<LUA_TNUMBER>(t, n, LUA_TNUMBER);
    }

    switch (ttype(key))
    {
    case LUA_TNIL:
        return luaO_nilobject;
    case LUA_TBOOLEAN:
        return chainsearchtagged<LUA_TBOOLEAN>(t, bvalue(key), LUA_TBOOLEAN);
    case LUA_TLIGHTUSERDATA:
        if (LUAU_UNLIKELY(luai_needslud96sidecar(key)))
            return luaH_getp96(t, key);
        return luaH_getp(t, pvalue(key), lightuserdatatag(key)); // special search function with tag comparison
    default:
        if (LUAU_UNLIKELY(ttisfathandle(key)))
            return luaH_getfathandle(t, key);
        return chainsearchtagged<LUA_TGCO>(t, gcvalue(key), ttype(key));
    }
}

const TValue* luaH_get(LuaTable* t, const TValue* key)
{
    return getimpl(t, key);
}

static LUAU_FORCEINLINE TValue* newkeyimpl(lua_State* L, LuaTable* t, const TValue* key)
{
    switch (ttype(key))
    {
    case LUA_TNIL:
        luaG_runerror(L, "table index is nil");
        break;
    case LUA_TBOOLEAN:
        return newkeytagged<LUA_TBOOLEAN, false>(L, t, key, bvalue(key), -1);
    case LUA_TLIGHTUSERDATA:
        if (LUAU_UNLIKELY(luai_needslud96sidecar(key)))
            return newlud96key(L, t, key);
        return newkeytagged<LUA_TLIGHTUSERDATA, false>(L, t, key, pvalue(key), -1);
    case LUA_TNUMBER:
    {
        double n = nvalue(key);

        if (luai_numisnan(n))
            luaG_runerror(L, "table index is NaN");

        int k;
        luai_num2int(k, n);
        if (luai_numeq(cast_num(k), n))
        {
            if (k > 0)
                return newkeytagged<LUA_TNUMBER, true>(L, t, key, n, k);
        }

        return newkeytagged<LUA_TNUMBER, false>(L, t, key, n, -1);
    }
    case LUA_TVECTOR:
        if (luai_vecisnan(vvalue(key)))
            luaG_runerror(L, "table index contains NaN");

        return newvectorkey(L, t, vvalue(key));
    case LUA_TSTRING:
        return newkeytagged<LUA_TSTRING, false>(L, t, key, tsvalue(key), -1);
    default:
        if (LUAU_UNLIKELY(ttisfathandle(key)))
            return newfathandlekey(L, t, key);
        return newkeytagged<LUA_TGCO, false>(L, t, key, gcvalue(key), -1);
    }
}

TValue* luaH_set(lua_State* L, LuaTable* t, const TValue* key)
{
#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_UNLIKELY((t->marked & MARK_VEC_ARRAY_STATE) != 0))
        preparespecialarrayforkey(L, t, key);
#endif
    const TValue* p = getimpl(t, key);
    invalidateTMcache(t);
    if (p != luaO_nilobject)
        return cast_to(TValue*, p);
    else
        return newkeyimpl(L, t, key);
}

TValue* luaH_newkey(lua_State* L, LuaTable* t, const TValue* key)
{
#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_UNLIKELY((t->marked & MARK_VEC_ARRAY_STATE) != 0))
        preparespecialarrayforkey(L, t, key);
#endif
    return newkeyimpl(L, t, key);
}

TValue* luaH_setnum(lua_State* L, LuaTable* t, int key)
{
    // (1 <= key && key <= t->sizearray)
    if (unsigned(key) - 1 < unsigned(t->sizearray))
        return &t->array[key - 1];
#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_UNLIKELY((t->marked & MARK_VEC_ARRAY_STATE) != 0))
    {
        preparespecialarrayfornum(L, t, key);
        if (unsigned(key) - 1 < unsigned(t->sizearray))
            return &t->array[key - 1];
    }
#endif
    // hash fallback
    const TValue* p = luaH_getnum(t, key);
    if (p != luaO_nilobject)
        return cast_to(TValue*, p);
    else
    {
        double n = cast_num(key);

        TValue k;
        setnvalue(&k, n);
        if (key > 0)
            return newkeytagged<LUA_TNUMBER, true>(L, t, &k, n, key);
        return newkeytagged<LUA_TNUMBER, false>(L, t, &k, n, -1);
    }
}

TValue* luaH_setstr(lua_State* L, LuaTable* t, TString* key)
{
    const TValue* p = luaH_getstr(t, key);
    invalidateTMcache(t);
    if (p != luaO_nilobject)
        return cast_to(TValue*, p);
    else
    {
#if LUA_VECTOR_DOUBLE == 1
        if (LUAU_UNLIKELY(luai_isuntypedarray(t)))
            luaH_materializeuntyped(L, t);
#endif
        TValue k;
        setsvalue(L, &k, key);
        return newkeytagged<LUA_TSTRING, false>(L, t, &k, key, -1);
    }
}

TValue* luaH_setp(lua_State* L, LuaTable* t, void* key, int tag)
{
    LUAU_ASSERT(unsigned(tag) < LUA_LUTAG_LIMIT);
    const TValue* p = luaH_getp(t, key, tag);
    if (p != luaO_nilobject)
        return cast_to(TValue*, p);
    else
    {
#if LUA_VECTOR_DOUBLE == 1
        if (LUAU_UNLIKELY(luai_isuntypedarray(t)))
            luaH_materializeuntyped(L, t);
#endif
        TValue k;
        setpvalue(&k, key, tag);
        return newkeytagged<LUA_TLIGHTUSERDATA, false>(L, t, &k, key, -1);
    }
}

static int updateaboundary(LuaTable* t, int boundary)
{
    if (boundary < t->sizearray && ttisnil(&t->array[boundary - 1]))
    {
        if (boundary >= 2 && !ttisnil(&t->array[boundary - 2]))
        {
            maybesetaboundary(t, boundary - 1);
            return boundary - 1;
        }
    }
    else if (boundary + 1 < t->sizearray && !ttisnil(&t->array[boundary]) && ttisnil(&t->array[boundary + 1]))
    {
        maybesetaboundary(t, boundary + 1);
        return boundary + 1;
    }

    return 0;
}

/*
** Try to find a boundary in table `t'. A `boundary' is an integer index
** such that t[i] is non-nil and t[i+1] is nil (and 0 if t[1] is nil).
*/
int luaH_getn(LuaTable* t)
{
#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_UNLIKELY(luai_isuntypedarray(t)))
        return 0;

    if (LUAU_UNLIKELY(luai_isdensevecarray(t)))
    {
        DenseVecArrayHeader* hdr = luai_densevechdr(t);
        DoubleVectorLanes* lanes = reinterpret_cast<DoubleVectorLanes*>(hdr + 1);
        int cap = hdr->capacity;
        int boundary = hdr->boundary;

        if (boundary > 0)
        {
            if (!luai_isdensehole(&lanes[cap - 1]))
                return cap;
            if (boundary < cap && !luai_isdensehole(&lanes[boundary - 1]) && luai_isdensehole(&lanes[boundary]))
                return boundary;
            if (boundary <= cap && luai_isdensehole(&lanes[boundary - 1]))
            {
                if (boundary >= 2 && !luai_isdensehole(&lanes[boundary - 2]))
                {
                    hdr->boundary = boundary - 1;
                    return boundary - 1;
                }
            }
            else if (boundary + 1 < cap && !luai_isdensehole(&lanes[boundary]) && luai_isdensehole(&lanes[boundary + 1]))
            {
                hdr->boundary = boundary + 1;
                return boundary + 1;
            }
        }

        if (cap > 0 && luai_isdensehole(&lanes[cap - 1]))
        {
            DoubleVectorLanes* base = lanes;
            int rest = cap;
            while (int half = rest >> 1)
            {
                base = luai_isdensehole(&base[half]) ? base : base + half;
                rest -= half;
            }
            int found = !luai_isdensehole(base) + int(base - lanes);
            hdr->boundary = found;
            return found;
        }

        return cap;
    }
#endif
    int boundary = getaboundary(t);

    if (boundary > 0)
    {
        if (!ttisnil(&t->array[t->sizearray - 1]) && t->node == dummynode)
            return t->sizearray; // fast-path: the end of the array in `t' already refers to a boundary
        if (boundary < t->sizearray && !ttisnil(&t->array[boundary - 1]) && ttisnil(&t->array[boundary]))
            return boundary; // fast-path: boundary already refers to a boundary in `t'

        int foundboundary = updateaboundary(t, boundary);
        if (foundboundary > 0)
            return foundboundary;
    }

    int j = t->sizearray;

    if (j > 0 && ttisnil(&t->array[j - 1]))
    {
        // "branchless" binary search from Array Layouts for Comparison-Based Searching, Paul Khuong, Pat Morin, 2017.
        // note that clang is cmov-shy on cmovs around memory operands, so it will compile this to a branchy loop.
        TValue* base = t->array;
        int rest = j;
        while (int half = rest >> 1)
        {
            base = ttisnil(&base[half]) ? base : base + half;
            rest -= half;
        }
        int boundary = !ttisnil(base) + int(base - t->array);
        maybesetaboundary(t, boundary);
        return boundary;
    }
    else
    {
        // validate boundary invariant
        LUAU_ASSERT(t->node == dummynode || ttisnil(luaH_getnum(t, j + 1)));
        return j;
    }
}

LuaTable* luaH_clone(lua_State* L, LuaTable* tt)
{
    LuaTable* t = luaM_newgco(L, LuaTable, sizeof(LuaTable), L->activememcat, LUA_TTABLE);
    luaC_init(L, t, LUA_TTABLE);
    t->metatable = tt->metatable;
    t->tmcache = tt->tmcache;
    t->array = NULL;
    t->sizearray = 0;
    t->lsizenode = 0;
    t->nodemask8 = 0;
    t->readonly = 0;
    t->safeenv = 0;
    t->node = cast_to(LuaNode*, dummynode);
    t->lastfree = 0;

#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_UNLIKELY(luai_isuntypedarray(tt)))
    {
        LUAU_ASSERT(tt->node == dummynode && tt->sizearray == 0);
        int cap = tt->aboundary;
        t->array = luaM_newarray(L, cap, TValue, t->memcat);
        t->aboundary = cap;
        t->marked |= MARK_VEC_UNTYPED_ARRAY;
        return t;
    }

    if (LUAU_UNLIKELY(luai_isdensevecarray(tt)))
    {
        int cap = luai_denseveccap(tt);
        size_t bytes = luai_densevecarraybytes(cap);
        void* buf = luaM_new_(L, bytes, t->memcat);
        memcpy(buf, tt->array, bytes);
        t->array = static_cast<TValue*>(buf);
        t->marked |= MARK_VEC_DENSE_ARRAY;
        L->global->hasdoublevectors = 1;
    }
    else
#endif
        if (tt->sizearray)
    {
        t->array = luaM_newarray(L, tt->sizearray, TValue, t->memcat);
        maybesetaboundary(t, getaboundary(tt));
        t->sizearray = tt->sizearray;

        memcpy(t->array, tt->array, t->sizearray * sizeof(TValue));
    }

    if (tt->node != dummynode)
    {
        int size = 1 << tt->lsizenode;
        bool hassidecar = luai_hasveckeysidecar(tt);
        size_t nodebytes = luaM_arraysize_(L, size_t(size), luai_nodestoragebytes(1, hassidecar));
        LuaNode* newnode = static_cast<LuaNode*>(luaM_new_(L, nodebytes, t->memcat));
        memcpy(newnode, tt->node, nodebytes);
        if (LUAU_UNLIKELY(hassidecar))
        {
            LuauVectorKeySlot* newsidecar = luai_veckeysidecar(newnode, size);
            for (int i = 0; i < size; ++i)
            {
                if (issidecarkey(&newnode[i].key) || (newnode[i].key.tt == LUA_TDEADKEY && newnode[i].key.extra < 0))
                    newnode[i].key.value.p = newsidecar[i].v;
            }
            luai_setveckeysidecar(t, true);
        }
        t->node = newnode;
        t->lsizenode = tt->lsizenode;
        t->nodemask8 = tt->nodemask8;
        t->lastfree = tt->lastfree;
    }

#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_UNLIKELY((tt->marked & MARK_VEC_TABLE_LANES) != 0))
        luaV_clonetablelanes(L, t, tt);
#endif

    return t;
}

void luaH_clear(LuaTable* tt)
{
#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_UNLIKELY(luai_isuntypedarray(tt)))
    {
        LUAU_ASSERT(tt->node == dummynode && tt->sizearray == 0);
        tt->tmcache = cast_byte(~0);
        return;
    }

    if (LUAU_UNLIKELY(luai_isdensevecarray(tt)))
    {
        DenseVecArrayHeader* hdr = luai_densevechdr(tt);
        DoubleVectorLanes* lanes = reinterpret_cast<DoubleVectorLanes*>(hdr + 1);
        int cap = hdr->capacity;
        for (int i = 0; i < cap; ++i)
            luai_setdensehole(&lanes[i]);
        hdr->boundary = 0;

        if (tt->node != dummynode)
        {
            int size = sizenode(tt);
            tt->lastfree = size;

            if (FFlag::LuauFastTableClear)
            {
                for (int i = 0; i < size; ++i)
                {
                    tt->node[i].val = luaH_dummynode.val;
                    tt->node[i].key = luaH_dummynode.key;
                }
            }
            else
            {
                for (int i = 0; i < size; ++i)
                {
                    LuaNode* n = gnode(tt, i);
                    setnilvalue(gkey(n));
                    setnilvalue(gval(n));
                    gnext(n) = 0;
                }
            }
        }

        tt->tmcache = cast_byte(~0);
        return;
    }
#endif
    // clear array part
    if (FFlag::LuauFastTableClear)
    {
        for (int i = 0; i < tt->sizearray; ++i)
        {
            tt->array[i] = luaH_dummynode.val;
        }
    }
    else
    {
        for (int i = 0; i < tt->sizearray; ++i)
        {
            setnilvalue(&tt->array[i]);
        }
    }

    maybesetaboundary(tt, 0);

    // clear hash part
    if (tt->node != dummynode)
    {
        int size = sizenode(tt);
        tt->lastfree = size;

        if (FFlag::LuauFastTableClear)
        {
            for (int i = 0; i < size; ++i)
            {
                tt->node[i].val = luaH_dummynode.val;
                tt->node[i].key = luaH_dummynode.key;
            }
        }
        else
        {
            for (int i = 0; i < size; ++i)
            {
                LuaNode* n = gnode(tt, i);
                setnilvalue(gkey(n));
                setnilvalue(gval(n));
                gnext(n) = 0;
            }
        }
    }

    // back to empty -> no tag methods present
    tt->tmcache = cast_byte(~0);
}

void luaH_setreadonly(lua_State* L, LuaTable* t, bool readonly)
{
    if (luaH_getreadonly(t) == (readonly ? 1 : 0))
        return;

    if (readonly)
    {
        t->readonly = 1;

        // check if this table is likely to be used as a metatable
        if (t->node == dummynode)
            return;

        // collect all metamethods
        TValue metamethods[TM_N];
        bool found = false;
        uint8_t tmcache = 0;

        for (int i = 0; i < TM_N; i++)
        {
            const TValue* val = luaH_getstr(t, L->global->tmname[i]);
#if LUA_VECTOR_DOUBLE == 1
            if (LUAU_UNLIKELY(ttisvector(val)))
            {
                // Skip array-prefix metamethod cache when any metamethod is an owner-local double vector.
                found = false;
                for (int j = i; j < TM_N; j++)
                {
                    if (j <= TM_EQ && ttisnil(luaH_getstr(t, L->global->tmname[j])))
                        tmcache |= cast_byte(1u << j);
                }
                break;
            }
#endif
            setobj(L, &metamethods[TM_N - (i + 1)], val); // metamethods will be stored in reverse
            bool hasValue = !ttisnil(val);
            found |= hasValue;

            if (i <= TM_EQ && !hasValue)
                tmcache |= cast_byte(1u << i);
        }

        // update the metamethod presence cache
        t->tmcache = tmcache;

#if LUA_VECTOR_DOUBLE == 1
        if (LUAU_UNLIKELY(luai_hasdensevecstate(t)))
            found = false;
#endif

        // if there are metamethods, place the metamethod cache before the array elements
        if (found)
        {
            // if allocation fails, the optimization is skipped instead of erroring as an error might be unexpected from a table freeze
            if (TValue* newarray = luaM_trynewarray(L, t->sizearray + TM_N, TValue, t->memcat))
            {
                TValue* oldarray = t->array;

                if (t->sizearray != 0)
                    memcpy(newarray + TM_N, oldarray, t->sizearray * sizeof(TValue));

                memcpy(newarray, metamethods, sizeof(metamethods));
                t->array = newarray + TM_N;
                t->readonly |= 2;

                luaM_freearray(L, oldarray, t->sizearray, TValue, t->memcat);
            }
        }
    }
    else
    {
        // if we have a metamethod cache, transform the array part back to the original layout (or delete when sizearray is 0)
        if (hasmetacache(t))
        {
            TValue* oldarray = t->array;
            TValue* newarray = nullptr;

            if (t->sizearray != 0)
            {
                newarray = luaM_newarray(L, t->sizearray, TValue, t->memcat);
                memcpy(newarray, oldarray, t->sizearray * sizeof(TValue));
            }

            t->array = newarray;
            luaM_freearray(L, oldarray - TM_N, t->sizearray + TM_N, TValue, t->memcat);
        }

        t->readonly = 0;
    }
}

int luaH_getreadonly(LuaTable* t)
{
    return t->readonly != 0 ? 1 : 0;
}

#if LUA_VECTOR_DOUBLE == 1
LuaTable* luaH_newuntypedarray(lua_State* L, int narray)
{
    if (narray < DENSE_UNTYPED_MIN_SIZE)
        return luaH_new(L, narray, 0);

    if (narray > MAXSIZE)
        luaG_runerror(L, "table overflow");

    LuaTable* t = luaM_newgco(L, LuaTable, sizeof(LuaTable), L->activememcat, LUA_TTABLE);
    luaC_init(L, t, LUA_TTABLE);
    t->metatable = NULL;
    t->tmcache = cast_byte(~0);
    t->array = NULL;
    t->sizearray = 0;
    t->lastfree = 0;
    t->lsizenode = 0;
    t->readonly = 0;
    t->safeenv = 0;
    t->nodemask8 = 0;
    t->node = cast_to(LuaNode*, dummynode);

    t->array = luaM_newarray(L, narray, TValue, t->memcat);
    t->aboundary = narray;
    t->marked |= MARK_VEC_UNTYPED_ARRAY;
    return t;
}

LuaTable* luaH_newdensevecarray(lua_State* L, int narray, const double* initvec)
{
    if (narray <= 0)
        return luaH_new(L, 0, 0);

    if (initvec && luai_isdenseholeval(initvec))
    {
        LuaTable* t = luaH_new(L, narray, 0);
        TValue tmp;
        tmp.value.vptr = const_cast<double*>(initvec);
        tmp.tt.bits = LUA_NANTAG_DOUBLE_VEC;
        luaV_filltablearrvec(L, t, narray, &tmp);
        return t;
    }

    if (narray > MAXSIZE)
        luaG_runerror(L, "table overflow");

    DoubleVectorLanes initcopy;
    if (initvec)
        memcpy(initcopy.v, initvec, sizeof(DoubleVectorLanes));

    LuaTable* t = luaM_newgco(L, LuaTable, sizeof(LuaTable), L->activememcat, LUA_TTABLE);
    luaC_init(L, t, LUA_TTABLE);
    t->metatable = NULL;
    t->tmcache = cast_byte(~0);
    t->array = NULL;
    t->sizearray = 0;
    t->lastfree = 0;
    t->lsizenode = 0;
    t->readonly = 0;
    t->safeenv = 0;
    t->nodemask8 = 0;
    t->node = cast_to(LuaNode*, dummynode);

    size_t lanebytes = luaM_arraysize_(L, size_t(narray), sizeof(DoubleVectorLanes));
    if (lanebytes > SIZE_MAX - sizeof(DenseVecArrayHeader))
        luaG_runerror(L, "table overflow");

    DenseVecArrayHeader* hdr = static_cast<DenseVecArrayHeader*>(luaM_new_(L, sizeof(DenseVecArrayHeader) + lanebytes, t->memcat));
    hdr->capacity = narray;
    hdr->boundary = initvec ? narray : 0;
    hdr->pad[0] = 0;
    hdr->pad[1] = 0;
    hdr->pad[2] = 0;

    DoubleVectorLanes* lanes = reinterpret_cast<DoubleVectorLanes*>(hdr + 1);
    if (initvec)
    {
        for (int i = 0; i < narray; ++i)
            memcpy(lanes[i].v, initcopy.v, sizeof(DoubleVectorLanes));
    }
    else
    {
        for (int i = 0; i < narray; ++i)
            luai_setdensehole(&lanes[i]);
    }

    t->array = reinterpret_cast<TValue*>(hdr);
    t->marked |= MARK_VEC_DENSE_ARRAY;
    L->global->hasdoublevectors = 1;
    return t;
}

void luaH_materializeuntyped(lua_State* L, LuaTable* t)
{
    (void)L;
    LUAU_ASSERT(luai_isuntypedarray(t) && t->sizearray == 0 && t->node == dummynode);

    int cap = t->aboundary;
    TValue* arr = t->array;
    for (int i = 0; i < cap; ++i)
        setnilvalue(&arr[i]);

    t->sizearray = cap;
    t->aboundary = 0;
    t->marked &= uint8_t(~MARK_VEC_UNTYPED_ARRAY);
}

static void materializeuntypedtodensevec(lua_State* L, LuaTable* t)
{
    LUAU_ASSERT(luai_isuntypedarray(t) && t->sizearray == 0 && t->node == dummynode);

    int cap = t->aboundary;
    TValue* oldarray = t->array;

    size_t lanebytes = luaM_arraysize_(L, size_t(cap), sizeof(DoubleVectorLanes));
    if (lanebytes > SIZE_MAX - sizeof(DenseVecArrayHeader))
        luaG_runerror(L, "table overflow");

    DenseVecArrayHeader* hdr = static_cast<DenseVecArrayHeader*>(luaM_new_(L, sizeof(DenseVecArrayHeader) + lanebytes, t->memcat));
    hdr->capacity = cap;
    hdr->boundary = 0;
    hdr->pad[0] = 0;
    hdr->pad[1] = 0;
    hdr->pad[2] = 0;

    DoubleVectorLanes* lanes = reinterpret_cast<DoubleVectorLanes*>(hdr + 1);
    for (int i = 0; i < cap; ++i)
        luai_setdensehole(&lanes[i]);

    t->array = reinterpret_cast<TValue*>(hdr);
    t->aboundary = 0;
    t->marked = uint8_t((t->marked & ~MARK_VEC_UNTYPED_ARRAY) | MARK_VEC_DENSE_ARRAY);
    L->global->hasdoublevectors = 1;

    luaM_freearray(L, oldarray, cap, TValue, t->memcat);
}

void luaH_growdensevec(lua_State* L, LuaTable* t, int mincap)
{
    LUAU_ASSERT(luai_isdensevecarray(t) && t->sizearray == 0);
    if (mincap > MAXSIZE)
        luaG_runerror(L, "table overflow");

    DenseVecArrayHeader* oldhdr = luai_densevechdr(t);
    int oldcap = oldhdr->capacity;
    if (mincap <= oldcap)
        return;

    int newcap = oldcap > 0 ? oldcap : 4;
    while (newcap < mincap)
    {
        if (newcap > MAXSIZE / 2)
        {
            newcap = mincap;
            break;
        }
        newcap *= 2;
    }

    size_t lanebytes = luaM_arraysize_(L, size_t(newcap), sizeof(DoubleVectorLanes));
    if (lanebytes > SIZE_MAX - sizeof(DenseVecArrayHeader))
        luaG_runerror(L, "table overflow");

    DenseVecArrayHeader* newhdr = static_cast<DenseVecArrayHeader*>(luaM_new_(L, sizeof(DenseVecArrayHeader) + lanebytes, t->memcat));
    memcpy(newhdr, oldhdr, luai_densevecarraybytes(oldcap));
    newhdr->capacity = newcap;

    DoubleVectorLanes* lanes = reinterpret_cast<DoubleVectorLanes*>(newhdr + 1);
    for (int i = oldcap; i < newcap; ++i)
        luai_setdensehole(&lanes[i]);

    t->array = reinterpret_cast<TValue*>(newhdr);
    luaM_free_(L, oldhdr, luai_densevecarraybytes(oldcap), t->memcat);
}

void luaH_demotedensevec(lua_State* L, LuaTable* t)
{
    luaV_demotedensevectable(L, t);
}

bool luaH_getnum_into(lua_State* L, LuaTable* t, int key, TValue* dst)
{
    if (LUAU_UNLIKELY(luai_isdensevecarray(t)))
    {
        int cap = luai_denseveccap(t);
        if (unsigned(key) - 1 < unsigned(cap))
        {
            const DoubleVectorLanes* lane = &luai_denseveclanes(t)[key - 1];
            if (luai_isdensehole(lane))
                return false;
            luaV_copyvecptr2stack(L, dst, lane->v);
            return true;
        }
    }

    const TValue* res = luaH_getnum(t, key);
    if (ttisnil(res))
        return false;
    setobj2s(L, dst, res);
    return true;
}

bool luaH_get_into(lua_State* L, LuaTable* t, const TValue* key, TValue* dst)
{
    if (LUAU_UNLIKELY(luai_isdensevecarray(t)) && ttisnumber(key))
    {
        int k;
        double n = nvalue(key);
        luai_num2int(k, n);
        if (luai_numeq(cast_num(k), n))
            return luaH_getnum_into(L, t, k, dst);
    }

    const TValue* res = getimpl(t, key);
    if (ttisnil(res))
        return false;
    setobj2s(L, dst, res);
    return true;
}

void luaH_setnum_val(lua_State* L, LuaTable* t, int key, const TValue* val)
{
    if (LUAU_UNLIKELY(luai_isuntypedarray(t)))
    {
        if (ttisnil(val))
            return;

        if (ttisvector(val) && !luai_isdenseholeval(val->value.vptr) && unsigned(key) - 1 < unsigned(t->aboundary))
        {
            DoubleVectorLanes lanescopy;
            memcpy(lanescopy.v, val->value.vptr, sizeof(DoubleVectorLanes));
            materializeuntypedtodensevec(L, t);
            DenseVecArrayHeader* hdr = luai_densevechdr(t);
            DoubleVectorLanes* lanes = reinterpret_cast<DoubleVectorLanes*>(hdr + 1);
            memcpy(lanes[key - 1].v, lanescopy.v, sizeof(DoubleVectorLanes));
            if (key == 1 && hdr->boundary == 0)
                hdr->boundary = 1;
            return;
        }

        luaH_materializeuntyped(L, t);
        setobj2table(L, t, luaH_setnum(L, t, key), val);
        return;
    }

    if (t->sizearray == 0 && !luai_hasdensevecstate(t) && t->node == dummynode && key >= 1 && key <= 4 && ttisvector(val) &&
        !luai_isdenseholeval(val->value.vptr))
    {
        const int initcap = 4;
        DoubleVectorLanes lanescopy;
        memcpy(lanescopy.v, val->value.vptr, sizeof(DoubleVectorLanes));

        size_t bytes = luai_densevecarraybytes(initcap);
        DenseVecArrayHeader* hdr = static_cast<DenseVecArrayHeader*>(luaM_new_(L, bytes, t->memcat));
        hdr->capacity = initcap;
        hdr->boundary = (key == 1) ? 1 : 0;
        hdr->pad[0] = 0;
        hdr->pad[1] = 0;
        hdr->pad[2] = 0;

        DoubleVectorLanes* lanes = reinterpret_cast<DoubleVectorLanes*>(hdr + 1);
        for (int i = 0; i < initcap; ++i)
            luai_setdensehole(&lanes[i]);
        memcpy(lanes[key - 1].v, lanescopy.v, sizeof(DoubleVectorLanes));

        t->array = reinterpret_cast<TValue*>(hdr);
        t->marked |= MARK_VEC_DENSE_ARRAY;
        L->global->hasdoublevectors = 1;
        return;
    }

    if (LUAU_UNLIKELY(luai_isdensevecarray(t)))
    {
        if (key >= 1)
        {
            DenseVecArrayHeader* hdr = luai_densevechdr(t);
            int cap = hdr->capacity;
            if (key <= cap)
            {
                DoubleVectorLanes* lanes = reinterpret_cast<DoubleVectorLanes*>(hdr + 1);
                if (ttisnil(val))
                {
                    luai_setdensehole(&lanes[key - 1]);
                    return;
                }
                if (ttisvector(val) && !luai_isdenseholeval(val->value.vptr))
                {
                    double* dst = lanes[key - 1].v;
                    const double* src = val->value.vptr;
                    if (dst != src)
                        memcpy(dst, src, sizeof(DoubleVectorLanes));
                    return;
                }
                luaH_demotedensevec(L, t);
                setobj2table(L, t, &t->array[key - 1], val);
                return;
            }

            if (ttisnil(val))
                return;

            int growlimit = cap < 8 ? 16 : (cap <= MAXSIZE / 2 ? cap * 2 : MAXSIZE);
            if (t->node == dummynode && ttisvector(val) && !luai_isdenseholeval(val->value.vptr) && key <= growlimit)
            {
                DoubleVectorLanes lanescopy;
                memcpy(lanescopy.v, val->value.vptr, sizeof(DoubleVectorLanes));
                luaH_growdensevec(L, t, key);
                hdr = luai_densevechdr(t);
                DoubleVectorLanes* lanes = reinterpret_cast<DoubleVectorLanes*>(hdr + 1);
                memcpy(lanes[key - 1].v, lanescopy.v, sizeof(DoubleVectorLanes));
                if (hdr->boundary == cap && key == cap + 1)
                    hdr->boundary = key;
                return;
            }

            luaH_demotedensevec(L, t);
            setobj2table(L, t, luaH_setnum(L, t, key), val);
            return;
        }

        // Non-positive integer keys go straight to hash without demoting dense array
        setobj2table(L, t, luaH_setnum(L, t, key), val);
        return;
    }

    setobj2table(L, t, luaH_setnum(L, t, key), val);
}

void luaH_set_val(lua_State* L, LuaTable* t, const TValue* key, const TValue* val)
{
    if (ttisnumber(key))
    {
        int k;
        double n = nvalue(key);
        luai_num2int(k, n);
        if (luai_numeq(cast_num(k), n))
        {
            luaH_setnum_val(L, t, k, val);
            return;
        }
    }

    setobj2table(L, t, luaH_set(L, t, key), val);
}
#endif
