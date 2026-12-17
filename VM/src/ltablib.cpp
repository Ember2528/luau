// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
// This code is based on Lua 5.x implementation licensed under MIT License; see lua_LICENSE.txt for details
#include "lualib.h"

#include "lapi.h"
#include "lnumutils.h"
#include "lstate.h"
#include "ltable.h"
#include "lstring.h"
#include "lgc.h"
#include "ldebug.h"
#include "lvm.h"

LUAU_FASTFLAG(LuauNoOverflows)

static int foreachi(lua_State* L)
{
    luaL_checktype(L, 1, LUA_TTABLE);
    luaL_checktype(L, 2, LUA_TFUNCTION);
    int i;
    int n = lua_objlen(L, 1);
    for (i = 1; i <= n; i++)
    {
        lua_pushvalue(L, 2);   // function
        lua_pushinteger(L, i); // 1st argument
        lua_rawgeti(L, 1, i);  // 2nd argument
        lua_call(L, 2, 1);
        if (!lua_isnil(L, -1))
            return 1;
        lua_pop(L, 1); // remove nil result
    }
    return 0;
}

static int foreach (lua_State* L)
{
    luaL_checktype(L, 1, LUA_TTABLE);
    luaL_checktype(L, 2, LUA_TFUNCTION);
    lua_pushnil(L); // first key
    while (lua_next(L, 1))
    {
        lua_pushvalue(L, 2);  // function
        lua_pushvalue(L, -3); // key
        lua_pushvalue(L, -3); // value
        lua_call(L, 2, 1);
        if (!lua_isnil(L, -1))
            return 1;
        lua_pop(L, 2); // remove value and result
    }
    return 0;
}

static int maxn(lua_State* L)
{
    double max = 0;
    luaL_checktype(L, 1, LUA_TTABLE);

    LuaTable* t = hvalue(L->base);

#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_UNLIKELY(luai_isdensevecarray(t)))
    {
        const DoubleVectorLanes* lanes = luai_denseveclanes(t);
        int cap = luai_denseveccap(t);
        for (int i = 0; i < cap; i++)
        {
            if (!luai_isdensehole(&lanes[i]))
                max = i + 1;
        }
    }
    else
#endif
        for (int i = 0; i < t->sizearray; i++)
        {
            if (!ttisnil(&t->array[i]))
                max = i + 1;
        }

    for (int i = 0; i < sizenode(t); i++)
    {
        LuaNode* n = gnode(t, i);

        if (!ttisnil(gval(n)) && ttisnumber(gkey(n)))
        {
            double v = nvalue(gkey(n));

            if (v > max)
                max = v;
        }
    }

    lua_pushnumber(L, max);
    return 1;
}

static int getn(lua_State* L)
{
    luaL_checktype(L, 1, LUA_TTABLE);
    lua_pushinteger(L, lua_objlen(L, 1));
    return 1;
}

static bool shouldsparsemove(LuaTable* src, LuaTable* dst, int n)
{
    const int minsparsemoveelems = 32;
    if (n <= minsparsemoveelems)
        return false;

    int srcelems = src->sizearray + sizenode(src);
    int dstelems = dst->sizearray + sizenode(dst);
    int maxelems = srcelems > dstelems ? srcelems : dstelems;
    if (LUAU_LIKELY(n / 2 <= maxelems))
        return false;

#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_UNLIKELY(((src->marked | dst->marked) & MARK_VEC_ARRAY_STATE) != 0))
    {
        int srcarr = luai_isdensevecarray(src) ? luai_denseveccap(src) : (luai_isuntypedarray(src) ? src->aboundary : src->sizearray);
        int dstarr = luai_isdensevecarray(dst) ? luai_denseveccap(dst) : (luai_isuntypedarray(dst) ? dst->aboundary : dst->sizearray);
        srcelems = srcarr + sizenode(src);
        dstelems = dstarr + sizenode(dst);
        maxelems = srcelems > dstelems ? srcelems : dstelems;
        return n / 2 > maxelems;
    }
#endif
    return true;
}

static bool tovalidintkey(lua_State* L, int idx, int f, int e, int* result)
{
    if (lua_type(L, idx) == LUA_TNUMBER)
    {
        double nkey = lua_tonumber(L, idx);

        if (nkey >= f && nkey <= e)
        {
            luai_num2int(*result, nkey);
            return luai_numeq(cast_num(*result), nkey);
        }
    }

    return false;
}

#if LUA_VECTOR_DOUBLE == 1
static LUAU_NOINLINE bool moveelements_dense(LuaTable* src, LuaTable* dst, int f, int t, int n)
{
    int srccap = luai_denseveccap(src);
    int dstcap = luai_denseveccap(dst);
    if (unsigned(f) - 1 < unsigned(srccap) && unsigned(t) - 1 < unsigned(dstcap) && unsigned(f) - 1 + unsigned(n) <= unsigned(srccap) &&
        unsigned(t) - 1 + unsigned(n) <= unsigned(dstcap))
    {
        memmove(&luai_denseveclanes(dst)[t - 1], &luai_denseveclanes(src)[f - 1], size_t(n) * sizeof(DoubleVectorLanes));
        return true;
    }
    return false;
}
#endif

static void moveelements(lua_State* L, int srct, int dstt, int f, int e, int t, bool sparsemove)
{
    LuaTable* src = hvalue(L->base + (srct - 1));
    LuaTable* dst = hvalue(L->base + (dstt - 1));

    if (dst->readonly)
        luaG_readonlyerror(L);

    int n = e - f + 1; // number of elements to move

    if (LUAU_LIKELY(
            unsigned(f) - 1 < unsigned(src->sizearray) && unsigned(t) - 1 < unsigned(dst->sizearray) &&
            unsigned(f) - 1 + unsigned(n) <= unsigned(src->sizearray) && unsigned(t) - 1 + unsigned(n) <= unsigned(dst->sizearray)
        ))
    {
        TValue* srcarray = src->array;
        TValue* dstarray = dst->array;

        luaC_barrierfast(L, dst);

        if (t > e || t <= f || (dstt != srct && dst != src))
        {
#if LUA_VECTOR_DOUBLE == 1
            if (LUAU_LIKELY((src->marked & MARK_VEC_TABLE_LANES) == 0))
            {
                for (int i = 0; i < n; ++i)
                    setobj(L, &dstarray[t + i - 1], &srcarray[f + i - 1]);
            }
            else
            {
                for (int i = 0; i < n; ++i)
                    setobj2tablearr(L, dst, t + i - 1, &srcarray[f + i - 1]);
            }
#else
            for (int i = 0; i < n; ++i)
            {
                TValue* s = &srcarray[f + i - 1];
                TValue* d = &dstarray[t + i - 1];
                setobj2table(L, dst, d, s);
            }
#endif
        }
        else
        {
#if LUA_VECTOR_DOUBLE == 1
            if (LUAU_LIKELY((src->marked & MARK_VEC_TABLE_LANES) == 0))
            {
                for (int i = n - 1; i >= 0; i--)
                    setobj(L, &dstarray[(t + i) - 1], &srcarray[(f + i) - 1]);
            }
            else
            {
                for (int i = n - 1; i >= 0; i--)
                    setobj2tablearr(L, dst, (t + i) - 1, &srcarray[(f + i) - 1]);
            }
#else
            for (int i = n - 1; i >= 0; i--)
            {
                TValue* s = &srcarray[(f + i) - 1];
                TValue* d = &dstarray[(t + i) - 1];
                setobj2table(L, dst, d, s);
            }
#endif
        }
    }
#if LUA_VECTOR_DOUBLE == 1
    else if (LUAU_UNLIKELY(luai_isdensevecarray(src) && luai_isdensevecarray(dst)) && moveelements_dense(src, dst, f, t, n))
    {
        return;
    }
#endif
    else if (sparsemove)
    {
        int srcta = lua_absindex(L, srct);
        int dstta = lua_absindex(L, dstt);

        int te = t + (n - 1);

        // temporary table to hold elements from source that are being moved
        lua_newtable(L);

        // collect integer key elements that are being moved
        for (int iter = 0; (iter = lua_rawiter(L, srcta, iter)) != -1;)
        {
            int ikey = 0;
            if (tovalidintkey(L, -2, f, e, &ikey))
                lua_rawseti(L, -3, ikey); // pops value
            else
                lua_pop(L, 1); // pop value

            lua_pop(L, 1); // pop key
        }

        // clear the destination range
        for (int iter = 0; (iter = lua_rawiter(L, dstta, iter)) != -1;)
        {
            int ikey = 0;
            if (tovalidintkey(L, -2, t, te, &ikey))
            {
                lua_pushnil(L);
                lua_rawseti(L, dstta, ikey);
            }

            lua_pop(L, 2);
        }

        // copy the elements from the temporary table to the destination table
        for (int iter = 0; (iter = lua_rawiter(L, -1, iter)) != -1;)
        {
            int ikey = lua_tointeger(L, -2);
            lua_rawseti(L, dstta, ikey - f + t);
            lua_pop(L, 1);
        }

        lua_pop(L, 1);
    }
    else
    {
        if (t > e || t <= f || dst != src)
        {
            for (int i = 0; i < n; ++i)
            {
                lua_rawgeti(L, srct, f + i);
                lua_rawseti(L, dstt, t + i);
            }
        }
        else
        {
            for (int i = n - 1; i >= 0; i--)
            {
                lua_rawgeti(L, srct, f + i);
                lua_rawseti(L, dstt, t + i);
            }
        }
    }
}

static int tinsert(lua_State* L)
{
    luaL_checktype(L, 1, LUA_TTABLE);
    int n = lua_objlen(L, 1);
    int pos; // where to insert new element
    switch (lua_gettop(L))
    {
    case 2:
    {                // called with only 2 arguments
        pos = n + 1; // insert new element at the end
        break;
    }
    case 3:
    {
        pos = luaL_checkinteger(L, 2); // 2nd argument is the position

        // move up elements if necessary
        if (1 <= pos && pos <= n)
            moveelements(L, 1, 1, pos, n, pos + 1, /* sparsemove */ false);
        break;
    }
    default:
    {
        luaL_error(L, "wrong number of arguments to 'insert'");
    }
    }
    lua_rawseti(L, 1, pos); // t[pos] = v
    return 0;
}

static int tremove(lua_State* L)
{
    luaL_checktype(L, 1, LUA_TTABLE);
    int n = lua_objlen(L, 1);
    int pos = luaL_optinteger(L, 2, n);

    if (!(1 <= pos && pos <= n)) // position is outside bounds?
        return 0;                // nothing to remove
    lua_rawgeti(L, 1, pos);      // result = t[pos]

    moveelements(L, 1, 1, pos + 1, n, pos, /* sparsemove */ false);

    lua_pushnil(L);
    lua_rawseti(L, 1, n); // t[n] = nil
    return 1;
}

/*
** Copy elements (1[f], ..., 1[e]) into (tt[t], tt[t+1], ...). Whenever
** possible, copy in increasing order, which is better for rehashing.
** "possible" means destination after original range, or smaller
** than origin, or copying to another table.
*/
#if LUA_VECTOR_DOUBLE == 1
static LUAU_NOINLINE void growspecialdstformove(lua_State* L, LuaTable* src, LuaTable* dst, int f, int t, int n)
{
    if (luai_isdensevecarray(dst))
    {
        int dstcap = luai_denseveccap(dst);
        if (t > 0 && (t - 1) <= dstcap && (t - 1 + n) > dstcap)
        {
            if (luai_isdensevecarray(src))
                luaH_growdensevec(L, dst, t - 1 + n);
            else
                luaH_resizearray(L, dst, t - 1 + n);
        }
    }
    else if (luai_isuntypedarray(dst))
    {
        if (t > 0 && (t - 1) <= dst->aboundary)
        {
            if (luai_isdensevecarray(src))
            {
                int srccap = luai_denseveccap(src);
                if (unsigned(f) - 1 < unsigned(srccap) && unsigned(f) - 1 + unsigned(n) <= unsigned(srccap))
                {
                    int targetcap = (t - 1 + n) > dst->aboundary ? (t - 1 + n) : dst->aboundary;
                    luaH_materializeuntypedtodensevec(L, dst, targetcap);
                    return;
                }
            }
            if ((t - 1 + n) > dst->aboundary)
                luaH_resizearray(L, dst, t - 1 + n);
        }
    }
}
#endif

static int tmove(lua_State* L)
{
    luaL_checktype(L, 1, LUA_TTABLE);
    int f = luaL_checkinteger(L, 2);
    int e = luaL_checkinteger(L, 3);
    int t = luaL_checkinteger(L, 4);
    int tt = !lua_isnoneornil(L, 5) ? 5 : 1; // destination table
    luaL_checktype(L, tt, LUA_TTABLE);

    if (e >= f)
    { // otherwise, nothing to move
        luaL_argcheck(L, f > 0 || e < INT_MAX + f, 3, "too many elements to move");
        int n = e - f + 1; // number of elements to move
        luaL_argcheck(L, t <= INT_MAX - n + 1, 4, "destination wrap around");

        LuaTable* dst = hvalue(L->base + (tt - 1));

        if (dst->readonly) // also checked in moveelements, but this blocks resizes of r/o tables
            luaG_readonlyerror(L);

        bool sparsemove = shouldsparsemove(hvalue(L->base), dst, n);

        if (t > 0 && (t - 1) + n > dst->sizearray)
        {
#if LUA_VECTOR_DOUBLE == 1
            if (LUAU_UNLIKELY((dst->marked & MARK_VEC_ARRAY_STATE) != 0))
            {
                growspecialdstformove(L, hvalue(L->base), dst, f, t, n);
            }
            else if ((t - 1) <= dst->sizearray)
            { // grow the destination table array
                luaH_resizearray(L, dst, t - 1 + n);
            }
#else
            if ((t - 1) <= dst->sizearray)
            { // grow the destination table array
                luaH_resizearray(L, dst, t - 1 + n);
            }
#endif
        }

        moveelements(L, 1, tt, f, e, t, sparsemove);
    }
    lua_pushvalue(L, tt); // return destination table
    return 1;
}

static void addfield(lua_State* L, luaL_Strbuf* b, int i, LuaTable* t)
{
    if (t && (FFlag::LuauNoOverflows ? unsigned(i) - 1 : unsigned(i - 1)) < unsigned(t->sizearray) && ttisstring(&t->array[i - 1]))
    {
        TString* ts = tsvalue(&t->array[i - 1]);
        luaL_addlstring(b, getstr(ts), ts->len);
    }
    else
    {
        int tt = lua_rawgeti(L, 1, i);
        if (tt != LUA_TSTRING && tt != LUA_TNUMBER)
            luaL_error(L, "invalid value (%s) at index %d in table for 'concat'", luaL_typename(L, -1), i);
        luaL_addvalue(b);
    }
}

static int tconcat(lua_State* L)
{
    size_t lsep;
    const char* sep = luaL_optlstring(L, 2, "", &lsep);
    luaL_checktype(L, 1, LUA_TTABLE);
    int i = luaL_optinteger(L, 3, 1);
    int last = luaL_opt(L, luaL_checkinteger, 4, lua_objlen(L, 1));

    LuaTable* t = hvalue(L->base);

    luaL_Strbuf b;
    luaL_buffinit(L, &b);
    for (; i < last; i++)
    {
        addfield(L, &b, i, t);
        if (lsep != 0)
            luaL_addlstring(&b, sep, lsep);
    }
    if (i == last) // add last value (if interval was not empty)
        addfield(L, &b, i, t);
    luaL_pushresult(&b);
    return 1;
}

static int tpack(lua_State* L)
{
    int n = lua_gettop(L);    // number of elements to pack
    lua_createtable(L, n, 1); // create result table

    LuaTable* t = hvalue(L->top - 1);

#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_LIKELY(L->stacklanes == nullptr))
    {
        for (int i = 0; i < n; ++i)
            setobj(L, &t->array[i], L->base + i);
    }
    else
    {
        for (int i = 0; i < n; ++i)
            setobj2tablearr(L, t, i, L->base + i);
    }
#else
    for (int i = 0; i < n; ++i)
    {
        TValue* e = &t->array[i];
        setobj2table(L, t, e, L->base + i);
    }
#endif

    // t.n = number of elements
    TValue* nv = luaH_setstr(L, t, luaS_newliteral(L, "n"));
    setnvalue(nv, n);

    return 1; // return table
}

static int tunpack(lua_State* L)
{
    luaL_checktype(L, 1, LUA_TTABLE);
    LuaTable* t = hvalue(L->base);

    int i = luaL_optinteger(L, 2, 1);
    int e = luaL_opt(L, luaL_checkinteger, 3, lua_objlen(L, 1));
    if (i > e)
        return 0;                 // empty range
    unsigned n = (unsigned)e - i; // number of elements minus 1 (avoid overflows)
    if (n >= (unsigned int)INT_MAX || !lua_checkstack(L, (int)(++n)))
        luaL_error(L, "too many results to unpack");

    // fast-path: direct array-to-stack copy
    if (i == 1 && int(n) <= t->sizearray)
    {
#if LUA_VECTOR_DOUBLE == 1
        if (LUAU_LIKELY((t->marked & MARK_VEC_TABLE_LANES) == 0))
        {
            for (i = 0; i < int(n); i++)
                setobj2s_novec(L, L->top + i, &t->array[i]);
        }
        else
        {
            for (i = 0; i < int(n); i++)
                setobj2s(L, L->top + i, &t->array[i]);
        }
#else
        for (i = 0; i < int(n); i++)
            setobj2s(L, L->top + i, &t->array[i]);
#endif
        L->top += n;
    }
#if LUA_VECTOR_DOUBLE == 1
    else if (i == 1 && LUAU_UNLIKELY(luai_isdensevecarray(t)) && int(n) <= luai_denseveccap(t))
    {
        const DoubleVectorLanes* lanes = luai_denseveclanes(t);
        for (i = 0; i < int(n); i++)
        {
            if (luai_isdensehole(&lanes[i]))
                setnilvalue(L->top + i);
            else
                luaV_copyvecptr2stack(L, L->top + i, lanes[i].v);
        }
        L->top += n;
        return (int)n;
    }
#endif
    else
    {
        // push arg[i..e - 1] (to avoid overflows)
        for (; i < e; i++)
            lua_rawgeti(L, 1, i);
        lua_rawgeti(L, 1, e); // push last element
    }
    return (int)n;
}

typedef int (*SortPredicate)(lua_State* L, const TValue* l, const TValue* r);

static int sort_func(lua_State* L, const TValue* l, const TValue* r)
{
    LUAU_ASSERT(L->top == L->base + 2); // table, function

    setobj2s(L, L->top, &L->base[1]);
    setobj2s(L, L->top + 1, l);
    setobj2s(L, L->top + 2, r);
    L->top += 3; // safe because of LUA_MINSTACK guarantee
    luaD_call(L, L->top - 3, 1);
    L->top -= 1; // maintain stack depth

    return !l_isfalse(L->top);
}

inline void sort_swap(lua_State* L, LuaTable* t, int i, int j)
{
    TValue* arr = t->array;
    int n = t->sizearray;
    LUAU_ASSERT(unsigned(i) < unsigned(n) && unsigned(j) < unsigned(n)); // contract maintained in sort_less after predicate call

    // no barrier required because both elements are in the array before and after the swap
#if LUA_VECTOR_DOUBLE == 1
    // Same-table TValues keep their existing owner-local lane pointers when swapped in place.
    TValue temp;
    setobj_sametable(L, &temp, &arr[i]);
    setobj_sametable(L, &arr[i], &arr[j]);
    setobj_sametable(L, &arr[j], &temp);
#else
    TValue temp;
    setobj2s(L, &temp, &arr[i]);
    setobj2table(L, t, &arr[i], &arr[j]);
    setobj2table(L, t, &arr[j], &temp);
#endif
}

inline int sort_less(lua_State* L, LuaTable* t, int i, int j, SortPredicate pred)
{
    TValue* arr = t->array;
    int n = t->sizearray;
    LUAU_ASSERT(unsigned(i) < unsigned(n) && unsigned(j) < unsigned(n)); // contract maintained in sort_less after predicate call

    int res = pred(L, &arr[i], &arr[j]);

    // predicate call may resize the table, which is invalid
    if (t->sizearray != n)
        luaL_error(L, "table modified during sorting");

    return res;
}

static void sort_siftheap(lua_State* L, LuaTable* t, int l, int u, SortPredicate pred, int root)
{
    LUAU_ASSERT(l <= u);
    int count = u - l + 1;

    // process all elements with two children
    while (root * 2 + 2 < count)
    {
        int left = root * 2 + 1, right = root * 2 + 2;
        int next = root;
        next = sort_less(L, t, l + next, l + left, pred) ? left : next;
        next = sort_less(L, t, l + next, l + right, pred) ? right : next;

        if (next == root)
            break;

        sort_swap(L, t, l + root, l + next);
        root = next;
    }

    // process last element if it has just one child
    int lastleft = root * 2 + 1;
    if (lastleft == count - 1 && sort_less(L, t, l + root, l + lastleft, pred))
        sort_swap(L, t, l + root, l + lastleft);
}

static void sort_heap(lua_State* L, LuaTable* t, int l, int u, SortPredicate pred)
{
    LUAU_ASSERT(l <= u);
    int count = u - l + 1;

    for (int i = count / 2 - 1; i >= 0; --i)
        sort_siftheap(L, t, l, u, pred, i);

    for (int i = count - 1; i > 0; --i)
    {
        sort_swap(L, t, l, l + i);
        sort_siftheap(L, t, l, l + i - 1, pred, 0);
    }
}

static void sort_rec(lua_State* L, LuaTable* t, int l, int u, int limit, SortPredicate pred)
{
    // sort range [l..u] (inclusive, 0-based)
    while (l < u)
    {
        // if the limit has been reached, quick sort is going over the permitted nlogn complexity, so we fall back to heap sort
        if (limit == 0)
            return sort_heap(L, t, l, u, pred);

        // sort elements a[l], a[(l+u)/2] and a[u]
        // note: this simultaneously acts as a small sort and a median selector
        if (sort_less(L, t, u, l, pred)) // a[u] < a[l]?
            sort_swap(L, t, u, l);       // swap a[l] - a[u]
        if (u - l == 1)
            break;                       // only 2 elements
        int m = l + ((u - l) >> 1);      // midpoint
        if (sort_less(L, t, m, l, pred)) // a[m]<a[l]?
            sort_swap(L, t, m, l);
        else if (sort_less(L, t, u, m, pred)) // a[u]<a[m]?
            sort_swap(L, t, m, u);
        if (u - l == 2)
            break; // only 3 elements

        // here l, m, u are ordered; m will become the new pivot
        int p = u - 1;
        sort_swap(L, t, m, u - 1); // pivot is now (and always) at u-1

        // a[l] <= P == a[u-1] <= a[u], only need to sort from l+1 to u-2
        int i = l;
        int j = u - 1;
        for (;;)
        { // invariant: a[l..i] <= P <= a[j..u]
            // repeat ++i until a[i] >= P
            while (sort_less(L, t, ++i, p, pred))
            {
                if (i >= u)
                    luaL_error(L, "invalid order function for sorting");
            }
            // repeat --j until a[j] <= P
            while (sort_less(L, t, p, --j, pred))
            {
                if (j <= l)
                    luaL_error(L, "invalid order function for sorting");
            }
            if (j < i)
                break;
            sort_swap(L, t, i, j);
        }

        // swap pivot a[p] with a[i], which is the new midpoint
        sort_swap(L, t, p, i);

        // adjust limit to allow 1.5 log2N recursive steps
        limit = (limit >> 1) + (limit >> 2);

        // a[l..i-1] <= a[i] == P <= a[i+1..u]
        // sort smaller half recursively; the larger half is sorted in the next loop iteration
        if (i - l < u - i)
        {
            sort_rec(L, t, l, i - 1, limit, pred);
            l = i + 1;
        }
        else
        {
            sort_rec(L, t, i + 1, u, limit, pred);
            u = i - 1;
        }
    }
}

static int tsort(lua_State* L)
{
    luaL_checktype(L, 1, LUA_TTABLE);
    LuaTable* t = hvalue(L->base);
    int n = luaH_getn(t);
    if (t->readonly)
        luaG_readonlyerror(L);

    SortPredicate pred = luaV_lessthan;
    if (!lua_isnoneornil(L, 2)) // is there a 2nd argument?
    {
        luaL_checktype(L, 2, LUA_TFUNCTION);
        pred = sort_func;
    }
    lua_settop(L, 2); // make sure there are two arguments

    if (n > 1)
    {
#if LUA_VECTOR_DOUBLE == 1
        if (LUAU_UNLIKELY(luai_isdensevecarray(t)))
            luaH_demotedensevec(L, t);
#endif
        sort_rec(L, t, 0, n - 1, n, pred);
    }
    return 0;
}

static int tcreate(lua_State* L)
{
    int size = luaL_checkinteger(L, 1);
    if (size < 0)
        luaL_argerror(L, 1, "size out of range");

#if LUA_VECTOR_DOUBLE == 1
    if (!lua_isnoneornil(L, 2))
    {
        if (ttisvector(L->base + 1))
        {
            luaC_checkGC(L);
            luaC_threadbarrier(L);
            luaL_checkstack(L, 1, "not enough stack space");
            LuaTable* t = luaH_newdensevecarray(L, size, (L->base + 1)->value.vptr);
            sethvalue(L, L->top, t);
            L->top++;
            return 1;
        }

        lua_createtable(L, size, 0);
        LuaTable* t = hvalue(L->top - 1);
        StkId v = L->base + 1;
        for (int i = 0; i < size; ++i)
            setobj(L, &t->array[i], v);
    }
    else
    {
        luaC_checkGC(L);
        luaC_threadbarrier(L);
        luaL_checkstack(L, 1, "not enough stack space");
        LuaTable* t = luaH_newuntypedarray(L, size);
        sethvalue(L, L->top, t);
        L->top++;
    }
#else
    if (!lua_isnoneornil(L, 2))
    {
        lua_createtable(L, size, 0);
        LuaTable* t = hvalue(L->top - 1);

        StkId v = L->base + 1;

        for (int i = 0; i < size; ++i)
        {
            TValue* e = &t->array[i];
            setobj2table(L, t, e, v);
        }
    }
    else
    {
        lua_createtable(L, size, 0);
    }
#endif

    return 1;
}

static int tfind(lua_State* L)
{
    int init = 1;
    int nargs = int(L->top - L->base);

    if (nargs < 1 || !ttistable(L->base))
        luaL_checktype(L, 1, LUA_TTABLE);
    if (nargs < 2)
        luaL_checkany(L, 2);
    if (nargs >= 3 && !ttisnil(L->base + 2))
        init = luaL_checkinteger(L, 3);

    if (init < 1)
        luaL_argerror(L, 3, "index out of range");

    LuaTable* t = hvalue(L->base);

#if LUA_VECTOR_DOUBLE == 1
    int arrsize = luai_isdensevecarray(t) ? luai_denseveccap(t) : t->sizearray;
    if (init > arrsize && t->node == &luaH_dummynode)
#else
    if (init > t->sizearray && t->node == &luaH_dummynode)
#endif
    {
        lua_pushnil(L);
        return 1;
    }

    // Fast array search can only be performed when metamethod is absent/not used, as it can mutate table and relocate stack
    if ((!iscollectable(L->base + 1) && !ttisfastlud(L->base + 1)) || ttisnil(luaT_gettmbyobj(L, L->base + 1, TM_EQ)))
    {
        if (int index = luaH_rawfind(t, init, L->base + 1))
            lua_pushinteger(L, index);
        else
            lua_pushnil(L);

        return 1;
    }

#if LUA_VECTOR_DOUBLE == 1
    if (LUAU_UNLIKELY(luai_isdensevecarray(t)))
    {
        lua_pushnil(L);
        return 1;
    }
#endif

    if (FFlag::LuauNoOverflows)
    {
        // cast to unsigned to avoid a signed integer overflow
        for (unsigned i = unsigned(init); int(i) > 0; ++i)
        {
            const TValue* e = luaH_getnum(t, i);
            if (ttisnil(e))
                break;

            StkId v = L->base + 1;

            if (equalobj(L, v, e))
            {
                lua_pushinteger(L, i);
                return 1;
            }
        }
    }
    else
    {
        for (int i = init;; ++i)
        {
            const TValue* e = luaH_getnum(t, i);
            if (ttisnil(e))
                break;

            StkId v = L->base + 1;

            if (equalobj(L, v, e))
            {
                lua_pushinteger(L, i);
                return 1;
            }
        }
    }

    lua_pushnil(L);
    return 1;
}

static int tclear(lua_State* L)
{
    luaL_checktype(L, 1, LUA_TTABLE);

    LuaTable* tt = hvalue(L->base);
    if (tt->readonly)
        luaG_readonlyerror(L);

    luaH_clear(L, tt);
    return 0;
}

static int tfreeze(lua_State* L)
{
    luaL_checktype(L, 1, LUA_TTABLE);
    luaL_argcheck(L, !lua_getreadonly(L, 1), 1, "table is already frozen");
    luaL_argcheck(L, !luaL_getmetafield(L, 1, "__metatable"), 1, "table has a protected metatable");

    lua_setreadonly(L, 1, true);

    lua_pushvalue(L, 1);
    return 1;
}

static int tisfrozen(lua_State* L)
{
    luaL_checktype(L, 1, LUA_TTABLE);

    lua_pushboolean(L, lua_getreadonly(L, 1));
    return 1;
}

static int tclone(lua_State* L)
{
    luaL_checktype(L, 1, LUA_TTABLE);
    luaL_argcheck(L, !luaL_getmetafield(L, 1, "__metatable"), 1, "table has a protected metatable");

    LuaTable* tt = luaH_clone(L, hvalue(L->base));

    TValue v;
    sethvalue(L, &v, tt);
    luaA_pushvalue(L, &v);

    return 1;
}

static const luaL_Reg tab_funcs[] = {
    {"concat", tconcat},
    {"foreach", foreach},
    {"foreachi", foreachi},
    {"getn", getn},
    {"maxn", maxn},
    {"insert", tinsert},
    {"remove", tremove},
    {"sort", tsort},
    {"pack", tpack},
    {"unpack", tunpack},
    {"move", tmove},
    {"create", tcreate},
    {"find", tfind},
    {"clear", tclear},
    {"freeze", tfreeze},
    {"isfrozen", tisfrozen},
    {"clone", tclone},
    {NULL, NULL},
};

int luaopen_table(lua_State* L)
{
    luaL_register(L, LUA_TABLIBNAME, tab_funcs);

    // Lua 5.1 compat
    lua_pushcfunction(L, tunpack, "unpack");
    lua_setglobal(L, "unpack");

    return 1;
}
