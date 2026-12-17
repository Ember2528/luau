// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
// This code is based on Lua 5.x implementation licensed under MIT License; see lua_LICENSE.txt for details
#include "ludata.h"

#include "lgc.h"
#include "lmem.h"

#include <string.h>

#define MAXUSIZE (INT_MAX - sizeof(Udata))

Udata* luaU_newudata(lua_State* L, size_t s, int tag)
{
    if (s > MAXUSIZE)
        luaM_toobig(L, "userdata too big", MAXUSIZE);
    Udata* u = luaM_newgcoudata(L, Udata, sizeudata(s), L->activememcat, LUA_TUSERDATA, tag);
    luaC_init(L, u, LUA_TUSERDATA);
    u->len = int(s);
    u->metatable = NULL;
    LUAU_ASSERT(tag >= 0 && tag <= 255);
    u->tag = uint8_t(tag);
    if (unsigned(tag) < LUA_UTAG_LIMIT)
    {
        global_State* g = L->global;
        g->udataallocatedmask[tag >> 6] |= uint64_t(1) << (tag & 63);
        if (LUAU_UNLIKELY(g->hasimmutableudata))
        {
            LuauExtState* ext = g->ext;
            LUAU_ASSERT(ext != NULL);
            if (ext->udataimmutable[tag])
            {
                if (ext->udatafastslot[tag] < LUA_UTAG_FAST_SLOTS)
                    u->marked |= UDATA_IMMUTABLE_MASK;
                if (ext->udatacaps[tag] & LUA_UDATA_CAP_CANONICAL_MT)
                    u->metatable = g->udatamt[tag];
            }
        }
    }
    return u;
}

void luaU_freeudata(lua_State* L, Udata* u, lua_Page* page)
{
    lua_Destructor dtor = nullptr;

    if (u->tag < LUA_UTAG_LIMIT)
        dtor = L->global->udatagc[u->tag];
    else if (u->tag == UTAG_IDTOR)
        memcpy(&dtor, &u->data + u->len - sizeof(dtor), sizeof(dtor));

    // TODO: access to L here is highly unsafe since this is called during internal GC traversal
    // certain operations such as lua_getthreaddata are okay, but by and large this risks crashes on improper use
    if (dtor)
        dtor(L, u->data);


    luaM_freegco(L, u, sizeudata(u->len), u->memcat, page);
}
