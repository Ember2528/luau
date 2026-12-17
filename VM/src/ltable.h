// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
// This code is based on Lua 5.x implementation licensed under MIT License; see lua_LICENSE.txt for details
#pragma once

#include "lobject.h"

#define gnode(t, i) (&(t)->node[i])
#define gkey(n) (&(n)->key)
#define gval(n) (&(n)->val)

#define gval2slot(t, v) int(cast_to(LuaNode*, static_cast<const TValue*>(v)) - t->node)

// reset cache of absent metamethods, cache is updated in luaT_gettm
#define invalidateTMcache(t) t->tmcache = 0

LUAI_FUNC const TValue* luaH_getnum(LuaTable* t, int key);
LUAI_FUNC TValue* luaH_setnum(lua_State* L, LuaTable* t, int key);
LUAI_FUNC const TValue* luaH_getstr(LuaTable* t, TString* key);
LUAI_FUNC TValue* luaH_setstr(lua_State* L, LuaTable* t, TString* key);
LUAI_FUNC const TValue* luaH_getp(LuaTable* t, void* key, int tag);
LUAI_FUNC TValue* luaH_setp(lua_State* L, LuaTable* t, void* key, int tag);
LUAI_FUNC const TValue* luaH_getvectorinline(const LuaTable* t, const LUA_VECTOR_TYPE* v);
LUAI_FUNC const TValue* luaH_get(LuaTable* t, const TValue* key);
LUAI_FUNC TValue* luaH_set(lua_State* L, LuaTable* t, const TValue* key);
LUAI_FUNC TValue* luaH_newkey(lua_State* L, LuaTable* t, const TValue* key);
LUAI_FUNC LuaTable* luaH_new(lua_State* L, int narray, int lnhash);
LUAI_FUNC void luaH_resizearray(lua_State* L, LuaTable* t, int nasize);
LUAI_FUNC void luaH_resizehash(lua_State* L, LuaTable* t, int nhsize);
LUAI_FUNC void luaH_free(lua_State* L, LuaTable* t, struct lua_Page* page);
LUAI_FUNC int luaH_next(lua_State* L, LuaTable* t, StkId key);
LUAI_FUNC int luaH_rawfind(LuaTable* t, int startpos, StkId value);
LUAI_FUNC int luaH_getn(LuaTable* t);
LUAI_FUNC LuaTable* luaH_clone(lua_State* L, LuaTable* tt);
LUAI_FUNC void luaH_clear(lua_State* L, LuaTable* tt);
LUAI_FUNC void luaH_setreadonly(lua_State* L, LuaTable* t, bool readonly);
LUAI_FUNC int luaH_getreadonly(LuaTable* t);

#if LUA_VECTOR_DOUBLE == 1
LUAI_FUNC LuaTable* luaH_newuntypedarray(lua_State* L, int narray);
LUAI_FUNC LuaTable* luaH_newdensevecarray(lua_State* L, int narray, const double* initvec);
LUAI_FUNC void luaH_materializeuntyped(lua_State* L, LuaTable* t);
LUAI_FUNC void luaH_materializeuntypedtodensevec(lua_State* L, LuaTable* t, int mincap);
LUAI_FUNC void luaH_growdensevec(lua_State* L, LuaTable* t, int mincap);
LUAI_FUNC void luaH_demotedensevec(lua_State* L, LuaTable* t);
LUAI_FUNC bool luaH_getnum_into(lua_State* L, LuaTable* t, int key, TValue* dst);
LUAI_FUNC bool luaH_get_into(lua_State* L, LuaTable* t, const TValue* key, TValue* dst);
LUAI_FUNC void luaH_setnum_val(lua_State* L, LuaTable* t, int key, const TValue* val);
LUAI_FUNC void luaH_set_val(lua_State* L, LuaTable* t, const TValue* key, const TValue* val);
#endif

#define luaH_setslot(L, t, slot, key) (invalidateTMcache(t), (slot == luaO_nilobject ? luaH_newkey(L, t, key) : cast_to(TValue*, slot)))

struct LuaDummyNodeBlock
{
    LuaNode node;
    uint8_t next[8];
};

extern const LuaDummyNodeBlock luaH_dummynodeblock;
#define luaH_dummynode (luaH_dummynodeblock.node)
