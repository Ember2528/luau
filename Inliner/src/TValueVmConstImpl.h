// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#pragma once

#include "Luau/Bytecode.h"
#include "Luau/BytecodeGraph.h"
#include "Luau/Sccp.h"

#include "lmem.h"
#include "lobject.h"
#include "lstate.h"

#include <optional>
#include <vector>

namespace Luau
{
namespace Bytecode
{

constexpr size_t kDefaultBackingSize = 8;

struct TempTValueBacking
{
    lua_State* L;
    std::vector<TValue*> chunks;
#if LUA_VECTOR_DOUBLE == 1
    std::vector<DoubleVectorLanes*> laneChunks;
    size_t laneCountInChunk = 0;
#endif
    size_t chunkSize = kDefaultBackingSize;
    size_t countInChunk = 0;
    uint8_t memcat;

    explicit TempTValueBacking(lua_State* L)
        : L(L)
        , memcat(L->activememcat)
    {
        allocateChunk();
    }

    TempTValueBacking(const TempTValueBacking&) = delete;
    TempTValueBacking(TempTValueBacking&&) = delete;

    TempTValueBacking& operator=(const TempTValueBacking&) = delete;
    TempTValueBacking& operator=(TempTValueBacking&&) = delete;

    ~TempTValueBacking() noexcept
    {
#if LUA_VECTOR_DOUBLE == 1
        for (DoubleVectorLanes* lchunk : laneChunks)
            luaM_freearray(L, lchunk, chunkSize, DoubleVectorLanes, memcat);
#endif
        for (TValue* chunk : chunks)
            luaM_freearray(L, chunk, chunkSize, TValue, memcat);
    }

    TValue* nextTValue()
    {
        if (countInChunk >= chunkSize)
            allocateChunk();

        return &chunks.back()[countInChunk++];
    }

    void setVector(TValue* tv, LUA_VECTOR_TYPE x, LUA_VECTOR_TYPE y, LUA_VECTOR_TYPE z, LUA_VECTOR_TYPE w)
    {
#if LUA_VECTOR_DOUBLE == 1
        if (laneChunks.empty() || laneCountInChunk >= chunkSize)
        {
            laneChunks.reserve(laneChunks.size() + 1);
            DoubleVectorLanes* lchunk = luaM_newarray(L, chunkSize, DoubleVectorLanes, memcat);
            laneChunks.push_back(lchunk);
            laneCountInChunk = 0;
        }
        double* dst = laneChunks.back()[laneCountInChunk++].v;
        dst[0] = x;
        dst[1] = y;
        dst[2] = z;
        dst[3] = condvector4(w, 0.0);
        tv->value.vptr = dst;
        tv->tt.bits = LUA_NANTAG_DOUBLE_VEC;
#else
        setvvalue(L, tv, x, y, z, w);
#endif
    }

private:
    void allocateChunk()
    {
        chunks.reserve(chunks.size() + 1);
        TValue* chunk = luaM_newarray(L, chunkSize, TValue, memcat);
        chunks.push_back(chunk);
        countInChunk = 0;
    }
};

// VmConstOps implementation backed by runtime TValue* constants.
// evaluate and makeNil allocate scratch TValues via backing; backing is mutable
// because the VmConstOps interface declares these methods const.
struct TValueVmConstImpl : public VmConstOps
{
    BcFunction<TValue*>& func;
    mutable TempTValueBacking backing;

    explicit TValueVmConstImpl(lua_State* L, BcFunction<TValue*>& func)
        : VmConstOps()
        , func(func)
        , backing(L)
    {
    }

    std::optional<BcOp> evaluate(const BcOp& lhsOp, const BcOp& rhsOp, LuauOpcode op) const override;
    bool falsey(const BcOp& falseyOp) const override;

    bool compare(const BcOp& lhsOp, const BcOp& rhsOp, BcCondition cond) const override;

    BcOp makeNil() const override;
    BcOp makeImmBool(bool value) const override;

    bool isOrderable(const BcOp& vmConstOp) const override;
    bool kindEquals(const BcOp& lhsOp, const BcOp& rhsOp) const override;

    bool fullyequal(const BcOp& lhsOp, const BcOp& rhsOp) const override;

    std::optional<bool> eq(const BcOp& lhsOp, const BcOp& rhsOp) const override;

    bool isNil(const BcOp& op) const override;
    bool isBoolean(const BcOp& op) const override;
    bool isNumber(const BcOp& op) const override;

    bool asBoolean(const BcOp& op) const override;
    double asNumber(const BcOp& op) const override;

    BcRef<BcImm> asImm(BcOp op) const override;
};

} // namespace Bytecode
} // namespace Luau
