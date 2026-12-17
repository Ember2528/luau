// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#pragma once

#include "Luau/Label.h"
#include "Luau/CodeGenCommon.h"
#include "lobject.h"

#include <string.h>

namespace Luau
{
namespace CodeGen
{

constexpr unsigned kTValueSizeLog2 = 4;
constexpr unsigned kLuaNodeSizeLog2 = 5;
static_assert(sizeof(TValue) == (1u << kTValueSizeLog2) && sizeof(LuaNode) == (1u << kLuaNodeSizeLog2), "Unexpected TValue or LuaNode size");

inline constexpr int32_t encodeTagImm(uint8_t tag)
{
#if LUA_VECTOR_DOUBLE == 0
    CODEGEN_ASSERT(tag != LUA_TVECTOR);
#endif
    return int32_t(luai_encodenantag(tag));
}

inline constexpr int32_t encodeBoolTagImm(bool value)
{
    return int32_t(value ? LUA_NANTAG_TRUE : LUA_NANTAG_FALSE);
}

#if LUA_VECTOR_DOUBLE == 0
// Shared constant-w inline float vector predicate used by OptimizeConstProp and IrAnalysis.
inline bool isSafeInlineVectorW(float w)
{
    uint32_t bits;
    memcpy(&bits, &w, sizeof(bits));
    return bits < LUA_NANTAG_BASE;
}
#endif

// TKey.tt and TKey.next are packed together in a bitfield
constexpr unsigned kOffsetOfTKeyTagNext = 12; // offsetof cannot be used on a bit field
constexpr unsigned kTKeyTagBits = 4;
constexpr unsigned kTKeyTagMask = (1 << kTKeyTagBits) - 1;

constexpr unsigned kOffsetOfInstructionC = 3;

constexpr unsigned kLimitedGprRegCount = 7;
constexpr unsigned kLimitedSimdRegCount = 6;

// Leaf functions that are placed in every module to perform common instruction sequences
struct ModuleHelpers
{
    // A64/X64
    Label exitContinueVm;
    Label exitNoContinueVm;
    Label exitContinueVmClearNativeFlag;
    Label updatePcAndContinueInVm; // no reentry
    Label return_;
    Label interrupt;

    // A64
    Label continueCall; // x0: closure

#if LUA_VECTOR_DOUBLE == 1
    // Fixed-frame unwind-safe owner-local double vector copy helpers
    Label copyVec2Stack;
    Label copyVec2TableArr;
    Label copyVec2TableArrWithLanes;
    Label copyVec2TableNode;
    Label copyVec2TableGeneric;
    Label copyVec2Closure;
    Label copyVec2Object;
    Label copyVec2Upval;
#endif
};

} // namespace CodeGen
} // namespace Luau
