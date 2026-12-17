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
inline uint32_t inlineVectorBits(float w)
{
    uint32_t bits;
    static_assert(sizeof(bits) == sizeof(w), "Expected float32");
    memcpy(&bits, &w, sizeof(bits));
    return bits;
}

// Sign changes and quieting cannot turn a clean lane into a reserved tag.
inline bool isCleanInlineLane(float lane)
{
    constexpr uint32_t mask = LUA_NANTAG_BASE & 0x7fbfffffu;
    return (inlineVectorBits(lane) & mask) != mask;
}

inline bool isSafeInlineVectorW(float w)
{
    return inlineVectorBits(w) < LUA_NANTAG_BASE;
}
#endif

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
    Label copyVec2Table;
    Label copyVec2Closure;
    Label copyVec2Object;
    Label copyVec2Upval;
#endif
};

} // namespace CodeGen
} // namespace Luau
