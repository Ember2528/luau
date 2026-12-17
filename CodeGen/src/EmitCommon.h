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

#if LUA_NANTAG
inline constexpr int32_t encodeTagImm(uint8_t tag)
{
#if LUA_NANTAG_INLINE_VEC
    CODEGEN_ASSERT(tag != LUA_TVECTOR);
#endif
    return int32_t(luai_encodenantag(tag));
}
#else
inline constexpr int32_t encodeTagImm(uint8_t tag)
{
    return int32_t(tag);
}
#endif

#if LUA_NANTAG_INLINE_VEC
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
};

} // namespace CodeGen
} // namespace Luau
