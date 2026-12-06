// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#pragma once

#include "Luau/AssemblyBuilderA64.h"

#include "EmitCommon.h"

#include "lobject.h"
#include "ltm.h"
#include "lstate.h"

// AArch64 ABI reminder:
// Arguments: x0-x7, v0-v7
// Return: x0, v0 (or x8 that points to the address of the resulting structure)
// Volatile: x9-x15, v16-v31 ("caller-saved", any call may change them)
// Intra-procedure-call temporary: x16-x17 (any call or relocated jump may change them, as linker may point branches to veneers to perform long jumps)
// Non-volatile: x19-x28, v8-v15 ("callee-saved", preserved after calls, only bottom half of SIMD registers is preserved!)
// Reserved: x18: reserved for platform use; x29: frame pointer (unless omitted); x30: link register; x31: stack pointer

namespace Luau
{
namespace CodeGen
{

namespace A64
{

// Data that is very common to access is placed in non-volatile registers:
// 1. Constant registers (only loaded during codegen entry)
inline constexpr RegisterA64 rState = x19;         // lua_State* L
inline constexpr RegisterA64 rNativeContext = x20; // NativeContext* context
inline constexpr RegisterA64 rGlobalState = x21;   // global_State* L->global

// 2. Frame registers (reloaded when call frame changes; rBase is also reloaded after all calls that may reallocate stack)
inline constexpr RegisterA64 rConstants = x22; // TValue* k
inline constexpr RegisterA64 rClosure = x23;   // Closure* cl
inline constexpr RegisterA64 rCode = x24;      // Instruction* code
inline constexpr RegisterA64 rBase = x25;      // StkId base

// Native code is as stackless as the interpreter, so we can place some data on the stack once and have it accessible at any point
// See CodeGenA64.cpp for layout
inline constexpr unsigned kStashSlots = 9;  // stashed non-volatile registers
inline constexpr unsigned kTempSlots = 1;   // 8 bytes of temporary space, such luxury!
inline constexpr unsigned kSpillSlots = 22; // slots for spilling temporary registers

inline constexpr unsigned kStackSize = (kStashSlots + kTempSlots + kSpillSlots) * 8;
#if LUA_VECTOR_DOUBLE == 1
// Fixed unwind-safe save area placed directly above kStackSize for out-of-line owner-local cold stubs:
// 18 volatile GPRs (x0..x17 = 144 B) + 24 volatile SIMD Q regs (q0..q7, q16..q31 = 384 B).
inline constexpr unsigned kColdSaveGprOffset = kStackSize;
inline constexpr unsigned kColdSaveSimdOffset = kStackSize + 144;
inline constexpr unsigned kEntryStackSize = kStackSize + 144 + 384;
static_assert(kColdSaveGprOffset % 16 == 0 && kColdSaveSimdOffset % 16 == 0 && kEntryStackSize % 16 == 0 && kEntryStackSize <= 4095);
#else
inline constexpr unsigned kEntryStackSize = kStackSize;
#endif

inline constexpr AddressA64 sSpillArea = mem(sp, (kStashSlots + kTempSlots) * 8);
inline constexpr AddressA64 sTemporary = mem(sp, kStashSlots * 8);

inline void emitUpdateBase(AssemblyBuilderA64& build)
{
    build.ldr(rBase, mem(rState, offsetof(lua_State, base)));
}

inline constexpr int kTagLoadOffset = int(offsetof(TValue, tt)) - 4;
inline constexpr uint16_t kNaNTagNegBaseA64 = uint16_t(0u - LUA_NANTAG_BASE); // 128

inline void emitCompareTagA64(AssemblyBuilderA64& build, RegisterA64 reg, uint8_t tag)
{
#if LUA_VECTOR_DOUBLE == 0
    CODEGEN_ASSERT(tag != LUA_TVECTOR);
#endif
    uint32_t neg = uint32_t(0u - uint32_t(encodeTagImm(tag)));
    CODEGEN_ASSERT(neg <= AssemblyBuilderA64::kMaxImmediate);
    build.cmn(reg, uint16_t(neg));
}

inline void emitLoadTagImmA64(AssemblyBuilderA64& build, RegisterA64 reg, uint8_t tag)
{
#if LUA_VECTOR_DOUBLE == 0
    build.mov(reg, tag == LUA_TVECTOR ? 0 : encodeTagImm(tag));
#else
    build.mov(reg, encodeTagImm(tag));
#endif
}

// 8-byte aligned load at [offsetof(TValue, tt) - 4] + LSR #32 avoids store-to-load forwarding stalls after 16-byte STR Q writes.
inline void emitLoadTagA64(AssemblyBuilderA64& build, RegisterA64 dstX, AddressA64 addr)
{
    CODEGEN_ASSERT(dstX.kind == KindA64::x);
    build.ldr(dstX, addr);
    build.lsr(dstX, dstX, 32);
}

inline void emitJumpIfNilA64(AssemblyBuilderA64& build, RegisterA64 regW, Label& target)
{
    CODEGEN_ASSERT(regW.kind == KindA64::w);
    emitCompareTagA64(build, regW, LUA_TNIL);
    build.b(ConditionA64::Equal, target);
}

inline void emitJumpIfNotNilA64(AssemblyBuilderA64& build, RegisterA64 regW, Label& target)
{
    CODEGEN_ASSERT(regW.kind == KindA64::w);
    emitCompareTagA64(build, regW, LUA_TNIL);
    build.b(ConditionA64::NotEqual, target);
}

inline void emitCheckCollectableA64(AssemblyBuilderA64& build, RegisterA64 regW, Label& skip)
{
    CODEGEN_ASSERT(regW.kind == KindA64::w);
    build.cmn(regW, uint16_t(0u - LUA_NANTAG_COLLECTABLE_MIN));
    build.b(ConditionA64::CarryClear, skip);
}

#if LUA_VECTOR_DOUBLE == 0
// Sets CarryClear iff rawW represents LUA_TVECTOR (raw w bits < LUA_NANTAG_BASE), CarrySet iff non-vector.
inline void emitTestVectorTagA64(AssemblyBuilderA64& build, RegisterA64 rawW)
{
    CODEGEN_ASSERT(rawW.kind == KindA64::w);
    build.cmn(rawW, kNaNTagNegBaseA64);
}
#endif

// Sets Equal iff rawW represents LUA_TBOOLEAN (LUA_NANTAG_FALSE or LUA_NANTAG_TRUE).
inline void emitTestBoolTagA64(AssemblyBuilderA64& build, RegisterA64 tmpW, RegisterA64 rawW)
{
    CODEGEN_ASSERT(tmpW.kind == KindA64::w && rawW.kind == KindA64::w);
    build.orr(tmpW, rawW, uint32_t(LUA_NANTAG_SUB_BIT));
    build.cmn(tmpW, uint16_t(0u - LUA_NANTAG_TRUE));
}

// Sets Equal iff rawW represents LUA_TFUNCTION (LUA_NANTAG_LCLOSURE or LUA_NANTAG_CCLOSURE).
inline void emitTestFuncTagA64(AssemblyBuilderA64& build, RegisterA64 tmpW, RegisterA64 rawW)
{
    CODEGEN_ASSERT(tmpW.kind == KindA64::w && rawW.kind == KindA64::w);
    build.orr(tmpW, rawW, uint32_t(LUA_NANTAG_SUB_BIT));
    build.cmn(tmpW, uint16_t(0u - LUA_NANTAG_CCLOSURE));
}

// Jumps to target iff rawW represents LUA_TOBJECT (LUA_NANTAG_OBJECT or fast class slots 0xfffffff8..0xffffffff).
inline void emitJumpIfObjectTagA64(AssemblyBuilderA64& build, RegisterA64 rawW, Label& target)
{
    CODEGEN_ASSERT(rawW.kind == KindA64::w);
    build.cmn(rawW, uint16_t(0u - LUA_NANTAG_FAST_OBJECT_BASE));
    build.b(ConditionA64::CarrySet, target);
    emitCompareTagA64(build, rawW, LUA_TOBJECT);
    build.b(ConditionA64::Equal, target);
}

// Jumps to target iff rawW does NOT represent LUA_TOBJECT.
inline void emitJumpIfNotObjectTagA64(AssemblyBuilderA64& build, RegisterA64 rawW, Label& target)
{
    CODEGEN_ASSERT(rawW.kind == KindA64::w);
    Label isObject;
    build.cmn(rawW, uint16_t(0u - LUA_NANTAG_FAST_OBJECT_BASE));
    build.b(ConditionA64::CarrySet, isObject);
    emitCompareTagA64(build, rawW, LUA_TOBJECT);
    build.b(ConditionA64::NotEqual, target);
    build.setLabel(isObject);
}

// Sets dstW to 1 iff (rawW is LUA_TOBJECT) == equal. dstW may alias rawW; tmpW must be distinct from both.
inline void emitCmpObjectTagA64(AssemblyBuilderA64& build, RegisterA64 dstW, RegisterA64 tmpW, RegisterA64 rawW, bool equal)
{
    CODEGEN_ASSERT(dstW.kind == KindA64::w && tmpW.kind == KindA64::w && rawW.kind == KindA64::w);
    CODEGEN_ASSERT(tmpW != dstW && tmpW != rawW);
    build.cmn(rawW, uint16_t(0u - LUA_NANTAG_FAST_OBJECT_BASE));
    build.cset(tmpW, ConditionA64::CarrySet);
    emitCompareTagA64(build, rawW, LUA_TOBJECT);
    build.cset(dstW, ConditionA64::Equal);
    build.orr(dstW, dstW, tmpW);
    if (!equal)
    {
        build.cmp(dstW, uint16_t(0));
        build.cset(dstW, ConditionA64::Equal);
    }
}

// Sets UnsignedLessEqual iff rawW is falsy (LUA_TNIL = 0xffffff80 or LUA_NANTAG_FALSE = 0xffffff81).
inline void emitTestFalsyTagA64(AssemblyBuilderA64& build, RegisterA64 tmpW, RegisterA64 rawW)
{
    CODEGEN_ASSERT(rawW.kind == KindA64::w);
#if LUA_VECTOR_DOUBLE == 1
    (void)tmpW;
    emitCompareTagA64(build, rawW, LUA_TBOOLEAN);
#else
    CODEGEN_ASSERT(tmpW.kind == KindA64::w);
    build.add(tmpW, rawW, kNaNTagNegBaseA64);
    build.cmp(tmpW, uint16_t(1));
#endif
}

// Materializes a 64-bit value with encodeBoolTagImm(value) in bits [63:32] and 0xffffffff in bits [31:0].
inline void emitLoadBoolTagImm64A64(AssemblyBuilderA64& build, RegisterA64 regX, bool value)
{
    CODEGEN_ASSERT(regX.kind == KindA64::x);
    build.movn(regX, uint16_t(~uint32_t(encodeBoolTagImm(value))), 32);
}

// Decodes an encoded NaN-tag word to a 0..15 base lua_Type value in dstW.
// dstW may alias rawW, while tmpW must be distinct from both.
inline void emitDecodeTagA64(AssemblyBuilderA64& build, RegisterA64 dstW, RegisterA64 tmpW, RegisterA64 rawW)
{
    CODEGEN_ASSERT(dstW.kind == KindA64::w && tmpW.kind == KindA64::w && rawW.kind == KindA64::w);
    CODEGEN_ASSERT(tmpW != dstW && tmpW != rawW);
#if LUA_VECTOR_DOUBLE == 0
    emitTestVectorTagA64(build, rawW);
    build.ubfx(dstW, rawW, 0, LUA_NANTAG_DECODE_BITS);
    build.cmn(rawW, uint16_t(0u - LUA_NANTAG_FAST_OBJECT_BASE));
    build.mov(tmpW, LUA_TOBJECT);
    build.csel(dstW, tmpW, dstW, ConditionA64::CarrySet);
    build.mov(tmpW, LUA_TVECTOR);
    build.csel(dstW, tmpW, dstW, ConditionA64::CarryClear);
#else
    build.ubfx(dstW, rawW, 0, LUA_NANTAG_DECODE_BITS);
    build.cmn(rawW, uint16_t(0u - LUA_NANTAG_FAST_OBJECT_BASE));
    build.mov(tmpW, LUA_TOBJECT);
    build.csel(dstW, tmpW, dstW, ConditionA64::CarrySet);
#endif
}

// Materializes a 64-bit value with encodeTagImm(tag) in bits [63:32] and 0xffffffff in the
// unused TValue padding [31:0]. Writing 8 bytes at [offsetof(TValue, tt) - 4] matches
// LOAD_TAG's 8-byte read and avoids 4B->8B store-to-load forwarding stalls.
// Must never be used for LUA_TLIGHTUSERDATA (which stores lightuserdatatag in extra)
// or inline LUA_TVECTOR (where [31:0] holds vector lane z).
inline void emitLoadTagImm64A64(AssemblyBuilderA64& build, RegisterA64 regX, uint8_t tag)
{
    CODEGEN_ASSERT(regX.kind == KindA64::x);
    CODEGEN_ASSERT((LUA_VECTOR_DOUBLE == 1 || tag != LUA_TVECTOR) && tag != LUA_TLIGHTUSERDATA && tag != LUA_TBOOLEAN && tag < 64);
    build.movn(regX, uint16_t(~uint32_t(encodeTagImm(tag))), 32);
}

inline void emitStoreTagRegA64(AssemblyBuilderA64& build, RegisterA64 regX, AddressA64 addr)
{
    CODEGEN_ASSERT(regX.kind == KindA64::x);
    build.str(regX, addr);
}

inline void emitStoreTagImmA64(AssemblyBuilderA64& build, RegisterA64 regX, AddressA64 addr, uint8_t tag)
{
    emitLoadTagImm64A64(build, regX, tag);
    build.str(regX, addr);
}

#if LUA_VECTOR_DOUBLE == 1
inline constexpr uint32_t kFastScratchGprA64 = 0x0fu;     // x0..x3
inline constexpr uint32_t kRemainingVolGprA64 = 0x3fff0u; // x4..x17
inline constexpr uint32_t kVolSimdMaskA64 = 0xffff00ffu;  // q0..q7, q16..q31
inline constexpr uint32_t kFastScratchSimdA64 = 0x03u;    // q0, q1

inline int32_t coldGprSlotOffsetA64(uint8_t regIdx)
{
    CODEGEN_ASSERT(regIdx <= 17);
    return int32_t(kColdSaveGprOffset + regIdx * 8);
}

inline int32_t coldSimdSlotOffsetA64(uint8_t regIdx)
{
    if (regIdx < 8)
        return int32_t(kColdSaveSimdOffset + regIdx * 16);
    CODEGEN_ASSERT(regIdx >= 16 && regIdx < 32);
    return int32_t(kColdSaveSimdOffset + (regIdx - 8) * 16);
}

inline void emitSaveColdRegsA64(AssemblyBuilderA64& build, uint32_t gprMask, uint32_t simdMask)
{
    for (uint8_t i = 0; i <= 17; ++i)
    {
        if (gprMask & (1u << i))
            build.str(RegisterA64{KindA64::x, i}, mem(sp, coldGprSlotOffsetA64(i)));
    }
    for (uint8_t i = 0; i < 32; ++i)
    {
        if (simdMask & (1u << i))
            build.str(RegisterA64{KindA64::q, i}, mem(sp, coldSimdSlotOffsetA64(i)));
    }
}

inline void emitRestoreColdRegsA64(AssemblyBuilderA64& build, uint32_t gprMask, uint32_t simdMask)
{
    for (uint8_t i = 0; i < 32; ++i)
    {
        if (simdMask & (1u << i))
            build.ldr(RegisterA64{KindA64::q, i}, mem(sp, coldSimdSlotOffsetA64(i)));
    }
    for (uint8_t i = 0; i <= 17; ++i)
    {
        if (gprMask & (1u << i))
            build.ldr(RegisterA64{KindA64::x, i}, mem(sp, coldGprSlotOffsetA64(i)));
    }
}
#endif

} // namespace A64
} // namespace CodeGen
} // namespace Luau
