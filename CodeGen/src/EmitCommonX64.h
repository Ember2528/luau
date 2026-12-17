// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#pragma once

#include "Luau/AssemblyBuilderX64.h"

#include "EmitCommon.h"

#include "lobject.h"
#include "lstate.h"
#include "ltm.h"

// MS x64 ABI reminder:
// Arguments: rcx, rdx, r8, r9 ('overlapped' with xmm0-xmm3)
// Return: rax, xmm0
// Nonvolatile: r12-r15, rdi, rsi, rbx, rbp
// SIMD: only xmm6-xmm15 are non-volatile, all ymm upper parts are volatile

// AMD64 ABI reminder:
// Arguments: rdi, rsi, rdx, rcx, r8, r9 (xmm0-xmm7)
// Return: rax, rdx, xmm0, xmm1
// Nonvolatile: r12-r15, rbx, rbp
// SIMD: all volatile

namespace Luau
{
namespace CodeGen
{

enum class IrCondition : uint8_t;
struct IrOp;

namespace X64
{

struct IrRegAllocX64;

inline constexpr uint32_t kFunctionAlignment = 32;

// Data that is very common to access is placed in non-volatile registers
inline constexpr RegisterX64 rState = r15;         // lua_State* L
inline constexpr RegisterX64 rBase = r14;          // StkId base
inline constexpr RegisterX64 rNativeContext = r13; // NativeContext* context
inline constexpr RegisterX64 rConstants = r12;     // TValue* k

inline constexpr unsigned kExtraLocals = 3; // Number of 8 byte slots available for specialized local variables specified below
inline constexpr unsigned kSpillSlots = 23; // Number of 8 byte slots available for register allocator to spill data into
static_assert((kExtraLocals + kSpillSlots) * 8 % 16 == 0, "locals have to preserve 16 byte alignment");

inline constexpr uint8_t kWindowsFirstNonVolXmmReg = 6;

inline constexpr uint8_t kWindowsUsableXmmRegs = 10; // Some xmm regs are non-volatile, we have to balance how many we want to use/preserve
inline constexpr uint8_t kSystemVUsableXmmRegs = 16; // All xmm regs are volatile

inline uint8_t getXmmRegisterCount(ABIX64 abi)
{
    return abi == ABIX64::SystemV ? kSystemVUsableXmmRegs : kWindowsUsableXmmRegs;
}

// Native code is as stackless as the interpreter, so we can place some data on the stack once and have it accessible at any point
// Stack is separated into sections for different data. See CodeGenX64.cpp for layout overview
inline constexpr unsigned kStackAlign = 8; // Bytes we need to align the stack for non-vol xmm register storage
inline constexpr unsigned kStackLocalStorage = 8 * kExtraLocals;
inline constexpr unsigned kStackSpillStorage = 8 * kSpillSlots;
#if LUA_VECTOR_DOUBLE == 1
// Fixed unwind-safe save area used exclusively by out-of-line owner-local cold stubs:
// 80 bytes (9 volatile GPR slots + retaddr) + 256 bytes (up to 16 volatile XMMs) + 16 bytes (helper scratch), 16-byte aligned.
inline constexpr unsigned kStackColdSaveStorage = 352;
#else
inline constexpr unsigned kStackColdSaveStorage = 0;
#endif
inline constexpr unsigned kStackExtraArgumentStorage = 2 * 8; // Bytes for 5th and 6th function call arguments used under Windows ABI
inline constexpr unsigned kStackRegHomeStorage = 4 * 8;       // Register 'home' locations that can be used by callees under Windows ABI

inline unsigned getNonVolXmmStorageSize(ABIX64 abi, uint8_t xmmRegCount)
{
    if (abi == ABIX64::SystemV)
        return 0;

    // First 6 are volatile
    if (xmmRegCount <= kWindowsFirstNonVolXmmReg)
        return 0;

    CODEGEN_ASSERT(xmmRegCount <= 16);
    return (xmmRegCount - kWindowsFirstNonVolXmmReg) * 16;
}

// Useful offsets to specific parts
inline constexpr unsigned kStackOffsetToLocals = kStackExtraArgumentStorage + kStackRegHomeStorage;
inline constexpr unsigned kStackOffsetToSpillSlots = kStackOffsetToLocals + kStackLocalStorage;
inline constexpr unsigned kStackOffsetToColdSave = kStackOffsetToSpillSlots + kStackSpillStorage;

inline unsigned getFullStackSize(ABIX64 abi, uint8_t xmmRegCount)
{
    return kStackOffsetToColdSave + kStackColdSaveStorage + getNonVolXmmStorageSize(abi, xmmRegCount) + kStackAlign;
}

inline constexpr OperandX64 sClosure = qword[rsp + kStackOffsetToLocals + 0]; // Closure* cl
inline constexpr OperandX64 sCode = qword[rsp + kStackOffsetToLocals + 8];    // Instruction* code
inline constexpr OperandX64 sTemporarySlot = addr[rsp + kStackOffsetToLocals + 16];

inline constexpr OperandX64 sSpillArea = addr[rsp + kStackOffsetToSpillSlots];
#if LUA_VECTOR_DOUBLE == 1
inline constexpr OperandX64 sColdSaveArea = addr[rsp + kStackOffsetToColdSave];
#endif

inline OperandX64 luauReg(int ri)
{
    return xmmword[rBase + ri * sizeof(TValue)];
}

inline OperandX64 luauRegAddress(int ri)
{
    return addr[rBase + ri * sizeof(TValue)];
}

inline OperandX64 luauRegValue(int ri)
{
    return qword[rBase + ri * sizeof(TValue) + offsetof(TValue, value)];
}

inline OperandX64 luauRegTag(int ri)
{
    return dword[rBase + ri * sizeof(TValue) + offsetof(TValue, tt)];
}

inline OperandX64 luauRegExtra(int ri)
{
    return dword[rBase + ri * sizeof(TValue) + offsetof(TValue, extra)];
}

inline OperandX64 luauRegValueInt(int ri)
{
    return dword[rBase + ri * sizeof(TValue) + offsetof(TValue, value)];
}

inline OperandX64 luauRegValueVector(int ri, int index)
{
    return dword[rBase + ri * sizeof(TValue) + offsetof(TValue, value) + (sizeof(float) * index)];
}

inline OperandX64 luauConstant(int ki)
{
    return xmmword[rConstants + ki * sizeof(TValue)];
}

inline OperandX64 luauConstantAddress(int ki)
{
    return addr[rConstants + ki * sizeof(TValue)];
}

inline OperandX64 luauConstantTag(int ki)
{
    return dword[rConstants + ki * sizeof(TValue) + offsetof(TValue, tt)];
}

inline OperandX64 luauConstantValue(int ki)
{
    return qword[rConstants + ki * sizeof(TValue) + offsetof(TValue, value)];
}

inline OperandX64 luauNodeKeyValue(RegisterX64 node)
{
    return qword[node + offsetof(LuaNode, key) + offsetof(TKey, value)];
}

// Note: tag has dirty upper bits
inline OperandX64 luauNodeKeyTag(RegisterX64 node)
{
    return dword[node + offsetof(LuaNode, key) + kOffsetOfTKeyTagNext];
}

inline void setLuauReg(AssemblyBuilderX64& build, RegisterX64 tmp, int ri, OperandX64 op)
{
    CODEGEN_ASSERT(op.cat == CategoryX64::mem);

    build.vmovups(tmp, op);
    build.vmovups(luauReg(ri), tmp);
}

#if LUA_VECTOR_DOUBLE == 0
// Sets Below iff src represents LUA_TVECTOR (raw w bits < LUA_NANTAG_BASE).
inline void emitTestVectorTagX64(AssemblyBuilderX64& build, OperandX64 src)
{
    build.cmp(src, int32_t(LUA_NANTAG_BASE));
}
#endif

// Sets Equal iff src represents LUA_TBOOLEAN (LUA_NANTAG_FALSE or LUA_NANTAG_TRUE).
inline void emitTestBoolTagX64(AssemblyBuilderX64& build, RegisterX64 tmp, OperandX64 src)
{
    CODEGEN_ASSERT(tmp.size == SizeX64::dword);
    if (src.cat != CategoryX64::reg || src.base != tmp)
        build.mov(tmp, src);
    build.and_(tmp, ~int32_t(LUA_NANTAG_SUB_BIT));
    build.cmp(tmp, int32_t(LUA_NANTAG_FALSE));
}

// Sets Equal iff src represents LUA_TFUNCTION (LUA_NANTAG_LCLOSURE or LUA_NANTAG_CCLOSURE).
inline void emitTestFuncTagX64(AssemblyBuilderX64& build, RegisterX64 tmp, OperandX64 src)
{
    CODEGEN_ASSERT(tmp.size == SizeX64::dword);
    if (src.cat != CategoryX64::reg || src.base != tmp)
        build.mov(tmp, src);
    build.and_(tmp, ~int32_t(LUA_NANTAG_SUB_BIT));
    build.cmp(tmp, int32_t(LUA_NANTAG_LCLOSURE));
}

// Jumps to target iff src represents LUA_TLIGHTUSERDATA (generic LUA_NANTAG_LUD or fast 0xffffffa0..0xffffffbf).
inline void emitJumpIfLudTagX64(AssemblyBuilderX64& build, RegisterX64 tmp, RegisterX64 tmp2, OperandX64 src, Label& target)
{
    CODEGEN_ASSERT(tmp.size == SizeX64::dword && tmp2.size == SizeX64::dword && tmp != tmp2);
    if (src.cat != CategoryX64::reg || src.base != tmp)
        build.mov(tmp, src);
    build.lea(qwordReg(tmp2), addr[qwordReg(tmp) + int32_t(0u - LUA_NANTAG_FAST_LUD_BASE)]);
    build.cmp(tmp2, int32_t(LUA_NANTAG_FAST_LUD_COUNT));
    build.jcc(ConditionX64::Below, target);
    build.cmp(tmp, int32_t(LUA_NANTAG_LUD));
    build.jcc(ConditionX64::Equal, target);
}

// Jumps to target iff src does NOT represent LUA_TLIGHTUSERDATA.
inline void emitJumpIfNotLudTagX64(AssemblyBuilderX64& build, RegisterX64 tmp, RegisterX64 tmp2, OperandX64 src, Label& target)
{
    CODEGEN_ASSERT(tmp.size == SizeX64::dword && tmp2.size == SizeX64::dword && tmp != tmp2);
    if (src.cat != CategoryX64::reg || src.base != tmp)
        build.mov(tmp, src);
    Label isLud;
    build.lea(qwordReg(tmp2), addr[qwordReg(tmp) + int32_t(0u - LUA_NANTAG_FAST_LUD_BASE)]);
    build.cmp(tmp2, int32_t(LUA_NANTAG_FAST_LUD_COUNT));
    build.jcc(ConditionX64::Below, isLud);
    build.cmp(tmp, int32_t(LUA_NANTAG_LUD));
    build.jcc(ConditionX64::NotEqual, target);
    build.setLabel(isLud);
}

// Sets zeroed dst (dword) to 1 iff (src is LUA_TLIGHTUSERDATA) == equal.
inline void emitCmpLudTagX64(AssemblyBuilderX64& build, RegisterX64 dst, RegisterX64 tmp1, RegisterX64 tmp2, OperandX64 src, bool equal)
{
    CODEGEN_ASSERT(dst.size == SizeX64::dword && tmp1.size == SizeX64::dword && tmp2.size == SizeX64::dword);
    if (src.cat != CategoryX64::reg || src.base != tmp1)
        build.mov(tmp1, src);
    build.lea(qwordReg(tmp2), addr[qwordReg(tmp1) + int32_t(0u - LUA_NANTAG_FAST_LUD_BASE)]);
    build.cmp(tmp2, int32_t(LUA_NANTAG_FAST_LUD_COUNT));
    build.setcc(ConditionX64::Below, byteReg(tmp2));
    build.cmp(tmp1, int32_t(LUA_NANTAG_LUD));
    build.setcc(ConditionX64::Equal, byteReg(dst));
    build.or_(byteReg(dst), byteReg(tmp2));
    if (!equal)
        build.xor_(dst, 1);
}

// Jumps to target iff src represents LUA_TUSERDATA (LUA_NANTAG_USERDATA, LUA_NANTAG_UDATA_EXTRA, or ext udata slots).
// Preserves tmp (loaded with src); clobbers tmp2.
inline void emitJumpIfUdataTagX64(AssemblyBuilderX64& build, RegisterX64 tmp, RegisterX64 tmp2, OperandX64 src, Label& target)
{
    CODEGEN_ASSERT(tmp.size == SizeX64::dword && tmp2.size == SizeX64::dword && tmp != tmp2);
    if (src.cat != CategoryX64::reg || src.base != tmp)
        build.mov(tmp, src);
    build.lea(qwordReg(tmp2), addr[qwordReg(tmp) + int32_t(0u - LUA_NANTAG_FAST_UDATA_BASE)]);
    build.cmp(tmp2, int32_t(LUA_NANTAG_EXT_UDATA_COUNT));
    build.jcc(ConditionX64::Below, target);
    build.mov(tmp2, tmp);
    build.and_(tmp2, ~int32_t(LUA_NANTAG_SUB_BIT));
    build.cmp(tmp2, int32_t(LUA_NANTAG_USERDATA));
    build.jcc(ConditionX64::Equal, target);
}

// Jumps to target iff src does NOT represent LUA_TUSERDATA.
// Preserves tmp (loaded with src); clobbers tmp2.
inline void emitJumpIfNotUdataTagX64(AssemblyBuilderX64& build, RegisterX64 tmp, RegisterX64 tmp2, OperandX64 src, Label& target)
{
    CODEGEN_ASSERT(tmp.size == SizeX64::dword && tmp2.size == SizeX64::dword && tmp != tmp2);
    if (src.cat != CategoryX64::reg || src.base != tmp)
        build.mov(tmp, src);
    Label isUdata;
    build.lea(qwordReg(tmp2), addr[qwordReg(tmp) + int32_t(0u - LUA_NANTAG_FAST_UDATA_BASE)]);
    build.cmp(tmp2, int32_t(LUA_NANTAG_EXT_UDATA_COUNT));
    build.jcc(ConditionX64::Below, isUdata);
    build.mov(tmp2, tmp);
    build.and_(tmp2, ~int32_t(LUA_NANTAG_SUB_BIT));
    build.cmp(tmp2, int32_t(LUA_NANTAG_USERDATA));
    build.jcc(ConditionX64::NotEqual, target);
    build.setLabel(isUdata);
}

// Jumps to target iff src does NOT represent a real heap Udata (excludes GC-rooted fat handles 0xfffffff0..0xfffffff7).
// Preserves tmp (loaded with src); clobbers tmp2.
inline void emitJumpIfNotRealUdataTagX64(AssemblyBuilderX64& build, RegisterX64 tmp, RegisterX64 tmp2, OperandX64 src, Label& target)
{
    CODEGEN_ASSERT(tmp.size == SizeX64::dword && tmp2.size == SizeX64::dword && tmp != tmp2);
    if (src.cat != CategoryX64::reg || src.base != tmp)
        build.mov(tmp, src);
    Label isUdata;
    build.lea(qwordReg(tmp2), addr[qwordReg(tmp) + int32_t(0u - LUA_NANTAG_FAST_UDATA_BASE)]);
    build.cmp(tmp2, int32_t(LUA_NANTAG_FAST_UDATA_COUNT));
    build.jcc(ConditionX64::Below, isUdata);
    build.mov(tmp2, tmp);
    build.and_(tmp2, ~int32_t(LUA_NANTAG_SUB_BIT));
    build.cmp(tmp2, int32_t(LUA_NANTAG_USERDATA));
    build.jcc(ConditionX64::NotEqual, target);
    build.setLabel(isUdata);
}

// Sets zeroed dst (dword) to 1 iff (src is LUA_TUSERDATA) == equal.
inline void emitCmpUdataTagX64(AssemblyBuilderX64& build, RegisterX64 dst, RegisterX64 tmp1, RegisterX64 tmp2, OperandX64 src, bool equal)
{
    CODEGEN_ASSERT(dst.size == SizeX64::dword && tmp1.size == SizeX64::dword && tmp2.size == SizeX64::dword);
    if (src.cat != CategoryX64::reg || src.base != tmp1)
        build.mov(tmp1, src);
    build.lea(qwordReg(tmp2), addr[qwordReg(tmp1) + int32_t(0u - LUA_NANTAG_FAST_UDATA_BASE)]);
    build.cmp(tmp2, int32_t(LUA_NANTAG_EXT_UDATA_COUNT));
    build.setcc(ConditionX64::Below, byteReg(tmp2));
    build.and_(tmp1, ~int32_t(LUA_NANTAG_SUB_BIT));
    build.cmp(tmp1, int32_t(LUA_NANTAG_USERDATA));
    build.setcc(ConditionX64::Equal, byteReg(dst));
    build.or_(byteReg(dst), byteReg(tmp2));
    if (!equal)
        build.xor_(dst, 1);
}

// Jumps to target iff src represents LUA_TOBJECT (LUA_NANTAG_OBJECT or fast class slots 0xfffffff8..0xffffffff).
// Preserves tmp (loaded with src).
inline void emitJumpIfObjectTagX64(AssemblyBuilderX64& build, RegisterX64 tmp, OperandX64 src, Label& target)
{
    CODEGEN_ASSERT(tmp.size == SizeX64::dword);
    if (src.cat != CategoryX64::reg || src.base != tmp)
        build.mov(tmp, src);
    build.cmp(tmp, int32_t(LUA_NANTAG_FAST_OBJECT_BASE));
    build.jcc(ConditionX64::AboveEqual, target);
    build.cmp(tmp, int32_t(LUA_NANTAG_OBJECT));
    build.jcc(ConditionX64::Equal, target);
}

// Jumps to target iff src does NOT represent LUA_TOBJECT.
// Preserves tmp (loaded with src).
inline void emitJumpIfNotObjectTagX64(AssemblyBuilderX64& build, RegisterX64 tmp, OperandX64 src, Label& target)
{
    CODEGEN_ASSERT(tmp.size == SizeX64::dword);
    if (src.cat != CategoryX64::reg || src.base != tmp)
        build.mov(tmp, src);
    Label isObject;
    build.cmp(tmp, int32_t(LUA_NANTAG_FAST_OBJECT_BASE));
    build.jcc(ConditionX64::AboveEqual, isObject);
    build.cmp(tmp, int32_t(LUA_NANTAG_OBJECT));
    build.jcc(ConditionX64::NotEqual, target);
    build.setLabel(isObject);
}

// Sets zeroed dst (dword) to 1 iff (src is LUA_TOBJECT) == equal.
inline void emitCmpObjectTagX64(AssemblyBuilderX64& build, RegisterX64 dst, RegisterX64 tmp1, RegisterX64 tmp2, OperandX64 src, bool equal)
{
    CODEGEN_ASSERT(dst.size == SizeX64::dword && tmp1.size == SizeX64::dword && tmp2.size == SizeX64::dword);
    if (src.cat != CategoryX64::reg || src.base != tmp1)
        build.mov(tmp1, src);
    build.cmp(tmp1, int32_t(LUA_NANTAG_FAST_OBJECT_BASE));
    build.setcc(ConditionX64::AboveEqual, byteReg(tmp2));
    build.cmp(tmp1, int32_t(LUA_NANTAG_OBJECT));
    build.setcc(ConditionX64::Equal, byteReg(dst));
    build.or_(byteReg(dst), byteReg(tmp2));
    if (!equal)
        build.xor_(dst, 1);
}

// Computes (uint64_t(tt) << 32) | uint64_t(extra) for Udata* ptr into dstQ (qword), clobbering tmpQ (qword).
inline void emitLoadUdataTagAndExtraX64(AssemblyBuilderX64& build, RegisterX64 dstQ, RegisterX64 tmpQ, RegisterX64 ptr)
{
    CODEGEN_ASSERT(dstQ.size == SizeX64::qword && tmpQ.size == SizeX64::qword && ptr.size == SizeX64::qword);
    CODEGEN_ASSERT(dstQ != tmpQ && dstQ != ptr && tmpQ != ptr);
    Label isMutable, lenOk, done;
    build.test(byte[ptr + offsetof(Udata, marked)], UDATA_IMMUTABLE_MASK);
    build.jcc(ConditionX64::Zero, isMutable);

    build.mov(tmpQ, qword[rState + offsetof(lua_State, global)]);
    build.mov(tmpQ, qword[tmpQ + int32_t(offsetof(global_State, ext))]);
    build.movzx(dwordReg(dstQ), byte[ptr + offsetof(Udata, tag)]);
    static_assert(offsetof(LuauExtState, udataimmpack) == 0, "LuauExtState::udataimmpack must sit at offset 0");
    build.mov(dstQ, qword[tmpQ + dstQ * 8]);
    build.mov(dwordReg(tmpQ), dword[ptr + offsetof(Udata, len)]);
    build.cmp(dwordReg(tmpQ), 0xffff);
    build.jcc(ConditionX64::BelowEqual, lenOk);
    build.mov(dwordReg(tmpQ), 0xffff);
    build.setLabel(lenOk);
    build.shl(dwordReg(tmpQ), 16);
    build.or_(dstQ, tmpQ);
    build.jmp(done);

    build.setLabel(isMutable);
    build.mov(dwordReg(dstQ), int32_t(LUA_NANTAG_USERDATA));
    build.shl(dstQ, 32);
    build.setLabel(done);
}

// Sets BelowEqual iff src is falsy (LUA_TNIL = 0xffffff80 or LUA_NANTAG_FALSE = 0xffffff81).
inline void emitTestFalsyTagX64(AssemblyBuilderX64& build, RegisterX64 tmp, OperandX64 src)
{
#if LUA_VECTOR_DOUBLE == 1
    (void)tmp;
    build.cmp(src, int32_t(LUA_NANTAG_FALSE));
#else
    CODEGEN_ASSERT(tmp.size == SizeX64::dword);
    if (src.cat != CategoryX64::reg || src.base != tmp)
        build.mov(tmp, src);
    build.sub(tmp, int32_t(LUA_NANTAG_BASE));
    build.cmp(tmp, 1);
#endif
}

// Decodes an encoded NaN-tag word in raw into dst (0..15 base lua_Type), clobbering tmp. raw is preserved.
inline void emitDecodeTagX64(AssemblyBuilderX64& build, RegisterX64 dst, RegisterX64 raw, RegisterX64 tmp)
{
    CODEGEN_ASSERT(dst.size == SizeX64::dword && raw.size == SizeX64::dword && tmp.size == SizeX64::dword);
    CODEGEN_ASSERT(dst != raw && tmp != raw && dst != tmp);
    build.mov(dst, raw);
    build.and_(dst, int32_t(LUA_NANTAG_DECODE_MASK));
    build.lea(qwordReg(tmp), addr[qwordReg(raw) + int32_t(0u - LUA_NANTAG_FAST_UDATA_BASE)]);
    build.cmp(tmp, int32_t(LUA_NANTAG_EXT_UDATA_COUNT));
    build.mov(tmp, LUA_TUSERDATA);
    build.cmov(ConditionX64::Below, dst, tmp);
    build.cmp(raw, int32_t(LUA_NANTAG_FAST_OBJECT_BASE));
    build.mov(tmp, LUA_TOBJECT);
    build.cmov(ConditionX64::AboveEqual, dst, tmp);
    build.lea(qwordReg(tmp), addr[qwordReg(raw) + int32_t(0u - LUA_NANTAG_FAST_LUD_BASE)]);
    build.cmp(tmp, int32_t(LUA_NANTAG_FAST_LUD_COUNT));
    build.mov(tmp, LUA_TLIGHTUSERDATA);
    build.cmov(ConditionX64::Below, dst, tmp);
#if LUA_VECTOR_DOUBLE == 0
    build.cmp(raw, int32_t(LUA_NANTAG_BASE));
    build.mov(tmp, LUA_TVECTOR);
    build.cmov(ConditionX64::Below, dst, tmp);
#endif
}

void jumpOnNumberCmp(AssemblyBuilderX64& build, RegisterX64 tmp, OperandX64 lhs, OperandX64 rhs, IrCondition cond, Label& label, bool floatPrecision);

ConditionX64 getConditionInt(IrCondition cond);

void getTableNodeAtCachedSlot(AssemblyBuilderX64& build, RegisterX64 tmp, RegisterX64 node, RegisterX64 table, int pcpos);
void convertNumberToIndexOrJump(AssemblyBuilderX64& build, RegisterX64 tmp, RegisterX64 numd, RegisterX64 numi, Label& label);

void callArithHelper(IrRegAllocX64& regs, AssemblyBuilderX64& build, int ra, OperandX64 b, OperandX64 c, TMS tm);
void callLengthHelper(IrRegAllocX64& regs, AssemblyBuilderX64& build, int ra, int rb);
void callGetTable(IrRegAllocX64& regs, AssemblyBuilderX64& build, int rb, OperandX64 c, int ra);
void callSetTable(IrRegAllocX64& regs, AssemblyBuilderX64& build, int rb, OperandX64 c, int ra);
void checkObjectBarrierConditions(AssemblyBuilderX64& build, RegisterX64 tmp, RegisterX64 object, RegisterX64 ra, IrOp raOp, int ratag, Label& skip);
void checkObjectBarrierConditions_DEPRECATED(AssemblyBuilderX64& build, RegisterX64 tmp, RegisterX64 object, IrOp ra, int ratag, Label& skip);
void callBarrierObject(IrRegAllocX64& regs, AssemblyBuilderX64& build, RegisterX64 object, IrOp objectOp, RegisterX64 ra, IrOp raOp, int ratag);
void callBarrierObject_DEPRECATED(IrRegAllocX64& regs, AssemblyBuilderX64& build, RegisterX64 object, IrOp objectOp, IrOp ra, int ratag);
void callBarrierTableFast(IrRegAllocX64& regs, AssemblyBuilderX64& build, RegisterX64 table, IrOp tableOp);
void callStepGc(IrRegAllocX64& regs, AssemblyBuilderX64& build);

void emitClearNativeFlag(AssemblyBuilderX64& build);
void emitExit(AssemblyBuilderX64& build, bool continueInVm);
void emitUpdateBase(AssemblyBuilderX64& build);
void emitInterrupt(AssemblyBuilderX64& build);
void emitFallback(IrRegAllocX64& regs, AssemblyBuilderX64& build, int offset, int pcpos);

void emitUpdatePcForExit(AssemblyBuilderX64& build);

void emitReturn(AssemblyBuilderX64& build, ModuleHelpers& helpers);
void emitDispatchLuauCall(AssemblyBuilderX64& build, ModuleHelpers& helpers);

#if LUA_VECTOR_DOUBLE == 1
inline constexpr uint16_t kFastScratchGprX64 = (1u << 0) | (1u << 10) | (1u << 11); // rax, r10, r11
inline constexpr uint16_t kFastScratchXmmX64 = (1u << 0);                           // xmm0 (and ymm0 w/ vzeroupper)
// Dedicated 8-byte slot in sColdSaveArea (between r11 at +64 and xmm0 at +80) used by shared copyVec2* helpers
inline constexpr int32_t kColdRetAddrOffsetX64 = 72;
// Dedicated 16-byte scratch area at the end of sColdSaveArea (past xmm15 at +320..+335) for shared copyVec2Table* helpers
inline constexpr int32_t kColdScratch0OffsetX64 = 336;
inline constexpr int32_t kColdScratch1OffsetX64 = 344;
static_assert(kColdScratch0OffsetX64 >= 80 + 16 * 16, "kColdScratch0OffsetX64 overlaps XMM save slots");
static_assert(kColdScratch1OffsetX64 == kColdScratch0OffsetX64 + 8, "kColdScratch1OffsetX64 must follow kColdScratch0OffsetX64");
static_assert(
    kColdScratch1OffsetX64 + 8 <= int32_t(kStackColdSaveStorage) && (kStackColdSaveStorage % 16) == 0,
    "kStackColdSaveStorage size/alignment mismatch"
);

inline uint16_t getVolatileGprMaskX64(ABIX64 abi)
{
    // SystemV volatile GPRs: rax(0), rcx(1), rdx(2), rsi(6), rdi(7), r8(8), r9(9), r10(10), r11(11)
    // Windows volatile GPRs: rax(0), rcx(1), rdx(2), r8(8), r9(9), r10(10), r11(11)
    return abi == ABIX64::SystemV ? 0x0fc7u : 0x0f07u;
}

inline uint16_t getVolatileXmmMaskX64(ABIX64 abi)
{
    return abi == ABIX64::SystemV ? 0xffffu : 0x003fu;
}

inline int32_t coldGprSlotOffsetX64(uint8_t regIdx)
{
    switch (regIdx)
    {
    case 0:
        return 0; // rax
    case 1:
        return 8; // rcx
    case 2:
        return 16; // rdx
    case 6:
        return 24; // rsi
    case 7:
        return 32; // rdi
    case 8:
        return 40; // r8
    case 9:
        return 48; // r9
    case 10:
        return 56; // r10
    case 11:
        return 64; // r11
    default:
        CODEGEN_ASSERT(!"Non-volatile GPR in cold stub save mask");
        return 0;
    }
}

inline int32_t coldXmmSlotOffsetX64(uint8_t xmmIdx)
{
    CODEGEN_ASSERT(xmmIdx < 16);
    return 80 + int32_t(xmmIdx) * 16;
}

inline void emitSaveColdRegsX64(AssemblyBuilderX64& build, uint16_t gprMask, uint16_t xmmMask)
{
    for (uint8_t i = 0; i < 16; ++i)
    {
        if (gprMask & (1u << i))
            build.mov(qword[sColdSaveArea + coldGprSlotOffsetX64(i)], RegisterX64{SizeX64::qword, i});
    }
    for (uint8_t i = 0; i < 16; ++i)
    {
        if (xmmMask & (1u << i))
            build.vmovups(xmmword[sColdSaveArea + coldXmmSlotOffsetX64(i)], RegisterX64{SizeX64::xmmword, i});
    }
}

inline void emitRestoreColdRegsX64(AssemblyBuilderX64& build, uint16_t gprMask, uint16_t xmmMask)
{
    for (uint8_t i = 0; i < 16; ++i)
    {
        if (xmmMask & (1u << i))
            build.vmovups(RegisterX64{SizeX64::xmmword, i}, xmmword[sColdSaveArea + coldXmmSlotOffsetX64(i)]);
    }
    for (uint8_t i = 0; i < 16; ++i)
    {
        if (gprMask & (1u << i))
            build.mov(RegisterX64{SizeX64::qword, i}, qword[sColdSaveArea + coldGprSlotOffsetX64(i)]);
    }
}

inline void emitSetSavedPcX64(AssemblyBuilderX64& build, RegisterX64 tmp1, RegisterX64 tmp2, uint32_t pcpos)
{
    // Skip when pcpos is kBlockNoStartPc (synthetic IR tests without bytecode mapping).
    if (pcpos == ~0u)
        return;
    CODEGEN_ASSERT(tmp1.size == SizeX64::qword && tmp2.size == SizeX64::qword && tmp1 != tmp2);
    build.mov(tmp1, sCode);
    build.add(tmp1, int32_t((pcpos + 1) * sizeof(Instruction)));
    build.mov(tmp2, qword[rState + offsetof(lua_State, ci)]);
    build.mov(qword[tmp2 + offsetof(CallInfo, savedpc)], tmp1);
}
#endif

} // namespace X64
} // namespace CodeGen
} // namespace Luau
