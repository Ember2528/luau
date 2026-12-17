// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#pragma once

#include "Luau/AssemblyBuilderX64.h"
#include "Luau/DenseHash.h"
#include "Luau/IrData.h"
#include "Luau/IrRegAllocX64.h"

#include "IrValueLocationTracking.h"
#include "luaconf.h"

#include <vector>

struct Proto;

namespace Luau
{
namespace CodeGen
{

struct ModuleHelpers;
struct AssemblyOptions;
struct LoweringStats;
enum class CodeGenCounter : unsigned;

namespace X64
{

struct IrLoweringX64
{
    IrLoweringX64(LogBuilder* logger, AssemblyBuilderX64& build, ModuleHelpers& helpers, IrFunction& function, LoweringStats* stats);

    void lowerInst(IrInst& inst, uint32_t index, const IrBlock& next);
    void startBlock(const IrBlock& curr);
    void finishBlock(const IrBlock& curr, const IrBlock& next);
    void finishFunction();

    bool hasError() const;

    bool isFallthroughBlock(const IrBlock& target, const IrBlock& next);
    void jumpOrFallthrough(IrBlock& target, const IrBlock& next);

    Label& getTargetLabel(IrOp op, uint32_t index, Label& fresh);
    void finalizeTargetLabel(IrOp op, uint32_t index, Label& fresh);

    void jumpOrAbortOnUndefNoFinalize(ConditionX64 cond, IrOp target, uint32_t index, const IrBlock& next, Label& fresh);
    void jumpOrAbortOnUndef(ConditionX64 cond, IrOp target, uint32_t index, const IrBlock& next);
    void jumpOrAbortOnUndef(IrOp target, uint32_t index, const IrBlock& next);

    void storeFloat(OperandX64 dst, IrOp src);
    void storeDoubleAsFloat(OperandX64 dst, IrOp src);
#if LUA_VECTOR_DOUBLE == 0
    void packFloat4(RegisterX64 dst, IrOp x, IrOp y, IrOp z, IrOp w);
#endif
    void checkSafeEnv(IrOp target, uint32_t index, const IrBlock& next);

    void allocAndIncrementCounterAt(CodeGenCounter kind, uint32_t pcpos);
    void incrementCounterAt(size_t offset);

    // Operand data lookup helpers
    OperandX64 memRegDoubleOp(IrOp op);
    OperandX64 memRegFloatOp(IrOp op);
    OperandX64 memRegUintOp(IrOp op);
    OperandX64 memRegIntOp(IrOp op);
    OperandX64 memRegInt64Op(IrOp op);
    OperandX64 memRegTagOp(IrOp op);
    RegisterX64 regOp(IrOp op);
    OperandX64 bufferAddrOp(IrOp bufferOp, IrOp indexOp, uint8_t tag);

    IrConst constOp(IrOp op) const;
    uint8_t tagOp(IrOp op) const;
    int intOp(IrOp op) const;
    int64_t int64Op(IrOp op) const;
    unsigned uintOp(IrOp op) const;
    unsigned importOp(IrOp op) const;
    double doubleOp(IrOp op) const;

    IrBlock& blockOp(IrOp op) const;
    Label& labelOp(IrOp op) const;

    ConditionX64 emitTestConstTag(OperandX64 src, uint8_t ctag);
    void emitCondBranch(ConditionX64 cond, IrOp trueOp, IrOp falseOp, const IrBlock& next);

#if LUA_VECTOR_DOUBLE == 0
    OperandX64 vectorClampMaskOp();
#endif

#if LUA_VECTOR_DOUBLE == 1
    enum class ColdVecStubKind : uint8_t
    {
        EnsureStackLanes,
        GetTableArrLanes,
        CopyVec2Stack,
        CopyVec2Heap,
        CopyVec2Upval,
    };

    struct ColdVecStub
    {
        ColdVecStubKind kind;
        StoreOwnerKind ownerKind = StoreOwnerKind::None;
        Label self;
        Label resume;
        uint16_t liveGprMask = 0;
        uint16_t liveXmmMask = 0;
        RegisterX64 outReg = noreg;
        RegisterX64 ownerReg = noreg;
        RegisterX64 dstBaseReg = noreg;
        RegisterX64 arrLanesReg = noreg;
        RegisterX64 srcValReg = noreg;
        int32_t dstDisp = 0;
        uint32_t pcpos = kBlockNoStartPc;
    };

    void snapshotColdRegs(uint16_t& liveGprMask, uint16_t& liveXmmMask, RegisterX64 excludeGpr1 = noreg, RegisterX64 excludeGpr2 = noreg) const;
    void emitCompareDoubleVecTagAndJump(ColdVecStub& stub, IrOp valOp, RegisterX64 srcVal, uint32_t index, RegisterX64 excludeGpr = noreg);
    void emitColdVecStubs();
#endif

    struct InterruptHandler
    {
        Label self;
        unsigned int pcpos;
        Label next;
    };

    struct ExitHandler
    {
        Label self;
        unsigned int pcpos;
    };

    LogBuilder* logger = nullptr;
    AssemblyBuilderX64& build;
    ModuleHelpers& helpers;

    IrFunction& function;
    LoweringStats* stats = nullptr;

    IrRegAllocX64 regs;

    IrValueLocationTracking valueTracker;

    std::vector<InterruptHandler> interruptHandlers;
    std::vector<ExitHandler> exitHandlers;
    DenseHashMap<uint32_t, uint32_t> exitHandlerMap;
#if LUA_VECTOR_DOUBLE == 1
    std::vector<ColdVecStub> coldVecStubs;
    uint32_t currBcPos = kBlockNoStartPc;
    uint32_t currBlockStart = kInvalidInstIdx;
    uint32_t cachedTagSrcInst = kInvalidInstIdx;
    uint32_t cachedTagInst = kInvalidInstIdx;
#endif

#if LUA_VECTOR_DOUBLE == 0
    OperandX64 vectorClampMask = noreg;
#endif

    uint32_t exitSyncAllocToken = 0;
    uint32_t exitSyncInstIdx = kInvalidInstIdx;
};

} // namespace X64
} // namespace CodeGen
} // namespace Luau
