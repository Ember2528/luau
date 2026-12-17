// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#pragma once

#include "Luau/AssemblyBuilderA64.h"
#include "Luau/CodeGenOptions.h"
#include "Luau/DenseHash.h"
#include "Luau/IrData.h"

#include "IrRegAllocA64.h"
#include "IrValueLocationTracking.h"
#include "luaconf.h"

#include <vector>

namespace Luau
{
namespace CodeGen
{

struct ModuleHelpers;
struct AssemblyOptions;
struct LoweringStats;
enum class CodeGenCounter : unsigned;

namespace A64
{

struct IrLoweringA64
{
    IrLoweringA64(LogBuilder* logger, AssemblyBuilderA64& build, ModuleHelpers& helpers, IrFunction& function, LoweringStats* stats);

    void lowerInst(IrInst& inst, uint32_t index, const IrBlock& next);
    void startBlock(const IrBlock& curr);
    void finishBlock(const IrBlock& curr, const IrBlock& next);
    void finishFunction();

    bool hasError() const;

    bool isFallthroughBlock(const IrBlock& target, const IrBlock& next);
    void jumpOrFallthrough(IrBlock& target, const IrBlock& next);

    Label& getTargetLabel(IrOp op, uint32_t index, Label& fresh);
    void finalizeTargetLabel(IrOp op, uint32_t index, Label& fresh);

    void checkSafeEnv(IrOp target, uint32_t index, const IrBlock& next);

    void allocAndIncrementCounterAt(CodeGenCounter kind, uint32_t pcpos);
    void incrementCounterAt(size_t offset);

    void checkObjectBarrierConditions(RegisterA64 object, RegisterA64 temp, RegisterA64 ra, IrOp raOp, int ratag, Label& skip);
#if LUA_VECTOR_DOUBLE == 0
    void packFloat4(RegisterA64 dst, IrOp x, IrOp y, IrOp z, IrOp w);
#endif

    // Operand data build helpers
    // May emit data/address synthesis instructions
    RegisterA64 tempDouble(IrOp op);
    RegisterA64 tempFloat(IrOp op);
    RegisterA64 tempInt(IrOp op);
    RegisterA64 tempInt64(IrOp op);
    RegisterA64 tempUint(IrOp op);
    AddressA64 tempAddr(IrOp op, int offset, RegisterA64 tempStorage = noreg); // Existing temporary register can be provided
    AddressA64 tempAddrBuffer(IrOp bufferOp, IrOp indexOp, uint8_t tag);

    // May emit restore instructions
    RegisterA64 regOp(IrOp op);

    // Operand data lookup helpers
    IrConst constOp(IrOp op) const;
    uint8_t tagOp(IrOp op) const;
    int intOp(IrOp op) const;
    int64_t int64Op(IrOp op) const;
    unsigned uintOp(IrOp op) const;
    unsigned importOp(IrOp op) const;
    double doubleOp(IrOp op) const;

    IrBlock& blockOp(IrOp op) const;
    Label& labelOp(IrOp op) const;

    ConditionA64 emitTestConstTag(RegisterA64 srcW, uint8_t ctag);
    void emitCondBranch(ConditionA64 cond, IrOp trueOp, IrOp falseOp, const IrBlock& next);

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
        uint32_t liveGprMask = 0;
        uint32_t liveSimdMask = 0;
        RegisterA64 outReg = noreg;
        RegisterA64 ownerReg = noreg;
        RegisterA64 dstBaseReg = noreg;
        RegisterA64 arrLanesReg = noreg;
        RegisterA64 srcValReg = noreg;
        int32_t dstDisp = 0;
        uint32_t pcpos = kBlockNoStartPc;
    };

    void snapshotColdRegs(uint32_t& liveGprMask, uint32_t& liveSimdMask, RegisterA64 excludeGpr1 = noreg, RegisterA64 excludeGpr2 = noreg) const;
    void emitCompareDoubleVecTagAndJump(ColdVecStub& stub, IrOp valOp, RegisterA64 srcVal, uint32_t index, RegisterA64 excludeGpr = noreg);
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
    AssemblyBuilderA64& build;
    ModuleHelpers& helpers;

    IrFunction& function;
    LoweringStats* stats = nullptr;

    IrRegAllocA64 regs;

    IrValueLocationTracking valueTracker;

    std::vector<InterruptHandler> interruptHandlers;
    std::vector<ExitHandler> exitHandlers;
    DenseHashMap<uint32_t, uint32_t> exitHandlerMap;
#if LUA_VECTOR_DOUBLE == 1
    std::vector<ColdVecStub> coldVecStubs;
    uint32_t cachedTagSrcInst = kInvalidInstIdx;
    uint32_t cachedTagInst = kInvalidInstIdx;
#endif

    uint32_t exitSyncAllocToken = 0;
    uint32_t exitSyncInstIdx = kInvalidInstIdx;
#if LUA_VECTOR_DOUBLE == 1
    uint32_t currBcPos = kBlockNoStartPc;
#endif
#if LUA_VECTOR_DOUBLE == 0
    uint32_t vectorClampMaskOffset = 0;
#endif

    bool error = false;
};

} // namespace A64
} // namespace CodeGen
} // namespace Luau
