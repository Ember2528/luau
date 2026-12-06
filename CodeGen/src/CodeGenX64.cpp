// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#include "CodeGenX64.h"

#include "Luau/AssemblyBuilderX64.h"
#include "Luau/IrCallWrapperX64.h"
#include "Luau/UnwindBuilder.h"

#include "CodeGenContext.h"
#include "NativeState.h"
#include "EmitCommonX64.h"

#include "lstate.h"

/* An overview of native environment stack setup that we are making in the entry function:
 * Each line is 8 bytes, stack grows downwards.
 *
 * | ... previous frames ...
 * | rdx home space | (unused)
 * | rcx home space | (unused)
 * | return address |
 * | ... saved non-volatile registers ... <-- rsp + kStackSizeFull
 * |   alignment    |
 * | xmm9 non-vol   |
 * | xmm9 cont.     |
 * | xmm8 non-vol   |
 * | xmm8 cont.     |
 * | xmm7 non-vol   |
 * | xmm7 cont.     |
 * | xmm6 non-vol   |
 * | xmm6 cont.     |
 * | spill slot 5   |
 * | spill slot 4   |
 * | spill slot 3   |
 * | spill slot 2   |
 * | spill slot 1   | <-- rsp + kStackOffsetToSpillSlots
 * | sTemporarySlot |
 * | sCode          |
 * | sClosure       | <-- rsp + kStackOffsetToLocals
 * | argument 6     | <-- rsp + 40
 * | argument 5     | <-- rsp + 32
 * | r9 home space  |
 * | r8 home space  |
 * | rdx home space |
 * | rcx home space | <-- rsp points here
 *
 * Arguments to our entry function are saved to home space only on Windows.
 * Space for arguments to function we call is always reserved, but used only on Windows.
 *
 * Right now we use a frame pointer, but because of a fixed layout we can omit it in the future
 */

namespace Luau
{
namespace CodeGen
{
namespace X64
{

struct EntryLocations
{
    Label start;
    Label prologueEnd;
    Label epilogueStart;
};

static EntryLocations buildEntryFunction(AssemblyBuilderX64& build, UnwindBuilder& unwind)
{
    EntryLocations locations;

    build.align(kFunctionAlignment, X64::AlignmentDataX64::Ud2);

    locations.start = build.setLabel();
    unwind.startFunction();

    RegisterX64 rArg1 = IrCallWrapperX64::suggestArgumentRegister<0>(SizeX64::qword, build);
    RegisterX64 rArg2 = IrCallWrapperX64::suggestArgumentRegister<1>(SizeX64::qword, build);
    RegisterX64 rArg3 = IrCallWrapperX64::suggestArgumentRegister<2>(SizeX64::qword, build);
    RegisterX64 rArg4 = IrCallWrapperX64::suggestArgumentRegister<3>(SizeX64::qword, build);

    // Save common non-volatile registers
    if (build.abi == ABIX64::SystemV)
    {
        // We need to use a standard rbp-based frame setup for debuggers to work with JIT code
        build.push(rbp);
        build.mov(rbp, rsp);
    }

    build.push(rbx);
    build.push(r12);
    build.push(r13);
    build.push(r14);
    build.push(r15);

    if (build.abi == ABIX64::Windows)
    {
        // Save non-volatile registers that are specific to Windows x64 ABI
        build.push(rdi);
        build.push(rsi);

        // On Windows, rbp is available as a general-purpose non-volatile register and this might be freed up
        build.push(rbp);
    }

    // Allocate stack space
    uint8_t usableXmmRegCount = getXmmRegisterCount(build.abi);
    unsigned xmmStorageSize = getNonVolXmmStorageSize(build.abi, usableXmmRegCount);
    unsigned fullStackSize = getFullStackSize(build.abi, usableXmmRegCount);

    build.sub(rsp, fullStackSize);

    OperandX64 xmmStorageOffset = rsp + (fullStackSize - (kStackAlign + xmmStorageSize));

    // On Windows, we have to save non-volatile xmm registers
    std::vector<RegisterX64> savedXmmRegs;

    if (build.abi == ABIX64::Windows)
    {
        if (usableXmmRegCount > kWindowsFirstNonVolXmmReg)
            savedXmmRegs.reserve(usableXmmRegCount - kWindowsFirstNonVolXmmReg);

        for (uint8_t i = kWindowsFirstNonVolXmmReg, offset = 0; i < usableXmmRegCount; i++, offset += 16)
        {
            RegisterX64 xmmReg = RegisterX64{SizeX64::xmmword, i};
            build.vmovaps(xmmword[xmmStorageOffset + offset], xmmReg);
            savedXmmRegs.push_back(xmmReg);
        }
    }

    locations.prologueEnd = build.setLabel();

    uint32_t prologueSize = build.getLabelOffset(locations.prologueEnd) - build.getLabelOffset(locations.start);

    if (build.abi == ABIX64::SystemV)
        unwind.prologueX64(prologueSize, fullStackSize, /* setupFrame= */ true, {rbx, r12, r13, r14, r15}, {});
    else if (build.abi == ABIX64::Windows)
        unwind.prologueX64(prologueSize, fullStackSize, /* setupFrame= */ false, {rbx, r12, r13, r14, r15, rdi, rsi, rbp}, savedXmmRegs);

    // Setup native execution environment
    build.mov(rState, rArg1);
    build.mov(rNativeContext, rArg4);
    build.mov(rBase, qword[rState + offsetof(lua_State, base)]); // L->base
    build.mov(rax, qword[rState + offsetof(lua_State, ci)]);     // L->ci
    build.mov(rax, qword[rax + offsetof(CallInfo, func)]);       // L->ci->func
    build.mov(rax, qword[rax + offsetof(TValue, value.gc)]);     // L->ci->func->value.gc aka cl
    build.mov(sClosure, rax);
    build.mov(rConstants, qword[rArg2 + offsetof(Proto, k)]); // proto->k
    build.mov(rax, qword[rArg2 + offsetof(Proto, code)]);     // proto->code
    build.mov(sCode, rax);

    // Jump to the specified instruction; further control flow will be handled with custom ABI with register setup from EmitCommonX64.h
    build.jmp(rArg3);

    // Even though we jumped away, we will return here in the end
    locations.epilogueStart = build.setLabel();

    // Epilogue and exit
    if (build.abi == ABIX64::Windows)
    {
        // xmm registers are restored before the official epilogue that has to start with 'add rsp/lea rsp'
        for (uint8_t i = kWindowsFirstNonVolXmmReg, offset = 0; i < usableXmmRegCount; i++, offset += 16)
            build.vmovaps(RegisterX64{SizeX64::xmmword, i}, xmmword[xmmStorageOffset + offset]);
    }

    build.add(rsp, fullStackSize);

    if (build.abi == ABIX64::Windows)
    {
        build.pop(rbp);
        build.pop(rsi);
        build.pop(rdi);
    }

    build.pop(r15);
    build.pop(r14);
    build.pop(r13);
    build.pop(r12);
    build.pop(rbx);

    if (build.abi == ABIX64::SystemV)
        build.pop(rbp);

    build.ret();

    // Our entry function is special, it spans the whole remaining code area
    unwind.finishFunction(build.getLabelOffset(locations.start), kFullBlockFunction);

    return locations;
}

bool initHeaderFunctions(BaseCodeGenContext& codeGenContext)
{
    AssemblyBuilderX64 build(/* logger= */ nullptr, /* features= */ 0);
    UnwindBuilder& unwind = *codeGenContext.unwindBuilder.get();

    unwind.startInfo(UnwindBuilder::X64);

    EntryLocations entryLocations = buildEntryFunction(build, unwind);

    build.finalize();

    unwind.finishInfo();

    CODEGEN_ASSERT(build.data.empty());

    codeGenContext.gateAllocationData =
        codeGenContext.codeAllocator.allocate(build.data.data(), int(build.data.size()), build.code.data(), int(build.code.size()));

    if (!codeGenContext.gateAllocationData.start)
        return false;

    uint8_t* codeStart = codeGenContext.gateAllocationData.codeStart;

    // Set the offset at the beginning so that functions in new blocks will not overlay the locations
    // specified by the unwind information of the entry function
    unwind.setBeginOffset(build.getLabelOffset(entryLocations.prologueEnd));

    codeGenContext.context.gateEntry = codeStart + build.getLabelOffset(entryLocations.start);
    codeGenContext.context.gateExit = codeStart + build.getLabelOffset(entryLocations.epilogueStart);

    return true;
}

void assembleHelpers(LogBuilder* logger, X64::AssemblyBuilderX64& build, ModuleHelpers& helpers)
{
    if (logger)
        logger->append("; updatePcAndContinueInVm\n");
    build.setLabel(helpers.updatePcAndContinueInVm);
    emitUpdatePcForExit(build);

    if (logger)
        logger->append("; exitContinueVmClearNativeFlag\n");
    build.setLabel(helpers.exitContinueVmClearNativeFlag);
    emitClearNativeFlag(build);

    if (logger)
        logger->append("; exitContinueVm\n");
    build.setLabel(helpers.exitContinueVm);
    emitExit(build, /* continueInVm */ true);

    if (logger)
        logger->append("; exitNoContinueVm\n");
    build.setLabel(helpers.exitNoContinueVm);
    emitExit(build, /* continueInVm */ false);

    if (logger)
        logger->append("; interrupt\n");
    build.setLabel(helpers.interrupt);
    emitInterrupt(build);

    if (logger)
        logger->append("; return\n");
    build.setLabel(helpers.return_);
    emitReturn(build, helpers);

#if LUA_VECTOR_DOUBLE == 1
    uint16_t volGpr = getVolatileGprMaskX64(build.abi);
    uint16_t volXmm = getVolatileXmmMaskX64(build.abi);
    uint16_t slowSaveGpr = uint16_t(volGpr & ~kFastScratchGprX64);
    RegisterX64 arg0 = IrCallWrapperX64::suggestArgumentRegister<0>(SizeX64::qword, build);
    RegisterX64 arg1 = IrCallWrapperX64::suggestArgumentRegister<1>(SizeX64::qword, build);
    RegisterX64 arg2 = IrCallWrapperX64::suggestArgumentRegister<2>(SizeX64::qword, build);
    RegisterX64 arg3 = IrCallWrapperX64::suggestArgumentRegister<3>(SizeX64::qword, build);

    // copyVec2Stack: rax = TValue* dst, r10 = const double* srcPtr, r11 = return address
    {
        if (logger)
            logger->append("; copyVec2Stack\n");
        build.setLabel(helpers.copyVec2Stack);
        Label notYetVec, slowCall;
        build.cmp(dword[rax + offsetof(TValue, tt)], encodeTagImm(LUA_TVECTOR));
        build.jcc(ConditionX64::NotEqual, notYetVec);

        build.mov(rax, qword[rax + offsetof(TValue, value)]);
        emitSaveColdRegsX64(build, 0, kFastScratchXmmX64);
        build.vmovupd(ymm0, ymmword[r10]);
        build.vmovupd(ymmword[rax], ymm0);
        build.vzeroupper();
        emitRestoreColdRegsX64(build, 0, kFastScratchXmmX64);
        build.jmp(r11);

        build.setLabel(notYetVec);
        build.mov(qword[sColdSaveArea + kColdRetAddrOffsetX64], r11);
        build.mov(r11, qword[rState + offsetof(lua_State, stacklanes)]);
        build.test(r11, r11);
        build.jcc(ConditionX64::Zero, slowCall);

        build.mov(qword[sTemporarySlot + 0], rax);
        build.sub(rax, qword[rState + offsetof(lua_State, stack)]);
        build.lea(r11, addr[r11 + rax * 2]);
        build.mov(rax, qword[sTemporarySlot + 0]);
        emitSaveColdRegsX64(build, 0, kFastScratchXmmX64);
        build.vmovupd(ymm0, ymmword[r10]);
        build.vmovupd(ymmword[r11], ymm0);
        build.vzeroupper();
        build.mov(qword[rax + offsetof(TValue, value)], r11);
        build.mov(dword[rax + offsetof(TValue, tt)], encodeTagImm(LUA_TVECTOR));
        emitRestoreColdRegsX64(build, 0, kFastScratchXmmX64);
        build.jmp(qword[sColdSaveArea + kColdRetAddrOffsetX64]);

        build.setLabel(slowCall);
        emitSaveColdRegsX64(build, slowSaveGpr, volXmm);
        build.mov(arg0, rState);
        build.mov(arg1, rax);
        build.mov(arg2, r10);
        build.call(qword[rNativeContext + offsetof(NativeContext, copyVecPtr2Stack)]);
        emitRestoreColdRegsX64(build, slowSaveGpr, volXmm);
        build.jmp(qword[sColdSaveArea + kColdRetAddrOffsetX64]);
    }

    // copyVec2Upval: rax = UpVal* uv, r10 = const double* srcPtr, r11 = return address
    {
        if (logger)
            logger->append("; copyVec2Upval\n");
        build.setLabel(helpers.copyVec2Upval);
        Label slowCall;
        build.mov(qword[sColdSaveArea + kColdRetAddrOffsetX64], r11);
        build.mov(r11, qword[rax + offsetof(UpVal, v)]);
        build.cmp(dword[r11 + offsetof(TValue, tt)], encodeTagImm(LUA_TVECTOR));
        build.jcc(ConditionX64::NotEqual, slowCall);

        build.mov(r11, qword[r11 + offsetof(TValue, value)]);
        emitSaveColdRegsX64(build, 0, kFastScratchXmmX64);
        build.vmovupd(ymm0, ymmword[r10]);
        build.vmovupd(ymmword[r11], ymm0);
        build.vzeroupper();
        emitRestoreColdRegsX64(build, 0, kFastScratchXmmX64);
        build.jmp(qword[sColdSaveArea + kColdRetAddrOffsetX64]);

        build.setLabel(slowCall);
        emitSaveColdRegsX64(build, slowSaveGpr, volXmm);
        build.mov(arg0, rState);
        build.mov(arg1, rax);
        build.mov(arg2, r10);
        build.call(qword[rNativeContext + offsetof(NativeContext, copyVecPtr2Upval)]);
        emitRestoreColdRegsX64(build, slowSaveGpr, volXmm);
        build.jmp(qword[sColdSaveArea + kColdRetAddrOffsetX64]);
    }

    // Shared heap tails (retAddr is always in qword[sColdSaveArea + kColdRetAddrOffsetX64])
    Label sharedOverwriteInPlace, sharedHeapSlow;
    Label copyVec2TableMruCheck, checkSlot1, haveTlInR11, tableBumpMiss;

    if (logger)
        logger->append("; copyVec2HeapOverwrite\n");
    build.setLabel(sharedOverwriteInPlace);
    build.mov(rax, qword[rax + offsetof(TValue, value)]);
    emitSaveColdRegsX64(build, 0, kFastScratchXmmX64);
    build.vmovupd(ymm0, ymmword[r10]);
    build.vmovupd(ymmword[rax], ymm0);
    build.vzeroupper();
    emitRestoreColdRegsX64(build, 0, kFastScratchXmmX64);
    build.jmp(qword[sColdSaveArea + kColdRetAddrOffsetX64]);

    if (logger)
        logger->append("; copyVec2HeapSlow\n");
    build.setLabel(sharedHeapSlow);
    emitSaveColdRegsX64(build, slowSaveGpr, volXmm);
    build.mov(arg0, rState);
    build.mov(arg1, r11);
    build.mov(arg2, rax);
    build.mov(arg3, r10);
    build.mov(eax, dword[sTemporarySlot + 0]);
    build.call(qword[rNativeContext + rax]);
    emitRestoreColdRegsX64(build, slowSaveGpr, volXmm);
    build.jmp(qword[sColdSaveArea + kColdRetAddrOffsetX64]);

    // copyVec2Table{Generic,Node,Arr}: rax = dst, r10 = srcPtr, r11 = owner
    if (logger)
        logger->append("; copyVec2TableGeneric\n");
    build.setLabel(helpers.copyVec2TableGeneric);
    build.jmp(copyVec2TableMruCheck);

    if (logger)
        logger->append("; copyVec2TableNode\n");
    build.setLabel(helpers.copyVec2TableNode);
    build.jmp(copyVec2TableMruCheck);

    if (logger)
        logger->append("; copyVec2TableArr\n");
    build.setLabel(helpers.copyVec2TableArr);

    build.setLabel(copyVec2TableMruCheck);
    build.cmp(dword[rax + offsetof(TValue, tt)], encodeTagImm(LUA_TVECTOR));
    build.jcc(ConditionX64::Equal, sharedOverwriteInPlace);

    build.mov(qword[sColdSaveArea + coldGprSlotOffsetX64(10)], r10);
    build.mov(qword[sColdSaveArea + coldGprSlotOffsetX64(11)], r11);
    build.mov(r10, qword[rState + offsetof(lua_State, global)]);
    build.cmp(qword[r10 + offsetof(global_State, lastlanetable)], r11);
    build.jcc(ConditionX64::NotEqual, checkSlot1);
    build.mov(r11, qword[r10 + offsetof(global_State, lasttablelanes)]);
    build.jmp(haveTlInR11);

    build.setLabel(checkSlot1);
    build.cmp(qword[r10 + offsetof(global_State, lastlanetable) + sizeof(void*)], r11);
    build.jcc(ConditionX64::NotEqual, tableBumpMiss);
    build.mov(r11, qword[r10 + offsetof(global_State, lasttablelanes) + sizeof(void*)]);
    build.jmp(haveTlInR11);

    // copyVec2TableArrWithLanes: rax = dst, r10 = srcPtr, r11 = owner, [sTemporarySlot + 0] = TableLanes* tl
    if (logger)
        logger->append("; copyVec2TableArrWithLanes\n");
    build.setLabel(helpers.copyVec2TableArrWithLanes);
    build.cmp(dword[rax + offsetof(TValue, tt)], encodeTagImm(LUA_TVECTOR));
    build.jcc(ConditionX64::Equal, sharedOverwriteInPlace);
    build.mov(qword[sColdSaveArea + coldGprSlotOffsetX64(10)], r10);
    build.mov(qword[sColdSaveArea + coldGprSlotOffsetX64(11)], r11);
    build.mov(r11, qword[sTemporarySlot + 0]);

    build.setLabel(haveTlInR11);
    build.test(r11, r11);
    build.jcc(ConditionX64::Zero, tableBumpMiss);
    build.mov(r10, qword[r11 + offsetof(TableLanes, bumpcur)]);
    build.cmp(r10, qword[r11 + offsetof(TableLanes, bumpend)]);
    build.jcc(ConditionX64::NotBelow, tableBumpMiss);

    emitSaveColdRegsX64(build, 0, kFastScratchXmmX64);
    build.add(r10, int32_t(sizeof(DoubleVectorLanes)));
    build.mov(qword[r11 + offsetof(TableLanes, bumpcur)], r10);
    build.sub(r10, int32_t(sizeof(DoubleVectorLanes)));
    build.mov(r11, qword[sColdSaveArea + coldGprSlotOffsetX64(10)]);
    build.vmovupd(ymm0, ymmword[r11]);
    build.vmovupd(ymmword[r10], ymm0);
    build.vzeroupper();
    build.mov(dwordReg(r11), encodeTagImm(LUA_TVECTOR));
    build.vmovq(xmm0, r10);
    build.vpinsrd(xmm0, xmm0, dwordReg(r11), 3);
    build.vmovups(xmmword[rax], xmm0);
    emitRestoreColdRegsX64(build, 0, kFastScratchXmmX64);
    build.jmp(qword[sColdSaveArea + kColdRetAddrOffsetX64]);

    build.setLabel(tableBumpMiss);
    build.mov(r10, qword[sColdSaveArea + coldGprSlotOffsetX64(10)]);
    build.mov(r11, qword[sColdSaveArea + coldGprSlotOffsetX64(11)]);
    build.mov(dword[sTemporarySlot + 0], int32_t(offsetof(NativeContext, copyVecPtr2Table)));
    build.jmp(sharedHeapSlow);

    auto emitHeapKindHelper = [&](const char* name, Label& label, int32_t helperOffset)
    {
        if (logger)
            logger->formatAppend("; %s\n", name);
        build.setLabel(label);
        build.cmp(dword[rax + offsetof(TValue, tt)], encodeTagImm(LUA_TVECTOR));
        build.jcc(ConditionX64::Equal, sharedOverwriteInPlace);
        build.mov(dword[sTemporarySlot + 0], helperOffset);
        build.jmp(sharedHeapSlow);
    };

    emitHeapKindHelper("copyVec2Closure", helpers.copyVec2Closure, int32_t(offsetof(NativeContext, copyVecPtr2Closure)));
    emitHeapKindHelper("copyVec2Object", helpers.copyVec2Object, int32_t(offsetof(NativeContext, copyVecPtr2Object)));
#endif
}

} // namespace X64
} // namespace CodeGen
} // namespace Luau
