// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#pragma once

#include "Luau/AssemblyBuilderA64.h"
#include "Luau/AssemblyBuilderX64.h"
#include "Luau/CodeGen.h"
#include "Luau/IrBuilder.h"
#include "Luau/IrDump.h"
#include "Luau/IrUtils.h"
#include "Luau/LogBuilder.h"
#include "Luau/LoweringStats.h"
#include "Luau/OptimizeConstProp.h"
#include "Luau/OptimizeDeadStore.h"
#include "Luau/OptimizeFinalX64.h"

#include "CodeGenContext.h"
#include "EmitCommon.h"
#include "IrLoweringA64.h"
#include "IrLoweringX64.h"

#include "lgc.h"
#include "lobject.h"
#include "lstate.h"

#include <algorithm>
#include <bitset>
#include <utility>
#include <vector>

LUAU_FASTFLAG(DebugCodegenOptSize)
LUAU_FASTINT(CodegenHeuristicsInstructionLimit)
LUAU_FASTINT(CodegenHeuristicsBlockLimit)
LUAU_FASTINT(CodegenHeuristicsBlockInstructionLimit)
LUAU_FASTFLAG(DebugLuauUserDefinedClassesRuntime)

namespace Luau
{
namespace CodeGen
{

template<typename Fn>
struct VmRegDefVisitor
{
    int regCount;
    Fn onDef;

    void killReg(int r)
    {
        if (unsigned(r) < unsigned(regCount))
            onDef(r);
    }

    void def(IrOp op, int offset = 0)
    {
        killReg(vmRegOp(op) + offset);
    }
    void use(IrOp, int = 0) {}
    void maybeDef(IrOp op)
    {
        if (op.kind == IrOpKind::VmReg)
            killReg(vmRegOp(op));
    }
    void maybeUse(IrOp) {}
    void defVarargs(uint8_t start)
    {
        for (int r = int(start); r < regCount; ++r)
            onDef(r);
    }
    void useVarargs(uint8_t) {}
    void defRange(int start, int count)
    {
        int end = count < 0 ? regCount : std::min(start + count, regCount);
        for (int r = std::max(0, start); r < end; ++r)
            onDef(r);
    }
    void useRange(int, int) {}
    void capture(int reg)
    {
        killReg(reg);
    }
};

template<typename Fn>
VmRegDefVisitor<Fn> makeVmRegDefVisitor(int regCount, Fn&& onDef)
{
    return VmRegDefVisitor<Fn>{regCount, std::forward<Fn>(onDef)};
}

inline void gatherFunctionsHelper(
    std::vector<Proto*>& results,
    Proto* proto,
    const unsigned int flags,
    const bool hasNativeFunctions,
    const bool root
)
{
    // lazy-load stubs (luau_loadlazy) have no code yet; they run interpreted once built
    if (proto->lazychunk)
        return;

    if (results.size() <= size_t(proto->bytecodeid))
        results.resize(proto->bytecodeid + 1);

    // Skip protos that we've already compiled in this run: this happens because at -O2, inlined functions get their protos reused
    if (results[proto->bytecodeid])
        return;

    // if native module, compile cold functions if requested
    // if not native module, compile function if it has native attribute and is not root
    bool shouldGather = hasNativeFunctions ? (!root && (proto->flags & LPF_NATIVE_FUNCTION) != 0)
                                           : ((proto->flags & LPF_NATIVE_COLD) == 0 || (flags & CodeGen_ColdFunctions) != 0);

    if (shouldGather)
        results[proto->bytecodeid] = proto;

    // Recursively traverse child protos even if we aren't compiling this one
    for (int i = 0; i < proto->sizep; i++)
        gatherFunctionsHelper(results, proto->p[i], flags, hasNativeFunctions, false);
}

inline void gatherFunctions(std::vector<Proto*>& results, Proto* root, const unsigned int flags, const bool hasNativeFunctions = false)
{
    gatherFunctionsHelper(results, root, flags, hasNativeFunctions, true);
}

inline unsigned getInstructionCount(const std::vector<IrInst>& instructions, IrCmd cmd)
{
    return unsigned(std::count_if(
        instructions.begin(),
        instructions.end(),
        [&cmd](const IrInst& inst)
        {
            return inst.cmd == cmd;
        }
    ));
}

template<typename Visitor>
inline void invalidateCallClobberedVmRegs(Visitor& visitor, const IrInst& inst)
{
    switch (inst.cmd)
    {
    case IrCmd::CALL:
    case IrCmd::INVOKE_FASTPCALL:
        if (HAS_OP_A(inst) && inst.ops[0].kind == IrOpKind::VmReg)
            visitor.defRange(vmRegOp(inst.ops[0]), -1);
        break;
    case IrCmd::INVOKE_NAMECALL:
    case IrCmd::FASTCALL:
    case IrCmd::INVOKE_FASTCALL:
        if (HAS_OP_B(inst) && inst.ops[1].kind == IrOpKind::VmReg)
            visitor.defRange(vmRegOp(inst.ops[1]), -1);
        break;
    case IrCmd::FORGLOOP:
    case IrCmd::FORGLOOP_FALLBACK:
        if (HAS_OP_A(inst) && inst.ops[0].kind == IrOpKind::VmReg)
            visitor.defRange(vmRegOp(inst.ops[0]) + 2, -1);
        break;
    default:
        break;
    }
}

inline bool getConstTag(IrFunction& function, IrOp op, uint8_t& tag)
{
    if (op.kind != IrOpKind::Constant)
        return false;
    const IrConst& c = function.constOp(op);
    if (c.kind != IrConstKind::Tag)
        return false;
    tag = c.valueTag;
    return true;
}

#if LUA_VECTOR_DOUBLE == 0
void optimizeInlineVectorTags(IrFunction& function);
#else
struct PendingVecSrc
{
    int reg1 = -1;
    int reg2 = -1;
    bool anyReg = false;
    bool heap = false;

    bool hasDependency() const
    {
        return reg1 >= 0 || reg2 >= 0 || anyReg || heap;
    }
};

PendingVecSrc classifyPendingVecSrc(const IrFunction& function, IrOp op);
bool isPendingVecSrcWritten(IrFunction& function, IrInst& inst, const PendingVecSrc& src, const std::bitset<256>& capturedRegs);
void optimizeOwnerLocalDoubles(IrFunction& function);
void annotateKnownVectorStores(IrFunction& function, const std::vector<uint32_t>& sortedBlocks);
#endif
void fuseBooleanTagStores(IrFunction& function);
void optimizeTagTruthiness(IrFunction& function);
void optimizeFastUdataOps(IrFunction& function);
void finalizeSubstitutions(IrFunction& function, const std::vector<uint32_t>& sortedBlocks);
bool verifyTValueSafety(IrFunction& function, const std::vector<uint32_t>& sortedBlocks);

inline VmEnvironmentInfo populateVmEnvironmentInfo(lua_State* L, bool allowVmSpecialization = true)
{
    VmEnvironmentInfo envInfo;
    envInfo.allowVmSpecialization = allowVmSpecialization;
    envInfo.hasPcall = L->global->builtinPcall != nullptr;
    envInfo.hasXpcall = L->global->builtinXpcall != nullptr;
    static_assert(
        LUA_UTAG_LIMIT > 0 && LUA_UTAG_LIMIT <= VmEnvironmentInfo::kUdataTagLimit, "LUA_UTAG_LIMIT exceeds VmEnvironmentInfo::kUdataTagLimit"
    );
    static_assert(LUA_UTAG_MASK_WORDS <= VmEnvironmentInfo::kUdataTagMaskWords, "LUA_UTAG_MASK_WORDS exceeds VmEnvironmentInfo::kUdataTagMaskWords");
    static_assert(LUA_UTAG_FAST_SLOTS == VmEnvironmentInfo::kUdataFastSlots, "LUA_UTAG_FAST_SLOTS mismatch");
    static_assert(VmEnvironmentInfo::kUdataCapNoMt == LUA_UDATA_CAP_NO_MT, "VmEnvironmentInfo NO_MT cap bit mismatch");
    if (!allowVmSpecialization)
    {
        // Keep dynamic immutable-userdata tag/extra loading active so shared modules never bake VM-local fast slots or caps.
        envInfo.hasImmutableUdata = true;
        return envInfo;
    }

    envInfo.hasImmutableUdata = L->global->hasimmutableudata;
    if (LuauExtState* ext = L->global->ext)
    {
        memcpy(envInfo.udataFastSlot, ext->udatafastslot, sizeof(ext->udatafastslot));
        memcpy(envInfo.udataCaps, ext->udatacaps, sizeof(ext->udatacaps));
        if (envInfo.hasImmutableUdata)
        {
            for (int i = 0; i < LUA_UTAG_LIMIT; i++)
            {
                if (ext->udatafastslot[i] < LUA_UTAG_FAST_SLOTS && (ext->udatacaps[i] & LUA_UDATA_CAP_NO_MT) != 0)
                {
                    envInfo.hasNoMtUdata = true;
                    break;
                }
            }
        }
        if (ext->inlinefieldcount > 0)
        {
            envInfo.inlineFields.reserve(ext->inlinefieldcount);
            for (uint8_t i = 0; i < ext->inlinefieldcount; i++)
            {
                const LuauInlineFieldDesc& d = ext->inlinefields[i];
                envInfo.inlineFields.push_back({d.name, d.kind, d.tagorkind, d.fieldtype, d.offsetorbit, d.bitwidth});
            }
        }
        if (FFlag::DebugLuauUserDefinedClassesRuntime)
        {
            for (uint8_t slot = 0; slot < LUA_OBJECT_FAST_SLOTS; slot++)
            {
                if (LuauClass* cls = ext->fastclasses[slot])
                {
                    if (!isdead(L->global, obj2gco(cls)) && cls->offsettomember != nullptr)
                    {
                        for (uint32_t off = 0; off < cls->numberofinstancemembers; off++)
                        {
                            if (TString* name = cls->offsettomember[off])
                                envInfo.fastObjectMembers.push_back({name, slot, off});
                        }
                    }
                }
            }
        }
    }
    return envInfo;
}

struct VmSpecializationLocks
{
    std::vector<IrFunction::UsedInlineFieldKey> inlineFields;
    uint64_t bakedUdataTags[VmEnvironmentInfo::kUdataTagMaskWords] = {};
    bool bakedGenericNonImmUdataStore = false;
};

inline void recordVmSpecializationLocks(VmSpecializationLocks& dst, const IrFunction& fn)
{
    dst.inlineFields.insert(dst.inlineFields.end(), fn.usedInlineFields.begin(), fn.usedInlineFields.end());
    for (int i = 0; i < VmEnvironmentInfo::kUdataTagMaskWords; i++)
        dst.bakedUdataTags[i] |= fn.bakedUdataTags[i];
    dst.bakedGenericNonImmUdataStore |= fn.bakedGenericNonImmUdataStore;
}

inline void commitVmSpecializationLocks(lua_State* L, const VmSpecializationLocks& locks) noexcept
{
    global_State* g = L->global;
    if (locks.bakedGenericNonImmUdataStore)
        g->udatagenericstorelocked = true;
    for (int i = 0; i < LUA_UTAG_MASK_WORDS; i++)
        g->udatastaticbaked[i] |= locks.bakedUdataTags[i];

    if (!locks.inlineFields.empty())
    {
        if (LuauExtState* ext = g->ext)
        {
            for (const IrFunction::UsedInlineFieldKey& key : locks.inlineFields)
            {
                for (uint8_t i = 0; i < ext->inlinefieldcount; i++)
                {
                    LuauInlineFieldDesc& desc = ext->inlinefields[i];
                    if (desc.kind == key.kind && desc.tagorkind == key.tagOrKind && desc.name == key.namePtr)
                        desc.locked = 1;
                }
            }
        }
    }
}

template<typename AssemblyBuilder, typename IrLowering>
inline bool lowerImpl(
    LogBuilder* logger,
    AssemblyBuilder& build,
    IrLowering& lowering,
    IrFunction& function,
    const std::vector<uint32_t>& sortedBlocks,
    int bytecodeid,
    AssemblyOptions options
)
{
    if (!verifyTValueSafety(function, sortedBlocks))
    {
        if (function.stats)
            ++function.stats->loweringErrors;
        return false;
    }

    // For each IR instruction that begins a bytecode instruction, which bytecode instruction is it?
    std::vector<uint32_t> bcLocations(function.instructions.size() + 1, ~0u);

    for (size_t i = 0; i < function.bcMapping.size(); ++i)
    {
        uint32_t irLocation = function.bcMapping[i].irLocation;

        if (irLocation != ~0u)
            bcLocations[irLocation] = uint32_t(i);
    }

    if (!logger)
    {
        options.includeAssembly = false;
        options.includeIr = false;
    }

    bool outputEnabled = options.includeAssembly || options.includeIr;

    std::string emptyLog;
    IrToStringContext ctx{
        logger ? logger->text : emptyLog, function.blocks, function.constants, function.cfg, function.vmExitInfo, function.counterSets, function.proto
    };

    // We use this to skip outlined fallback blocks from IR/asm text output
    size_t textSize = ctx.result.length();
    uint32_t codeSize = build.getCodeSize();
    bool seenFallback = false;

    IrBlock dummy;
    dummy.start = ~0u;

    // Make sure entry block is first
    CODEGEN_ASSERT(sortedBlocks[0] == 0);
    CODEGEN_ASSERT(function.entryBlock == 0);

#if LUA_VECTOR_DOUBLE == 1
    std::vector<uint32_t> blockEndBcPos(function.blocks.size(), kBlockNoStartPc);
#endif

    for (size_t i = 0; i < sortedBlocks.size(); ++i)
    {
        uint32_t blockIndex = sortedBlocks[i];
        IrBlock& block = function.blocks[blockIndex];

        if (block.kind == IrBlockKind::Dead)
            continue;

        CODEGEN_ASSERT(block.start != ~0u);
        CODEGEN_ASSERT(block.finish != ~0u);
        CODEGEN_ASSERT(!seenFallback || block.kind == IrBlockKind::Fallback || block.kind == IrBlockKind::ExitSync);

        // If we want to skip fallback/exit code IR/asm, we'll record when those blocks start once we see them
        if ((block.kind == IrBlockKind::Fallback || block.kind == IrBlockKind::ExitSync) && !seenFallback)
        {
            textSize = ctx.result.length();
            codeSize = build.getCodeSize();
            seenFallback = true;
        }

        if (options.includeIr)
        {
            if (options.includeIrPrefix == IncludeIrPrefix::Yes)
                logger->formatAppend("# ");

            toStringDetailed(ctx, block, blockIndex, options.includeUseInfo, options.includeCfgInfo, options.includeRegFlowInfo);
        }

        // Values can only reference restore operands in the current block chain
        function.validRestoreOpBlocks.push_back(blockIndex);

        build.setLabel(block.label);

#if LUA_VECTOR_DOUBLE == 1
        uint32_t currBcPos = block.startpc;
        if (currBcPos == kBlockNoStartPc)
        {
            if (block.kind == IrBlockKind::ExitSync && block.finish >= block.start)
            {
                IrInst& term = function.instructions[block.finish];
                if (HAS_OP_A(term) && OP_A(term).kind == IrOpKind::VmExit && vmExitOp(OP_A(term)) != kVmExitEntryGuardPc)
                    currBcPos = vmExitOp(OP_A(term));
                else if (term.cmd == IrCmd::JUMP && HAS_OP_A(term) && OP_A(term).kind == IrOpKind::Block)
                {
                    uint32_t targetPc = function.blockOp(OP_A(term)).startpc;
                    if (targetPc != kBlockNoStartPc)
                        currBcPos = targetPc;
                }
            }
            if (currBcPos == kBlockNoStartPc)
            {
                for (uint32_t predIdx : predecessors(function.cfg, blockIndex))
                {
                    if (predIdx < blockEndBcPos.size() && blockEndBcPos[predIdx] != kBlockNoStartPc)
                    {
                        currBcPos = blockEndBcPos[predIdx];
                        break;
                    }
                }
            }
        }
        lowering.currBcPos = currBcPos;
#endif

        if (blockIndex == function.entryBlock)
        {
            function.entryLocation = build.getLabelOffset(block.label);
        }

        lowering.startBlock(block);

        IrBlock& nextBlock = getNextBlock(function, sortedBlocks, dummy, i);

        // Optimizations often propagate information between blocks
        // To make sure the register and spill state is correct when blocks are lowered, we check that sorted block order matches the expected one
        if (block.expectedNextBlock != ~0u)
            CODEGEN_ASSERT(function.getBlockIndex(nextBlock) == block.expectedNextBlock);

        // Block might establish a safe environment right at the start
        if ((block.flags & kBlockFlagSafeEnvCheck) != 0)
        {
            if (options.includeIr)
            {
                if (options.includeIrPrefix == IncludeIrPrefix::Yes)
                    logger->formatAppend("# ");

                logger->formatAppend("  implicit CHECK_SAFE_ENV exit(%u)\n", block.startpc);
            }

            CODEGEN_ASSERT(block.startpc != kBlockNoStartPc);
            lowering.checkSafeEnv(IrOp{IrOpKind::VmExit, block.startpc}, kInvalidInstIdx, nextBlock);
        }

        for (uint32_t index = block.start; index <= block.finish; index++)
        {
            CODEGEN_ASSERT(index < function.instructions.size());

            uint32_t bcLocation = bcLocations[index];

            // If IR instruction is the first one for the original bytecode, we can annotate it with source code text
            if (outputEnabled && options.annotator && bcLocation != ~0u)
            {
                options.annotator(options.annotatorContext, ctx.result, bytecodeid, bcLocation);

                // If available, report inferred register tags
                BytecodeTypes bcTypes = function.getBytecodeTypesAt(bcLocation);

                if (bcTypes.result != LBC_TYPE_ANY || bcTypes.a != LBC_TYPE_ANY || bcTypes.b != LBC_TYPE_ANY || bcTypes.c != LBC_TYPE_ANY)
                {
                    toString(ctx.result, bcTypes, options.compilationOptions.userdataTypes);

                    logger->formatAppend("\n");
                }
            }

            // If bytecode needs the location of this instruction for jumps, record it
            if (bcLocation != ~0u)
            {
#if LUA_VECTOR_DOUBLE == 1
                lowering.currBcPos = bcLocation;
#endif
                Label label = (index == block.start) ? block.label : build.setLabel();
                function.bcMapping[bcLocation].asmLocation = build.getLabelOffset(label);
            }

            IrInst& inst = function.instructions[index];

            // Skip pseudo instructions, but make sure they are not used at this stage
            // This also prevents them from getting into text output when that's enabled
            if (isPseudo(inst.cmd))
            {
                // Process potential store location hint that existed at this location
                if (const StoreLocationHint* hint = function.findStoreLocationHint(index))
                {
                    lowering.regs.currInstIdx = index;
                    lowering.valueTracker.processStoreLocationHint(hint);
                    lowering.regs.currInstIdx = kInvalidInstIdx;
                }

                CODEGEN_ASSERT(inst.useCount == 0);
                continue;
            }

            // Either instruction result value is not referenced or the use count is not zero
            CODEGEN_ASSERT(inst.lastUse == 0 || inst.useCount != 0);

            if (options.includeIr)
            {
                if (options.includeIrPrefix == IncludeIrPrefix::Yes)
                    logger->formatAppend("# ");

                toStringDetailed(ctx, block, blockIndex, inst, index, options.includeUseInfo);
            }

            lowering.lowerInst(inst, index, nextBlock);

            if (lowering.hasError())
            {
                // Place labels for all blocks that we're skipping
                // This is needed to avoid AssemblyBuilder assertions about jumps in earlier blocks with unplaced labels
                for (size_t j = i + 1; j < sortedBlocks.size(); ++j)
                {
                    IrBlock& abandoned = function.blocks[sortedBlocks[j]];

                    build.setLabel(abandoned.label);
                }

                lowering.finishFunction();

                return false;
            }
        }

        lowering.finishBlock(block, nextBlock);

#if LUA_VECTOR_DOUBLE == 1
        blockEndBcPos[blockIndex] = lowering.currBcPos;
#endif

        if (function.jitRngState)
        {
            // Insert a random-length NOP sled after each block to make intra-function
            // gadget offsets unpredictable. 0–7 bytes; A64 rounds down to a multiple of 4.
            IrInst& termInst = function.instructions[block.finish];

            bool blockFallsThrough = anyArgumentMatch(
                termInst,
                [&](IrOp op)
                {
                    return op.kind == IrOpKind::Block && function.blockOp(op).start == nextBlock.start;
                }
            );

            // Single-predecessor fallthrough should skip padding altogether
            if (!(blockFallsThrough && termInst.cmd == IrCmd::JUMP && nextBlock.useCount == 1))
            {
                uint32_t maxNopBytes = blockFallsThrough ? 4 : 8;
                uint32_t nopBytes = jitRngRandom(function.jitRngState) % maxNopBytes;
                if (nopBytes > 0)
                    build.nop(nopBytes);
            }
        }

        if (options.includeIr && options.includeIrPrefix == IncludeIrPrefix::Yes)
            logger->formatAppend("#\n");

        if (block.expectedNextBlock == ~0u)
            function.validRestoreOpBlocks.clear();
    }

    if (!seenFallback)
    {
        textSize = ctx.result.length();
        codeSize = build.getCodeSize();
    }

    lowering.finishFunction();

    if (outputEnabled && !options.includeOutlinedCode && textSize < ctx.result.size())
    {
        ctx.result.resize(textSize);

        if (options.includeAssembly)
            logger->formatAppend("; skipping %u bytes of outlined code\n", unsigned((build.getCodeSize() - codeSize) * sizeof(build.code[0])));
    }

    return true;
}

inline bool lowerIr(
    LogBuilder* logger,
    X64::AssemblyBuilderX64& build,
    IrBuilder& ir,
    const std::vector<uint32_t>& sortedBlocks,
    ModuleHelpers& helpers,
    Proto* proto,
    AssemblyOptions options,
    LoweringStats* stats
)
{
    optimizeMemoryOperandsX64(ir.function);

    X64::IrLoweringX64 lowering(logger, build, helpers, ir.function, stats);

    return lowerImpl(logger, build, lowering, ir.function, sortedBlocks, proto ? proto->bytecodeid : 0, options);
}

inline bool lowerIr(
    LogBuilder* logger,
    A64::AssemblyBuilderA64& build,
    IrBuilder& ir,
    const std::vector<uint32_t>& sortedBlocks,
    ModuleHelpers& helpers,
    Proto* proto,
    AssemblyOptions options,
    LoweringStats* stats
)
{
    A64::IrLoweringA64 lowering(logger, build, helpers, ir.function, stats);

    return lowerImpl(logger, build, lowering, ir.function, sortedBlocks, proto ? proto->bytecodeid : 0, options);
}

template<typename AssemblyBuilder>
inline bool lowerFunction(
    IrBuilder& ir,
    LogBuilder* logger,
    AssemblyBuilder& build,
    ModuleHelpers& helpers,
    Proto* proto,
    AssemblyOptions options,
    LoweringStats* stats,
    CodeGenCompilationResult& codeGenCompilationResult
)
{
    ir.function.stats = stats;
    ir.function.recordCounters = options.compilationOptions.recordCounters;

    if (options.compilationOptions.nopPadding && proto != nullptr)
        ir.function.jitRngState = jitRngSeed(uintptr_t(proto));

    killUnusedBlocks(ir.function);

    unsigned preOptBlockCount = 0;
    unsigned maxBlockInstructions = 0;

    for (const IrBlock& block : ir.function.blocks)
    {
        preOptBlockCount += (block.kind != IrBlockKind::Dead);
        unsigned blockInstructions = block.finish - block.start;
        maxBlockInstructions = std::max(maxBlockInstructions, blockInstructions);
    }

    // we update stats before checking the heuristic so that even if we bail out
    // our stats include information about the limit that was exceeded.
    if (stats)
    {
        stats->blocksPreOpt += preOptBlockCount;
        stats->maxBlockInstructions = maxBlockInstructions;
    }

    if (preOptBlockCount >= unsigned(FInt::CodegenHeuristicsBlockLimit.value))
    {
        codeGenCompilationResult = CodeGenCompilationResult::CodeGenOverflowBlockLimit;
        return false;
    }

    if (maxBlockInstructions >= unsigned(FInt::CodegenHeuristicsBlockInstructionLimit.value))
    {
        codeGenCompilationResult = CodeGenCompilationResult::CodeGenOverflowBlockInstructionLimit;
        return false;
    }

    computeCfgInfo(ir.function);

    fuseBooleanTagStores(ir.function);
    optimizeFastUdataOps(ir.function);

    constPropInBlockChains(ir);

    if (!FFlag::DebugCodegenOptSize)
    {
        double startTime = 0.0;
        unsigned constPropInstructionCount = 0;

        if (stats)
        {
            constPropInstructionCount = getInstructionCount(ir.function.instructions, IrCmd::SUBSTITUTE);
            startTime = lua_clock();
        }

        createLinearBlocks(ir);

        if (stats)
        {
            stats->blockLinearizationStats.timeSeconds += lua_clock() - startTime;
            constPropInstructionCount = getInstructionCount(ir.function.instructions, IrCmd::SUBSTITUTE) - constPropInstructionCount;
            stats->blockLinearizationStats.constPropInstructionCount += constPropInstructionCount;
        }
    }

#if LUA_VECTOR_DOUBLE == 0
    optimizeInlineVectorTags(ir.function);
#else
    optimizeOwnerLocalDoubles(ir.function);
#endif
    optimizeTagTruthiness(ir.function);

    markDeadStoresInBlockChains(ir);

    // Recompute the CFG predecessors/successors to match block uses after optimizations
    computeCfgBlockEdges(ir.function);

    std::vector<uint32_t> sortedBlocks = getSortedBlockOrder(ir.function);

#if LUA_VECTOR_DOUBLE == 1
    annotateKnownVectorStores(ir.function, sortedBlocks);
#endif

    // In order to allocate registers during lowering, we need to know where instruction results are last used
    updateLastUseLocations(ir.function, sortedBlocks);

    if (stats)
    {
        for (const IrBlock& block : ir.function.blocks)
        {
            if (block.kind != IrBlockKind::Dead)
                ++stats->blocksPostOpt;
        }
    }

    bool result = lowerIr(logger, build, ir, sortedBlocks, helpers, proto, options, stats);

    if (!result)
        codeGenCompilationResult = CodeGenCompilationResult::CodeGenLoweringFailure;

    return result;
}

} // namespace CodeGen
} // namespace Luau
