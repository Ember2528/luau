// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#include "Luau/IrAnalysis.h"

#include "Luau/DenseHash.h"
#include "Luau/IrData.h"
#include "Luau/IrUtils.h"
#include "Luau/IrVisitUseDef.h"

#include "EmitCommon.h"
#include "lobject.h"

#include <algorithm>
#include <bitset>
#include <float.h>
#include <math.h>
#include <string.h>

namespace Luau
{
namespace CodeGen
{

void updateUseCounts(IrFunction& function)
{
    std::vector<IrBlock>& blocks = function.blocks;
    std::vector<IrInst>& instructions = function.instructions;

    for (IrBlock& block : blocks)
        block.useCount = 0;

    for (IrInst& inst : instructions)
        inst.useCount = 0;

    auto checkOp = [&](IrOp op)
    {
        if (op.kind == IrOpKind::Inst)
        {
            IrInst& target = instructions[op.index];
            target.useCount++;
        }
        else if (op.kind == IrOpKind::Block)
        {
            IrBlock& target = blocks[op.index];
            target.useCount++;
        }
    };

    for (IrInst& inst : instructions)
    {
        for (IrOp& op : inst.ops)
            checkOp(op);
    }
}

static void updateLastUseForOp(IrFunction& function, uint32_t instIdx, IrOp op)
{
    if (op.kind == IrOpKind::Inst)
    {
        function.instructions[op.index].lastUse = uint32_t(instIdx);
    }
    else if (op.kind == IrOpKind::Block && function.blockOp(op).kind == IrBlockKind::ExitSync)
    {
        if (VmExitSyncInfo* syncInfo = function.vmExitInfo.find(instIdx))
        {
            for (auto argOp : syncInfo->argOps)
                updateLastUseForOp(function, instIdx, argOp);
        }
    }
}

void updateLastUseLocations(IrFunction& function, const std::vector<uint32_t>& sortedBlocks)
{
    std::vector<IrInst>& instructions = function.instructions;

#if defined(LUAU_ASSERTENABLED)
    // Last use assignments should be called only once
    for (IrInst& inst : instructions)
        CODEGEN_ASSERT(inst.lastUse == 0);
#endif

    for (size_t i = 0; i < sortedBlocks.size(); ++i)
    {
        uint32_t blockIndex = sortedBlocks[i];
        IrBlock& block = function.blocks[blockIndex];

        if (block.kind == IrBlockKind::Dead)
            continue;

        VmExitSyncInfo* syncInfo = nullptr;

        if (block.kind == IrBlockKind::ExitSync)
        {
            if (const uint32_t* key = function.blockToVmExitMap.find(blockIndex))
                syncInfo = function.vmExitInfo.find(*key);

            CODEGEN_ASSERT(syncInfo);
        }

        CODEGEN_ASSERT(block.start != ~0u);
        CODEGEN_ASSERT(block.finish != ~0u);

        for (uint32_t instIdx = block.start; instIdx <= block.finish; instIdx++)
        {
            CODEGEN_ASSERT(instIdx < function.instructions.size());
            IrInst& inst = instructions[instIdx];

            if (isPseudo(inst.cmd))
                continue;

            for (IrOp& op : inst.ops)
            {
                if (syncInfo)
                {
                    if (std::find(syncInfo->argOps.begin(), syncInfo->argOps.end(), op) != syncInfo->argOps.end())
                        continue;
                }

                updateLastUseForOp(function, instIdx, op);
            }
        }
    }
}

void updateLastUseLocationsInBlock(IrFunction& function, uint32_t blockIdx)
{
    IrBlock& block = function.blocks[blockIdx];

    for (uint32_t instIdx = block.start; instIdx <= block.finish; instIdx++)
    {
        IrInst& inst = function.instructions[instIdx];

        for (auto& op : inst.ops)
        {
            if (op.kind == IrOpKind::Inst)
                function.instructions[op.index].lastUse = instIdx;
        }
    }
}

bool isUsedInVmExitSync(IrFunction& function, uint32_t instIdx, uint32_t targetInstIdx)
{
    if (VmExitSyncInfo* syncInfo = function.vmExitInfo.find(instIdx))
    {
        for (auto argOp : syncInfo->argOps)
        {
            CODEGEN_ASSERT(argOp.kind == IrOpKind::Inst);

            if (argOp.index == targetInstIdx)
                return true;
        }
    }

    return false;
}

static bool isInstUseForOp(IrFunction& function, uint32_t instIdx, uint32_t targetInstIdx, IrOp op, bool& inVmExitSync)
{
    if (op.kind == IrOpKind::Inst)
    {
        return op.index == targetInstIdx;
    }

    if (op.kind == IrOpKind::Block && function.blockOp(op).kind == IrBlockKind::ExitSync)
    {
        return inVmExitSync = isUsedInVmExitSync(function, instIdx, targetInstIdx);
    }

    return false;
}

uint32_t getNextInstUse(IrFunction& function, uint32_t targetInstIdx, uint32_t startInstIdx, bool& inVmExitSync)
{
    CODEGEN_ASSERT(startInstIdx < function.instructions.size());
    IrInst& targetInst = function.instructions[targetInstIdx];

    for (uint32_t i = startInstIdx; i <= targetInst.lastUse; i++)
    {
        IrInst& inst = function.instructions[i];

        if (isPseudo(inst.cmd))
            continue;

        for (IrOp& op : inst.ops)
        {
            if (isInstUseForOp(function, i, targetInstIdx, op, inVmExitSync))
                return i;
        }
    }

    // There must be a next use since there is the last use location
    CODEGEN_ASSERT(!"Failed to find next use");
    return targetInst.lastUse;
}

std::pair<uint32_t, uint32_t> getLiveInOutValueCount(IrFunction& function, IrBlock& start, bool visitChain)
{
    // TODO: the function is not called often, but having a small vector would help here
    std::vector<uint32_t> blocks;

    if (visitChain)
    {
        for (IrBlock* block = &start; block; block = tryGetNextBlockInChain(function, *block))
            blocks.push_back(function.getBlockIndex(*block));
    }
    else
    {
        blocks.push_back(function.getBlockIndex(start));
    }

    uint32_t liveIns = 0;
    uint32_t liveOuts = 0;

    for (uint32_t blockIdx : blocks)
    {
        const IrBlock& block = function.blocks[blockIdx];

        // If an operand refers to something inside the current block chain, it completes the instruction we marked as 'live out'
        // If it refers to something outside, it has to be a 'live in'
        auto checkOp = [&function, &blocks, &liveIns, &liveOuts](IrOp op)
        {
            if (op.kind == IrOpKind::Inst)
            {
                for (uint32_t blockIdx : blocks)
                {
                    const IrBlock& block = function.blocks[blockIdx];

                    if (op.index >= block.start && op.index <= block.finish)
                    {
                        CODEGEN_ASSERT(liveOuts != 0);
                        liveOuts--;
                        return;
                    }
                }

                liveIns++;
            }
        };

        for (uint32_t instIdx = block.start; instIdx <= block.finish; instIdx++)
        {
            IrInst& inst = function.instructions[instIdx];

            if (isPseudo(inst.cmd))
                continue;

            liveOuts += inst.useCount;

            for (IrOp& op : inst.ops)
                checkOp(op);
        }
    }

    return std::make_pair(liveIns, liveOuts);
}

uint32_t getLiveInValueCount(IrFunction& function, IrBlock& block)
{
    return getLiveInOutValueCount(function, block, false).first;
}

uint32_t getLiveOutValueCount(IrFunction& function, IrBlock& block)
{
    return getLiveInOutValueCount(function, block, false).second;
}

void requireVariadicSequence(RegisterSet& sourceRs, const RegisterSet& defRs, uint8_t varargStart)
{
    if (!defRs.varargSeq)
    {
        // Peel away registers from variadic sequence that we define
        while (defRs.regs.test(varargStart))
            varargStart++;

        CODEGEN_ASSERT(!sourceRs.varargSeq || sourceRs.varargStart == varargStart);

        sourceRs.varargSeq = true;
        sourceRs.varargStart = varargStart;
    }
    else
    {
        // Variadic use sequence might include registers before def sequence
        for (int i = varargStart; i < defRs.varargStart; i++)
        {
            if (!defRs.regs.test(i))
                sourceRs.regs.set(i);
        }
    }
}

struct BlockVmRegLiveInComputation
{
    BlockVmRegLiveInComputation(RegisterSet& defRs, std::bitset<256>& capturedRegs)
        : defRs(defRs)
        , capturedRegs(capturedRegs)
    {
    }

    RegisterSet& defRs;
    std::bitset<256>& capturedRegs;

    RegisterSet inRs;

    void def(IrOp op, int offset = 0)
    {
        defRs.regs.set(vmRegOp(op) + offset, true);
    }

    void use(IrOp op, int offset = 0)
    {
        if (!defRs.regs.test(vmRegOp(op) + offset))
            inRs.regs.set(vmRegOp(op) + offset, true);
    }

    void maybeDef(IrOp op)
    {
        if (op.kind == IrOpKind::VmReg)
            defRs.regs.set(vmRegOp(op), true);
    }

    void maybeUse(IrOp op)
    {
        if (op.kind == IrOpKind::VmReg)
        {
            if (!defRs.regs.test(vmRegOp(op)))
                inRs.regs.set(vmRegOp(op), true);
        }
    }

    void defVarargs(uint8_t varargStart)
    {
        defRs.varargSeq = true;
        defRs.varargStart = varargStart;
    }

    void useVarargs(uint8_t varargStart)
    {
        requireVariadicSequence(inRs, defRs, varargStart);

        // Variadic sequence has been consumed
        defRs.varargSeq = false;
        defRs.varargStart = 0;
    }

    void defRange(int start, int count)
    {
        if (count == -1)
        {
            defVarargs(start);
        }
        else
        {
            for (int i = start; i < start + count; i++)
                defRs.regs.set(i, true);
        }
    }

    void useRange(int start, int count)
    {
        if (count == -1)
        {
            useVarargs(start);
        }
        else
        {
            for (int i = start; i < start + count; i++)
            {
                if (!defRs.regs.test(i))
                    inRs.regs.set(i, true);
            }
        }
    }

    void capture(int reg)
    {
        capturedRegs.set(reg, true);
    }
};

static RegisterSet computeBlockLiveInRegSet(IrFunction& function, const IrBlock& block, RegisterSet& defRs, std::bitset<256>& capturedRegs)
{
    BlockVmRegLiveInComputation visitor(defRs, capturedRegs);
    visitVmRegDefsUses(visitor, function, block);
    return visitor.inRs;
}

// The algorithm used here is commonly known as backwards data-flow analysis.
// For each block, we track 'upward-exposed' (live-in) uses of registers - a use of a register that hasn't been defined in the block yet.
// We also track the set of registers that were defined in the block.
// When initial live-in sets of registers are computed, propagation of those uses upwards through predecessors is performed.
// If predecessor doesn't define the register, we have to add it to the live-in set.
// Extending the set of live-in registers of a block requires re-checking of that block.
// Propagation runs iteratively, using a worklist of blocks to visit until a fixed point is reached.
// This algorithm can be easily extended to cover phi instructions, but we don't use those yet.
static void computeCfgLiveInOutRegSets(IrFunction& function)
{
    CfgInfo& info = function.cfg;

    // Clear existing data
    // 'in' and 'captured' data is not cleared because it will be overwritten below
    info.def.clear();
    info.out.clear();

    // Try to compute Luau VM register use-def info
    info.in.resize(function.blocks.size());
    info.def.resize(function.blocks.size());
    info.out.resize(function.blocks.size());

    // Captured registers are tracked for the whole function
    // It should be possible to have a more precise analysis for them in the future
    std::bitset<256> capturedRegs;

    // First we compute live-in set of each block
    for (size_t blockIdx = 0; blockIdx < function.blocks.size(); blockIdx++)
    {
        const IrBlock& block = function.blocks[blockIdx];

        if (block.kind == IrBlockKind::Dead)
            continue;

        info.in[blockIdx] = computeBlockLiveInRegSet(function, block, info.def[blockIdx], capturedRegs);
    }

    info.captured.regs = capturedRegs;

    // With live-in sets ready, we can arrive at a fixed point for both in/out registers by requesting required registers from predecessors
    std::vector<uint32_t> worklist;

    std::vector<uint8_t> inWorklist;
    inWorklist.resize(function.blocks.size(), false);

    // We will have to visit each block at least once, so we add all of them to the worklist immediately
    for (size_t blockIdx = 0; blockIdx < function.blocks.size(); blockIdx++)
    {
        const IrBlock& block = function.blocks[blockIdx];

        if (block.kind == IrBlockKind::Dead)
            continue;

        worklist.push_back(uint32_t(blockIdx));
        inWorklist[blockIdx] = true;
    }

    while (!worklist.empty())
    {
        uint32_t blockIdx = worklist.back();
        worklist.pop_back();
        inWorklist[blockIdx] = false;

        IrBlock& curr = function.blocks[blockIdx];
        RegisterSet& inRs = info.in[blockIdx];
        RegisterSet& defRs = info.def[blockIdx];
        RegisterSet& outRs = info.out[blockIdx];

        // Current block has to provide all registers in successor blocks
        BlockIteratorWrapper successorsIt = successors(info, blockIdx);
        for (uint32_t succIdx : successorsIt)
        {
            IrBlock& succ = function.blocks[succIdx];

            // This is a step away from the usual definition of live range flow through CFG
            // Exit from a regular block to a fallback block is not considered a block terminator
            // This is because fallback blocks define an alternative implementation of the same operations
            // This can cause the current block to define more registers that actually were available at fallback entry
            if (curr.kind != IrBlockKind::Fallback && succ.kind == IrBlockKind::Fallback)
            {
                // If this is the only successor, this skip will not be valid
                CODEGEN_ASSERT(successorsIt.size() != 1);
                continue;
            }

            const RegisterSet& succRs = info.in[succIdx];

            outRs.regs |= succRs.regs;

            if (succRs.varargSeq)
            {
                CODEGEN_ASSERT(!outRs.varargSeq || outRs.varargStart == succRs.varargStart);

                outRs.varargSeq = true;
                outRs.varargStart = succRs.varargStart;
            }
        }

        RegisterSet oldInRs = inRs;

        // If current block didn't define a live-out, it has to be live-in
        inRs.regs |= outRs.regs & ~defRs.regs;

        if (outRs.varargSeq)
            requireVariadicSequence(inRs, defRs, outRs.varargStart);

        // If we have new live-ins, we have to notify all predecessors
        // We don't allow changes to the start of the variadic sequence, so we skip checking that member
        if (inRs.regs != oldInRs.regs || inRs.varargSeq != oldInRs.varargSeq)
        {
            for (uint32_t predIdx : predecessors(info, blockIdx))
            {
                if (!inWorklist[predIdx])
                {
                    worklist.push_back(predIdx);
                    inWorklist[predIdx] = true;
                }
            }
        }
    }

    // Collect data on all registers that are written
    function.cfg.written.regs.reset();

    for (size_t blockIdx = 0; blockIdx < function.blocks.size(); blockIdx++)
    {
        const IrBlock& block = function.blocks[blockIdx];

        if (block.kind == IrBlockKind::Dead)
            continue;

        RegisterSet& defRs = info.def[blockIdx];

        function.cfg.written.regs |= defRs.regs;

        if (defRs.varargSeq)
        {
            if (!function.cfg.written.varargSeq || defRs.varargStart < function.cfg.written.varargStart)
                function.cfg.written.varargStart = defRs.varargStart;

            function.cfg.written.varargSeq = true;
        }
    }

    // If Proto data is available, validate that entry block arguments match required registers
    if (function.proto)
    {
        RegisterSet& entryIn = info.in[0];

        CODEGEN_ASSERT(!entryIn.varargSeq);

        for (size_t i = 0; i < entryIn.regs.size(); i++)
            CODEGEN_ASSERT(!entryIn.regs.test(i) || i < function.proto->numparams);
    }
}

void computeCfgBlockEdges(IrFunction& function)
{
    CfgInfo& info = function.cfg;

    // Clear existing data
    info.predecessorsOffsets.clear();
    info.successorsOffsets.clear();

    // Compute predecessors block edges
    info.predecessorsOffsets.reserve(function.blocks.size());
    info.successorsOffsets.reserve(function.blocks.size());

    int edgeCount = 0;

    for (const IrBlock& block : function.blocks)
    {
        info.predecessorsOffsets.push_back(edgeCount);
        edgeCount += block.useCount;
    }

    info.predecessors.resize(edgeCount);
    info.successors.resize(edgeCount);

    edgeCount = 0;

    for (size_t blockIdx = 0; blockIdx < function.blocks.size(); blockIdx++)
    {
        const IrBlock& block = function.blocks[blockIdx];

        info.successorsOffsets.push_back(edgeCount);

        if (block.kind == IrBlockKind::Dead)
            continue;

        for (uint32_t instIdx = block.start; instIdx <= block.finish; instIdx++)
        {
            const IrInst& inst = function.instructions[instIdx];

            auto checkOp = [&](IrOp op)
            {
                if (op.kind == IrOpKind::Block)
                {
                    // We use a trick here, where we use the starting offset of the predecessor list as the position where to write next predecessor
                    // The values will be adjusted back in a separate loop later
                    info.predecessors[info.predecessorsOffsets[op.index]++] = uint32_t(blockIdx);

                    info.successors[edgeCount++] = op.index;
                }
            };

            for (const IrOp& op : inst.ops)
                checkOp(op);
        }
    }

    // Offsets into the predecessor list were used as iterators in the previous loop
    // To adjust them back, block use count is subtracted (predecessor count is equal to how many uses block has)
    for (size_t blockIdx = 0; blockIdx < function.blocks.size(); blockIdx++)
    {
        const IrBlock& block = function.blocks[blockIdx];

        info.predecessorsOffsets[blockIdx] -= block.useCount;
    }
}

// Assign tree depth and pre- and post- DFS visit order of the tree/graph nodes
// Optionally, collect required node order into a vector
template<auto childIt>
void computeBlockOrdering(
    IrFunction& function,
    std::vector<BlockOrdering>& ordering,
    std::vector<uint32_t>* preOrder,
    std::vector<uint32_t>* postOrder
)
{
    CfgInfo& info = function.cfg;

    CODEGEN_ASSERT(info.idoms.size() == function.blocks.size());

    ordering.clear();
    ordering.resize(function.blocks.size());

    // Get depth-first post-order using manual stack instead of recursion
    struct StackItem
    {
        uint32_t blockIdx;
        uint32_t itPos;
    };
    std::vector<StackItem> stack;

    if (preOrder)
        preOrder->reserve(function.blocks.size());
    if (postOrder)
        postOrder->reserve(function.blocks.size());

    uint32_t nextPreOrder = 0;
    uint32_t nextPostOrder = 0;

    stack.push_back({0, 0});
    ordering[0].visited = true;
    ordering[0].preOrder = nextPreOrder++;

    while (!stack.empty())
    {
        StackItem& item = stack.back();
        BlockIteratorWrapper children = childIt(info, item.blockIdx);

        if (item.itPos < children.size())
        {
            uint32_t childIdx = children[item.itPos++];

            BlockOrdering& childOrdering = ordering[childIdx];

            if (!childOrdering.visited)
            {
                childOrdering.visited = true;
                childOrdering.depth = uint32_t(stack.size());
                childOrdering.preOrder = nextPreOrder++;

                if (preOrder)
                    preOrder->push_back(item.blockIdx);

                stack.push_back({childIdx, 0});
            }
        }
        else
        {
            ordering[item.blockIdx].postOrder = nextPostOrder++;

            if (postOrder)
                postOrder->push_back(item.blockIdx);

            stack.pop_back();
        }
    }
}

// Dominance tree construction based on 'A Simple, Fast Dominance Algorithm' [Keith D. Cooper, et al]
// This solution has quadratic complexity in the worst case.
// It is possible to switch to SEMI-NCA algorithm (also quadratic) mentioned in 'Linear-Time Algorithms for Dominators and Related Problems' [Loukas
// Georgiadis]

// Find block that is common between blocks 'a' and 'b' on the path towards the entry
static uint32_t findCommonDominator(const std::vector<uint32_t>& idoms, const std::vector<BlockOrdering>& data, uint32_t a, uint32_t b)
{
    while (a != b)
    {
        while (data[a].postOrder < data[b].postOrder)
        {
            a = idoms[a];
            CODEGEN_ASSERT(a != ~0u);
        }

        while (data[b].postOrder < data[a].postOrder)
        {
            b = idoms[b];
            CODEGEN_ASSERT(b != ~0u);
        }
    }

    return a;
}

void computeCfgImmediateDominators(IrFunction& function)
{
    CfgInfo& info = function.cfg;

    // Clear existing data
    info.idoms.clear();
    info.idoms.resize(function.blocks.size(), ~0u);

    std::vector<BlockOrdering> ordering;
    std::vector<uint32_t> blocksInPostOrder;
    computeBlockOrdering<successors>(function, ordering, /* preOrder */ nullptr, &blocksInPostOrder);

    // Entry node is temporarily marked to be an idom of itself to make algorithm work
    info.idoms[0] = 0;

    // Iteratively compute immediate dominators
    bool updated = true;

    while (updated)
    {
        updated = false;

        // Go over blocks in reverse post-order of CFG
        // '- 2' skips the root node which is last in post-order traversal
        for (int i = int(blocksInPostOrder.size() - 2); i >= 0; i--)
        {
            uint32_t blockIdx = blocksInPostOrder[i];
            uint32_t newIdom = ~0u;

            for (uint32_t predIdx : predecessors(info, blockIdx))
            {
                if (uint32_t predIdom = info.idoms[predIdx]; predIdom != ~0u)
                {
                    if (newIdom == ~0u)
                        newIdom = predIdx;
                    else
                        newIdom = findCommonDominator(info.idoms, ordering, newIdom, predIdx);
                }
            }

            if (newIdom != info.idoms[blockIdx])
            {
                info.idoms[blockIdx] = newIdom;

                // Run until a fixed point is reached
                updated = true;
            }
        }
    }

    // Entry node doesn't have an immediate dominator
    info.idoms[0] = ~0u;
}

void computeCfgDominanceTreeChildren(IrFunction& function)
{
    CfgInfo& info = function.cfg;

    // Clear existing data
    info.domChildren.clear();

    info.domChildrenOffsets.clear();
    info.domChildrenOffsets.resize(function.blocks.size());

    // First we need to know children count of each node in the dominance tree
    // We use offset array for to hold this data, counts will be readjusted to offsets later
    for (size_t blockIdx = 0; blockIdx < function.blocks.size(); blockIdx++)
    {
        uint32_t domParent = info.idoms[blockIdx];

        if (domParent != ~0u)
            info.domChildrenOffsets[domParent]++;
    }

    // Convert counts to offsets using prefix sum
    uint32_t total = 0;

    for (size_t blockIdx = 0; blockIdx < function.blocks.size(); blockIdx++)
    {
        uint32_t& offset = info.domChildrenOffsets[blockIdx];
        uint32_t count = offset;
        offset = total;
        total += count;
    }

    info.domChildren.resize(total);

    for (size_t blockIdx = 0; blockIdx < function.blocks.size(); blockIdx++)
    {
        // We use a trick here, where we use the starting offset of the dominance children list as the position where to write next child
        // The values will be adjusted back in a separate loop later
        uint32_t domParent = info.idoms[blockIdx];

        if (domParent != ~0u)
            info.domChildren[info.domChildrenOffsets[domParent]++] = uint32_t(blockIdx);
    }

    // Offsets into the dominance children list were used as iterators in the previous loop
    // That process basically moved the values in the array 1 step towards the start
    // Here we move them one step towards the end and restore 0 for first offset
    for (int blockIdx = int(function.blocks.size() - 1); blockIdx > 0; blockIdx--)
        info.domChildrenOffsets[blockIdx] = info.domChildrenOffsets[blockIdx - 1];
    info.domChildrenOffsets[0] = 0;

    computeBlockOrdering<domChildren>(function, info.domOrdering, /* preOrder */ nullptr, /* postOrder */ nullptr);
}

// This algorithm is based on 'A Linear Time Algorithm for Placing Phi-Nodes' [Vugranam C.Sreedhar]
// It uses the optimized form from LLVM that relies an implicit DJ-graph (join edges are edges of the CFG that are not part of the dominance tree)
void computeIteratedDominanceFrontierForDefs(
    IdfContext& ctx,
    const IrFunction& function,
    const std::vector<uint32_t>& defBlocks,
    const std::vector<uint32_t>& liveInBlocks
)
{
    CODEGEN_ASSERT(!function.cfg.domOrdering.empty());

    CODEGEN_ASSERT(ctx.queue.empty());
    CODEGEN_ASSERT(ctx.worklist.empty());

    ctx.idf.clear();

    ctx.visits.clear();
    ctx.visits.resize(function.blocks.size());

    for (uint32_t defBlock : defBlocks)
    {
        const BlockOrdering& ordering = function.cfg.domOrdering[defBlock];
        ctx.queue.push({defBlock, ordering});
    }

    while (!ctx.queue.empty())
    {
        IdfContext::BlockAndOrdering root = ctx.queue.top();
        ctx.queue.pop();

        CODEGEN_ASSERT(ctx.worklist.empty());
        ctx.worklist.push_back(root.blockIdx);
        ctx.visits[root.blockIdx].seenInWorklist = true;

        while (!ctx.worklist.empty())
        {
            uint32_t blockIdx = ctx.worklist.back();
            ctx.worklist.pop_back();

            // Check if successor node is the node where dominance of the current root ends, making it a part of dominance frontier set
            for (uint32_t succIdx : successors(function.cfg, blockIdx))
            {
                const BlockOrdering& succOrdering = function.cfg.domOrdering[succIdx];

                // Nodes in the DF of root always have a level that is less than or equal to the level of root
                if (succOrdering.depth > root.ordering.depth)
                    continue;

                if (ctx.visits[succIdx].seenInQueue)
                    continue;

                ctx.visits[succIdx].seenInQueue = true;

                // Skip successor block if it doesn't have our variable as a live in there
                if (std::find(liveInBlocks.begin(), liveInBlocks.end(), succIdx) == liveInBlocks.end())
                    continue;

                ctx.idf.push_back(succIdx);

                // If block doesn't have its own definition of the variable, add it to the queue
                if (std::find(defBlocks.begin(), defBlocks.end(), succIdx) == defBlocks.end())
                    ctx.queue.push({succIdx, succOrdering});
            }

            // Add dominance tree children that haven't been processed yet to the worklist
            for (uint32_t domChildIdx : domChildren(function.cfg, blockIdx))
            {
                if (ctx.visits[domChildIdx].seenInWorklist)
                    continue;

                ctx.visits[domChildIdx].seenInWorklist = true;
                ctx.worklist.push_back(domChildIdx);
            }
        }
    }
}

void computeCfgInfo(IrFunction& function)
{
    computeCfgBlockEdges(function);
    computeCfgImmediateDominators(function);
    computeCfgDominanceTreeChildren(function);
    computeCfgLiveInOutRegSets(function);
}

BlockIteratorWrapper predecessors(const CfgInfo& cfg, uint32_t blockIdx)
{
    CODEGEN_ASSERT(blockIdx < cfg.predecessorsOffsets.size());

    uint32_t start = cfg.predecessorsOffsets[blockIdx];
    uint32_t end = blockIdx + 1 < cfg.predecessorsOffsets.size() ? cfg.predecessorsOffsets[blockIdx + 1] : uint32_t(cfg.predecessors.size());

    return BlockIteratorWrapper{cfg.predecessors.data() + start, cfg.predecessors.data() + end};
}

BlockIteratorWrapper successors(const CfgInfo& cfg, uint32_t blockIdx)
{
    CODEGEN_ASSERT(blockIdx < cfg.successorsOffsets.size());

    uint32_t start = cfg.successorsOffsets[blockIdx];
    uint32_t end = blockIdx + 1 < cfg.successorsOffsets.size() ? cfg.successorsOffsets[blockIdx + 1] : uint32_t(cfg.successors.size());

    return BlockIteratorWrapper{cfg.successors.data() + start, cfg.successors.data() + end};
}

BlockIteratorWrapper domChildren(const CfgInfo& cfg, uint32_t blockIdx)
{
    CODEGEN_ASSERT(blockIdx < cfg.domChildrenOffsets.size());

    uint32_t start = cfg.domChildrenOffsets[blockIdx];
    uint32_t end = blockIdx + 1 < cfg.domChildrenOffsets.size() ? cfg.domChildrenOffsets[blockIdx + 1] : uint32_t(cfg.domChildren.size());

    return BlockIteratorWrapper{cfg.domChildren.data() + start, cfg.domChildren.data() + end};
}

namespace
{

bool getConstTag(IrFunction& function, IrOp op, uint8_t& tag)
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
bool isNormalFiniteFloat32(float f)
{
    // Excludes +/-0.0, subnormals (which hardware FTZ/DAZ modes could flush to zero), +/-Inf, and NaN.
    return isfinite(f) && fabsf(f) >= FLT_MIN;
}

bool evalConstVecWUnary(IrCmd cmd, float a, float& out)
{
    switch (cmd)
    {
    case IrCmd::ABS_VEC:
        out = fabsf(a);
        return true;
    case IrCmd::UNM_VEC:
        out = -a;
        return true;
    case IrCmd::FLOOR_VEC:
        out = floorf(a);
        return true;
    case IrCmd::CEIL_VEC:
        out = ceilf(a);
        return true;
    default:
        return false;
    }
}

bool evalConstVecWBinary(IrCmd cmd, float a, float b, float& out)
{
    switch (cmd)
    {
    case IrCmd::ADD_VEC:
        out = a + b;
        return true;
    case IrCmd::SUB_VEC:
        out = a - b;
        return true;
    case IrCmd::MUL_VEC:
        if ((!isfinite(a) && !isNormalFiniteFloat32(b)) || (!isfinite(b) && !isNormalFiniteFloat32(a)))
            return false;
        out = a * b;
        return true;
    case IrCmd::DIV_VEC:
    case IrCmd::IDIV_VEC:
        if (!isNormalFiniteFloat32(a) && !isNormalFiniteFloat32(b))
            return false;
        out = cmd == IrCmd::IDIV_VEC ? floorf(a / b) : (a / b);
        return true;
    case IrCmd::MIN_VEC:
        out = a < b ? a : b;
        return true;
    case IrCmd::MAX_VEC:
        out = a > b ? a : b;
        return true;
    default:
        return false;
    }
}

bool isBinaryLaneSafe(IrCmd cmd, bool aNonNan, bool bNonNan, uint8_t fa, uint8_t fb, uint8_t finiteBit, uint8_t normalBit)
{
    if (cmd == IrCmd::ADD_VEC || cmd == IrCmd::SUB_VEC)
        return (aNonNan && (fb & finiteBit)) || (bNonNan && (fa & finiteBit));
    if (cmd == IrCmd::MUL_VEC || cmd == IrCmd::DIV_VEC || cmd == IrCmd::IDIV_VEC)
        return (aNonNan && (fb & normalBit)) || (bNonNan && (fa & normalBit));
    return aNonNan && bNonNan;
}

enum class VecLaneKind : uint8_t
{
    Unvisited,
    ConstW,
    NonNanW,
    Unknown,
};

struct VecLaneState
{
    VecLaneKind kind = VecLaneKind::Unknown;
    bool allNonNan = false;
    float constW = 0.0f;
};

constexpr uint8_t kAllFinite = 1u << 0;
constexpr uint8_t kAllNormalNonZero = 1u << 1;
constexpr uint8_t kWFinite = 1u << 2;
constexpr uint8_t kWNormalNonZero = 1u << 3;

bool sameFloatBits(float a, float b)
{
    uint32_t ba, bb;
    memcpy(&ba, &a, sizeof(ba));
    memcpy(&bb, &b, sizeof(bb));
    return ba == bb;
}

bool operator==(const VecLaneState& a, const VecLaneState& b)
{
    if (a.kind != b.kind || a.allNonNan != b.allNonNan)
        return false;
    return a.kind != VecLaneKind::ConstW || sameFloatBits(a.constW, b.constW);
}

bool operator!=(const VecLaneState& a, const VecLaneState& b)
{
    return !(a == b);
}

VecLaneState joinVecLaneState(const VecLaneState& a, const VecLaneState& b)
{
    if (a.kind == VecLaneKind::Unvisited)
        return b;
    if (b.kind == VecLaneKind::Unvisited)
        return a;
    if (a.kind == VecLaneKind::Unknown || b.kind == VecLaneKind::Unknown)
        return VecLaneState{};

    bool all = a.allNonNan && b.allNonNan;
    if (a.kind == VecLaneKind::ConstW && b.kind == VecLaneKind::ConstW && sameFloatBits(a.constW, b.constW))
        return {VecLaneKind::ConstW, all, a.constW};
    return {VecLaneKind::NonNanW, all, 0.0f};
}

uint8_t computeConstVecFiniteMask(float x, float y, float z, float w, bool hasXYZ)
{
    uint8_t fmask = 0;
    if (isfinite(w))
        fmask |= kWFinite;
    if (isNormalFiniteFloat32(w))
        fmask |= kWNormalNonZero;
    if (hasXYZ)
    {
        if (isfinite(x) && isfinite(y) && isfinite(z) && isfinite(w))
            fmask |= kAllFinite;
        if (isNormalFiniteFloat32(x) && isNormalFiniteFloat32(y) && isNormalFiniteFloat32(z) && isNormalFiniteFloat32(w))
            fmask |= kAllNormalNonZero;
    }
    return fmask;
}

bool isInlineVectorOp(IrCmd cmd)
{
    switch (cmd)
    {
    case IrCmd::TAG_VECTOR:
    case IrCmd::ADD_VEC:
    case IrCmd::SUB_VEC:
    case IrCmd::MUL_VEC:
    case IrCmd::DIV_VEC:
    case IrCmd::IDIV_VEC:
    case IrCmd::MULADD_VEC:
    case IrCmd::UNM_VEC:
    case IrCmd::MIN_VEC:
    case IrCmd::MAX_VEC:
    case IrCmd::FLOOR_VEC:
    case IrCmd::CEIL_VEC:
    case IrCmd::ABS_VEC:
    case IrCmd::SELECT_VEC:
    case IrCmd::FLOAT_TO_VEC:
    case IrCmd::BUILD_VEC:
    case IrCmd::BUFFER_READVECTOR:
    case IrCmd::STORE_VECTOR:
        return true;
    default:
        return false;
    }
}

struct RegKillVisitor
{
    std::vector<VecLaneState>& regs;
    int regCount;

    void killReg(int r)
    {
        if (unsigned(r) < unsigned(regCount))
            regs[size_t(r)] = VecLaneState{};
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
            regs[size_t(r)] = VecLaneState{};
    }
    void useVarargs(uint8_t) {}
    void defRange(int start, int count)
    {
        if (count == -1)
            defVarargs(uint8_t(start));
        else
            for (int r = start; r < start + count && r < regCount; ++r)
                killReg(r);
    }
    void useRange(int, int) {}
    void capture(int reg)
    {
        killReg(reg);
    }
};

struct InlineVectorSafetyInfo
{
    std::vector<uint8_t> safeTValue;
    std::vector<uint8_t> redundantVectorCheckTag;
};

// Shared whole-function closed dataflow analysis for inline float vectors:
// Tracks exact non-NaN constant-w (ConstW), non-NaN lane-3 (NonNanW), and all-4-lane non-NaN
// invariants across non-captured VM registers and CFG merges/loops. Used identically by both
// optimizeInlineVectorTags (to elide redundant TAG_VECTOR / CHECK_TAG) and verifyTValueSafety
// (always-on Debug+Release pre-lowering security verifier) so they cannot drift.
InlineVectorSafetyInfo analyzeInlineVectorSafety(IrFunction& function, const std::vector<uint32_t>& sortedBlocks, bool recordCheckTag)
{
    const size_t numInsts = function.instructions.size();
    const size_t numBlocks = function.blocks.size();

    InlineVectorSafetyInfo out;
    out.safeTValue.assign(numInsts, 0);
    if (recordCheckTag)
        out.redundantVectorCheckTag.assign(numInsts, 0);

    auto isSafeOp = [&](IrOp op) -> bool
    {
        return op.kind == IrOpKind::Inst && op.index < numInsts && out.safeTValue[op.index] != 0;
    };

    bool hasVecOps = false;
    int regCount = function.proto ? std::min<int>(int(function.proto->maxstacksize), 256) : 0;
    std::bitset<256> capturedRegs = function.cfg.captured.regs;

    for (uint32_t blockIndex : sortedBlocks)
    {
        const IrBlock& block = function.blocks[blockIndex];
        if (block.kind == IrBlockKind::Dead)
            continue;
        for (uint32_t index = block.start; index <= block.finish; ++index)
        {
            IrInst& inst = function.instructions[index];
            if (isInlineVectorOp(inst.cmd))
                hasVecOps = true;
            else if (inst.cmd == IrCmd::CAPTURE && OP_A(inst).kind == IrOpKind::VmReg && function.uintOp(OP_B(inst)) == 1)
                capturedRegs.set(vmRegOp(OP_A(inst)));
            if (!function.proto)
            {
                for (const IrOp& op : inst.ops)
                {
                    if (op.kind == IrOpKind::VmReg)
                        regCount = std::max(regCount, vmRegOp(op) + 1);
                }
            }
            if (!hasVecOps)
            {
                if (inst.cmd == IrCmd::LOAD_TVALUE || inst.cmd == IrCmd::GET_UPVALUE)
                    out.safeTValue[index] = 1;
                else if (inst.cmd == IrCmd::SUBSTITUTE && OP_A(inst).kind == IrOpKind::Inst && OP_A(inst).index < numInsts)
                    out.safeTValue[index] = out.safeTValue[OP_A(inst).index];
                else if (inst.cmd == IrCmd::SELECT_IF_TRUTHY && isSafeOp(OP_A(inst)) && isSafeOp(OP_B(inst)) && isSafeOp(OP_C(inst)))
                    out.safeTValue[index] = 1;
            }
        }
    }

    if (!hasVecOps)
        return out;

    regCount = std::min<int>(regCount, 256);

    std::vector<VecLaneState> instState(numInsts);
    std::vector<uint8_t> instNonNanFloat(numInsts, 0);
    std::vector<uint8_t> instFiniteMask(numInsts, 0);
    std::vector<uint8_t> instKnownVectorTag(recordCheckTag ? numInsts : 0, 0);

    // Entry register state for each block, populated by pushing curRegs at the exact instruction
    // point of each outgoing IrOpKind::Block edge (so mid-block guards never inherit post-guard stores).
    std::vector<VecLaneState> blockIn(size_t(regCount) * numBlocks, VecLaneState{VecLaneKind::Unvisited, false, 0.0f});
    std::vector<uint8_t> blockReachable(numBlocks, 0);
    std::vector<uint8_t> blockEvaluated(numBlocks, 0);
    std::vector<VecLaneState> curRegs(static_cast<size_t>(regCount));

    const bool hasEntry = regCount > 0 && function.entryBlock < numBlocks && function.blocks[function.entryBlock].kind != IrBlockKind::Dead;
    if (hasEntry)
    {
        blockReachable[function.entryBlock] = 1;
        VecLaneState* entrySlice = &blockIn[size_t(function.entryBlock) * size_t(regCount)];
        std::fill(entrySlice, entrySlice + regCount, VecLaneState{});
    }

    auto getConstFloat = [&](IrOp op, float& f) -> bool
    {
        if (op.kind != IrOpKind::Constant)
            return false;
        const IrConst& c = function.constOp(op);
        if (c.kind != IrConstKind::Double)
            return false;
        f = float(c.valueDouble);
        return true;
    };

    auto isNonNanFloatOp = [&](IrOp op) -> bool
    {
        if (float f; getConstFloat(op, f))
            return !isnan(f);
        return op.kind == IrOpKind::Inst && op.index < numInsts && instNonNanFloat[op.index] != 0;
    };

    auto getInstState = [&](IrOp op) -> VecLaneState
    {
        return (op.kind == IrOpKind::Inst && op.index < numInsts) ? instState[op.index] : VecLaneState{};
    };

    auto getFiniteMask = [&](IrOp op) -> uint8_t
    {
        return (op.kind == IrOpKind::Inst && op.index < numInsts) ? instFiniteMask[op.index] : 0;
    };

    auto isNonNanW = [](const VecLaneState& s) -> bool
    {
        return s.kind == VecLaneKind::ConstW || s.kind == VecLaneKind::NonNanW;
    };

    auto isTrackedReg = [&](int r) -> bool
    {
        return unsigned(r) < unsigned(regCount) && !capturedRegs.test(size_t(r));
    };

    auto runPass = [&](bool useCfgEntry, bool unreachableOnly) -> bool
    {
        bool changed = false;

        auto pushEdge = [&](uint32_t targetBlock)
        {
            if (targetBlock >= numBlocks || function.blocks[targetBlock].kind == IrBlockKind::Dead)
                return;
            VecLaneState* dst = &blockIn[size_t(targetBlock) * size_t(regCount)];
            if (!blockReachable[targetBlock])
            {
                blockReachable[targetBlock] = 1;
                changed = true;
            }
            for (int r = 0; r < regCount; ++r)
            {
                VecLaneState incoming = capturedRegs.test(size_t(r)) ? VecLaneState{} : curRegs[size_t(r)];
                VecLaneState joined = joinVecLaneState(dst[size_t(r)], incoming);
                if (joined != dst[size_t(r)])
                {
                    dst[size_t(r)] = joined;
                    changed = true;
                }
            }
        };

        for (uint32_t blockIndex : sortedBlocks)
        {
            const IrBlock& block = function.blocks[blockIndex];
            if (block.kind == IrBlockKind::Dead)
                continue;

            if (unreachableOnly)
            {
                if (blockReachable[blockIndex])
                    continue;
                std::fill(curRegs.begin(), curRegs.end(), VecLaneState{});
            }
            else if (regCount > 0)
            {
                if (!useCfgEntry)
                {
                    std::fill(curRegs.begin(), curRegs.end(), VecLaneState{});
                }
                else
                {
                    if (!blockReachable[blockIndex])
                        continue;
                    const VecLaneState* inSlice = &blockIn[size_t(blockIndex) * size_t(regCount)];
                    for (int r = 0; r < regCount; ++r)
                    {
                        if (capturedRegs.test(size_t(r)) || inSlice[size_t(r)].kind == VecLaneKind::Unvisited)
                            curRegs[size_t(r)] = VecLaneState{};
                        else
                            curRegs[size_t(r)] = inSlice[size_t(r)];
                    }
                    if (!blockEvaluated[blockIndex])
                    {
                        blockEvaluated[blockIndex] = 1;
                        changed = true;
                    }
                }
            }

            for (uint32_t index = block.start; index <= block.finish; ++index)
            {
                IrInst& inst = function.instructions[index];
                const uint8_t prevSafe = out.safeTValue[index];
                const VecLaneState prevState = instState[index];
                const uint8_t prevFloat = instNonNanFloat[index];
                const uint8_t prevTag = recordCheckTag ? instKnownVectorTag[index] : 0;

                out.safeTValue[index] = 0;
                if (recordCheckTag)
                {
                    out.redundantVectorCheckTag[index] = 0;
                    instKnownVectorTag[index] = 0;
                }
                instState[index] = VecLaneState{};
                instNonNanFloat[index] = 0;
                instFiniteMask[index] = 0;

                if (inst.cmd == IrCmd::SUBSTITUTE)
                {
                    if (OP_A(inst).kind == IrOpKind::Inst && OP_A(inst).index < numInsts)
                    {
                        uint32_t src = OP_A(inst).index;
                        out.safeTValue[index] = out.safeTValue[src];
                        instState[index] = instState[src];
                        instNonNanFloat[index] = instNonNanFloat[src];
                        instFiniteMask[index] = instFiniteMask[src];
                        if (recordCheckTag)
                            instKnownVectorTag[index] = instKnownVectorTag[src];
                    }
                    if (useCfgEntry && !unreachableOnly &&
                        (prevSafe != out.safeTValue[index] || prevState != instState[index] || prevFloat != instNonNanFloat[index] ||
                         (recordCheckTag && prevTag != instKnownVectorTag[index])))
                        changed = true;
                    continue;
                }

                if (isPseudo(inst.cmd))
                    continue;

                switch (inst.cmd)
                {
                case IrCmd::LOAD_TAG:
                    if (recordCheckTag && OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        int r = vmRegOp(OP_A(inst));
                        if (isTrackedReg(r) && isNonNanW(curRegs[size_t(r)]))
                            instKnownVectorTag[index] = 1;
                    }
                    break;
                case IrCmd::LOAD_TVALUE:
                    out.safeTValue[index] = 1;
                    if (OP_A(inst).kind == IrOpKind::VmConst && function.proto)
                    {
                        const TValue* tv = &function.proto->k[vmConstOp(OP_A(inst))];
                        if (ttisvector(tv))
                        {
                            const float* v = vvalue(tv);
                            if (!isnan(v[3]))
                            {
                                bool all = !isnan(v[0]) && !isnan(v[1]) && !isnan(v[2]);
                                instState[index] = {VecLaneKind::ConstW, all, v[3]};
                                instFiniteMask[index] = computeConstVecFiniteMask(v[0], v[1], v[2], v[3], /* hasXYZ= */ true);
                            }
                        }
                    }
                    else if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        int r = vmRegOp(OP_A(inst));
                        if (isTrackedReg(r))
                            instState[index] = curRegs[size_t(r)];
                    }
                    break;
                case IrCmd::GET_UPVALUE:
                    out.safeTValue[index] = 1;
                    break;
                case IrCmd::LOAD_FLOAT:
                    if (OP_A(inst).kind == IrOpKind::VmConst && function.proto)
                    {
                        const TValue* tv = &function.proto->k[vmConstOp(OP_A(inst))];
                        int off = function.intOp(OP_B(inst));
                        if (ttisvector(tv) && (off == 0 || off == 4 || off == 8 || off == 12) && !isnan(vvalue(tv)[off / 4]))
                            instNonNanFloat[index] = 1;
                    }
                    else if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        int r = vmRegOp(OP_A(inst));
                        int off = function.intOp(OP_B(inst));
                        if (isTrackedReg(r))
                        {
                            const VecLaneState& rs = curRegs[size_t(r)];
                            if (rs.allNonNan || (off == 12 && isNonNanW(rs)))
                                instNonNanFloat[index] = 1;
                        }
                    }
                    break;
                case IrCmd::EXTRACT_VEC:
                {
                    VecLaneState s = getInstState(OP_A(inst));
                    if (s.allNonNan || (function.intOp(OP_B(inst)) == 3 && isNonNanW(s)))
                        instNonNanFloat[index] = 1;
                    break;
                }
                case IrCmd::FLOAT_TO_NUM:
                case IrCmd::NUM_TO_FLOAT:
                    if (isNonNanFloatOp(OP_A(inst)))
                        instNonNanFloat[index] = 1;
                    break;
                case IrCmd::TAG_VECTOR:
                    out.safeTValue[index] = 1;
                    instState[index] = getInstState(OP_A(inst));
                    instFiniteMask[index] = getFiniteMask(OP_A(inst));
                    break;
                case IrCmd::ABS_VEC:
                    out.safeTValue[index] = 1;
                    [[fallthrough]];
                case IrCmd::UNM_VEC:
                case IrCmd::FLOOR_VEC:
                case IrCmd::CEIL_VEC:
                {
                    VecLaneState s = getInstState(OP_A(inst));
                    if (s.kind == VecLaneKind::ConstW)
                    {
                        float res = 0.0f;
                        if (evalConstVecWUnary(inst.cmd, s.constW, res) && !isnan(res))
                        {
                            instState[index] = {VecLaneKind::ConstW, s.allNonNan, res};
                            out.safeTValue[index] = 1;
                        }
                    }
                    else if (s.kind == VecLaneKind::NonNanW)
                    {
                        instState[index] = {VecLaneKind::NonNanW, s.allNonNan, 0.0f};
                        out.safeTValue[index] = 1;
                    }
                    break;
                }
                case IrCmd::ADD_VEC:
                case IrCmd::SUB_VEC:
                case IrCmd::MUL_VEC:
                case IrCmd::DIV_VEC:
                case IrCmd::IDIV_VEC:
                case IrCmd::MIN_VEC:
                case IrCmd::MAX_VEC:
                {
                    VecLaneState sa = getInstState(OP_A(inst));
                    VecLaneState sb = getInstState(OP_B(inst));
                    uint8_t fa = getFiniteMask(OP_A(inst));
                    uint8_t fb = getFiniteMask(OP_B(inst));

                    bool all = isBinaryLaneSafe(inst.cmd, sa.allNonNan, sb.allNonNan, fa, fb, kAllFinite, kAllNormalNonZero);

                    if (sa.kind == VecLaneKind::ConstW && sb.kind == VecLaneKind::ConstW)
                    {
                        float res = 0.0f;
                        if (evalConstVecWBinary(inst.cmd, sa.constW, sb.constW, res) && !isnan(res))
                        {
                            instState[index] = {VecLaneKind::ConstW, all, res};
                            out.safeTValue[index] = 1;
                        }
                    }
                    else if (isBinaryLaneSafe(inst.cmd, isNonNanW(sa), isNonNanW(sb), fa, fb, kWFinite, kWNormalNonZero))
                    {
                        instState[index] = {VecLaneKind::NonNanW, all, 0.0f};
                        out.safeTValue[index] = 1;
                    }
                    break;
                }
                case IrCmd::MULADD_VEC:
                {
                    VecLaneState sa = getInstState(OP_A(inst));
                    VecLaneState sb = getInstState(OP_B(inst));
                    uint8_t fa = getFiniteMask(OP_A(inst));
                    uint8_t fb = getFiniteMask(OP_B(inst));
                    uint8_t fc = getFiniteMask(OP_C(inst));

                    bool all = ((sa.allNonNan && (fb & kAllNormalNonZero)) || (sb.allNonNan && (fa & kAllNormalNonZero))) && (fc & kAllFinite);
                    bool wOk = (((isNonNanW(sa) && (fb & kWNormalNonZero)) || (isNonNanW(sb) && (fa & kWNormalNonZero))) && (fc & kWFinite)) ||
                               ((fa & kWFinite) && (fb & kWFinite) && (fc & kWFinite));
                    if (wOk)
                    {
                        instState[index] = {VecLaneKind::NonNanW, all, 0.0f};
                        out.safeTValue[index] = 1;
                    }
                    break;
                }
                case IrCmd::SELECT_VEC:
                {
                    VecLaneState j = joinVecLaneState(getInstState(OP_A(inst)), getInstState(OP_B(inst)));
                    if (isNonNanW(j))
                    {
                        instState[index] = j;
                        out.safeTValue[index] = 1;
                    }
                    break;
                }
                case IrCmd::FLOAT_TO_VEC:
                    if (float w; getConstFloat(OP_A(inst), w))
                    {
                        if (!isnan(w))
                        {
                            instState[index] = {VecLaneKind::ConstW, true, w};
                            out.safeTValue[index] = 1;
                            instFiniteMask[index] = computeConstVecFiniteMask(w, w, w, w, /* hasXYZ= */ true);
                        }
                    }
                    else if (isNonNanFloatOp(OP_A(inst)))
                    {
                        instState[index] = {VecLaneKind::NonNanW, true, 0.0f};
                        out.safeTValue[index] = 1;
                    }
                    break;
                case IrCmd::BUFFER_READVECTOR:
                    if (OP_D(inst).kind == IrOpKind::Constant && function.intOp(OP_D(inst)) < 4)
                    {
                        instState[index] = {VecLaneKind::ConstW, false, 0.0f};
                        instFiniteMask[index] = kWFinite;
                        out.safeTValue[index] = 1;
                    }
                    break;
                case IrCmd::BUILD_VEC:
                {
                    bool all = isNonNanFloatOp(OP_A(inst)) && isNonNanFloatOp(OP_B(inst)) && isNonNanFloatOp(OP_C(inst));
                    float fa = 0.0f, fb = 0.0f, fc = 0.0f, fd = 0.0f;
                    bool hasXYZ = getConstFloat(OP_A(inst), fa) && getConstFloat(OP_B(inst), fb) && getConstFloat(OP_C(inst), fc);
                    if (getConstFloat(OP_D(inst), fd))
                    {
                        if (isSafeInlineVectorW(fd))
                            out.safeTValue[index] = 1;
                        if (!isnan(fd))
                        {
                            instState[index] = {VecLaneKind::ConstW, all, fd};
                            instFiniteMask[index] = computeConstVecFiniteMask(fa, fb, fc, fd, hasXYZ);
                        }
                    }
                    else if (isNonNanFloatOp(OP_D(inst)))
                    {
                        instState[index] = {VecLaneKind::NonNanW, all, 0.0f};
                        out.safeTValue[index] = 1;
                    }
                    break;
                }
                case IrCmd::SELECT_IF_TRUTHY:
                    if (isSafeOp(OP_A(inst)) && isSafeOp(OP_B(inst)) && isSafeOp(OP_C(inst)))
                    {
                        out.safeTValue[index] = 1;
                        instState[index] = joinVecLaneState(getInstState(OP_B(inst)), getInstState(OP_C(inst)));
                    }
                    break;
                case IrCmd::CHECK_TAG:
                {
                    uint8_t tag = 0;
                    if (recordCheckTag && getConstTag(function, OP_B(inst), tag) && tag == LUA_TVECTOR)
                    {
                        if (OP_A(inst).kind == IrOpKind::VmReg)
                        {
                            int r = vmRegOp(OP_A(inst));
                            if (isTrackedReg(r) && isNonNanW(curRegs[size_t(r)]))
                                out.redundantVectorCheckTag[index] = 1;
                        }
                        else if (OP_A(inst).kind == IrOpKind::Inst && OP_A(inst).index < numInsts && instKnownVectorTag[OP_A(inst).index] != 0)
                        {
                            out.redundantVectorCheckTag[index] = 1;
                        }
                    }
                    break;
                }
                case IrCmd::STORE_TVALUE:
                    if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        int r = vmRegOp(OP_A(inst));
                        if (isTrackedReg(r))
                            curRegs[size_t(r)] = getInstState(OP_B(inst));
                    }
                    break;
                case IrCmd::STORE_VECTOR:
                    if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        int r = vmRegOp(OP_A(inst));
                        if (isTrackedReg(r))
                        {
                            uint8_t tag = 0;
                            if (HAS_OP_E(inst) && getConstTag(function, OP_E(inst), tag) && tag == LUA_TVECTOR)
                            {
                                bool all = isNonNanFloatOp(OP_B(inst)) && isNonNanFloatOp(OP_C(inst)) && isNonNanFloatOp(OP_D(inst));
                                curRegs[size_t(r)] = {VecLaneKind::ConstW, all, 0.0f};
                            }
                            else
                            {
                                curRegs[size_t(r)] = VecLaneState{};
                            }
                        }
                    }
                    break;
                default:
                    if (regCount > 0)
                    {
                        RegKillVisitor killer{curRegs, regCount};
                        visitVmRegDefsUses(killer, function, inst);
                    }
                    break;
                }

                if (useCfgEntry && !unreachableOnly)
                {
                    if (prevSafe != out.safeTValue[index] || prevState != instState[index] || prevFloat != instNonNanFloat[index] ||
                        (recordCheckTag && prevTag != instKnownVectorTag[index]))
                        changed = true;

                    if (regCount > 0)
                    {
                        for (const IrOp& op : inst.ops)
                        {
                            if (op.kind == IrOpKind::Block)
                                pushEdge(op.index);
                        }
                    }
                }
            }
        }

        return changed;
    };

    if (hasEntry)
    {
        bool converged = false;
        for (int pass = 0; pass < 8; ++pass)
        {
            if (!runPass(/* useCfgEntry= */ true, /* unreachableOnly= */ false))
            {
                converged = true;
                break;
            }
        }
        if (converged)
        {
            runPass(/* useCfgEntry= */ false, /* unreachableOnly= */ true);
        }
        else
        {
            // Fail closed to pure intra-block analysis if the convergence cap is ever reached.
            std::fill(out.safeTValue.begin(), out.safeTValue.end(), uint8_t(0));
            if (recordCheckTag)
            {
                std::fill(out.redundantVectorCheckTag.begin(), out.redundantVectorCheckTag.end(), uint8_t(0));
                std::fill(instKnownVectorTag.begin(), instKnownVectorTag.end(), uint8_t(0));
            }
            std::fill(instState.begin(), instState.end(), VecLaneState{});
            std::fill(instNonNanFloat.begin(), instNonNanFloat.end(), uint8_t(0));
            std::fill(instFiniteMask.begin(), instFiniteMask.end(), uint8_t(0));
            runPass(/* useCfgEntry= */ false, /* unreachableOnly= */ false);
        }
    }
    else
    {
        runPass(/* useCfgEntry= */ false, /* unreachableOnly= */ false);
    }

    return out;
}
#endif

} // namespace

#if LUA_VECTOR_DOUBLE == 0
void optimizeInlineVectorTags(IrFunction& function)
{
    bool hasCandidate = false;
    for (const IrBlock& block : function.blocks)
    {
        if (block.kind == IrBlockKind::Dead)
            continue;
        for (uint32_t index = block.start; index <= block.finish; ++index)
        {
            IrInst& inst = function.instructions[index];
            uint8_t tag = 0;
            if (inst.cmd == IrCmd::TAG_VECTOR || (inst.cmd == IrCmd::CHECK_TAG && getConstTag(function, OP_B(inst), tag) && tag == LUA_TVECTOR))
            {
                hasCandidate = true;
                break;
            }
        }
        if (hasCandidate)
            break;
    }

    if (!hasCandidate)
        return;

    std::vector<uint32_t> sortedBlocks = getSortedBlockOrder(function);
    InlineVectorSafetyInfo info = analyzeInlineVectorSafety(function, sortedBlocks, /* recordCheckTag= */ true);
    bool substituted = false;
    bool cfgChanged = false;

    auto isElidableTagVector = [&](uint32_t idx) -> bool
    {
        if (idx >= function.instructions.size())
            return false;
        IrInst& ti = function.instructions[idx];
        return ti.cmd == IrCmd::TAG_VECTOR && OP_A(ti).kind == IrOpKind::Inst && OP_A(ti).index < info.safeTValue.size() &&
               info.safeTValue[OP_A(ti).index] != 0;
    };

    for (uint32_t blockIndex : sortedBlocks)
    {
        const IrBlock& block = function.blocks[blockIndex];
        if (block.kind == IrBlockKind::Dead)
            continue;
        for (uint32_t index = block.start; index <= block.finish; ++index)
        {
            IrInst& inst = function.instructions[index];
            if (inst.cmd == IrCmd::TAG_VECTOR && isElidableTagVector(index))
            {
                if (inst.useCount == 0)
                {
                    kill(function, inst);
                }
                else
                {
                    // Resolve past any chained elidable TAG_VECTOR / SUBSTITUTE so applySubstitutions never sees chained SUBSTITUTE ops.
                    IrOp root = OP_A(inst);
                    while (root.kind == IrOpKind::Inst && root.index < function.instructions.size())
                    {
                        IrInst& rInst = function.instructions[root.index];
                        if (rInst.cmd == IrCmd::SUBSTITUTE || isElidableTagVector(root.index))
                            root = OP_A(rInst);
                        else
                            break;
                    }
                    substitute(function, inst, root);
                    substituted = true;
                }
            }
            else if (inst.cmd == IrCmd::CHECK_TAG && info.redundantVectorCheckTag[index] != 0)
            {
                if (OP_C(inst).kind == IrOpKind::Block && block.expectedNextBlock == OP_C(inst).index)
                    continue;
                if (OP_C(inst).kind == IrOpKind::Block)
                    cfgChanged = true;
                IrInst* loadTag = function.asInstOp(OP_A(inst));
                kill(function, inst);
                if (loadTag && loadTag->cmd == IrCmd::LOAD_TAG && loadTag->useCount == 0)
                    kill(function, *loadTag);
            }
        }
    }

    if (substituted)
    {
        for (uint32_t blockIndex : sortedBlocks)
        {
            const IrBlock& block = function.blocks[blockIndex];
            if (block.kind == IrBlockKind::Dead)
                continue;
            for (uint32_t index = block.start; index <= block.finish; ++index)
                applySubstitutions(function, function.instructions[index]);
        }
        for (uint32_t blockIndex : sortedBlocks)
        {
            const IrBlock& block = function.blocks[blockIndex];
            if (block.kind == IrBlockKind::Dead)
                continue;
            for (uint32_t index = block.start; index <= block.finish; ++index)
            {
                IrInst& inst = function.instructions[index];
                if (inst.cmd == IrCmd::SUBSTITUTE && inst.useCount == 0)
                    kill(function, inst);
            }
        }
    }

    if (cfgChanged)
    {
        auto countLive = [&]()
        {
            size_t n = 0;
            for (const IrBlock& b : function.blocks)
                n += (b.kind != IrBlockKind::Dead);
            return n;
        };
        for (size_t prev = countLive();;)
        {
            killUnusedBlocks(function);
            size_t next = countLive();
            if (next == prev)
                break;
            prev = next;
        }
    }
}
#endif

// Under split FALSE/TRUE NaNTag encoding, CHECK_TRUTHY and NOT_ANY with a dynamic tag
// inspect only OP_A (tt.bits) and never read OP_B (value.b). Drop OP_B so dead LOAD_INTs are removed.
void optimizeTagTruthiness(IrFunction& function)
{
    for (IrBlock& block : function.blocks)
    {
        if (block.kind == IrBlockKind::Dead)
            continue;

        for (uint32_t index = block.start; index <= block.finish; ++index)
        {
            IrInst& inst = function.instructions[index];
            if ((inst.cmd == IrCmd::CHECK_TRUTHY || inst.cmd == IrCmd::NOT_ANY) && OP_A(inst).kind != IrOpKind::Constant &&
                OP_B(inst).kind != IrOpKind::Undef)
            {
                replace(function, OP_B(inst), IrOp{IrOpKind::Undef, 0});
            }
        }
    }
}

// When immutable userdata tags (0..31) are registered, fuse:
// 1. CHECK_TAG(LOAD_TAG(r), LUA_TUSERDATA, fail) + CHECK_USERDATA_TAG(LOAD_POINTER(r), k, fail) -> CHECK_FAST_UDATA_TAG(r, k, fail)
// 2. STORE_POINTER(dst, NEW_USERDATA(..., k)) + STORE_TAG(dst, LUA_TUSERDATA) -> STORE_SPLIT_TVALUE(dst, LUA_TUSERDATA, newUdata)
void optimizeFastUdataOps(IrFunction& function)
{
    uint32_t immMask = function.envInfo.udataImmutableMask;
    if (immMask == 0)
        return;

    for (IrBlock& block : function.blocks)
    {
        if (block.kind == IrBlockKind::Dead)
            continue;

        for (uint32_t index = block.start; index <= block.finish; ++index)
        {
            IrInst& inst = function.instructions[index];
            if (isPseudo(inst.cmd))
                continue;

            if (inst.cmd == IrCmd::CHECK_USERDATA_TAG && OP_A(inst).kind == IrOpKind::Inst && OP_B(inst).kind == IrOpKind::Constant)
            {
                int utag = function.intOp(OP_B(inst));
                if (unsigned(utag) < LUA_UTAG_FAST_LIMIT && (immMask & (1u << utag)) != 0)
                {
                    IrInst& ptrInst = function.instOp(OP_A(inst));
                    if (ptrInst.cmd == IrCmd::LOAD_POINTER && OP_A(ptrInst).kind == IrOpKind::VmReg)
                    {
                        IrOp reg = OP_A(ptrInst);
                        IrOp fail = OP_C(inst);
                        uint32_t checkTagIdx = kInvalidInstIdx;
                        bool safe = true;

                        for (uint32_t j = index; j > block.start;)
                        {
                            --j;
                            IrInst& prev = function.instructions[j];
                            if (isPseudo(prev.cmd))
                                continue;
                            if (prev.cmd == IrCmd::CHECK_TAG && OP_A(prev).kind == IrOpKind::Inst && OP_B(prev).kind == IrOpKind::Constant &&
                                function.tagOp(OP_B(prev)) == LUA_TUSERDATA && OP_C(prev) == fail)
                            {
                                IrInst& tagLoad = function.instOp(OP_A(prev));
                                if (tagLoad.cmd == IrCmd::LOAD_TAG && OP_A(tagLoad) == reg && OP_A(inst).index > j)
                                {
                                    checkTagIdx = j;
                                    break;
                                }
                            }
                            if (hasSideEffects(prev.cmd) || prev.cmd == IrCmd::CMP_ANY)
                            {
                                safe = false;
                                break;
                            }
                        }

                        if (safe && checkTagIdx != kInvalidInstIdx)
                        {
                            replace(function, block, checkTagIdx, IrInst{IrCmd::CHECK_FAST_UDATA_TAG, {reg, OP_B(inst), fail}});
                            kill(function, inst);
                            continue;
                        }
                    }
                }
            }

            if (inst.cmd == IrCmd::STORE_TAG && OP_B(inst).kind == IrOpKind::Constant && function.tagOp(OP_B(inst)) == LUA_TUSERDATA)
            {
                IrOp dst = OP_A(inst);
                uint32_t storePtrIdx = kInvalidInstIdx;
                for (uint32_t j = index; j > block.start;)
                {
                    --j;
                    IrInst& prev = function.instructions[j];
                    if (isPseudo(prev.cmd))
                        continue;
                    if (prev.cmd == IrCmd::STORE_POINTER && OP_A(prev) == dst && OP_B(prev).kind == IrOpKind::Inst &&
                        function.instOp(OP_B(prev)).cmd == IrCmd::NEW_USERDATA)
                    {
                        storePtrIdx = j;
                    }
                    break;
                }

                if (storePtrIdx != kInvalidInstIdx)
                {
                    IrOp ptrOp = OP_B(function.instructions[storePtrIdx]);
                    replace(function, block, index, IrInst{IrCmd::STORE_SPLIT_TVALUE, {dst, OP_B(inst), ptrOp}});
                    kill(function, function.instructions[storePtrIdx]);
                }
            }
        }
    }
}

// Mandatory pre-lowering security verifier (always enforced in Debug and Release):
// Under 16-byte NaN-tagging, every SSA value stored as a 16-byte TValue (STORE_TVALUE,
// SET_UPVALUE) or inspected as a tagged TValue (SELECT_IF_TRUTHY) must come from a closed
// whitelist of TValue-safe producers (and under inline float vectors, the closed fixed-point
// non-NaN lane analysis shared with optimizeInlineVectorTags), and every constant-tag store
// must write an in-range tag, so no optimization bug can forge a tag or GCO pointer.
bool verifyTValueSafety(IrFunction& function, const std::vector<uint32_t>& sortedBlocks)
{
    const size_t numInsts = function.instructions.size();
#if LUA_VECTOR_DOUBLE == 0
    InlineVectorSafetyInfo info = analyzeInlineVectorSafety(function, sortedBlocks, /* recordCheckTag= */ false);
    const std::vector<uint8_t>& safeTValue = info.safeTValue;
#else
    std::vector<uint8_t> safeTValue(numInsts, 0);
#endif

    auto isSafeOp = [&](IrOp op) -> bool
    {
        return op.kind == IrOpKind::Inst && op.index < numInsts && safeTValue[op.index] != 0;
    };

    for (uint32_t blockIndex : sortedBlocks)
    {
        const IrBlock& block = function.blocks[blockIndex];
        if (block.kind == IrBlockKind::Dead)
            continue;

        for (uint32_t index = block.start; index <= block.finish; ++index)
        {
            IrInst& inst = function.instructions[index];
#if LUA_VECTOR_DOUBLE == 1
            if (inst.cmd == IrCmd::SUBSTITUTE)
            {
                if (OP_A(inst).kind == IrOpKind::Inst && OP_A(inst).index < numInsts)
                    safeTValue[index] = safeTValue[OP_A(inst).index];
                continue;
            }
#endif
            if (isPseudo(inst.cmd))
                continue;

            switch (inst.cmd)
            {
#if LUA_VECTOR_DOUBLE == 1
            case IrCmd::LOAD_TVALUE:
            case IrCmd::GET_UPVALUE:
                safeTValue[index] = 1;
                break;
#endif
            case IrCmd::SELECT_IF_TRUTHY:
                if (!isSafeOp(OP_A(inst)) || !isSafeOp(OP_B(inst)) || !isSafeOp(OP_C(inst)))
                    return false;
#if LUA_VECTOR_DOUBLE == 1
                safeTValue[index] = 1;
#endif
                break;
            case IrCmd::STORE_TVALUE:
            case IrCmd::SET_UPVALUE:
                if (!isSafeOp(OP_B(inst)))
                    return false;
                break;
            case IrCmd::STORE_TAG:
            case IrCmd::STORE_SPLIT_TVALUE:
            {
                uint8_t tag = 0;
                if (!getConstTag(function, OP_B(inst), tag))
                    return false;
                if (inst.cmd == IrCmd::STORE_TAG && tag == LUA_TBOOLEAN)
                    return false;
                if (inst.cmd == IrCmd::STORE_SPLIT_TVALUE && LUA_VECTOR_DOUBLE == 0 && tag == LUA_TVECTOR)
                    return false;
                if (tag >= LUA_T_COUNT && !(tag == LUA_TUPVAL && OP_A(inst).kind == IrOpKind::Inst))
                    return false;
                break;
            }
            case IrCmd::STORE_VECTOR:
#if LUA_VECTOR_DOUBLE == 0
            {
                uint8_t tag = 0;
                if (HAS_OP_E(inst) && (!getConstTag(function, OP_E(inst), tag) || tag != LUA_TVECTOR))
                    return false;
                break;
            }
#else
                // Inline float STORE_VECTOR is invalid when LUA_TVECTOR is a heap GC LuauVector*
                return false;
#endif
            case IrCmd::CHECK_FAST_UDATA_TAG:
            {
                if (OP_A(inst).kind != IrOpKind::VmReg || OP_B(inst).kind != IrOpKind::Constant)
                    return false;
                const IrConst& c = function.constOp(OP_B(inst));
                if (c.kind != IrConstKind::Int || unsigned(c.valueInt) >= LUA_UTAG_FAST_LIMIT)
                    return false;
                break;
            }
            default:
                break;
            }
        }
    }

    return true;
}

} // namespace CodeGen
} // namespace Luau
