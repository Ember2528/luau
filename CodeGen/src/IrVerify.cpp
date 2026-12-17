// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#include "CodeGenLower.h"

#include "Luau/IrAnalysis.h"
#include "Luau/IrData.h"
#include "Luau/IrUtils.h"
#include "Luau/IrVisitUseDef.h"

#include "EmitCommon.h"
#include "lobject.h"

#include <algorithm>
#include <bitset>
#include <vector>

namespace Luau
{
namespace CodeGen
{

static bool canSkipAcrossBoolStore(const IrInst& mid, IrOp dst)
{
    if (classifyIrCmdEffect(mid.cmd) != IrCmdEffect::Pure)
        return false;

    for (const IrOp& op : mid.ops)
    {
        if (op == dst)
            return false;
    }

    if (dst.kind != IrOpKind::VmReg)
    {
        switch (mid.cmd)
        {
        case IrCmd::LOAD_TAG:
        case IrCmd::LOAD_POINTER:
        case IrCmd::LOAD_DOUBLE:
        case IrCmd::LOAD_INT:
        case IrCmd::LOAD_FLOAT:
        case IrCmd::LOAD_INLINE_INT:
        case IrCmd::LOAD_TVALUE:
        case IrCmd::GET_UPVALUE:
            return false;
        default:
            break;
        }
    }

    return true;
}

// Fuse adjacent STORE_INT(dst, val) + STORE_TAG(dst, LUA_TBOOLEAN) pairs (in either order, including those
// emitted by host userdata hooks) into a single STORE_SPLIT_TVALUE(dst, LUA_TBOOLEAN, val) before constprop.
void fuseBooleanTagStores(IrFunction& function)
{
    for (IrBlock& block : function.blocks)
    {
        if (block.kind == IrBlockKind::Dead)
            continue;

        for (uint32_t index = block.start; index <= block.finish; ++index)
        {
            IrInst& inst = function.instructions[index];
            if (inst.cmd != IrCmd::STORE_TAG || OP_B(inst).kind != IrOpKind::Constant)
                continue;

            const IrConst& tagConst = function.constOp(OP_B(inst));
            if (tagConst.kind != IrConstKind::Tag || tagConst.valueTag != LUA_TBOOLEAN)
                continue;

            IrOp dst = OP_A(inst);
            uint32_t storeIntIdx = kInvalidInstIdx;
            bool fuseForward = false;

            for (uint32_t j = index; j > block.start;)
            {
                --j;
                IrInst& prev = function.instructions[j];
                if (prev.cmd == IrCmd::STORE_INT && OP_A(prev) == dst)
                {
                    storeIntIdx = j;
                    break;
                }
                if (!canSkipAcrossBoolStore(prev, dst))
                    break;
            }

            if (storeIntIdx == kInvalidInstIdx)
            {
                for (uint32_t j = index + 1; j <= block.finish; ++j)
                {
                    IrInst& nextInst = function.instructions[j];
                    if (nextInst.cmd == IrCmd::STORE_INT && OP_A(nextInst) == dst)
                    {
                        storeIntIdx = j;
                        fuseForward = true;
                        break;
                    }
                    if (!canSkipAcrossBoolStore(nextInst, dst))
                        break;
                }
            }

            if (storeIntIdx != kInvalidInstIdx)
            {
                IrOp tagOp = OP_B(inst);
                IrOp valOp = OP_B(function.instructions[storeIntIdx]);
                if (fuseForward)
                {
                    replace(function, block, storeIntIdx, IrInst{IrCmd::STORE_SPLIT_TVALUE, {dst, tagOp, valOp}});
                    kill(function, inst);
                }
                else
                {
                    replace(function, block, index, IrInst{IrCmd::STORE_SPLIT_TVALUE, {dst, tagOp, valOp}});
                    kill(function, function.instructions[storeIntIdx]);
                }
            }
        }
    }
}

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

namespace
{

#if LUA_VECTOR_DOUBLE == 0
// A valid TValue can have any tag. Only a known vector can bypass TAG_VECTOR.
// A clean lane additionally excludes every NaN payload that can enter the tag
// range by changing the sign or setting the quiet bit. CleanAll implies CleanW.
constexpr uint8_t kValidTValue = 1 << 0;
constexpr uint8_t kVector = 1 << 1;
constexpr uint8_t kCleanW = 1 << 2;
constexpr uint8_t kCleanAll = 1 << 3;
constexpr uint8_t kVecMask = kVector | kCleanW | kCleanAll;

// Disjoint facts for scalar values, LOAD_TAG results and CHECK_TAG instructions.
// None of these can reach a VM register through the vector mask.
constexpr uint8_t kCleanScalar = 1 << 4;
constexpr uint8_t kVectorTag = 1 << 5;
constexpr uint8_t kRedundantCheck = 1 << 6;

uint8_t cleanVector(bool all)
{
    return kValidTValue | kVector | kCleanW | (all ? kCleanAll : 0);
}

bool isInlineVectorOp(IrCmd cmd)
{
    return isInlineVectorProducer(cmd) || cmd == IrCmd::STORE_VECTOR;
}

// The optimizer and the post-DSE verifier independently compute these facts.
// Register facts are intersected at the exact point of each outgoing edge.
std::vector<uint8_t> analyzeInlineVectorSafety(IrFunction& function, const std::vector<uint32_t>& sortedBlocks, bool recordCheckTag)
{
    const size_t numInsts = function.instructions.size();
    const size_t numBlocks = function.blocks.size();

    std::vector<uint8_t> facts(numInsts, 0);
    auto getFacts = [&](IrOp op) -> uint8_t
    {
        return (op.kind == IrOpKind::Inst && op.index < numInsts) ? facts[op.index] : 0;
    };
    auto isSafeOp = [&](IrOp op) -> bool
    {
        return (getFacts(op) & kValidTValue) != 0;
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
                    facts[index] = kValidTValue;
                else if (inst.cmd == IrCmd::SUBSTITUTE)
                    facts[index] = getFacts(OP_A(inst));
                else if (inst.cmd == IrCmd::SELECT_IF_TRUTHY && isSafeOp(OP_A(inst)) && isSafeOp(OP_B(inst)) && isSafeOp(OP_C(inst)))
                    facts[index] = kValidTValue;
            }
        }
    }

    if (!hasVecOps)
        return facts;

    regCount = std::min<int>(regCount, 256);

    // Entry register facts per block, populated at the exact instruction point of each outgoing Block edge.
    std::vector<uint8_t> blockIn(size_t(regCount) * numBlocks, 0xff);
    std::vector<uint8_t> blockReachable(numBlocks, 0);
    std::vector<uint8_t> curRegs(size_t(regCount), 0);

    const bool hasEntry = regCount > 0 && function.entryBlock < numBlocks && function.blocks[function.entryBlock].kind != IrBlockKind::Dead;
    if (hasEntry)
    {
        blockReachable[function.entryBlock] = 1;
        uint8_t* entrySlice = &blockIn[size_t(function.entryBlock) * size_t(regCount)];
        std::fill(entrySlice, entrySlice + regCount, uint8_t(0));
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

    auto isCleanScalar = [&](IrOp op) -> bool
    {
        if (float f; getConstFloat(op, f))
            return isCleanInlineLane(f);
        return (getFacts(op) & kCleanScalar) != 0;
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
            uint8_t* dst = &blockIn[size_t(targetBlock) * size_t(regCount)];
            if (!blockReachable[targetBlock])
            {
                blockReachable[targetBlock] = 1;
                changed = true;
            }
            for (int r = 0; r < regCount; ++r)
            {
                uint8_t joined = dst[size_t(r)] & curRegs[size_t(r)];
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
                std::fill(curRegs.begin(), curRegs.end(), uint8_t(0));
            }
            else if (regCount > 0)
            {
                if (!useCfgEntry)
                {
                    std::fill(curRegs.begin(), curRegs.end(), uint8_t(0));
                }
                else
                {
                    if (!blockReachable[blockIndex])
                        continue;
                    const uint8_t* inSlice = &blockIn[size_t(blockIndex) * size_t(regCount)];
                    std::copy_n(inSlice, regCount, curRegs.begin());
                }
            }

            for (uint32_t index = block.start; index <= block.finish; ++index)
            {
                IrInst& inst = function.instructions[index];
                const uint8_t prevFacts = facts[index];
                facts[index] = 0;

                if (inst.cmd == IrCmd::SUBSTITUTE)
                {
                    facts[index] = getFacts(OP_A(inst));
                    if (useCfgEntry && prevFacts != facts[index])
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
                        if (isTrackedReg(r) && (curRegs[r] & kVector))
                            facts[index] = kVectorTag;
                    }
                    break;
                case IrCmd::LOAD_TVALUE:
                    facts[index] = kValidTValue;
                    if (OP_A(inst).kind == IrOpKind::VmConst && function.proto)
                    {
                        const TValue* tv = &function.proto->k[vmConstOp(OP_A(inst))];
                        if (ttisvector(tv))
                        {
                            const float* v = vvalue(tv);
                            facts[index] = isCleanInlineLane(v[3])
                                               ? cleanVector(isCleanInlineLane(v[0]) && isCleanInlineLane(v[1]) && isCleanInlineLane(v[2]))
                                               : kValidTValue | kVector;
                        }
                    }
                    else if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        int r = vmRegOp(OP_A(inst));
                        if (isTrackedReg(r))
                            facts[index] |= curRegs[r];
                    }
                    break;
                case IrCmd::GET_UPVALUE:
                    facts[index] = kValidTValue;
                    break;
                case IrCmd::LOAD_FLOAT:
                {
                    unsigned off = unsigned(function.intOp(OP_B(inst)));
                    if (off > 12 || off % 4 != 0)
                        break;
                    if (OP_A(inst).kind == IrOpKind::VmConst && function.proto)
                    {
                        const TValue* tv = &function.proto->k[vmConstOp(OP_A(inst))];
                        if (ttisvector(tv) && isCleanInlineLane(vvalue(tv)[off / 4]))
                            facts[index] = kCleanScalar;
                    }
                    else if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        int r = vmRegOp(OP_A(inst));
                        if (isTrackedReg(r) && (curRegs[r] & (off == 12 ? kCleanW : kCleanAll)))
                            facts[index] = kCleanScalar;
                    }
                    break;
                }
                case IrCmd::EXTRACT_VEC:
                {
                    unsigned lane = unsigned(function.intOp(OP_B(inst)));
                    if (lane < 4 && (getFacts(OP_A(inst)) & (lane == 3 ? kCleanW : kCleanAll)))
                        facts[index] = kCleanScalar;
                    break;
                }
                case IrCmd::FLOAT_TO_NUM:
                case IrCmd::NUM_TO_FLOAT:
                    // A widening followed by a narrowing preserves the float payload
                    // modulo quieting or default NaN. Arbitrary doubles have no fact.
                    if (isCleanScalar(OP_A(inst)))
                        facts[index] = kCleanScalar;
                    break;
                case IrCmd::TAG_VECTOR:
                case IrCmd::ABS_VEC:
                    facts[index] = kValidTValue | kVector | (getFacts(OP_A(inst)) & kVecMask);
                    break;
                case IrCmd::UNM_VEC:
                case IrCmd::FLOOR_VEC:
                case IrCmd::CEIL_VEC:
                    if (getFacts(OP_A(inst)) & kCleanW)
                        facts[index] = getFacts(OP_A(inst));
                    break;
                case IrCmd::ADD_VEC:
                case IrCmd::SUB_VEC:
                case IrCmd::MUL_VEC:
                case IrCmd::DIV_VEC:
                case IrCmd::IDIV_VEC:
                case IrCmd::MIN_VEC:
                case IrCmd::MAX_VEC:
                case IrCmd::MULADD_VEC:
                case IrCmd::SELECT_VEC:
                {
                    // These x64/A64 lane-wise instructions select or quiet an input NaN,
                    // change its sign, or generate a default NaN (zero payload).
                    // SELECT_VEC's last two operands only form the selection mask.
                    uint8_t lanes = getFacts(OP_A(inst)) & getFacts(OP_B(inst));
                    if (inst.cmd == IrCmd::MULADD_VEC)
                        lanes &= getFacts(OP_C(inst));
                    if (lanes & kCleanW)
                        facts[index] = kValidTValue | (lanes & kVecMask);
                    break;
                }
                case IrCmd::FLOAT_TO_VEC:
                    if (isCleanScalar(OP_A(inst)))
                        facts[index] = cleanVector(true);
                    break;
                case IrCmd::BUFFER_READVECTOR:
                    if (OP_D(inst).kind == IrOpKind::Constant && (function.intOp(OP_D(inst)) == 2 || function.intOp(OP_D(inst)) == 3))
                        facts[index] = cleanVector(false);
                    break;
                case IrCmd::BUILD_VEC:
                    if (isCleanScalar(OP_D(inst)))
                        facts[index] = cleanVector(isCleanScalar(OP_A(inst)) && isCleanScalar(OP_B(inst)) && isCleanScalar(OP_C(inst)));
                    else if (float w; getConstFloat(OP_D(inst), w) && isSafeInlineVectorW(w))
                        facts[index] = kValidTValue | kVector;
                    break;
                case IrCmd::SELECT_IF_TRUTHY:
                    if (isSafeOp(OP_A(inst)) && isSafeOp(OP_B(inst)) && isSafeOp(OP_C(inst)))
                        facts[index] = kValidTValue | ((getFacts(OP_B(inst)) & getFacts(OP_C(inst))) & kVecMask);
                    break;
                case IrCmd::CHECK_TAG:
                {
                    uint8_t tag = 0;
                    if (recordCheckTag && getConstTag(function, OP_B(inst), tag) && tag == LUA_TVECTOR)
                    {
                        if (OP_A(inst).kind == IrOpKind::VmReg)
                        {
                            int r = vmRegOp(OP_A(inst));
                            if (isTrackedReg(r) && (curRegs[r] & kVector))
                                facts[index] = kRedundantCheck;
                        }
                        else if (getFacts(OP_A(inst)) & kVectorTag)
                            facts[index] = kRedundantCheck;
                    }
                    break;
                }
                case IrCmd::STORE_TVALUE:
                    if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        int r = vmRegOp(OP_A(inst));
                        if (isTrackedReg(r))
                            curRegs[size_t(r)] = getFacts(OP_B(inst)) & kVecMask;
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
                                bool xyzClean = isCleanScalar(OP_B(inst)) && isCleanScalar(OP_C(inst)) && isCleanScalar(OP_D(inst));
                                curRegs[r] = cleanVector(xyzClean) & kVecMask;
                            }
                            else
                            {
                                curRegs[size_t(r)] = 0;
                            }
                        }
                    }
                    break;
                default:
                    if (regCount > 0)
                    {
                        auto killer = makeVmRegDefVisitor(
                            regCount,
                            [&](int r)
                            {
                                curRegs[size_t(r)] = 0;
                            }
                        );
                        visitVmRegDefsUses(killer, function, inst);
                        invalidateCallClobberedVmRegs(killer, inst);
                    }
                    break;
                }

                if (useCfgEntry && !unreachableOnly)
                {
                    if (prevFacts != facts[index])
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
            std::fill(facts.begin(), facts.end(), uint8_t(0));
            runPass(/* useCfgEntry= */ false, /* unreachableOnly= */ false);
        }
    }
    else
    {
        runPass(/* useCfgEntry= */ false, /* unreachableOnly= */ false);
    }

    return facts;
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
    std::vector<uint8_t> facts = analyzeInlineVectorSafety(function, sortedBlocks, /* recordCheckTag= */ true);
    bool substituted = false;
    bool cfgChanged = false;

    auto isElidableTagVector = [&](uint32_t idx) -> bool
    {
        if (idx >= function.instructions.size())
            return false;
        IrInst& ti = function.instructions[idx];
        return ti.cmd == IrCmd::TAG_VECTOR && OP_A(ti).kind == IrOpKind::Inst && OP_A(ti).index < facts.size() &&
               (facts[OP_A(ti).index] & kVector) != 0;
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
            else if (inst.cmd == IrCmd::CHECK_TAG && (facts[index] & kRedundantCheck))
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
        finalizeSubstitutions(function, sortedBlocks);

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

void finalizeSubstitutions(IrFunction& function, const std::vector<uint32_t>& sortedBlocks)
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

static bool canSkipAcrossUdataStore(const IrInst& mid, IrOp dst, bool allowNewUserdata)
{
    IrCmdEffect eff = classifyIrCmdEffect(mid.cmd);
    if (eff != IrCmdEffect::Pure && eff != IrCmdEffect::PayloadWrite && !(allowNewUserdata && mid.cmd == IrCmd::NEW_USERDATA))
        return false;

    for (const IrOp& op : mid.ops)
    {
        if (op == dst)
            return false;
    }

    // For non-VM-register targets (heap/table slots), avoid reordering across any other memory load.
    if (dst.kind != IrOpKind::VmReg)
    {
        switch (mid.cmd)
        {
        case IrCmd::LOAD_TAG:
        case IrCmd::LOAD_POINTER:
        case IrCmd::LOAD_DOUBLE:
        case IrCmd::LOAD_INT:
        case IrCmd::LOAD_FLOAT:
        case IrCmd::LOAD_INLINE_INT:
        case IrCmd::LOAD_TVALUE:
        case IrCmd::GET_UPVALUE:
            return false;
        default:
            break;
        }
    }

    return true;
}

static bool isBarrierForFastUdataCheck(IrCmd cmd)
{
    return classifyIrCmdEffect(cmd) != IrCmdEffect::Pure;
}

// When immutable userdata tags (0..127) are registered, fuse:
// 1. CHECK_TAG(LOAD_TAG(r), LUA_TUSERDATA, fail) + CHECK_USERDATA_TAG(LOAD_POINTER(r), k, fail) -> CHECK_FAST_UDATA_TAG(r, k, fail)
// 2. STORE_POINTER(dst, ptr) + STORE_TAG(dst, LUA_TUSERDATA) (in either order) -> STORE_SPLIT_TVALUE(dst, LUA_TUSERDATA, ptr)
void optimizeFastUdataOps(IrFunction& function)
{
    if (!function.envInfo.hasImmutableUdata)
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
                if (function.envInfo.hasFastUdataSlot(utag))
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
                                uint32_t tagLoadIdx = OP_A(prev).index;
                                if (tagLoad.cmd == IrCmd::LOAD_TAG && OP_A(tagLoad) == reg && OP_A(inst).index > j && tagLoadIdx >= block.start &&
                                    tagLoadIdx < j)
                                {
                                    for (uint32_t k = j; k > tagLoadIdx + 1;)
                                    {
                                        --k;
                                        IrInst& mid = function.instructions[k];
                                        if (!isPseudo(mid.cmd) && isBarrierForFastUdataCheck(mid.cmd))
                                        {
                                            safe = false;
                                            break;
                                        }
                                    }
                                    if (safe)
                                        checkTagIdx = j;
                                    break;
                                }
                            }
                            if (isBarrierForFastUdataCheck(prev.cmd))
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
                bool fuseForward = false;

                for (uint32_t j = index; j > block.start;)
                {
                    --j;
                    IrInst& prev = function.instructions[j];
                    if (prev.cmd == IrCmd::STORE_POINTER && OP_A(prev) == dst && OP_B(prev).kind == IrOpKind::Inst)
                    {
                        storePtrIdx = j;
                        break;
                    }
                    if (!canSkipAcrossUdataStore(prev, dst, /* allowNewUserdata= */ false))
                        break;
                }

                if (storePtrIdx == kInvalidInstIdx)
                {
                    for (uint32_t j = index + 1; j <= block.finish; ++j)
                    {
                        IrInst& nextInst = function.instructions[j];
                        if (nextInst.cmd == IrCmd::STORE_POINTER && OP_A(nextInst) == dst && OP_B(nextInst).kind == IrOpKind::Inst)
                        {
                            storePtrIdx = j;
                            fuseForward = true;
                            break;
                        }
                        if (!canSkipAcrossUdataStore(nextInst, dst, /* allowNewUserdata= */ true))
                            break;
                    }
                }

                if (storePtrIdx != kInvalidInstIdx)
                {
                    IrOp tagOp = OP_B(inst);
                    IrOp ptrOp = OP_B(function.instructions[storePtrIdx]);
                    if (fuseForward)
                    {
                        replace(function, block, storePtrIdx, IrInst{IrCmd::STORE_SPLIT_TVALUE, {dst, tagOp, ptrOp}});
                        kill(function, inst);
                    }
                    else
                    {
                        replace(function, block, index, IrInst{IrCmd::STORE_SPLIT_TVALUE, {dst, tagOp, ptrOp}});
                        kill(function, function.instructions[storePtrIdx]);
                    }
                }
            }
        }
    }
}

// Mandatory pre-lowering safety verifier (always enforced in Debug and Release):
// Under 16-byte NaN-tagging, every SSA value stored as a 16-byte TValue (STORE_TVALUE,
// SET_UPVALUE) or inspected as a tagged TValue (SELECT_IF_TRUTHY) must come from a closed
// whitelist of TValue-safe producers (and under inline float vectors, the closed fixed-point
// payload analysis shared with optimizeInlineVectorTags), and every constant-tag store
// must write an in-range tag, so no optimization bug can forge a tag or GCO pointer.
bool verifyTValueSafety(IrFunction& function, const std::vector<uint32_t>& sortedBlocks)
{
    const size_t numInsts = function.instructions.size();
#if LUA_VECTOR_DOUBLE == 0
    std::vector<uint8_t> facts = analyzeInlineVectorSafety(function, sortedBlocks, /* recordCheckTag= */ false);
    auto isSafeOp = [&](IrOp op) -> bool
    {
        return op.kind == IrOpKind::Inst && op.index < numInsts && (facts[op.index] & kValidTValue) != 0;
    };
#else
    std::bitset<256> capturedRegs = function.cfg.captured.regs;
    for (uint32_t blockIndex : sortedBlocks)
    {
        const IrBlock& block = function.blocks[blockIndex];
        if (block.kind == IrBlockKind::Dead)
            continue;
        for (uint32_t index = block.start; index <= block.finish; ++index)
        {
            IrInst& ci = function.instructions[index];
            if (ci.cmd == IrCmd::CAPTURE && OP_A(ci).kind == IrOpKind::VmReg && function.uintOp(OP_B(ci)) == 1)
                capturedRegs.set(vmRegOp(OP_A(ci)));
        }
    }
    std::vector<uint8_t> safeTValue(numInsts, 0);
    auto isSafeOp = [&](IrOp op) -> bool
    {
        return op.kind == IrOpKind::Inst && op.index < numInsts && safeTValue[op.index] != 0;
    };
#endif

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
                if (!isSafeOp(OP_B(inst)))
                    return false;
#if LUA_VECTOR_DOUBLE == 1
                if (inst.doubleVecHint == DoubleVecHint::NonVector)
                {
                    IrInst& src = function.instOp(OP_B(inst));
                    if (src.cmd == IrCmd::LOAD_TVALUE)
                    {
                        if (OP_A(src).kind == IrOpKind::VmConst && function.proto && ttisvector(&function.proto->k[vmConstOp(OP_A(src))]))
                            return false;
                        uint8_t ctag = 0;
                        if (HAS_OP_C(src) && getConstTag(function, OP_C(src), ctag) && ctag == LUA_TVECTOR)
                            return false;
                    }
                }
                if (OP_A(inst).kind == IrOpKind::Inst)
                {
                    if (inst.doubleVecHint != DoubleVecHint::NonVector)
                    {
                        if (!HAS_OP_D(inst) || OP_D(inst).kind != IrOpKind::Inst || OP_D(inst).index >= numInsts)
                            return false;
                        if (getCmdValueKind(function.instructions[OP_D(inst).index].cmd) != IrValueKind::Pointer)
                            return false;
                        if (!HAS_OP_E(inst) || OP_E(inst).kind != IrOpKind::Constant)
                            return false;
                        const IrConst& kc = function.constOp(OP_E(inst));
                        if (kc.kind != IrConstKind::Int || kc.valueInt < int(StoreOwnerKind::Table) || kc.valueInt > int(StoreOwnerKind::Object))
                            return false;
                        if (HAS_OP_F(inst))
                            return false;
                    }
                }
                if (block.kind == IrBlockKind::ExitSync && inst.doubleVecHint != DoubleVecHint::NonVector)
                {
                    if (const uint32_t* guardIdxPtr = function.blockToVmExitMap.find(blockIndex))
                    {
                        uint32_t guardIdx = *guardIdxPtr;
                        uint32_t srcIdx = OP_B(inst).index;
                        PendingVecSrc src = classifyPendingVecSrc(function, OP_B(inst));
                        if (src.hasDependency())
                        {
                            if (srcIdx >= guardIdx || guardIdx >= numInsts)
                                return false;
                        }
                        if (srcIdx < guardIdx && guardIdx < numInsts && src.hasDependency())
                        {
                            {
                                uint32_t startIdx = srcIdx;
                                if (OP_A(inst).kind == IrOpKind::VmReg)
                                {
                                    if (const VmExitSyncInfo* syncInfo = function.vmExitInfo.find(guardIdx))
                                    {
                                        uint8_t dstReg = vmRegOp(OP_A(inst));
                                        for (const VmExitStoreInfo& regStore : syncInfo->regStores)
                                        {
                                            if (regStore.reg != dstReg)
                                                continue;
                                            for (const VmExitStoreRecord& record : regStore.stores)
                                            {
                                                if (record.backup.cmd == IrCmd::STORE_TVALUE && record.backup.ops.size() >= 2 &&
                                                    record.backup.ops[0] == OP_A(inst) && record.backup.ops[1] == OP_B(inst) &&
                                                    record.instIdx > srcIdx && record.instIdx < guardIdx)
                                                {
                                                    startIdx = record.instIdx;
                                                    break;
                                                }
                                            }
                                            break;
                                        }
                                    }
                                }

                                // Locate the block containing guardIdx so we do not scan across unrelated outlined fallback blocks
                                uint32_t guardBlockIdx = kInvalidInstIdx;
                                uint32_t startBlockIdx = kInvalidInstIdx;
                                for (uint32_t bIdx : sortedBlocks)
                                {
                                    const IrBlock& b = function.blocks[bIdx];
                                    if (b.kind != IrBlockKind::Dead && guardIdx >= b.start && guardIdx <= b.finish)
                                        guardBlockIdx = bIdx;
                                    if (b.kind != IrBlockKind::Dead && startIdx >= b.start && startIdx <= b.finish)
                                        startBlockIdx = bIdx;
                                }
                                if (guardBlockIdx == kInvalidInstIdx || startBlockIdx == kInvalidInstIdx)
                                    return false;

                                std::vector<uint32_t> chain;
                                chain.push_back(guardBlockIdx);
                                uint32_t cur = guardBlockIdx;
                                while (cur != startBlockIdx)
                                {
                                    if (function.blocks[cur].useCount != 1 || chain.size() >= function.blocks.size())
                                        return false;
                                    uint32_t predIdx = kInvalidInstIdx;
                                    for (uint32_t candIdx : sortedBlocks)
                                    {
                                        const IrBlock& cb = function.blocks[candIdx];
                                        if (cb.kind != IrBlockKind::Dead && cb.kind != IrBlockKind::ExitSync && cb.expectedNextBlock == cur)
                                        {
                                            const IrInst& term = function.instructions[cb.finish];
                                            if (term.cmd == IrCmd::JUMP && !term.ops.empty() && term.ops[0].kind == IrOpKind::Block &&
                                                term.ops[0].index == cur)
                                            {
                                                predIdx = candIdx;
                                                break;
                                            }
                                        }
                                    }
                                    if (predIdx == kInvalidInstIdx)
                                        return false;
                                    chain.push_back(predIdx);
                                    cur = predIdx;
                                }

                                // Scan instructions strictly between startIdx and guardIdx across the unique chain for aliasing mutations
                                for (size_t ci = chain.size(); ci > 0; --ci)
                                {
                                    uint32_t bIdx = chain[ci - 1];
                                    const IrBlock& cb = function.blocks[bIdx];
                                    uint32_t scanStart = (bIdx == startBlockIdx) ? (startIdx + 1) : cb.start;
                                    uint32_t scanEnd = (bIdx == guardBlockIdx) ? guardIdx : (cb.finish + 1);

                                    for (uint32_t mid = scanStart; mid < scanEnd; ++mid)
                                    {
                                        IrInst& m = function.instructions[mid];
                                        if (isPseudo(m.cmd))
                                            continue;
                                        if ((src.heap && isHeapMutatingCmd(m)) || isCallOrRegClobber(m.cmd))
                                            return false;
                                        if (isPendingVecSrcWritten(function, m, src, capturedRegs))
                                            return false;
                                    }
                                }
                            }
                        }
                    }
                }
#endif
                break;
            case IrCmd::SET_UPVALUE:
                if (!isSafeOp(OP_B(inst)))
                    return false;
#if LUA_VECTOR_DOUBLE == 1
                if (inst.doubleVecHint == DoubleVecHint::NonVector)
                {
                    IrInst& src = function.instOp(OP_B(inst));
                    if (src.cmd == IrCmd::LOAD_TVALUE)
                    {
                        if (OP_A(src).kind == IrOpKind::VmConst && function.proto && ttisvector(&function.proto->k[vmConstOp(OP_A(src))]))
                            return false;
                        uint8_t ctag = 0;
                        if (HAS_OP_C(src) && getConstTag(function, OP_C(src), ctag) && ctag == LUA_TVECTOR)
                            return false;
                    }
                }
#endif
                break;
            case IrCmd::CHECK_TRUTHY:
            case IrCmd::NOT_ANY:
            {
                uint8_t tag = 0;
                if (getConstTag(function, OP_A(inst), tag) && tag == LUA_TBOOLEAN && OP_B(inst).kind == IrOpKind::Undef)
                    return false;
                break;
            }
#if LUA_VECTOR_DOUBLE == 1
            case IrCmd::BARRIER_OBJ:
            case IrCmd::BARRIER_TABLE_FORWARD:
                if (OP_B(inst).kind == IrOpKind::Inst && !isSafeOp(OP_B(inst)))
                    return false;
                break;
#endif
#if LUA_VECTOR_DOUBLE == 1
            case IrCmd::LOAD_DOUBLE:
            case IrCmd::LOAD_INT:
                if (OP_A(inst).kind == IrOpKind::Inst &&
                    (OP_A(inst).index >= numInsts || getCmdValueKind(function.instructions[OP_A(inst).index].cmd) != IrValueKind::Tvalue))
                    return false;
                break;
            case IrCmd::LOAD_TAG:
            case IrCmd::LOAD_POINTER:
                if (OP_A(inst).kind == IrOpKind::Inst)
                {
                    if (OP_A(inst).index >= numInsts)
                        return false;
                    IrValueKind vk = getCmdValueKind(function.instructions[OP_A(inst).index].cmd);
                    if (vk != IrValueKind::Pointer && vk != IrValueKind::Tvalue)
                        return false;
                }
                break;
#endif
            case IrCmd::STORE_TAG:
            case IrCmd::STORE_SPLIT_TVALUE:
            {
                uint8_t tag = 0;
                if (!getConstTag(function, OP_B(inst), tag))
                    return false;
                if (inst.cmd == IrCmd::STORE_TAG && tag == LUA_TBOOLEAN)
                    return false;
                if (tag == LUA_TOBJECT)
                    return false;
                // Under immutable userdata tags, every userdata write must be fused into STORE_SPLIT_TVALUE by optimizeFastUdataOps.
                if (inst.cmd == IrCmd::STORE_TAG && function.envInfo.hasImmutableUdata && tag == LUA_TUSERDATA)
                    return false;
                if (LUA_VECTOR_DOUBLE == 1 && tag == LUA_TVECTOR)
                    return false;
                if (inst.cmd == IrCmd::STORE_SPLIT_TVALUE && LUA_VECTOR_DOUBLE == 0 && tag == LUA_TVECTOR)
                    return false;
                if (inst.cmd == IrCmd::STORE_SPLIT_TVALUE && function.envInfo.hasImmutableUdata && tag == LUA_TUSERDATA &&
                    (OP_C(inst).kind != IrOpKind::Inst || OP_C(inst).index >= numInsts))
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
                // Inline float STORE_VECTOR is invalid when LUA_TVECTOR is owner-local double
                return false;
#endif
            case IrCmd::CALL_ATOMIC_NOGC_VEC:
#if LUA_VECTOR_DOUBLE == 1
                return false;
#else
                break;
#endif
            case IrCmd::GET_DENSE_VEC:
            case IrCmd::SET_DENSE_VEC:
            case IrCmd::JUMP_IF_DENSE_VEC:
#if LUA_VECTOR_DOUBLE == 0
                return false;
#else
                break;
#endif
            case IrCmd::STORE_DOUBLE_VEC:
#if LUA_VECTOR_DOUBLE == 1
            {
                if (inst.ops.size() < 5 || OP_A(inst).kind != IrOpKind::VmReg)
                    return false;
                for (int k = 1; k <= 4; ++k)
                {
                    IrOp op = getOp(inst, k);
                    if (op.kind == IrOpKind::Constant)
                    {
                        if (function.constOp(op).kind != IrConstKind::Double)
                            return false;
                    }
                    else if (op.kind == IrOpKind::Inst)
                    {
                        if (op.index >= numInsts || getCmdValueKind(function.instructions[op.index].cmd) != IrValueKind::Double)
                            return false;
                    }
                    else
                    {
                        return false;
                    }
                }
                if (block.kind == IrBlockKind::ExitSync && inst.doubleVecHint == DoubleVecHint::Vector)
                    return false;
                break;
            }
#else
                return false;
#endif
            case IrCmd::NEW_USERDATA:
            {
                if (OP_A(inst).kind != IrOpKind::Constant || OP_B(inst).kind != IrOpKind::Constant)
                    return false;
                const IrConst& sz = function.constOp(OP_A(inst));
                const IrConst& tag = function.constOp(OP_B(inst));
                if (sz.kind != IrConstKind::Int || sz.valueInt < 0 || tag.kind != IrConstKind::Int || unsigned(tag.valueInt) >= LUA_UTAG_LIMIT)
                    return false;
                break;
            }
            case IrCmd::CHECK_FAST_UDATA_TAG:
            {
                if (OP_A(inst).kind != IrOpKind::VmReg || OP_B(inst).kind != IrOpKind::Constant)
                    return false;
                const IrConst& c = function.constOp(OP_B(inst));
                if (c.kind != IrConstKind::Int || !function.envInfo.hasFastUdataSlot(c.valueInt))
                    return false;
                break;
            }
            case IrCmd::LOAD_INLINE_INT:
            {
                if (OP_A(inst).kind != IrOpKind::VmReg || OP_B(inst).kind != IrOpKind::Constant || OP_C(inst).kind != IrOpKind::Constant)
                    return false;
                const IrConst& off = function.constOp(OP_B(inst));
                const IrConst& wid = function.constOp(OP_C(inst));
                if (off.kind != IrConstKind::Int || wid.kind != IrConstKind::Int)
                    return false;
                int w = wid.valueInt;
                int o = off.valueInt;
                if ((w != 1 && w != 2 && w != 4) || o < 0 || o + w > 12 || (o % w) != 0)
                    return false;
                break;
            }
            case IrCmd::CHECK_FAST_LUD_TAG:
            {
                if (OP_A(inst).kind != IrOpKind::VmReg || OP_B(inst).kind != IrOpKind::Constant)
                    return false;
                const IrConst& c = function.constOp(OP_B(inst));
                if (c.kind != IrConstKind::Int || unsigned(c.valueInt) >= LUA_LUTAG_FAST_LIMIT)
                    return false;
                break;
            }
            case IrCmd::CHECK_FATHANDLE_KIND:
            {
                if (OP_A(inst).kind != IrOpKind::VmReg || OP_B(inst).kind != IrOpKind::Constant)
                    return false;
                const IrConst& c = function.constOp(OP_B(inst));
                if (c.kind != IrConstKind::Int || unsigned(c.valueInt) >= LUA_FATHANDLE_KIND_LIMIT)
                    return false;
                break;
            }
            case IrCmd::GET_OBJECT_MEMBER_ADDR:
            {
                if (OP_A(inst).kind != IrOpKind::Inst || OP_B(inst).kind != IrOpKind::Constant)
                    return false;
                const IrConst& c = function.constOp(OP_B(inst));
                if (c.kind != IrConstKind::Int || c.valueInt < 0)
                    return false;
                if (HAS_OP_C(inst) && OP_C(inst).kind != IrOpKind::Inst)
                    return false;
                break;
            }
            case IrCmd::GET_CLASS_PRIVATE_STATIC_ADDR:
            {
                if (OP_A(inst).kind != IrOpKind::Inst || OP_B(inst).kind != IrOpKind::Constant)
                    return false;
                const IrConst& c = function.constOp(OP_B(inst));
                if (c.kind != IrConstKind::Int || c.valueInt < 0)
                    return false;
                break;
            }
            case IrCmd::LOAD_UPVAL_CLASS:
            {
                if (OP_A(inst).kind != IrOpKind::VmUpvalue)
                    return false;
                if (OP_B(inst).kind != IrOpKind::Block && OP_B(inst).kind != IrOpKind::VmExit && OP_B(inst).kind != IrOpKind::Undef)
                    return false;
                break;
            }
            case IrCmd::CHECK_FAST_OBJECT_SLOT:
            {
                if (OP_A(inst).kind != IrOpKind::VmReg || OP_B(inst).kind != IrOpKind::Constant)
                    return false;
                const IrConst& c = function.constOp(OP_B(inst));
                if (c.kind != IrConstKind::Int || unsigned(c.valueInt) >= LUA_OBJECT_FAST_SLOTS)
                    return false;
                break;
            }
            case IrCmd::CHECK_OBJECT_CLASS:
            {
                if (OP_A(inst).kind != IrOpKind::VmReg || OP_B(inst).kind != IrOpKind::Inst)
                    return false;
                if (OP_C(inst).kind != IrOpKind::Block && OP_C(inst).kind != IrOpKind::VmExit && OP_C(inst).kind != IrOpKind::Undef)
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
