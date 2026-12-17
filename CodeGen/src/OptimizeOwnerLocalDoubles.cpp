// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#include "CodeGenLower.h"

#include "Luau/DenseHash.h"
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

#if LUA_VECTOR_DOUBLE == 1
bool isCallOrRegClobber(IrCmd cmd)
{
    switch (cmd)
    {
    case IrCmd::CALL:
    case IrCmd::FASTCALL:
    case IrCmd::INVOKE_FASTCALL:
    case IrCmd::INVOKE_FASTPCALL:
    case IrCmd::INVOKE_NAMECALL:
    case IrCmd::CALL_ATOMIC_GC:
    case IrCmd::CALL_ATOMIC_GC_GATED:
    case IrCmd::CMP_ANY:
    case IrCmd::DO_ARITH:
    case IrCmd::DO_LEN:
    case IrCmd::CONSTRUCT:
    case IrCmd::GET_TABLE:
    case IrCmd::SET_TABLE:
    case IrCmd::GET_CACHED_IMPORT:
    case IrCmd::CONCAT:
    case IrCmd::INTERRUPT:
    case IrCmd::CHECK_GC:
    case IrCmd::SETLIST:
    case IrCmd::FORGLOOP:
    case IrCmd::FORGLOOP_FALLBACK:
    case IrCmd::FORGPREP_XNEXT_FALLBACK:
    case IrCmd::FALLBACK_GETGLOBAL:
    case IrCmd::FALLBACK_SETGLOBAL:
    case IrCmd::FALLBACK_GETTABLEKS:
    case IrCmd::FALLBACK_SETTABLEKS:
    case IrCmd::FALLBACK_NAMECALL:
    case IrCmd::FALLBACK_PREPVARARGS:
    case IrCmd::FALLBACK_GETVARARGS:
    case IrCmd::FALLBACK_DUPCLOSURE:
    case IrCmd::FALLBACK_FORGPREP:
    case IrCmd::FALLBACK_NEWCLASS:
    case IrCmd::FALLBACK_NEWCLASSMEMBER:
    case IrCmd::FALLBACK_GETPRIVATEFIELD:
    case IrCmd::FALLBACK_SETPRIVATEFIELD:
        return true;
    default:
        return false;
    }
}

bool isHeapMutatingCmd(IrCmd cmd, const IrInst& inst)
{
    switch (cmd)
    {
    case IrCmd::STORE_TAG:
    case IrCmd::STORE_EXTRA:
    case IrCmd::STORE_POINTER:
    case IrCmd::STORE_DOUBLE:
    case IrCmd::STORE_INT:
    case IrCmd::STORE_VECTOR:
    case IrCmd::STORE_TVALUE:
    case IrCmd::STORE_SPLIT_TVALUE:
        return inst.ops.empty() || inst.ops[0].kind != IrOpKind::VmReg;
    case IrCmd::SET_UPVALUE:
    case IrCmd::TABLE_SETNUM:
    case IrCmd::SET_DENSE_VEC:
        return true;
    default:
        return isCallOrRegClobber(cmd);
    }
}

namespace
{
bool isImmediateSafeVecUse(const IrInst& m, uint32_t opIdx)
{
    switch (m.cmd)
    {
    case IrCmd::STORE_TVALUE:
    case IrCmd::SET_UPVALUE:
    case IrCmd::BARRIER_TABLE_FORWARD:
    case IrCmd::BARRIER_OBJ:
        return opIdx == 1;
    case IrCmd::LOAD_TAG:
    case IrCmd::LOAD_DOUBLE:
    case IrCmd::LOAD_INT:
        return opIdx == 0;
    default:
        return false;
    }
}

void addPendingVecSrcReg(PendingVecSrc& result, int reg)
{
    if (result.anyReg)
        return;
    if (reg == result.reg1 || reg == result.reg2)
        return;
    if (result.reg1 < 0)
        result.reg1 = reg;
    else if (result.reg2 < 0)
        result.reg2 = reg;
    else
    {
        result.anyReg = true;
        result.reg1 = -1;
        result.reg2 = -1;
    }
}

void visitPendingVecSrc(const IrFunction& function, IrOp cur, int depth, PendingVecSrc& result)
{
    if (depth >= 16 || cur.kind != IrOpKind::Inst || cur.index >= function.instructions.size())
    {
        result.anyReg = true;
        result.heap = true;
        return;
    }

    const IrInst& inst = function.instructions[cur.index];
    auto opAt = [&](size_t idx) -> IrOp
    {
        return idx < inst.ops.size() ? inst.ops[idx] : IrOp{};
    };
    switch (inst.cmd)
    {
    case IrCmd::SUBSTITUTE:
        visitPendingVecSrc(function, opAt(0), depth + 1, result);
        break;
    case IrCmd::LOAD_TVALUE:
        if (opAt(0).kind == IrOpKind::VmConst)
        {
            // Proto constants and Proto::klanes are immutable
        }
        else if (opAt(0).kind == IrOpKind::VmReg)
        {
            addPendingVecSrcReg(result, vmRegOp(opAt(0)));
        }
        else
        {
            result.heap = true;
        }
        break;
    case IrCmd::GET_UPVALUE:
        result.heap = true;
        break;
    case IrCmd::SELECT_IF_TRUTHY:
        visitPendingVecSrc(function, opAt(1), depth + 1, result);
        visitPendingVecSrc(function, opAt(2), depth + 1, result);
        break;
    default:
        result.anyReg = true;
        result.heap = true;
        break;
    }
}

struct PendingVecRegWriteVisitor
{
    const PendingVecSrc& src;
    const std::bitset<256>& capturedRegs;
    bool written = false;

    bool matches(int r) const
    {
        return src.anyReg || r == src.reg1 || r == src.reg2 || (src.heap && r >= 0 && r < 256 && capturedRegs.test(r));
    }

    void use(IrOp, int = 0) {}
    void maybeUse(IrOp) {}
    void useRange(int, int) {}
    void useVarargs(int) {}
    void capture(int) {}

    void def(IrOp op, int offset = 0)
    {
        if (matches(vmRegOp(op) + offset))
            written = true;
    }

    void maybeDef(IrOp op)
    {
        if (op.kind == IrOpKind::VmReg && matches(vmRegOp(op)))
            written = true;
    }

    void defRange(int start, int count)
    {
        if (src.anyReg && count != 0)
        {
            written = true;
            return;
        }

        int end = count < 0 ? 256 : std::min(256, start + count);
        for (int w = std::max(0, start); w < end; ++w)
        {
            if (matches(w))
            {
                written = true;
                return;
            }
        }
    }
};
} // namespace

PendingVecSrc classifyPendingVecSrc(const IrFunction& function, IrOp op)
{
    PendingVecSrc result;
    visitPendingVecSrc(function, op, 0, result);
    if (result.anyReg)
    {
        result.reg1 = -1;
        result.reg2 = -1;
    }
    return result;
}

bool isPendingVecSrcWritten(IrFunction& function, IrInst& inst, const PendingVecSrc& src, const std::bitset<256>& capturedRegs)
{
    PendingVecRegWriteVisitor check{src, capturedRegs};
    visitVmRegDefsUses(check, function, inst);
    return check.written;
}

namespace
{
// 2-bit lattice for owner-local double-vector knowledge:
//   0 = Uninit (bottom, not yet reached)
//   1 = NonVector (proven != LUA_TVECTOR)
//   2 = Vector (proven == LUA_TVECTOR)
//   3 = Unknown (top, may be either)
constexpr uint8_t kHintUninit = 0;
constexpr uint8_t kHintNonVec = 1;
constexpr uint8_t kHintVec = 2;
constexpr uint8_t kHintUnknown = 3;

inline uint8_t meetHint(uint8_t a, uint8_t b)
{
    return a | b;
}

inline DoubleVecHint latticeToHint(uint8_t h)
{
    if (h == kHintNonVec)
        return DoubleVecHint::NonVector;
    if (h == kHintVec)
        return DoubleVecHint::Vector;
    return DoubleVecHint::Unknown;
}

struct OwnerRegDefResetVisitor
{
    uint8_t* regState;
    uint32_t* regVersion;
    int regCount;

    void use(IrOp, int = 0) {}
    void maybeUse(IrOp) {}
    void useRange(int, int) {}
    void useVarargs(int) {}
    void capture(int) {}

    void def(IrOp op, int offset = 0)
    {
        int r = vmRegOp(op) + offset;
        if (r >= 0 && r < regCount)
        {
            regState[r] = kHintUnknown;
            regVersion[r]++;
        }
    }

    void maybeDef(IrOp op)
    {
        if (op.kind == IrOpKind::VmReg)
            def(op);
    }

    void defRange(int start, int count)
    {
        int end = count < 0 ? regCount : std::min(regCount, start + count);
        for (int r = std::max(0, start); r < end; ++r)
        {
            regState[r] = kHintUnknown;
            regVersion[r]++;
        }
    }
};

struct LastStoreClearVisitor
{
    uint32_t* lastVal;
    bool* lastNonVec;
    int* lastSrcReg;
    int* lastSrcReg2;
    bool* lastSrcAnyReg;
    bool* lastSrcHeap;
    uint32_t* lastBarrier;
    const std::bitset<256>& capturedRegs;
    int regCount;

    void clear(int r)
    {
        if (r >= 0 && r < regCount)
        {
            lastVal[r] = kInvalidInstIdx;
            lastNonVec[r] = false;
            lastSrcReg[r] = -1;
            lastSrcReg2[r] = -1;
            lastSrcAnyReg[r] = false;
            lastSrcHeap[r] = false;
            lastBarrier[r] = kInvalidInstIdx;
        }
        bool isCaptured = r >= 0 && r < 256 && capturedRegs.test(r);
        for (int k = 0; k < regCount; ++k)
        {
            if (lastSrcAnyReg[k] || lastSrcReg[k] == r || lastSrcReg2[k] == r || (isCaptured && lastSrcHeap[k]))
            {
                lastVal[k] = kInvalidInstIdx;
                lastNonVec[k] = false;
                lastSrcReg[k] = -1;
                lastSrcReg2[k] = -1;
                lastSrcAnyReg[k] = false;
                lastSrcHeap[k] = false;
            }
        }
    }

    void use(IrOp, int = 0) {}
    void maybeUse(IrOp) {}
    void useRange(int, int) {}
    void useVarargs(int) {}
    void capture(int) {}

    void def(IrOp op, int offset = 0)
    {
        clear(vmRegOp(op) + offset);
    }

    void maybeDef(IrOp op)
    {
        if (op.kind == IrOpKind::VmReg)
            def(op);
    }

    void defRange(int start, int count)
    {
        int end = count < 0 ? regCount : std::min(regCount, start + count);
        for (int r = std::max(0, start); r < end; ++r)
            clear(r);
    }
};
} // namespace

void optimizeOwnerLocalDoubles(IrFunction& function)
{
    const size_t numInsts = function.instructions.size();
    const size_t numBlocks = function.blocks.size();
    if (numBlocks == 0 || numInsts == 0)
        return;

    std::vector<uint32_t> sortedBlocks = getSortedBlockOrder(function);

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
            if (inst.cmd == IrCmd::CAPTURE && OP_A(inst).kind == IrOpKind::VmReg && function.uintOp(OP_B(inst)) == 1)
                capturedRegs.set(vmRegOp(OP_A(inst)));
            if (!function.proto)
            {
                for (const IrOp& op : inst.ops)
                {
                    if (op.kind == IrOpKind::VmReg)
                        regCount = std::max(regCount, vmRegOp(op) + 1);
                }
            }
        }
    }

    if (regCount > 256)
        regCount = 256;

    std::vector<uint8_t> blockIn(numBlocks * size_t(regCount), kHintUninit);
    std::vector<uint8_t> blockReachable(numBlocks, 0);
    std::vector<uint8_t> instHint(numInsts, kHintUnknown);
    std::vector<int> loadTagReg(numInsts, -1);

    // Entry block starts with all registers Unknown
    uint32_t entryBlock = function.entryBlock;
    if (entryBlock < numBlocks && function.blocks[entryBlock].kind != IrBlockKind::Dead)
    {
        blockReachable[entryBlock] = 1;
        uint8_t* entryIn = blockIn.data() + size_t(entryBlock) * size_t(regCount);
        for (int r = 0; r < regCount; ++r)
            entryIn[r] = kHintUnknown;
    }

    auto mergeEdge = [&](uint32_t targetBlock, const uint8_t* state) -> bool
    {
        if (targetBlock >= numBlocks || function.blocks[targetBlock].kind == IrBlockKind::Dead)
            return false;
        bool changed = false;
        if (!blockReachable[targetBlock])
        {
            blockReachable[targetBlock] = 1;
            changed = true;
        }
        uint8_t* dst = blockIn.data() + size_t(targetBlock) * size_t(regCount);
        for (int r = 0; r < regCount; ++r)
        {
            uint8_t merged = meetHint(dst[r], state[r]);
            if (merged != dst[r])
            {
                dst[r] = merged;
                changed = true;
            }
        }
        return changed;
    };

    auto getOpHint = [&](IrOp op) -> uint8_t
    {
        if (op.kind == IrOpKind::Inst && op.index < numInsts)
            return instHint[op.index];
        return kHintUnknown;
    };

    std::array<uint8_t, 256> regState;
    std::array<uint32_t, 256> regVersion;

    auto runDataflowPass = [&](bool updateEdges, bool annotate) -> bool
    {
        bool changed = false;
        std::vector<uint32_t> loadTagVersion(numInsts, 0);
        std::vector<uint32_t> loadTagBlock(numInsts, kInvalidInstIdx);

        for (uint32_t blockIndex : sortedBlocks)
        {
            const IrBlock& block = function.blocks[blockIndex];
            if (block.kind == IrBlockKind::Dead)
                continue;
            if (!blockReachable[blockIndex])
                continue;

            const uint8_t* inPtr = blockIn.data() + size_t(blockIndex) * size_t(regCount);
            for (int r = 0; r < regCount; ++r)
            {
                regState[r] = (inPtr[r] == kHintUninit || capturedRegs.test(r)) ? kHintUnknown : inPtr[r];
                regVersion[r] = 1;
            }

            auto setRegHint = [&](int r, uint8_t h)
            {
                if (r >= 0 && r < regCount)
                {
                    regState[r] = capturedRegs.test(r) ? kHintUnknown : h;
                    regVersion[r]++;
                }
            };

            auto pushTargetEdge = [&](IrOp target, int overrideReg, uint8_t overrideHint)
            {
                if (!updateEdges || target.kind != IrOpKind::Block)
                    return;
                if (overrideReg >= 0 && overrideReg < regCount && !capturedRegs.test(overrideReg))
                {
                    uint8_t saved = regState[overrideReg];
                    regState[overrideReg] = overrideHint;
                    changed |= mergeEdge(target.index, regState.data());
                    regState[overrideReg] = saved;
                }
                else
                {
                    changed |= mergeEdge(target.index, regState.data());
                }
            };

            for (uint32_t index = block.start; index <= block.finish; ++index)
            {
                IrInst& inst = function.instructions[index];

                if (inst.cmd == IrCmd::SUBSTITUTE)
                {
                    instHint[index] = getOpHint(OP_A(inst));
                    continue;
                }
                if (isPseudo(inst.cmd))
                    continue;

                switch (inst.cmd)
                {
                case IrCmd::LOAD_TAG:
                    if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        int r = vmRegOp(OP_A(inst));
                        loadTagReg[index] = r;
                        loadTagVersion[index] = (r >= 0 && r < regCount) ? regVersion[r] : 0;
                        loadTagBlock[index] = blockIndex;
                    }
                    else
                    {
                        loadTagReg[index] = -1;
                        loadTagBlock[index] = kInvalidInstIdx;
                    }
                    break;
                case IrCmd::LOAD_TVALUE:
                {
                    uint8_t h = kHintUnknown;
                    if (OP_A(inst).kind == IrOpKind::VmConst && function.proto)
                    {
                        const TValue* tv = &function.proto->k[vmConstOp(OP_A(inst))];
                        h = ttisvector(tv) ? kHintVec : kHintNonVec;
                    }
                    else if (HAS_OP_C(inst))
                    {
                        uint8_t tag = 0;
                        if (getConstTag(function, OP_C(inst), tag))
                            h = (tag == LUA_TVECTOR) ? kHintVec : kHintNonVec;
                    }
                    else if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        int r = vmRegOp(OP_A(inst));
                        if (r >= 0 && r < regCount)
                            h = regState[r];
                    }
                    instHint[index] = h;
                    break;
                }
                case IrCmd::GET_UPVALUE:
                    instHint[index] = kHintUnknown;
                    break;
                case IrCmd::SELECT_IF_TRUTHY:
                {
                    uint8_t hb = getOpHint(OP_B(inst));
                    uint8_t hc = getOpHint(OP_C(inst));
                    instHint[index] = meetHint(hb, hc);
                    break;
                }
                case IrCmd::STORE_TAG:
                    if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        uint8_t tag = 0;
                        if (getConstTag(function, OP_B(inst), tag))
                            setRegHint(vmRegOp(OP_A(inst)), tag == LUA_TVECTOR ? kHintVec : kHintNonVec);
                        else
                            setRegHint(vmRegOp(OP_A(inst)), kHintUnknown);
                    }
                    break;
                case IrCmd::STORE_SPLIT_TVALUE:
                    if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        uint8_t tag = 0;
                        if (getConstTag(function, OP_B(inst), tag))
                            setRegHint(vmRegOp(OP_A(inst)), tag == LUA_TVECTOR ? kHintVec : kHintNonVec);
                        else
                            setRegHint(vmRegOp(OP_A(inst)), kHintUnknown);
                    }
                    break;
                case IrCmd::STORE_DOUBLE:
                case IrCmd::STORE_INT:
                    if (OP_A(inst).kind == IrOpKind::VmReg)
                        setRegHint(vmRegOp(OP_A(inst)), kHintNonVec);
                    break;
                case IrCmd::STORE_POINTER:
                    if (OP_A(inst).kind == IrOpKind::VmReg)
                        setRegHint(vmRegOp(OP_A(inst)), kHintUnknown);
                    break;
                case IrCmd::STORE_DOUBLE_VEC:
                    if (OP_A(inst).kind == IrOpKind::VmReg)
                        setRegHint(vmRegOp(OP_A(inst)), kHintVec);
                    break;
                case IrCmd::STORE_EXTRA:
                    break;
                case IrCmd::STORE_TVALUE:
                {
                    uint8_t h = getOpHint(OP_B(inst));
                    if (annotate && h != kHintUnknown && h != kHintUninit)
                    {
                        DoubleVecHint dh = latticeToHint(h);
                        if (inst.doubleVecHint == DoubleVecHint::Unknown)
                            inst.doubleVecHint = dh;
                        if (inst.doubleVecHint == DoubleVecHint::NonVector && OP_A(inst).kind == IrOpKind::Inst && inst.ops.size() > 3)
                        {
                            for (size_t k = 3; k < inst.ops.size(); ++k)
                                removeUse(function, inst.ops[k]);
                            inst.ops.resize(3);
                        }
                    }
                    if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        uint8_t storeH = (inst.doubleVecHint == DoubleVecHint::NonVector) ? kHintNonVec
                                         : (inst.doubleVecHint == DoubleVecHint::Vector)  ? kHintVec
                                                                                          : h;
                        setRegHint(vmRegOp(OP_A(inst)), storeH);
                    }
                    break;
                }
                case IrCmd::SET_UPVALUE:
                {
                    uint8_t h = getOpHint(OP_B(inst));
                    if (annotate && h != kHintUnknown && h != kHintUninit && inst.doubleVecHint == DoubleVecHint::Unknown)
                        inst.doubleVecHint = latticeToHint(h);
                    break;
                }
                case IrCmd::RETURN:
                {
                    if (annotate && inst.doubleVecHint == DoubleVecHint::Unknown && OP_A(inst).kind == IrOpKind::VmReg &&
                        OP_B(inst).kind == IrOpKind::Constant)
                    {
                        int ra = vmRegOp(OP_A(inst));
                        int count = function.intOp(OP_B(inst));
                        if (count > 0 && ra >= 0 && ra + count <= regCount)
                        {
                            bool allNonVec = true;
                            for (int r = 0; r < count; ++r)
                            {
                                if (regState[ra + r] != kHintNonVec)
                                {
                                    allNonVec = false;
                                    break;
                                }
                            }
                            if (allNonVec)
                                inst.doubleVecHint = DoubleVecHint::NonVector;
                        }
                    }
                    break;
                }
                case IrCmd::CHECK_TAG:
                {
                    uint8_t tag = 0;
                    int checkedReg = -1;
                    if (getConstTag(function, OP_B(inst), tag))
                    {
                        if (OP_A(inst).kind == IrOpKind::VmReg)
                            checkedReg = vmRegOp(OP_A(inst));
                        else if (OP_A(inst).kind == IrOpKind::Inst && OP_A(inst).index < numInsts)
                        {
                            int r = loadTagReg[OP_A(inst).index];
                            if (r >= 0 && r < regCount && loadTagBlock[OP_A(inst).index] == blockIndex &&
                                loadTagVersion[OP_A(inst).index] == regVersion[r])
                                checkedReg = r;
                        }
                    }
                    // On failure edge, if we checked == LUA_TVECTOR then failure implies NonVector
                    pushTargetEdge(OP_C(inst), (tag == LUA_TVECTOR) ? checkedReg : -1, kHintNonVec);
                    if (checkedReg >= 0 && tag != 0xff)
                        setRegHint(checkedReg, tag == LUA_TVECTOR ? kHintVec : kHintNonVec);
                    break;
                }
                case IrCmd::CHECK_FAST_UDATA_TAG:
                case IrCmd::CHECK_FAST_LUD_TAG:
                case IrCmd::CHECK_FATHANDLE_KIND:
                case IrCmd::CHECK_FAST_OBJECT_SLOT:
                case IrCmd::CHECK_OBJECT_CLASS:
                {
                    pushTargetEdge(OP_C(inst), -1, kHintUnknown);
                    if (OP_A(inst).kind == IrOpKind::VmReg)
                        setRegHint(vmRegOp(OP_A(inst)), kHintNonVec);
                    break;
                }
                case IrCmd::JUMP_EQ_LCLOSURE:
                    pushTargetEdge(OP_B(inst), vmRegOp(OP_A(inst)), kHintNonVec);
                    pushTargetEdge(OP_C(inst), -1, kHintUnknown);
                    break;
                case IrCmd::JUMP_IF_TRUTHY:
                    // LUA_TVECTOR is always truthy, so falsy edge guarantees NonVector (nil/false)
                    pushTargetEdge(OP_B(inst), -1, kHintUnknown);
                    pushTargetEdge(OP_C(inst), vmRegOp(OP_A(inst)), kHintNonVec);
                    break;
                case IrCmd::JUMP_IF_FALSY:
                    pushTargetEdge(OP_B(inst), vmRegOp(OP_A(inst)), kHintNonVec);
                    pushTargetEdge(OP_C(inst), -1, kHintUnknown);
                    break;
                case IrCmd::JUMP_EQ_TAG:
                {
                    uint8_t tag = 0;
                    int checkedReg = -1;
                    IrOp nonConstOp;
                    if (getConstTag(function, OP_B(inst), tag))
                        nonConstOp = OP_A(inst);
                    else if (getConstTag(function, OP_A(inst), tag))
                        nonConstOp = OP_B(inst);

                    if (nonConstOp.kind == IrOpKind::VmReg)
                        checkedReg = vmRegOp(nonConstOp);
                    else if (nonConstOp.kind == IrOpKind::Inst && nonConstOp.index < numInsts)
                    {
                        int r = loadTagReg[nonConstOp.index];
                        if (r >= 0 && r < regCount && loadTagBlock[nonConstOp.index] == blockIndex &&
                            loadTagVersion[nonConstOp.index] == regVersion[r])
                            checkedReg = r;
                    }
                    pushTargetEdge(OP_C(inst), checkedReg, tag == LUA_TVECTOR ? kHintVec : kHintNonVec);
                    pushTargetEdge(OP_D(inst), (tag == LUA_TVECTOR) ? checkedReg : -1, kHintNonVec);
                    break;
                }
                case IrCmd::GET_DENSE_VEC:
                    pushTargetEdge(OP_D(inst), -1, kHintUnknown);
                    setRegHint(vmRegOp(OP_C(inst)), kHintVec);
                    break;
                default:
                {
                    OwnerRegDefResetVisitor resetVisitor{regState.data(), regVersion.data(), regCount};
                    visitVmRegDefsUses(resetVisitor, function, inst);
                    invalidateCallClobberedVmRegs(resetVisitor, inst);

                    for (const IrOp& op : inst.ops)
                    {
                        if (op.kind == IrOpKind::Block)
                            pushTargetEdge(op, -1, kHintUnknown);
                    }
                    break;
                }
                }
            }
        }

        return changed;
    };

    bool converged = false;
    for (int iter = 0; iter < 16; ++iter)
    {
        if (!runDataflowPass(/* updateEdges */ true, /* annotate */ false))
        {
            converged = true;
            break;
        }
    }

    if (!converged)
    {
        // Fail closed to intra-block knowledge only
        std::fill(blockIn.begin(), blockIn.end(), kHintUnknown);
        std::fill(blockReachable.begin(), blockReachable.end(), uint8_t(1));
        std::fill(instHint.begin(), instHint.end(), kHintUnknown);
    }

    runDataflowPass(/* updateEdges */ false, /* annotate */ true);

    // Pass 2: intra-chain redirection of LOAD_{TAG,DOUBLE,INT,POINTER,TVALUE} and BARRIER_*
    // from R[a] directly to the SSA TValue stored by a preceding STORE_TVALUE R[a], %val so
    // OptimizeDeadStore can sink or eliminate polymorphic STORE_TVALUE instructions out of hot loops.
    std::array<uint32_t, 256> lastStoreVal;
    std::array<bool, 256> lastStoreNonVec;
    std::array<int, 256> lastStoreSrcReg;
    std::array<int, 256> lastStoreSrcReg2;
    std::array<bool, 256> lastStoreSrcAnyReg;
    std::array<bool, 256> lastStoreSrcHeap;
    std::array<uint32_t, 256> lastStoreForBarrier;
    std::vector<uint8_t> visited(numBlocks, 0);
    bool substituted = false;

    auto unwrapSub = [&](uint32_t idx) -> uint32_t
    {
        while (idx < numInsts && function.instructions[idx].cmd == IrCmd::SUBSTITUTE && OP_A(function.instructions[idx]).kind == IrOpKind::Inst)
            idx = OP_A(function.instructions[idx]).index;
        return idx;
    };

    auto clearAllLastStore = [&]()
    {
        lastStoreVal.fill(kInvalidInstIdx);
        lastStoreNonVec.fill(false);
        lastStoreSrcReg.fill(-1);
        lastStoreSrcReg2.fill(-1);
        lastStoreSrcAnyReg.fill(false);
        lastStoreSrcHeap.fill(false);
        lastStoreForBarrier.fill(kInvalidInstIdx);
    };

    auto clearHeapDependentLastStore = [&](IrCmd cmd)
    {
        bool keepBarrier = false;
        switch (cmd)
        {
        case IrCmd::STORE_TVALUE:
        case IrCmd::STORE_SPLIT_TVALUE:
        case IrCmd::STORE_TAG:
        case IrCmd::STORE_DOUBLE:
        case IrCmd::STORE_INT:
        case IrCmd::STORE_POINTER:
        case IrCmd::STORE_VECTOR:
        case IrCmd::STORE_DOUBLE_VEC:
            keepBarrier = true;
            break;
        default:
            break;
        }
        for (int k = 0; k < regCount; ++k)
        {
            if (lastStoreSrcHeap[k])
            {
                lastStoreVal[k] = kInvalidInstIdx;
                lastStoreNonVec[k] = false;
                lastStoreSrcReg[k] = -1;
                lastStoreSrcReg2[k] = -1;
                lastStoreSrcAnyReg[k] = false;
                lastStoreSrcHeap[k] = false;
            }
        }
        if (!keepBarrier)
            lastStoreForBarrier.fill(kInvalidInstIdx);
    };

    LastStoreClearVisitor clearVisitor{
        lastStoreVal.data(),
        lastStoreNonVec.data(),
        lastStoreSrcReg.data(),
        lastStoreSrcReg2.data(),
        lastStoreSrcAnyReg.data(),
        lastStoreSrcHeap.data(),
        lastStoreForBarrier.data(),
        capturedRegs,
        regCount,
    };

    for (uint32_t startBlockIdx : sortedBlocks)
    {
        if (visited[startBlockIdx])
            continue;
        const IrBlock& startBlock = function.blocks[startBlockIdx];
        if (startBlock.kind == IrBlockKind::Dead || startBlock.kind == IrBlockKind::ExitSync)
            continue;

        clearAllLastStore();

        uint32_t curBlockIdx = startBlockIdx;
        while (curBlockIdx != kInvalidInstIdx)
        {
            visited[curBlockIdx] = 1;
            const IrBlock& block = function.blocks[curBlockIdx];

            for (uint32_t index = block.start; index <= block.finish; ++index)
            {
                IrInst& inst = function.instructions[index];
                if (isPseudo(inst.cmd))
                    continue;

                switch (inst.cmd)
                {
                case IrCmd::STORE_TVALUE:
                    if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        int r = vmRegOp(OP_A(inst));
                        clearVisitor.clear(r);
                        if (r >= 0 && r < regCount && !capturedRegs.test(r) && OP_B(inst).kind == IrOpKind::Inst)
                        {
                            uint32_t valIdx = unwrapSub(OP_B(inst).index);
                            IrInst& src = function.instructions[valIdx];
                            if (getCmdValueKind(src.cmd) == IrValueKind::Tvalue)
                            {
                                lastStoreVal[r] = valIdx;
                                lastStoreForBarrier[r] = valIdx;
                                bool nonVec = inst.doubleVecHint == DoubleVecHint::NonVector;
                                if (src.cmd == IrCmd::LOAD_TVALUE && OP_A(src).kind == IrOpKind::VmConst)
                                {
                                    if (function.proto && !ttisvector(&function.proto->k[vmConstOp(OP_A(src))]))
                                        nonVec = true;
                                }
                                PendingVecSrc srcInfo = nonVec ? PendingVecSrc{} : classifyPendingVecSrc(function, IrOp{IrOpKind::Inst, valIdx});
                                lastStoreNonVec[r] = nonVec;
                                lastStoreSrcReg[r] = srcInfo.reg1;
                                lastStoreSrcReg2[r] = srcInfo.reg2;
                                lastStoreSrcAnyReg[r] = srcInfo.anyReg;
                                lastStoreSrcHeap[r] = srcInfo.heap;
                            }
                        }
                    }
                    else
                    {
                        clearHeapDependentLastStore(inst.cmd);
                    }
                    break;
                case IrCmd::LOAD_TVALUE:
                    if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        int r = vmRegOp(OP_A(inst));
                        if (r >= 0 && r < regCount && lastStoreVal[r] != kInvalidInstIdx)
                        {
                            PendingVecSrc srcInfo{lastStoreSrcReg[r], lastStoreSrcReg2[r], lastStoreSrcAnyReg[r], lastStoreSrcHeap[r]};
                            if (lastStoreNonVec[r] || !srcInfo.hasDependency())
                            {
                                uint32_t targetIdx = unwrapSub(lastStoreVal[r]);
                                if (function.instructions[targetIdx].cmd == IrCmd::SUBSTITUTE)
                                    substitute(function, inst, OP_A(function.instructions[targetIdx]));
                                else
                                    substitute(function, inst, IrOp{IrOpKind::Inst, targetIdx});
                                substituted = true;
                            }
                            else
                            {
                                std::vector<std::pair<uint32_t, uint32_t>> uses;
                                uses.reserve(inst.useCount);
                                bool allUsesSafe = true;
                                for (uint32_t mIdx = index + 1; mIdx <= block.finish; ++mIdx)
                                {
                                    IrInst& m = function.instructions[mIdx];
                                    if (isPseudo(m.cmd))
                                        continue;
                                    if (isCallOrRegClobber(m.cmd) || (lastStoreSrcHeap[r] && isHeapMutatingCmd(m.cmd, m)))
                                    {
                                        if ((m.cmd == IrCmd::STORE_TVALUE || m.cmd == IrCmd::SET_UPVALUE) && OP_B(m).kind == IrOpKind::Inst &&
                                            OP_B(m).index == index)
                                        {
                                            uses.emplace_back(mIdx, 1u);
                                        }
                                        break;
                                    }
                                    bool srcRegWritten = isPendingVecSrcWritten(function, m, srcInfo, capturedRegs);
                                    for (uint32_t opIdx = 0; opIdx < uint32_t(m.ops.size()); ++opIdx)
                                    {
                                        if (m.ops[opIdx].kind == IrOpKind::Inst && m.ops[opIdx].index == index)
                                        {
                                            if (!isImmediateSafeVecUse(m, opIdx))
                                            {
                                                allUsesSafe = false;
                                                break;
                                            }
                                            uses.emplace_back(mIdx, opIdx);
                                        }
                                    }
                                    if (!allUsesSafe || srcRegWritten)
                                        break;
                                }
                                if (allUsesSafe && uses.size() == inst.useCount)
                                {
                                    for (const auto& [mIdx, opIdx] : uses)
                                        replace(function, function.instructions[mIdx].ops[opIdx], IrOp{IrOpKind::Inst, lastStoreVal[r]});
                                    kill(function, inst);
                                }
                            }
                        }
                    }
                    break;
                case IrCmd::BARRIER_TABLE_FORWARD:
                case IrCmd::BARRIER_OBJ:
                    if (OP_B(inst).kind == IrOpKind::VmReg)
                    {
                        int r = vmRegOp(OP_B(inst));
                        if (r >= 0 && r < regCount && lastStoreForBarrier[r] != kInvalidInstIdx)
                            replace(function, OP_B(inst), IrOp{IrOpKind::Inst, lastStoreForBarrier[r]});
                    }
                    break;
                case IrCmd::LOAD_TAG:
                case IrCmd::LOAD_DOUBLE:
                case IrCmd::LOAD_INT:
                    if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        int r = vmRegOp(OP_A(inst));
                        if (r >= 0 && r < regCount && lastStoreVal[r] != kInvalidInstIdx)
                            replace(function, OP_A(inst), IrOp{IrOpKind::Inst, lastStoreVal[r]});
                    }
                    break;
                case IrCmd::LOAD_POINTER:
                    if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        int r = vmRegOp(OP_A(inst));
                        if (r >= 0 && r < regCount && lastStoreVal[r] != kInvalidInstIdx && lastStoreNonVec[r])
                            replace(function, OP_A(inst), IrOp{IrOpKind::Inst, lastStoreVal[r]});
                    }
                    break;
                case IrCmd::CHECK_TAG:
                {
                    uint8_t tag = 0;
                    if (getConstTag(function, OP_B(inst), tag) && tag != LUA_TVECTOR && OP_A(inst).kind == IrOpKind::Inst)
                    {
                        IrInst& lt = function.instOp(OP_A(inst));
                        if (lt.cmd == IrCmd::LOAD_TAG && OP_A(lt).kind == IrOpKind::Inst)
                        {
                            uint32_t tvIdx = OP_A(lt).index;
                            for (int r = 0; r < regCount; ++r)
                            {
                                if (lastStoreVal[r] == tvIdx)
                                {
                                    lastStoreNonVec[r] = true;
                                    lastStoreSrcReg[r] = -1;
                                    lastStoreSrcReg2[r] = -1;
                                    lastStoreSrcAnyReg[r] = false;
                                    lastStoreSrcHeap[r] = false;
                                }
                            }
                        }
                    }
                    break;
                }
                default:
                    if (isCallOrRegClobber(inst.cmd))
                    {
                        clearAllLastStore();
                    }
                    else
                    {
                        if (isHeapMutatingCmd(inst.cmd, inst))
                            clearHeapDependentLastStore(inst.cmd);
                        visitVmRegDefsUses(clearVisitor, function, inst);
                    }
                    break;
                }
            }

            uint32_t nextBlockIdx = kInvalidInstIdx;
            if (block.expectedNextBlock != kInvalidInstIdx && block.expectedNextBlock < numBlocks)
            {
                const IrBlock& target = function.blocks[block.expectedNextBlock];
                const IrInst& term = function.instructions[block.finish];
                if (term.cmd == IrCmd::JUMP && !term.ops.empty() && term.ops[0].kind == IrOpKind::Block &&
                    term.ops[0].index == block.expectedNextBlock && target.useCount == 1 && target.kind != IrBlockKind::Fallback &&
                    target.kind != IrBlockKind::Dead && target.kind != IrBlockKind::ExitSync && !visited[block.expectedNextBlock])
                {
                    nextBlockIdx = block.expectedNextBlock;
                }
            }
            curBlockIdx = nextBlockIdx;
        }
    }

    if (substituted)
        finalizeSubstitutions(function, sortedBlocks);
}

void annotateKnownVectorStores(IrFunction& function, const std::vector<uint32_t>& sortedBlocks)
{
    const size_t numBlocks = function.blocks.size();
    const size_t numInsts = function.instructions.size();
    if (numBlocks == 0 || numInsts == 0)
        return;

    int regCount = function.proto ? std::min<int>(int(function.proto->maxstacksize), 256) : 0;
    std::bitset<256> capturedRegs = function.cfg.captured.regs;
    bool hasStoreDoubleVec = false;

    for (uint32_t blockIndex : sortedBlocks)
    {
        const IrBlock& block = function.blocks[blockIndex];
        if (block.kind == IrBlockKind::Dead)
            continue;
        for (uint32_t index = block.start; index <= block.finish; ++index)
        {
            IrInst& inst = function.instructions[index];
            if (inst.cmd == IrCmd::STORE_DOUBLE_VEC)
                hasStoreDoubleVec = true;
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
        }
    }

    if (!hasStoreDoubleVec || regCount == 0)
        return;
    if (regCount > 256)
        regCount = 256;

    // 0 = Uninit, 1 = KnownLiveVector, 2 = NotGuaranteedVector
    std::vector<uint8_t> blockIn(numBlocks * size_t(regCount), 0);
    std::vector<uint8_t> blockReachable(numBlocks, 0);
    uint32_t entryBlock = function.entryBlock;
    if (entryBlock < numBlocks && function.blocks[entryBlock].kind != IrBlockKind::Dead)
    {
        blockReachable[entryBlock] = 1;
        uint8_t* entryIn = blockIn.data() + size_t(entryBlock) * size_t(regCount);
        for (int r = 0; r < regCount; ++r)
            entryIn[r] = 2;
    }

    auto mergeEdge = [&](uint32_t targetBlock, const uint8_t* state) -> bool
    {
        if (targetBlock >= numBlocks || function.blocks[targetBlock].kind == IrBlockKind::Dead)
            return false;
        bool changed = false;
        if (!blockReachable[targetBlock])
        {
            blockReachable[targetBlock] = 1;
            changed = true;
        }
        uint8_t* dst = blockIn.data() + size_t(targetBlock) * size_t(regCount);
        for (int r = 0; r < regCount; ++r)
        {
            uint8_t merged = dst[r] == 0 ? state[r] : (dst[r] == 1 && state[r] == 1 ? 1 : 2);
            if (merged != dst[r])
            {
                dst[r] = merged;
                changed = true;
            }
        }
        return changed;
    };

    std::array<uint8_t, 256> regVec;
    std::array<uint32_t, 256> regVer;
    std::vector<int> loadTagReg(numInsts, -1);
    std::vector<uint32_t> loadTagVer(numInsts, 0);
    std::vector<uint32_t> loadTagBlock(numInsts, kInvalidInstIdx);

    auto runPass = [&](bool updateEdges, bool annotate) -> bool
    {
        bool changed = false;

        for (uint32_t blockIndex : sortedBlocks)
        {
            const IrBlock& block = function.blocks[blockIndex];
            if (block.kind == IrBlockKind::Dead)
                continue;
            if (!blockReachable[blockIndex])
                continue;

            const uint8_t* inPtr = blockIn.data() + size_t(blockIndex) * size_t(regCount);
            for (int r = 0; r < regCount; ++r)
            {
                regVec[r] = (inPtr[r] == 1 && !capturedRegs.test(r)) ? 1 : 2;
                regVer[r] = 1;
            }

            auto setVec = [&](int r, uint8_t v)
            {
                if (r >= 0 && r < regCount)
                {
                    regVec[r] = capturedRegs.test(r) ? 2 : v;
                    regVer[r]++;
                }
            };

            for (uint32_t index = block.start; index <= block.finish; ++index)
            {
                IrInst& inst = function.instructions[index];
                if (isPseudo(inst.cmd))
                    continue;

                switch (inst.cmd)
                {
                case IrCmd::LOAD_TAG:
                    if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        int r = vmRegOp(OP_A(inst));
                        loadTagReg[index] = r;
                        loadTagVer[index] = (r >= 0 && r < regCount) ? regVer[r] : 0;
                        loadTagBlock[index] = blockIndex;
                    }
                    else
                    {
                        loadTagReg[index] = -1;
                        loadTagBlock[index] = kInvalidInstIdx;
                    }
                    break;
                case IrCmd::STORE_DOUBLE_VEC:
                    if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        int r = vmRegOp(OP_A(inst));
                        if (annotate && block.kind != IrBlockKind::ExitSync && r >= 0 && r < regCount && regVec[r] == 1)
                            inst.doubleVecHint = DoubleVecHint::Vector;
                        setVec(r, 1);
                    }
                    break;
                case IrCmd::CHECK_TAG:
                {
                    if (updateEdges && OP_C(inst).kind == IrOpKind::Block)
                        changed |= mergeEdge(OP_C(inst).index, regVec.data());

                    uint8_t tag = 0;
                    if (getConstTag(function, OP_B(inst), tag) && tag == LUA_TVECTOR)
                    {
                        int r = -1;
                        if (OP_A(inst).kind == IrOpKind::VmReg)
                            r = vmRegOp(OP_A(inst));
                        else if (OP_A(inst).kind == IrOpKind::Inst && OP_A(inst).index < numInsts)
                        {
                            int cand = loadTagReg[OP_A(inst).index];
                            if (cand >= 0 && cand < regCount && loadTagBlock[OP_A(inst).index] == blockIndex &&
                                loadTagVer[OP_A(inst).index] == regVer[cand])
                                r = cand;
                        }
                        if (r >= 0)
                            setVec(r, 1);
                    }
                    break;
                }
                case IrCmd::GET_DENSE_VEC:
                    if (updateEdges && OP_D(inst).kind == IrOpKind::Block)
                        changed |= mergeEdge(OP_D(inst).index, regVec.data());
                    setVec(vmRegOp(OP_C(inst)), 1);
                    break;
                default:
                {
                    struct ResetVecVisitor
                    {
                        uint8_t* rv;
                        uint32_t* ver;
                        int n;
                        void use(IrOp, int = 0) {}
                        void maybeUse(IrOp) {}
                        void useRange(int, int) {}
                        void useVarargs(int) {}
                        void capture(int) {}
                        void def(IrOp op, int offset = 0)
                        {
                            int r = vmRegOp(op) + offset;
                            if (r >= 0 && r < n)
                            {
                                rv[r] = 2;
                                ver[r]++;
                            }
                        }
                        void maybeDef(IrOp op)
                        {
                            if (op.kind == IrOpKind::VmReg)
                                def(op);
                        }
                        void defRange(int start, int count)
                        {
                            int end = count < 0 ? n : std::min(n, start + count);
                            for (int r = std::max(0, start); r < end; ++r)
                            {
                                rv[r] = 2;
                                ver[r]++;
                            }
                        }
                    } visitor{regVec.data(), regVer.data(), regCount};
                    visitVmRegDefsUses(visitor, function, inst);
                    invalidateCallClobberedVmRegs(visitor, inst);

                    if (updateEdges)
                    {
                        for (const IrOp& op : inst.ops)
                        {
                            if (op.kind == IrOpKind::Block)
                                changed |= mergeEdge(op.index, regVec.data());
                        }
                    }
                    break;
                }
                }
            }
        }
        return changed;
    };

    bool converged = false;
    for (int iter = 0; iter < 16; ++iter)
    {
        if (!runPass(/* updateEdges */ true, /* annotate */ false))
        {
            converged = true;
            break;
        }
    }
    if (!converged)
    {
        std::fill(blockIn.begin(), blockIn.end(), uint8_t(2));
        std::fill(blockReachable.begin(), blockReachable.end(), uint8_t(1));
    }
    runPass(/* updateEdges */ false, /* annotate */ true);
}
#endif

} // namespace CodeGen
} // namespace Luau
