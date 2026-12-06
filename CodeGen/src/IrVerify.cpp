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
#include <float.h>
#include <math.h>
#include <string.h>
#include <vector>

namespace Luau
{
namespace CodeGen
{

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


// When immutable userdata tags (0..127) are registered, fuse:
// 1. CHECK_TAG(LOAD_TAG(r), LUA_TUSERDATA, fail) + CHECK_USERDATA_TAG(LOAD_POINTER(r), k, fail) -> CHECK_FAST_UDATA_TAG(r, k, fail)
// 2. STORE_POINTER(dst, NEW_USERDATA(..., k)) + STORE_TAG(dst, LUA_TUSERDATA) -> STORE_SPLIT_TVALUE(dst, LUA_TUSERDATA, newUdata)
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
                if (function.envInfo.isUdataImmutable(utag))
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
                if (!isSafeOp(OP_B(inst)))
                    return false;
#if LUA_VECTOR_DOUBLE == 1
                if (OP_A(inst).kind == IrOpKind::Inst)
                {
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
                    else
                    {
                        if (!HAS_OP_D(inst) || OP_D(inst).kind != IrOpKind::Inst || OP_D(inst).index >= numInsts)
                            return false;
                        if (getCmdValueKind(function.instructions[OP_D(inst).index].cmd) != IrValueKind::Pointer)
                            return false;
                        if (!HAS_OP_E(inst) || OP_E(inst).kind != IrOpKind::Constant)
                            return false;
                        const IrConst& kc = function.constOp(OP_E(inst));
                        if (kc.kind != IrConstKind::Int || kc.valueInt < int(StoreOwnerKind::TableArr) || kc.valueInt > int(StoreOwnerKind::Object))
                            return false;
                        if (HAS_OP_F(inst))
                        {
                            if (kc.valueInt != int(StoreOwnerKind::TableArr) || OP_F(inst).kind != IrOpKind::Inst || OP_F(inst).index >= numInsts ||
                                function.instructions[OP_F(inst).index].cmd != IrCmd::GET_TABLE_ARR_LANES)
                                return false;
                        }
                    }
                }
                if (block.kind == IrBlockKind::ExitSync && inst.doubleVecHint != DoubleVecHint::NonVector)
                {
                    if (const uint32_t* guardIdxPtr = function.blockToVmExitMap.find(blockIndex))
                    {
                        uint32_t guardIdx = *guardIdxPtr;
                        uint32_t srcIdx = OP_B(inst).index;
                        if (srcIdx < guardIdx && guardIdx < numInsts)
                        {
                            IrInst& src = function.instructions[srcIdx];
                            bool checkReg = src.cmd == IrCmd::LOAD_TVALUE && OP_A(src).kind == IrOpKind::VmReg;
                            int srcReg = checkReg ? vmRegOp(OP_A(src)) : -1;
                            bool checkHeap = !(src.cmd == IrCmd::LOAD_TVALUE && OP_A(src).kind == IrOpKind::VmConst) && !checkReg;

                            if (checkReg || checkHeap)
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
                                        if (checkHeap && isHeapMutatingCmd(m.cmd, m))
                                            return false;
                                        if (checkReg)
                                        {
                                            bool regMutated = false;
                                            switch (m.cmd)
                                            {
                                            case IrCmd::STORE_TAG:
                                            case IrCmd::STORE_EXTRA:
                                            case IrCmd::STORE_POINTER:
                                            case IrCmd::STORE_DOUBLE:
                                            case IrCmd::STORE_INT:
                                            case IrCmd::STORE_VECTOR:
                                            case IrCmd::STORE_DOUBLE_VEC:
                                            case IrCmd::STORE_TVALUE:
                                            case IrCmd::STORE_SPLIT_TVALUE:
                                                if (OP_A(m).kind == IrOpKind::VmReg && vmRegOp(OP_A(m)) == srcReg)
                                                    regMutated = true;
                                                break;
                                            case IrCmd::GET_DENSE_VEC:
                                                if (OP_C(m).kind == IrOpKind::VmReg && vmRegOp(OP_C(m)) == srcReg)
                                                    regMutated = true;
                                                break;
                                            default:
                                                if (isCallOrRegClobber(m.cmd))
                                                    regMutated = true;
                                                break;
                                            }
                                            if (regMutated)
                                                return false;
                                        }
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
                break;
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
            case IrCmd::GET_TABLE_ARR_LANES:
                if (OP_A(inst).kind != IrOpKind::Inst || OP_A(inst).index >= numInsts ||
                    getCmdValueKind(function.instructions[OP_A(inst).index].cmd) != IrValueKind::Pointer)
                    return false;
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
                // Inline float STORE_VECTOR is invalid when LUA_TVECTOR is owner-local double
                return false;
#endif
            case IrCmd::STORE_DOUBLE_VEC:
#if LUA_VECTOR_DOUBLE == 1
            {
                if (OP_A(inst).kind != IrOpKind::VmReg)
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
            case IrCmd::CHECK_FAST_UDATA_TAG:
            {
                if (OP_A(inst).kind != IrOpKind::VmReg || OP_B(inst).kind != IrOpKind::Constant)
                    return false;
                const IrConst& c = function.constOp(OP_B(inst));
                if (c.kind != IrConstKind::Int || !function.envInfo.isUdataImmutable(c.valueInt))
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
