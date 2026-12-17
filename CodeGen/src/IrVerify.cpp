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
#include <math.h>
#include <string.h>
#include <vector>

namespace Luau
{
namespace CodeGen
{

// Fuse adjacent STORE_INT(dst, val) + STORE_TAG(dst, LUA_TBOOLEAN) pairs (including those emitted
// by host userdata hooks) into a single STORE_SPLIT_TVALUE(dst, LUA_TBOOLEAN, val) before constprop.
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
            for (uint32_t j = index; j > block.start;)
            {
                --j;
                IrInst& prev = function.instructions[j];
                if (isPseudo(prev.cmd))
                    continue;
                if (prev.cmd == IrCmd::STORE_INT && OP_A(prev) == dst)
                {
                    storeIntIdx = j;
                    break;
                }
                if (hasSideEffects(prev.cmd))
                    break;
                bool touchesDst = false;
                for (const IrOp& op : prev.ops)
                {
                    if (op == dst)
                    {
                        touchesDst = true;
                        break;
                    }
                }
                if (touchesDst)
                    break;
            }

            if (storeIntIdx != kInvalidInstIdx)
            {
                IrOp valOp = OP_B(function.instructions[storeIntIdx]);
                replace(function, block, index, IrInst{IrCmd::STORE_SPLIT_TVALUE, {dst, OP_B(inst), valOp}});
                kill(function, function.instructions[storeIntIdx]);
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
// 8-bit monotone bitmask lattice for inline float vector safety (meet = bitwise &):
//   bit 0 (kSafeTValue)      : valid 16-byte TValue (cannot forge a NaNTag)
//   bit 1 (kNonNanW)         : inline vector whose lane 3 (w) is provably non-NaN (implies bit 0)
//   bit 2 (kFiniteW)         : lane 3 is provably finite (implies bit 1)
//   bit 3 (kNormalNonZeroW)  : lane 3 is provably isfinite(w) && fabsf(w) >= FLT_MIN, FTZ/DAZ-safe (implies bit 2)
//   bit 4 (kZeroW)           : lane 3 is provably +/-0.0f (implies bit 2; disjoint from bit 3)
//   bit 5 (kAllNonNan)       : all 4 lanes are provably non-NaN (implies bit 1)
//   bit 6 (kAllFinite)       : all 4 lanes are provably finite (implies bits 2, 5)
//   bit 7 (kAllNormalNonZero): all 4 lanes are provably normal finite non-zero (implies bits 3, 6)
constexpr uint8_t kSafeTValue = 1u << 0;
constexpr uint8_t kNonNanW = 1u << 1;
constexpr uint8_t kFiniteW = 1u << 2;
constexpr uint8_t kNormalNonZeroW = 1u << 3;
constexpr uint8_t kZeroW = 1u << 4;
constexpr uint8_t kAllNonNan = 1u << 5;
constexpr uint8_t kAllFinite = 1u << 6;
constexpr uint8_t kAllNormalNonZero = 1u << 7;

constexpr uint8_t kVecMask = uint8_t(~kSafeTValue);
constexpr uint8_t kUnvisited = 0xffu; // Disjoint from every valid register state (bit 0 clear, bits 3 & 4 disjoint)

uint32_t float32Bits(float f)
{
    static_assert(sizeof(uint32_t) == sizeof(float), "Expecting float to be 32-bit");
    uint32_t bits = 0;
    memcpy(&bits, &f, sizeof(bits));
    return bits;
}

bool isNormalFiniteFloat32(float f)
{
    // Bitwise exponent check: immune to MXCSR FTZ/DAZ modes (1 <= exp <= 254).
    uint32_t exp = (float32Bits(f) >> 23) & 0xffu;
    return exp != 0u && exp != 0xffu;
}

bool isExactZeroFloat32(float f)
{
    // Bitwise exact +/-0.0f check: avoids misclassifying subnormals as zero under DAZ.
    return (float32Bits(f) & 0x7fffffffu) == 0u;
}

uint8_t constVecFacts(float x, float y, float z, float w, bool hasXYZ, bool xyzNonNan)
{
    if (isnan(w))
        return isSafeInlineVectorW(w) ? kSafeTValue : 0;

    uint8_t m = kSafeTValue | kNonNanW;
    if (isfinite(w))
    {
        m |= kFiniteW;
        if (isExactZeroFloat32(w))
            m |= kZeroW;
        else if (isNormalFiniteFloat32(w))
            m |= kNormalNonZeroW;
    }
    if (xyzNonNan)
        m |= kAllNonNan;
    if (hasXYZ && isfinite(x) && isfinite(y) && isfinite(z) && isfinite(w))
    {
        m |= kAllNonNan | kAllFinite;
        if (isNormalFiniteFloat32(x) && isNormalFiniteFloat32(y) && isNormalFiniteFloat32(z) && isNormalFiniteFloat32(w))
            m |= kAllNormalNonZero;
    }
    return m;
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
    std::vector<uint8_t>& regs;
    int regCount;

    void killReg(int r)
    {
        if (unsigned(r) < unsigned(regCount))
            regs[size_t(r)] = 0;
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
            regs[size_t(r)] = 0;
    }
    void useVarargs(uint8_t) {}
    void defRange(int start, int count)
    {
        int end = count < 0 ? regCount : std::min(start + count, regCount);
        for (int r = std::max(0, start); r < end; ++r)
            regs[size_t(r)] = 0;
    }
    void useRange(int, int) {}
    void capture(int reg)
    {
        killReg(reg);
    }
};

struct InlineVectorSafetyInfo
{
    std::vector<uint8_t> facts;
    std::vector<uint8_t> redundantVectorCheckTag;
};

// Shared whole-function closed dataflow analysis for inline float vectors:
// Tracks the 8-bit vector lane lattice across non-captured VM registers and CFG merges/loops.
// Used identically by both optimizeInlineVectorTags and verifyTValueSafety so they cannot drift.
InlineVectorSafetyInfo analyzeInlineVectorSafety(IrFunction& function, const std::vector<uint32_t>& sortedBlocks, bool recordCheckTag)
{
    const size_t numInsts = function.instructions.size();
    const size_t numBlocks = function.blocks.size();

    InlineVectorSafetyInfo out;
    out.facts.assign(numInsts, 0);
    if (recordCheckTag)
        out.redundantVectorCheckTag.assign(numInsts, 0);

    auto getFacts = [&](IrOp op) -> uint8_t
    {
        return (op.kind == IrOpKind::Inst && op.index < numInsts) ? out.facts[op.index] : 0;
    };
    auto isSafeOp = [&](IrOp op) -> bool
    {
        return (getFacts(op) & kSafeTValue) != 0;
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
                    out.facts[index] = kSafeTValue;
                else if (inst.cmd == IrCmd::SUBSTITUTE)
                    out.facts[index] = getFacts(OP_A(inst));
                else if (inst.cmd == IrCmd::SELECT_IF_TRUTHY && isSafeOp(OP_A(inst)) && isSafeOp(OP_B(inst)) && isSafeOp(OP_C(inst)))
                    out.facts[index] = kSafeTValue;
            }
        }
    }

    if (!hasVecOps)
        return out;

    regCount = std::min<int>(regCount, 256);

    // Keep scalar float and LOAD_TAG facts separate from vector TValue facts so malformed IR cannot cross-alias them.
    std::vector<uint8_t> nonNanFloat(numInsts, 0);
    std::vector<uint8_t> knownVecTag(recordCheckTag ? numInsts : 0, 0);

    // Entry register facts per block, populated at the exact instruction point of each outgoing Block edge.
    std::vector<uint8_t> blockIn(size_t(regCount) * numBlocks, kUnvisited);
    std::vector<uint8_t> blockReachable(numBlocks, 0);
    std::vector<uint8_t> blockEvaluated(numBlocks, 0);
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

    auto isNonNanFloatOp = [&](IrOp op) -> bool
    {
        if (float f; getConstFloat(op, f))
            return !isnan(f);
        return op.kind == IrOpKind::Inst && op.index < numInsts && nonNanFloat[op.index] != 0;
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
                uint8_t incoming = capturedRegs.test(size_t(r)) ? 0 : curRegs[size_t(r)];
                uint8_t joined = dst[size_t(r)] & incoming;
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
                    for (int r = 0; r < regCount; ++r)
                        curRegs[size_t(r)] = (capturedRegs.test(size_t(r)) || inSlice[size_t(r)] == kUnvisited) ? 0 : inSlice[size_t(r)];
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
                const uint8_t prevFacts = out.facts[index];
                const uint8_t prevFloat = nonNanFloat[index];
                const uint8_t prevTag = recordCheckTag ? knownVecTag[index] : 0;

                out.facts[index] = 0;
                nonNanFloat[index] = 0;
                if (recordCheckTag)
                {
                    out.redundantVectorCheckTag[index] = 0;
                    knownVecTag[index] = 0;
                }

                if (inst.cmd == IrCmd::SUBSTITUTE)
                {
                    if (OP_A(inst).kind == IrOpKind::Inst && OP_A(inst).index < numInsts)
                    {
                        uint32_t src = OP_A(inst).index;
                        out.facts[index] = out.facts[src];
                        nonNanFloat[index] = nonNanFloat[src];
                        if (recordCheckTag)
                            knownVecTag[index] = knownVecTag[src];
                    }
                    if (useCfgEntry && !unreachableOnly &&
                        (prevFacts != out.facts[index] || prevFloat != nonNanFloat[index] || (recordCheckTag && prevTag != knownVecTag[index])))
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
                        if (isTrackedReg(r) && (curRegs[size_t(r)] & kNonNanW))
                            knownVecTag[index] = 1;
                    }
                    break;
                case IrCmd::LOAD_TVALUE:
                    out.facts[index] = kSafeTValue;
                    if (OP_A(inst).kind == IrOpKind::VmConst && function.proto)
                    {
                        const TValue* tv = &function.proto->k[vmConstOp(OP_A(inst))];
                        if (ttisvector(tv))
                        {
                            const float* v = vvalue(tv);
                            out.facts[index] =
                                constVecFacts(v[0], v[1], v[2], v[3], true, !isnan(v[0]) && !isnan(v[1]) && !isnan(v[2])) | kSafeTValue;
                        }
                    }
                    else if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        int r = vmRegOp(OP_A(inst));
                        if (isTrackedReg(r))
                            out.facts[index] = kSafeTValue | curRegs[size_t(r)];
                    }
                    break;
                case IrCmd::GET_UPVALUE:
                    out.facts[index] = kSafeTValue;
                    break;
                case IrCmd::LOAD_FLOAT:
                    if (OP_A(inst).kind == IrOpKind::VmConst && function.proto)
                    {
                        const TValue* tv = &function.proto->k[vmConstOp(OP_A(inst))];
                        int off = function.intOp(OP_B(inst));
                        if (ttisvector(tv) && (off == 0 || off == 4 || off == 8 || off == 12) && !isnan(vvalue(tv)[off / 4]))
                            nonNanFloat[index] = 1;
                    }
                    else if (OP_A(inst).kind == IrOpKind::VmReg)
                    {
                        int r = vmRegOp(OP_A(inst));
                        int off = function.intOp(OP_B(inst));
                        if (isTrackedReg(r) && ((curRegs[size_t(r)] & kAllNonNan) || (off == 12 && (curRegs[size_t(r)] & kNonNanW))))
                            nonNanFloat[index] = 1;
                    }
                    break;
                case IrCmd::EXTRACT_VEC:
                {
                    uint8_t s = getFacts(OP_A(inst));
                    if ((s & kAllNonNan) || (function.intOp(OP_B(inst)) == 3 && (s & kNonNanW)))
                        nonNanFloat[index] = 1;
                    break;
                }
                case IrCmd::FLOAT_TO_NUM:
                case IrCmd::NUM_TO_FLOAT:
                    if (isNonNanFloatOp(OP_A(inst)))
                        nonNanFloat[index] = 1;
                    break;
                case IrCmd::TAG_VECTOR:
                    out.facts[index] = kSafeTValue | (getFacts(OP_A(inst)) & kVecMask);
                    break;
                case IrCmd::ABS_VEC:
                case IrCmd::UNM_VEC:
                case IrCmd::FLOOR_VEC:
                case IrCmd::CEIL_VEC:
                {
                    uint8_t s = getFacts(OP_A(inst));
                    if (s & kNonNanW)
                    {
                        uint8_t keep = (inst.cmd == IrCmd::ABS_VEC || inst.cmd == IrCmd::UNM_VEC)
                                           ? kVecMask
                                           : uint8_t(kVecMask & ~(kNormalNonZeroW | kAllNormalNonZero));
                        out.facts[index] = kSafeTValue | (s & keep);
                    }
                    else if (inst.cmd == IrCmd::ABS_VEC)
                    {
                        out.facts[index] = kSafeTValue;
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
                    uint8_t a = getFacts(OP_A(inst));
                    uint8_t b = getFacts(OP_B(inst));
                    if (inst.cmd == IrCmd::MIN_VEC || inst.cmd == IrCmd::MAX_VEC)
                    {
                        uint8_t both = (a & b) & kVecMask;
                        if (both & kNonNanW)
                            out.facts[index] = kSafeTValue | both;
                        break;
                    }
                    bool wOk = false;
                    bool wZero = false;
                    bool allOk = false;
                    if (inst.cmd == IrCmd::ADD_VEC || inst.cmd == IrCmd::SUB_VEC)
                    {
                        wOk = ((a & kNonNanW) && (b & kFiniteW)) || ((b & kNonNanW) && (a & kFiniteW));
                        wZero = (a & kZeroW) && (b & kZeroW);
                        allOk = ((a & kAllNonNan) && (b & kAllFinite)) || ((b & kAllNonNan) && (a & kAllFinite));
                    }
                    else if (inst.cmd == IrCmd::MUL_VEC)
                    {
                        wOk = ((a & kNonNanW) && (b & kNormalNonZeroW)) || ((b & kNonNanW) && (a & kNormalNonZeroW)) ||
                              ((a & kFiniteW) && (b & kFiniteW));
                        wZero = ((a & kZeroW) && (b & kFiniteW)) || ((b & kZeroW) && (a & kFiniteW));
                        allOk = ((a & kAllNonNan) && (b & kAllNormalNonZero)) || ((b & kAllNonNan) && (a & kAllNormalNonZero)) ||
                                ((a & kAllFinite) && (b & kAllFinite));
                    }
                    else // DIV_VEC, IDIV_VEC
                    {
                        wOk = ((a & kNonNanW) && (b & kNormalNonZeroW)) || ((b & kNonNanW) && (a & kNormalNonZeroW));
                        wZero = (a & kZeroW) && (b & kNormalNonZeroW);
                        allOk = ((a & kAllNonNan) && (b & kAllNormalNonZero)) || ((b & kAllNonNan) && (a & kAllNormalNonZero));
                    }
                    if (wOk)
                        out.facts[index] = kSafeTValue | kNonNanW | (wZero ? uint8_t(kFiniteW | kZeroW) : 0) | (allOk ? kAllNonNan : 0);
                    break;
                }
                case IrCmd::MULADD_VEC:
                {
                    uint8_t a = getFacts(OP_A(inst));
                    uint8_t b = getFacts(OP_B(inst));
                    uint8_t c = getFacts(OP_C(inst));
                    bool mulOkW =
                        ((a & kNonNanW) && (b & kNormalNonZeroW)) || ((b & kNonNanW) && (a & kNormalNonZeroW)) || ((a & kFiniteW) && (b & kFiniteW));
                    if (mulOkW && (c & kFiniteW))
                    {
                        bool wZero = (((a & kZeroW) && (b & kFiniteW)) || ((b & kZeroW) && (a & kFiniteW))) && (c & kZeroW);
                        bool allOk = (((a & kAllNonNan) && (b & kAllNormalNonZero)) || ((b & kAllNonNan) && (a & kAllNormalNonZero)) ||
                                      ((a & kAllFinite) && (b & kAllFinite))) &&
                                     (c & kAllFinite);
                        out.facts[index] = kSafeTValue | kNonNanW | (wZero ? uint8_t(kFiniteW | kZeroW) : 0) | (allOk ? kAllNonNan : 0);
                    }
                    break;
                }
                case IrCmd::SELECT_VEC:
                {
                    uint8_t j = (getFacts(OP_A(inst)) & getFacts(OP_B(inst))) & kVecMask;
                    if (j & kNonNanW)
                        out.facts[index] = kSafeTValue | j;
                    break;
                }
                case IrCmd::FLOAT_TO_VEC:
                    if (float w; getConstFloat(OP_A(inst), w))
                    {
                        if (!isnan(w))
                            out.facts[index] = constVecFacts(w, w, w, w, true, true);
                    }
                    else if (isNonNanFloatOp(OP_A(inst)))
                    {
                        out.facts[index] = kSafeTValue | kNonNanW | kAllNonNan;
                    }
                    break;
                case IrCmd::BUFFER_READVECTOR:
                    if (OP_D(inst).kind == IrOpKind::Constant && function.intOp(OP_D(inst)) < 4)
                        out.facts[index] = kSafeTValue | kNonNanW | kFiniteW | kZeroW;
                    break;
                case IrCmd::BUILD_VEC:
                {
                    bool xyzNonNan = isNonNanFloatOp(OP_A(inst)) && isNonNanFloatOp(OP_B(inst)) && isNonNanFloatOp(OP_C(inst));
                    float fa = 0.0f, fb = 0.0f, fc = 0.0f, fd = 0.0f;
                    bool hasXYZ = getConstFloat(OP_A(inst), fa) && getConstFloat(OP_B(inst), fb) && getConstFloat(OP_C(inst), fc);
                    if (getConstFloat(OP_D(inst), fd))
                        out.facts[index] = constVecFacts(fa, fb, fc, fd, hasXYZ, xyzNonNan);
                    else if (isNonNanFloatOp(OP_D(inst)))
                        out.facts[index] = kSafeTValue | kNonNanW | (xyzNonNan ? kAllNonNan : 0);
                    break;
                }
                case IrCmd::SELECT_IF_TRUTHY:
                    if (isSafeOp(OP_A(inst)) && isSafeOp(OP_B(inst)) && isSafeOp(OP_C(inst)))
                        out.facts[index] = kSafeTValue | ((getFacts(OP_B(inst)) & getFacts(OP_C(inst))) & kVecMask);
                    break;
                case IrCmd::CHECK_TAG:
                {
                    uint8_t tag = 0;
                    if (recordCheckTag && getConstTag(function, OP_B(inst), tag) && tag == LUA_TVECTOR)
                    {
                        if (OP_A(inst).kind == IrOpKind::VmReg)
                        {
                            int r = vmRegOp(OP_A(inst));
                            if (isTrackedReg(r) && (curRegs[size_t(r)] & kNonNanW))
                                out.redundantVectorCheckTag[index] = 1;
                        }
                        else if (OP_A(inst).kind == IrOpKind::Inst && OP_A(inst).index < numInsts && knownVecTag[OP_A(inst).index] != 0)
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
                                bool xyzNonNan = isNonNanFloatOp(OP_B(inst)) && isNonNanFloatOp(OP_C(inst)) && isNonNanFloatOp(OP_D(inst));
                                curRegs[size_t(r)] = kNonNanW | kFiniteW | kZeroW | (xyzNonNan ? kAllNonNan : 0);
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
                        RegKillVisitor killer{curRegs, regCount};
                        visitVmRegDefsUses(killer, function, inst);
                        invalidateCallClobberedVmRegs(killer, inst);
                    }
                    break;
                }

                if (useCfgEntry && !unreachableOnly)
                {
                    if (prevFacts != out.facts[index] || prevFloat != nonNanFloat[index] || (recordCheckTag && prevTag != knownVecTag[index]))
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
            std::fill(out.facts.begin(), out.facts.end(), uint8_t(0));
            std::fill(nonNanFloat.begin(), nonNanFloat.end(), uint8_t(0));
            if (recordCheckTag)
            {
                std::fill(out.redundantVectorCheckTag.begin(), out.redundantVectorCheckTag.end(), uint8_t(0));
                std::fill(knownVecTag.begin(), knownVecTag.end(), uint8_t(0));
            }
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
        return ti.cmd == IrCmd::TAG_VECTOR && OP_A(ti).kind == IrOpKind::Inst && OP_A(ti).index < info.facts.size() &&
               (info.facts[OP_A(ti).index] & kSafeTValue) != 0;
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

// Mandatory pre-lowering safety verifier (always enforced in Debug and Release):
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
    auto isSafeOp = [&](IrOp op) -> bool
    {
        return op.kind == IrOpKind::Inst && op.index < numInsts && (info.facts[op.index] & kSafeTValue) != 0;
    };
#else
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
                if (inst.cmd == IrCmd::STORE_SPLIT_TVALUE && (LUA_VECTOR_DOUBLE == 0) && tag == LUA_TVECTOR)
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
