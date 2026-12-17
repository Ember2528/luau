// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#include "IrLoweringA64.h"

#include "Luau/DenseHash.h"
#include "Luau/IrData.h"
#include "Luau/IrUtils.h"
#include "Luau/LoweringStats.h"

#include "BitUtils.h"
#include "CodeGenUtils.h"
#include "EmitCommonA64.h"
#include "NativeState.h"

#include "lstate.h"
#include "lgc.h"

LUAU_FASTFLAG(LuauCodegenMultiLaneDot)
LUAU_FASTFLAG(DebugLuauUserDefinedClassesRuntime)

namespace Luau
{
namespace CodeGen
{
namespace A64
{

#if LUA_VECTOR_DOUBLE == 1
static void loadColdGprA64(AssemblyBuilderA64& build, RegisterA64 dstX, RegisterA64 input, uint32_t savedGprMask)
{
    CODEGEN_ASSERT(dstX.kind == KindA64::x && input != noreg);
    RegisterA64 inputX = input.kind == KindA64::x ? input : castReg(KindA64::x, input);
    if (savedGprMask & (1u << inputX.index))
        build.ldr(dstX, mem(sp, coldGprSlotOffsetA64(inputX.index)));
    else if (dstX != inputX)
        build.mov(dstX, inputX);
}

static void emitAddImmInPlaceA64(AssemblyBuilderA64& build, RegisterA64 dst, RegisterA64 scratch, int32_t imm)
{
    CODEGEN_ASSERT(dst.kind == KindA64::x && scratch.kind == KindA64::x && dst != scratch);
    if (imm == 0)
        return;
    if (imm > 0 && unsigned(imm) <= AssemblyBuilderA64::kMaxImmediate)
    {
        build.add(dst, dst, uint16_t(imm));
    }
    else if (imm < 0 && unsigned(-imm) <= AssemblyBuilderA64::kMaxImmediate)
    {
        build.sub(dst, dst, uint16_t(-imm));
    }
    else
    {
        build.mov(scratch, imm);
        build.add(dst, dst, scratch);
    }
}
#endif

static bool tryGetStaticUdataTagAndExtra(IrFunction& function, IrOp ptrOp, uint32_t& outTagBits, uint32_t& outExtra)
{
    if (!function.envInfo.allowVmSpecialization)
        return false;
    if (ptrOp.kind == IrOpKind::Inst)
    {
        IrInst& ptrInst = function.instOp(ptrOp);
        if (ptrInst.cmd == IrCmd::NEW_USERDATA)
        {
            int size = function.intOp(OP_A(ptrInst));
            int utag = function.intOp(OP_B(ptrInst));
            if (unsigned(utag) < unsigned(VmEnvironmentInfo::kUdataTagLimit))
                function.bakedUdataTags[utag >> 6] |= uint64_t(1) << (utag & 63);
            if (function.envInfo.hasImmutableUdata && function.envInfo.isUdataImmutable(utag))
            {
                uint8_t slot = function.envInfo.udataFastSlot[utag];
                outTagBits = slot < LUA_UTAG_FAST_SLOTS ? (LUA_NANTAG_FAST_UDATA_BASE | uint32_t(slot)) : LUA_NANTAG_UDATA_EXTRA;
                uint32_t clamped = uint32_t(size) >= 0xffffu ? 0xffffu : uint32_t(size);
                outExtra = (clamped << 16) | (uint32_t(function.envInfo.udataCaps[utag]) << 8) | uint32_t(utag);
                return true;
            }
            outTagBits = LUA_NANTAG_USERDATA;
            outExtra = 0;
            return true;
        }
    }
    if (!function.envInfo.hasImmutableUdata)
    {
        function.bakedGenericNonImmUdataStore = true;
        outTagBits = LUA_NANTAG_USERDATA;
        outExtra = 0;
        return true;
    }
    return false;
}

inline ConditionA64 getConditionFP(IrCondition cond)
{
    switch (cond)
    {
    case IrCondition::Equal:
        return ConditionA64::Equal;

    case IrCondition::NotEqual:
        return ConditionA64::NotEqual;

    case IrCondition::Less:
        return ConditionA64::Minus;

    case IrCondition::NotLess:
        return ConditionA64::Plus;

    case IrCondition::LessEqual:
        return ConditionA64::UnsignedLessEqual;

    case IrCondition::NotLessEqual:
        return ConditionA64::UnsignedGreater;

    case IrCondition::Greater:
        return ConditionA64::Greater;

    case IrCondition::NotGreater:
        return ConditionA64::LessEqual;

    case IrCondition::GreaterEqual:
        return ConditionA64::GreaterEqual;

    case IrCondition::NotGreaterEqual:
        return ConditionA64::Less;

    default:
        CODEGEN_ASSERT(!"Unexpected condition code");
        return ConditionA64::Always;
    }
}

inline ConditionA64 getConditionInt(IrCondition cond)
{
    switch (cond)
    {
    case IrCondition::Equal:
        return ConditionA64::Equal;

    case IrCondition::NotEqual:
        return ConditionA64::NotEqual;

    // Minus/Plus (MI/PL) check the N flag only, which is correct for small
    // integer comparisons where overflow cannot occur.
    case IrCondition::Less:
        return ConditionA64::Minus;

    case IrCondition::NotLess:
        return ConditionA64::Plus;

    case IrCondition::LessEqual:
        return ConditionA64::LessEqual;

    case IrCondition::NotLessEqual:
        return ConditionA64::Greater;

    case IrCondition::Greater:
        return ConditionA64::Greater;

    case IrCondition::NotGreater:
        return ConditionA64::LessEqual;

    case IrCondition::GreaterEqual:
        return ConditionA64::GreaterEqual;

    case IrCondition::NotGreaterEqual:
        return ConditionA64::Less;

    case IrCondition::UnsignedLess:
        return ConditionA64::CarryClear;

    case IrCondition::UnsignedLessEqual:
        return ConditionA64::UnsignedLessEqual;

    case IrCondition::UnsignedGreater:
        return ConditionA64::UnsignedGreater;

    case IrCondition::UnsignedGreaterEqual:
        return ConditionA64::CarrySet;

    default:
        CODEGEN_ASSERT(!"Unexpected condition code");
        return ConditionA64::Always;
    }
}

// Full-range signed integer condition mapping for int64 comparisons.
// Unlike getConditionInt which uses MI/PL (N flag only) for Less/NotLess,
// this uses LT/GE (N!=V / N==V) which correctly handles overflow.
// Example: CMP INT64_MAX, -1 sets N=1,V=1 so MI fires but LT does not.
// Helpful cheatsheet: https://gist.github.com/ryo/31017f265cc2f9ade124aea64543df22
inline ConditionA64 getConditionInt64(IrCondition cond)
{
    switch (cond)
    {
    case IrCondition::Equal:
        return ConditionA64::Equal;

    case IrCondition::NotEqual:
        return ConditionA64::NotEqual;

    case IrCondition::Less:
        return ConditionA64::Less;

    case IrCondition::NotLess:
        return ConditionA64::GreaterEqual;

    case IrCondition::LessEqual:
        return ConditionA64::LessEqual;

    case IrCondition::NotLessEqual:
        return ConditionA64::Greater;

    case IrCondition::Greater:
        return ConditionA64::Greater;

    case IrCondition::NotGreater:
        return ConditionA64::LessEqual;

    case IrCondition::GreaterEqual:
        return ConditionA64::GreaterEqual;

    case IrCondition::NotGreaterEqual:
        return ConditionA64::Less;

    case IrCondition::UnsignedLess:
        return ConditionA64::CarryClear;

    case IrCondition::UnsignedLessEqual:
        return ConditionA64::UnsignedLessEqual;

    case IrCondition::UnsignedGreater:
        return ConditionA64::UnsignedGreater;

    case IrCondition::UnsignedGreaterEqual:
        return ConditionA64::CarrySet;

    default:
        CODEGEN_ASSERT(!"Unexpected condition code");
        return ConditionA64::Always;
    }
}

static void emitAddOffset(AssemblyBuilderA64& build, RegisterA64 dst, RegisterA64 src, size_t offset)
{
    CODEGEN_ASSERT(dst != src);
    CODEGEN_ASSERT(offset <= INT_MAX);

    if (offset <= AssemblyBuilderA64::kMaxImmediate)
    {
        build.add(dst, src, uint16_t(offset));
    }
    else
    {
        build.mov(dst, int(offset));
        build.add(dst, dst, src);
    }
}

#if LUA_VECTOR_DOUBLE == 1
static void emitSetSavedPcA64(AssemblyBuilderA64& build, RegisterA64 tmp1, RegisterA64 tmp2, uint32_t pcpos)
{
    if (pcpos == kBlockNoStartPc)
        return;
    CODEGEN_ASSERT(tmp1.kind == KindA64::x && tmp2.kind == KindA64::x && tmp1 != tmp2);
    emitAddOffset(build, tmp1, rCode, (pcpos + 1) * sizeof(Instruction));
    build.ldr(tmp2, mem(rState, offsetof(lua_State, ci)));
    build.str(tmp1, mem(tmp2, offsetof(CallInfo, savedpc)));
}
#endif

static void emitAbort(AssemblyBuilderA64& build, Label& abort)
{
    Label skip;
    build.b(skip);
    build.setLabel(abort);
    build.udf();
    build.setLabel(skip);
}

static void emitFallback(AssemblyBuilderA64& build, int offset, int pcpos)
{
    // fallback(L, instruction, base, k)
    build.mov(x0, rState);
    emitAddOffset(build, x1, rCode, pcpos * sizeof(Instruction));
    build.mov(x2, rBase);
    build.mov(x3, rConstants);
    build.ldr(x4, mem(rNativeContext, offset));
    build.blr(x4);

    emitUpdateBase(build);
}

static void emitInvokeLibm1P(AssemblyBuilderA64& build, size_t func, int arg)
{
    CODEGEN_ASSERT(kTempSlots >= 1);
    CODEGEN_ASSERT(unsigned(sTemporary.data) <= AssemblyBuilderA64::kMaxImmediate);
    build.ldr(d0, mem(rBase, arg * sizeof(TValue) + offsetof(TValue, value.n)));
    build.add(x0, sp, uint16_t(sTemporary.data)); // sp-relative offset
    build.ldr(x1, mem(rNativeContext, uint32_t(func)));
    build.blr(x1);
}

static bool emitBuiltin(AssemblyBuilderA64& build, IrFunction& function, IrRegAllocA64& regs, int bfid, int res, int arg, int nresults)
{
    auto allocNumberTagReg = [&]() -> RegisterA64
    {
        RegisterA64 temp = regs.allocTemp(KindA64::x);
        emitLoadTagImm64A64(build, temp, LUA_TNUMBER);
        return temp;
    };
    auto emitStoreNumberTag = [&](RegisterA64 tagReg, int slot)
    {
        emitStoreTagRegA64(build, tagReg, mem(rBase, slot * sizeof(TValue) + kTagLoadOffset));
    };

    switch (bfid)
    {
    case LBF_MATH_FREXP:
    {
        CODEGEN_ASSERT(nresults == 1 || nresults == 2);
        emitInvokeLibm1P(build, offsetof(NativeContext, libm_frexp), arg);
        build.str(d0, mem(rBase, res * sizeof(TValue) + offsetof(TValue, value.n)));

        RegisterA64 temp = allocNumberTagReg();
        emitStoreNumberTag(temp, res);

        if (nresults == 2)
        {
            RegisterA64 temp2 = regs.allocTemp(KindA64::w);
            build.ldr(temp2, sTemporary);
            build.scvtf(d1, temp2);

            build.str(d1, mem(rBase, (res + 1) * sizeof(TValue) + offsetof(TValue, value.n)));
            emitStoreNumberTag(temp, res + 1);
        }
        return true;
    }
    case LBF_MATH_MODF:
    {
        CODEGEN_ASSERT(nresults == 1 || nresults == 2);
        emitInvokeLibm1P(build, offsetof(NativeContext, libm_modf), arg);
        build.ldr(d1, sTemporary);
        build.str(d1, mem(rBase, res * sizeof(TValue) + offsetof(TValue, value.n)));

        RegisterA64 temp = allocNumberTagReg();
        emitStoreNumberTag(temp, res);

        if (nresults == 2)
        {
            build.str(d0, mem(rBase, (res + 1) * sizeof(TValue) + offsetof(TValue, value.n)));
            emitStoreNumberTag(temp, res + 1);
        }
        return true;
    }

    default:
        CODEGEN_ASSERT(!"Missing A64 lowering");
        return false;
    }
}

static void emitDispatchLuauCall(AssemblyBuilderA64& build, ModuleHelpers& helpers)
{
    build.ldr(x1, mem(rState, offsetof(lua_State, ci)));

    // Switch current Closure
    build.ldr(rClosure, mem(x1, offsetof(CallInfo, func)));
    build.ldr(rClosure, mem(rClosure, offsetof(TValue, value.gc)));

    build.ldr(x2, mem(x1, offsetof(CallInfo, p)));

    // Switch current code and constants
    static_assert(offsetof(Proto, code) == offsetof(Proto, k) + sizeof(Proto::k));
    build.ldp(rConstants, rCode, mem(x2, offsetof(Proto, k)));

    // Get native function entry
    build.ldr(x3, mem(x2, offsetof(Proto, exectarget)));
    build.cbz(x3, helpers.exitContinueVm);

    // Mark call frame as native
    build.ldr(w4, mem(x1, offsetof(CallInfo, flags)));
    build.orr(w4, w4, LUA_CALLINFO_NATIVE);
    build.str(w4, mem(x1, offsetof(CallInfo, flags)));

    build.br(x3);
}

static uint32_t getFloatBits(float value)
{
    uint32_t result;
    static_assert(sizeof(result) == sizeof(value), "Expecting float to be 32-bit");
    memcpy(&result, &value, sizeof(value));
    return result;
}

static void emitConstDoubleToRegA64(AssemblyBuilderA64& build, RegisterA64 dst, RegisterA64 scratchX, double val)
{
    CODEGEN_ASSERT(dst.kind == KindA64::d && scratchX.kind == KindA64::x);
    CODEGEN_ASSERT(!AssemblyBuilderA64::isFmovSupportedFp64(val));

    uint64_t vali = getDoubleBits(val);

    if ((vali << 16) == 0)
    {
        build.movz(scratchX, uint16_t(vali >> 48), 48);
        build.fmov(dst, scratchX);
    }
    else if ((vali << 32) == 0)
    {
        build.movz(scratchX, uint16_t(vali >> 48), 48);
        build.movk(scratchX, uint16_t(vali >> 32), 32);
        build.fmov(dst, scratchX);
    }
    else
    {
        build.adr(scratchX, val);
        build.ldr(dst, scratchX);
    }
}

IrLoweringA64::IrLoweringA64(LogBuilder* logger, AssemblyBuilderA64& build, ModuleHelpers& helpers, IrFunction& function, LoweringStats* stats)
    : logger(logger)
    , build(build)
    , helpers(helpers)
    , function(function)
    , stats(stats)
    , regs(logger, build, function, stats, {{x0, x15}, {x16, x17}, {q0, q7}, {q16, q31}})
    , valueTracker(logger, function)

{
    valueTracker.setRestoreCallback(
        this,
        [](void* context, IrInst& inst)
        {
            IrLoweringA64* self = static_cast<IrLoweringA64*>(context);
            self->regs.restoreReg(inst);
        }
    );
}

void IrLoweringA64::lowerInst(IrInst& inst, uint32_t index, const IrBlock& next)
{
    regs.currInstIdx = index;

    valueTracker.beforeInstLowering(inst);

    switch (inst.cmd)
    {
    case IrCmd::LOAD_TAG:
    {
        inst.regA64 = regs.allocReg(KindA64::w, index);
        if (OP_A(inst).kind == IrOpKind::Inst && getCmdValueKind(function.instOp(OP_A(inst)).cmd) == IrValueKind::Tvalue)
        {
            build.umov_4s(inst.regA64, regOp(OP_A(inst)), 3);
#if LUA_VECTOR_DOUBLE == 1
            cachedTagSrcInst = OP_A(inst).index;
            cachedTagInst = index;
#endif
        }
        else
            emitLoadTagA64(build, castReg(KindA64::x, inst.regA64), tempAddr(OP_A(inst), kTagLoadOffset));
        break;
    }
    case IrCmd::LOAD_POINTER:
    {
        inst.regA64 = regs.allocReg(KindA64::x, index);
        if (OP_A(inst).kind == IrOpKind::Inst && getCmdValueKind(function.instOp(OP_A(inst)).cmd) == IrValueKind::Tvalue)
        {
            build.fmov(inst.regA64, castReg(KindA64::d, regOp(OP_A(inst))));
        }
        else
        {
            AddressA64 addr = tempAddr(OP_A(inst), offsetof(TValue, value.gc));
            build.ldr(inst.regA64, addr);
        }
        break;
    }
    case IrCmd::LOAD_DOUBLE:
    {
        inst.regA64 = regs.allocReg(KindA64::d, index);
        if (OP_A(inst).kind == IrOpKind::Inst && getCmdValueKind(function.instOp(OP_A(inst)).cmd) == IrValueKind::Tvalue)
        {
            build.fmov(inst.regA64, castReg(KindA64::d, regOp(OP_A(inst))));
        }
        else
        {
            AddressA64 addr = tempAddr(OP_A(inst), offsetof(TValue, value.n));
            build.ldr(inst.regA64, addr);
        }
        break;
    }
    case IrCmd::LOAD_INT:
    {
        inst.regA64 = regs.allocReg(KindA64::w, index);
        if (OP_A(inst).kind == IrOpKind::Inst && getCmdValueKind(function.instOp(OP_A(inst)).cmd) == IrValueKind::Tvalue)
        {
            build.umov_4s(inst.regA64, regOp(OP_A(inst)), 0);
        }
        else
        {
            AddressA64 addr = tempAddr(OP_A(inst), offsetof(TValue, value));
            build.ldr(inst.regA64, addr);
        }
        break;
    }
    case IrCmd::LOAD_FLOAT:
    {
        inst.regA64 = regs.allocReg(KindA64::s, index);
        AddressA64 addr = tempAddr(OP_A(inst), intOp(OP_B(inst)));

        build.ldr(inst.regA64, addr);
        break;
    }
    case IrCmd::LOAD_INLINE_INT:
    {
        static_assert(offsetof(TValue, value) == 0 && offsetof(TValue, extra) == 8, "LOAD_INLINE_INT expects value at 0 and extra at 8");
        static_assert(255 * sizeof(TValue) + 12 <= AssemblyBuilderA64::kMaxImmediate, "LOAD_INLINE_INT rBase displacement must fit in A64 add imm12");
        inst.regA64 = regs.allocReg(KindA64::w, index);
        int offset = intOp(OP_B(inst));
        int width = intOp(OP_C(inst));
        int disp = vmRegOp(OP_A(inst)) * int(sizeof(TValue)) + offset;
        int sizelog = width == 4 ? 2 : (width == 2 ? 1 : 0);
        AddressA64 addr = mem(rBase, disp);
        if (disp < 0 || unsigned(disp >> sizelog) > AddressA64::kMaxOffset || (disp & ((1 << sizelog) - 1)) != 0)
        {
            CODEGEN_ASSERT(disp >= 0 && size_t(disp) <= AssemblyBuilderA64::kMaxImmediate);
            RegisterA64 addrReg = castReg(KindA64::x, inst.regA64);
            build.add(addrReg, rBase, uint16_t(disp));
            addr = mem(addrReg);
        }
        if (width == 1)
            build.ldrb(inst.regA64, addr);
        else if (width == 2)
            build.ldrh(inst.regA64, addr);
        else if (width == 4)
            build.ldr(inst.regA64, addr);
        else
            CODEGEN_ASSERT(!"Unsupported LOAD_INLINE_INT width");
        break;
    }
    case IrCmd::LOAD_TVALUE:
    {
        inst.regA64 = regs.allocReg(KindA64::q, index);

        int addrOffset = HAS_OP_B(inst) ? intOp(OP_B(inst)) : 0;
        AddressA64 addr = tempAddr(OP_A(inst), addrOffset);
        build.ldr(inst.regA64, addr);
        break;
    }
    case IrCmd::LOAD_ENV:
        inst.regA64 = regs.allocReg(KindA64::x, index);
        build.ldr(inst.regA64, mem(rClosure, offsetof(Closure, env)));
        break;
    case IrCmd::GET_ARR_ADDR:
    {
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst)});
        build.ldr(inst.regA64, mem(regOp(OP_A(inst)), offsetof(LuaTable, array)));

        if (OP_B(inst).kind == IrOpKind::Inst)
        {
            build.add(inst.regA64, inst.regA64, regOp(OP_B(inst)), kTValueSizeLog2); // implicit uxtw
        }
        else if (OP_B(inst).kind == IrOpKind::Constant)
        {
            if (intOp(OP_B(inst)) == 0)
            {
                // no offset required
            }
            else if (intOp(OP_B(inst)) * sizeof(TValue) <= AssemblyBuilderA64::kMaxImmediate)
            {
                build.add(inst.regA64, inst.regA64, uint16_t(intOp(OP_B(inst)) * sizeof(TValue)));
            }
            else
            {
                RegisterA64 temp = regs.allocTemp(KindA64::x);
                build.mov(temp, intOp(OP_B(inst)) * sizeof(TValue));
                build.add(inst.regA64, inst.regA64, temp);
            }
        }
        else
            CODEGEN_ASSERT(!"Unsupported instruction form");
        break;
    }
    case IrCmd::GET_TABLE_ARR_LANES:
#if LUA_VECTOR_DOUBLE == 1
    {
        static_assert(
            offsetof(global_State, lastlanetable) % 8 == 0 && offsetof(global_State, lastlanetable) + sizeof(void*) <= AddressA64::kMaxOffset * 8,
            "global_State::lastlanetable must fit in scaled 8-byte A64 immediate offset"
        );
        static_assert(
            offsetof(global_State, lasttablelanes) % 8 == 0 && offsetof(global_State, lasttablelanes) + sizeof(void*) <= AddressA64::kMaxOffset * 8,
            "global_State::lasttablelanes must fit in scaled 8-byte A64 immediate offset"
        );

        RegisterA64 table = regOp(OP_A(inst));
        inst.regA64 = regs.allocReg(KindA64::x, index);
        RegisterA64 tmp = regs.allocTemp(KindA64::x);

        ColdVecStub stub;
        stub.kind = ColdVecStubKind::GetTableArrLanes;
        stub.outReg = inst.regA64;
        stub.ownerReg = table;
        stub.pcpos = currBcPos;
        snapshotColdRegs(stub.liveGprMask, stub.liveSimdMask, inst.regA64, tmp);

        Label checkSlot1, done;
        build.ldr(tmp, mem(rGlobalState, int32_t(offsetof(global_State, lastlanetable))));
        build.cmp(tmp, table);
        build.b(ConditionA64::NotEqual, checkSlot1);
        build.ldr(inst.regA64, mem(rGlobalState, int32_t(offsetof(global_State, lasttablelanes))));
        build.cbnz(inst.regA64, done);
        build.b(stub.self);

        build.setLabel(checkSlot1);
        build.ldr(tmp, mem(rGlobalState, int32_t(offsetof(global_State, lastlanetable) + sizeof(void*))));
        build.cmp(tmp, table);
        build.b(ConditionA64::NotEqual, stub.self);
        build.ldr(inst.regA64, mem(rGlobalState, int32_t(offsetof(global_State, lasttablelanes) + sizeof(void*))));
        build.cbz(inst.regA64, stub.self);

        build.setLabel(done);
        stub.resume = build.setLabel();
        coldVecStubs.push_back(stub);
        break;
    }
#else
        CODEGEN_ASSERT(!"GET_TABLE_ARR_LANES is only used when LUA_VECTOR_DOUBLE == 1");
        break;
#endif
    case IrCmd::GET_SLOT_NODE_ADDR:
    {
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst)});
        RegisterA64 temp1 = regs.allocTemp(KindA64::x);
        RegisterA64 temp1w = castReg(KindA64::w, temp1);
        RegisterA64 temp2 = regs.allocTemp(KindA64::w);
        RegisterA64 temp2x = castReg(KindA64::x, temp2);

        // note: since the stride of the load is the same as the destination register size, we can range check the array index, not the byte offset
        if (uintOp(OP_B(inst)) <= AddressA64::kMaxOffset)
            build.ldr(temp1w, mem(rCode, uintOp(OP_B(inst)) * sizeof(Instruction)));
        else
        {
            build.mov(temp1, uintOp(OP_B(inst)) * sizeof(Instruction));
            build.ldr(temp1w, mem(rCode, temp1));
        }

        // C field can be shifted as long as it's at the most significant byte of the instruction word
        CODEGEN_ASSERT(kOffsetOfInstructionC == 3);
        build.ldrb(temp2, mem(regOp(OP_A(inst)), offsetof(LuaTable, nodemask8)));
        build.and_(temp2, temp2, temp1w, -24);

        // note: this may clobber OP_A(inst), so it's important that we don't use it after this
        build.ldr(inst.regA64, mem(regOp(OP_A(inst)), offsetof(LuaTable, node)));
        build.add(inst.regA64, inst.regA64, temp2x, kLuaNodeSizeLog2); // "zero extend" temp2 to get a larger shift (top 32 bits are zero)
        break;
    }
    case IrCmd::GET_HASH_NODE_ADDR:
    {
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst)});
        RegisterA64 temp1 = regs.allocTemp(KindA64::w);
        RegisterA64 temp2 = regs.allocTemp(KindA64::w);
        RegisterA64 temp2x = castReg(KindA64::x, temp2);

        // hash & ((1 << lsizenode) - 1) == hash & ~(-1 << lsizenode)
        build.mov(temp1, -1);
        build.ldrb(temp2, mem(regOp(OP_A(inst)), offsetof(LuaTable, lsizenode)));
        build.lsl(temp1, temp1, temp2);
        build.mov(temp2, uintOp(OP_B(inst)));
        build.bic(temp2, temp2, temp1);

        // note: this may clobber OP_A(inst), so it's important that we don't use it after this
        build.ldr(inst.regA64, mem(regOp(OP_A(inst)), offsetof(LuaTable, node)));
        build.add(inst.regA64, inst.regA64, temp2x, kLuaNodeSizeLog2); // "zero extend" temp2 to get a larger shift (top 32 bits are zero)
        break;
    }
    case IrCmd::GET_CLOSURE_UPVAL_ADDR:
    {
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst)});
        RegisterA64 cl = OP_A(inst).kind == IrOpKind::Undef ? rClosure : regOp(OP_A(inst));

        build.add(inst.regA64, cl, uint16_t(offsetof(Closure, l.uprefs) + sizeof(TValue) * vmUpvalueOp(OP_B(inst))));
        break;
    }
    case IrCmd::GET_OBJECT_MEMBER_ADDR:
    {
        if (HAS_OP_C(inst))
        {
            RegisterA64 obj = regOp(OP_A(inst));
            RegisterA64 cls = regOp(OP_C(inst));
            RegisterA64 tempW = regs.allocTemp(KindA64::w);
            inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst), OP_C(inst)});
            build.ldr(tempW, mem(cls, offsetof(LuauClass, ownprivatefieldsstart)));
            build.ldr(inst.regA64, mem(obj, offsetof(LuauObject, members)));
            build.add(inst.regA64, inst.regA64, tempW, kTValueSizeLog2); // implicit uxtw
            int byteOffset = intOp(OP_B(inst)) * int(sizeof(TValue));
            if (byteOffset != 0)
            {
                if (unsigned(byteOffset) <= AssemblyBuilderA64::kMaxImmediate)
                {
                    build.add(inst.regA64, inst.regA64, uint16_t(byteOffset));
                }
                else
                {
                    RegisterA64 tempX = castReg(KindA64::x, tempW);
                    build.mov(tempX, byteOffset);
                    build.add(inst.regA64, inst.regA64, tempX);
                }
            }
        }
        else
        {
            inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst)});
            build.ldr(inst.regA64, mem(regOp(OP_A(inst)), offsetof(LuauObject, members)));
            int byteOffset = intOp(OP_B(inst)) * int(sizeof(TValue));
            if (byteOffset == 0)
            {
            }
            else if (unsigned(byteOffset) <= AssemblyBuilderA64::kMaxImmediate)
            {
                build.add(inst.regA64, inst.regA64, uint16_t(byteOffset));
            }
            else
            {
                RegisterA64 temp = regs.allocTemp(KindA64::x);
                build.mov(temp, byteOffset);
                build.add(inst.regA64, inst.regA64, temp);
            }
        }
        break;
    }
    case IrCmd::GET_CLASS_PRIVATE_STATIC_ADDR:
    {
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst)});
        build.ldr(inst.regA64, mem(regOp(OP_A(inst)), offsetof(LuauClass, privatestaticmembers)));
        int byteOffset = intOp(OP_B(inst)) * int(sizeof(TValue));
        if (byteOffset != 0)
        {
            if (unsigned(byteOffset) <= AssemblyBuilderA64::kMaxImmediate)
            {
                build.add(inst.regA64, inst.regA64, uint16_t(byteOffset));
            }
            else
            {
                RegisterA64 temp = regs.allocTemp(KindA64::x);
                build.mov(temp, byteOffset);
                build.add(inst.regA64, inst.regA64, temp);
            }
        }
        break;
    }
    case IrCmd::STORE_TAG:
    {
        uint8_t tag = tagOp(OP_B(inst));
#if LUA_VECTOR_DOUBLE == 0
        if (tag == LUA_TVECTOR)
        {
            build.str(wzr, tempAddr(OP_A(inst), offsetof(TValue, tt)));
            break;
        }
#endif
        if (tag == LUA_TLIGHTUSERDATA)
        {
            RegisterA64 temp = regs.allocTemp(KindA64::w);
            emitLoadTagImmA64(build, temp, tag);
            build.str(temp, tempAddr(OP_A(inst), offsetof(TValue, tt)));
            break;
        }
        if (tag == LUA_TUSERDATA)
        {
            if (function.envInfo.hasImmutableUdata)
            {
                RegisterA64 ptr = regs.allocTemp(KindA64::x);
                RegisterA64 tagX = regs.allocTemp(KindA64::x);
                RegisterA64 tmpX = regs.allocTemp(KindA64::x);
                RegisterA64 tmp2W = regs.allocTemp(KindA64::w);
                build.ldr(ptr, tempAddr(OP_A(inst), offsetof(TValue, value)));
                emitLoadUdataTagExtra64A64(build, tagX, tmpX, tmp2W, ptr);
                build.str(tagX, tempAddr(OP_A(inst), kTagLoadOffset));
                break;
            }
            function.bakedGenericNonImmUdataStore = true;
        }
        RegisterA64 temp = regs.allocTemp(KindA64::x);
        emitStoreTagImmA64(build, temp, tempAddr(OP_A(inst), kTagLoadOffset), tag);
        break;
    }
    case IrCmd::STORE_POINTER:
    {
        AddressA64 addr = tempAddr(OP_A(inst), offsetof(TValue, value));
        if (OP_B(inst).kind == IrOpKind::Constant)
        {
            CODEGEN_ASSERT(intOp(OP_B(inst)) == 0);
            build.str(xzr, addr);
        }
        else
        {
            build.str(regOp(OP_B(inst)), addr);
        }
        break;
    }
    case IrCmd::STORE_EXTRA:
    {
        AddressA64 addr = tempAddr(OP_A(inst), offsetof(TValue, extra));
        if (intOp(OP_B(inst)) == 0)
        {
            build.str(wzr, addr);
        }
        else
        {
            RegisterA64 temp = regs.allocTemp(KindA64::w);
            build.mov(temp, intOp(OP_B(inst)));
            build.str(temp, addr);
        }
        break;
    }
    case IrCmd::STORE_DOUBLE:
    {
        AddressA64 addr = tempAddr(OP_A(inst), offsetof(TValue, value));
        if (OP_B(inst).kind == IrOpKind::Constant && getDoubleBits(doubleOp(OP_B(inst))) == 0)
        {
            build.str(xzr, addr);
        }
        else
        {
            RegisterA64 temp = tempDouble(OP_B(inst));
            build.str(temp, addr);
        }
        break;
    }
    case IrCmd::STORE_INT:
    {
        AddressA64 addr = tempAddr(OP_A(inst), offsetof(TValue, value));
        if (OP_B(inst).kind == IrOpKind::Constant && intOp(OP_B(inst)) == 0)
        {
            build.str(wzr, addr);
        }
        else
        {
            RegisterA64 temp = tempInt(OP_B(inst));
            build.str(temp, addr);
        }
        break;
    }
    case IrCmd::STORE_VECTOR:
    {
        RegisterA64 temp1 = tempFloat(OP_B(inst));
        RegisterA64 temp2 = tempFloat(OP_C(inst));
        RegisterA64 temp3 = tempFloat(OP_D(inst));

        AddressA64 addr = tempAddr(OP_A(inst), offsetof(TValue, value));
        CODEGEN_ASSERT(addr.kind == AddressKindA64::imm && addr.data % 4 == 0 && unsigned(addr.data + 12) / 4 <= AddressA64::kMaxOffset);

        build.str(temp1, AddressA64(addr.base, addr.data + 0));
        build.str(temp2, AddressA64(addr.base, addr.data + 4));
        build.str(temp3, AddressA64(addr.base, addr.data + 8));

        if (HAS_OP_E(inst))
        {
            RegisterA64 temp = regs.allocTemp(KindA64::w);
            emitLoadTagImmA64(build, temp, tagOp(OP_E(inst)));
            build.str(temp, tempAddr(OP_A(inst), offsetof(TValue, tt)));
        }
        break;
    }
    case IrCmd::STORE_TVALUE:
    {
        int addrOffset = HAS_OP_C(inst) ? intOp(OP_C(inst)) : 0;

#if LUA_VECTOR_DOUBLE == 1
        if (inst.doubleVecHint != DoubleVecHint::NonVector)
        {
            if (OP_A(inst).kind == IrOpKind::VmReg)
            {
                RegisterA64 srcVal = regOp(OP_B(inst));
                int ra = vmRegOp(OP_A(inst));

                ColdVecStub stub;
                stub.kind = ColdVecStubKind::CopyVec2Stack;
                stub.srcValReg = srcVal;
                stub.dstDisp = ra;
                stub.pcpos = currBcPos;

                if (inst.doubleVecHint == DoubleVecHint::Vector)
                {
                    snapshotColdRegs(stub.liveGprMask, stub.liveSimdMask);
                    build.b(stub.self);
                }
                else
                {
                    emitCompareDoubleVecTagAndJump(stub, OP_B(inst), srcVal, index);
                    build.str(srcVal, mem(rBase, ra * sizeof(TValue)));
                }

                stub.resume = build.setLabel();
                coldVecStubs.push_back(stub);
                break;
            }
            else if (OP_A(inst).kind == IrOpKind::Inst)
            {
                RegisterA64 dstBase = regOp(OP_A(inst));
                RegisterA64 srcVal = regOp(OP_B(inst));
                RegisterA64 owner = regOp(OP_D(inst));
                StoreOwnerKind ownerKind = StoreOwnerKind(intOp(OP_E(inst)));
                RegisterA64 arrLanes = HAS_OP_F(inst) ? regOp(OP_F(inst)) : noreg;

                ColdVecStub stub;
                stub.kind = ColdVecStubKind::CopyVec2Heap;
                stub.ownerKind = ownerKind;
                stub.ownerReg = owner;
                stub.dstBaseReg = dstBase;
                stub.arrLanesReg = arrLanes;
                stub.srcValReg = srcVal;
                stub.dstDisp = addrOffset;
                stub.pcpos = currBcPos;

                if (inst.doubleVecHint == DoubleVecHint::Vector)
                {
                    snapshotColdRegs(stub.liveGprMask, stub.liveSimdMask);
                    build.b(stub.self);
                }
                else
                {
                    emitCompareDoubleVecTagAndJump(stub, OP_B(inst), srcVal, index);
                    build.str(srcVal, tempAddr(OP_A(inst), addrOffset));
                }

                stub.resume = build.setLabel();
                coldVecStubs.push_back(stub);
                break;
            }
            else
            {
                CODEGEN_ASSERT(!"Unsupported instruction form");
                break;
            }
        }
#endif

        AddressA64 addr = tempAddr(OP_A(inst), addrOffset);
        build.str(regOp(OP_B(inst)), addr);
        break;
    }
    case IrCmd::STORE_SPLIT_TVALUE:
    {
        int addrOffset = HAS_OP_D(inst) ? intOp(OP_D(inst)) : 0;

        RegisterA64 temptX = regs.allocTemp(KindA64::x);
        RegisterA64 tempt = castReg(KindA64::w, temptX);
        AddressA64 tagAddr = tempAddr(OP_A(inst), kTagLoadOffset + addrOffset);
        AddressA64 addr = tempAddr(OP_A(inst), offsetof(TValue, value) + addrOffset);

        if (tagOp(OP_B(inst)) == LUA_TBOOLEAN)
        {
            if (OP_C(inst).kind == IrOpKind::Constant)
            {
                bool bval = intOp(OP_C(inst)) != 0;
                emitLoadBoolTagImm64A64(build, temptX, bval);
                build.str(temptX, tagAddr);
                if (bval)
                {
                    build.mov(tempt, 1);
                    build.str(tempt, addr);
                }
                else
                {
                    build.str(wzr, addr);
                }
            }
            else
            {
                RegisterA64 valW = regOp(OP_C(inst));
                CODEGEN_ASSERT(valW.kind == KindA64::w);
                emitLoadBoolTagImm64A64(build, temptX, false);
                build.orr(temptX, temptX, castReg(KindA64::x, valW), 36);
                build.str(temptX, tagAddr);
                build.str(valW, addr);
            }
        }
        else if (tagOp(OP_B(inst)) == LUA_TNUMBER)
        {
            emitStoreTagImmA64(build, temptX, tagAddr, tagOp(OP_B(inst)));
            RegisterA64 temp = tempDouble(OP_C(inst));
            build.str(temp, addr);
        }
        else if (isGCO(tagOp(OP_B(inst))) || (LUA_VECTOR_DOUBLE == 1 && tagOp(OP_B(inst)) == LUA_TVECTOR))
        {
            if (tagOp(OP_B(inst)) == LUA_TUSERDATA)
            {
                uint32_t staticBits = 0;
                uint32_t staticExtra = 0;
                if (tryGetStaticUdataTagAndExtra(function, OP_C(inst), staticBits, staticExtra))
                {
                    if (staticBits != LUA_NANTAG_USERDATA)
                    {
                        emitLoadUdataTagExtraImm64A64(build, temptX, staticBits, staticExtra);
                        build.str(temptX, tagAddr);
                    }
                    else
                    {
                        emitStoreTagImmA64(build, temptX, tagAddr, LUA_TUSERDATA);
                    }
                }
                else
                {
                    RegisterA64 tmpX = regs.allocTemp(KindA64::x);
                    RegisterA64 tmp2W = regs.allocTemp(KindA64::w);
                    emitLoadUdataTagExtra64A64(build, temptX, tmpX, tmp2W, regOp(OP_C(inst)));
                    build.str(temptX, tagAddr);
                }
            }
            else
            {
                emitStoreTagImmA64(build, temptX, tagAddr, tagOp(OP_B(inst)));
            }
            build.str(regOp(OP_C(inst)), addr);
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        break;
    }
    case IrCmd::ADD_INT:
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst), OP_B(inst)});
        if (OP_B(inst).kind == IrOpKind::Constant && unsigned(intOp(OP_B(inst))) <= AssemblyBuilderA64::kMaxImmediate)
            build.add(inst.regA64, regOp(OP_A(inst)), uint16_t(intOp(OP_B(inst))));
        else if (OP_A(inst).kind == IrOpKind::Constant && unsigned(intOp(OP_A(inst))) <= AssemblyBuilderA64::kMaxImmediate)
            build.add(inst.regA64, regOp(OP_B(inst)), uint16_t(intOp(OP_A(inst))));
        else
        {
            RegisterA64 temp1 = tempInt(OP_A(inst));
            RegisterA64 temp2 = tempInt(OP_B(inst));
            build.add(inst.regA64, temp1, temp2);
        }
        break;
    case IrCmd::SUB_INT:
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst), OP_B(inst)});
        if (OP_B(inst).kind == IrOpKind::Constant && unsigned(intOp(OP_B(inst))) <= AssemblyBuilderA64::kMaxImmediate)
            build.sub(inst.regA64, regOp(OP_A(inst)), uint16_t(intOp(OP_B(inst))));
        else
        {
            RegisterA64 temp1 = tempInt(OP_A(inst));
            RegisterA64 temp2 = tempInt(OP_B(inst));
            build.sub(inst.regA64, temp1, temp2);
        }
        break;
    case IrCmd::ADD_INT64:
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst), OP_B(inst)});
        if (OP_B(inst).kind == IrOpKind::Constant && uint64_t(int64Op(OP_B(inst))) <= AssemblyBuilderA64::kMaxImmediate)
            build.add(inst.regA64, tempInt64(OP_A(inst)), uint16_t(int64Op(OP_B(inst))));
        else if (OP_A(inst).kind == IrOpKind::Constant && uint64_t(int64Op(OP_A(inst))) <= AssemblyBuilderA64::kMaxImmediate)
            build.add(inst.regA64, tempInt64(OP_B(inst)), uint16_t(int64Op(OP_A(inst))));
        else
        {
            RegisterA64 temp1 = tempInt64(OP_A(inst));
            RegisterA64 temp2 = tempInt64(OP_B(inst));
            build.add(inst.regA64, temp1, temp2);
        }
        break;
    case IrCmd::SUB_INT64:
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst), OP_B(inst)});
        if (OP_B(inst).kind == IrOpKind::Constant && uint64_t(int64Op(OP_B(inst))) <= AssemblyBuilderA64::kMaxImmediate)
            build.sub(inst.regA64, tempInt64(OP_A(inst)), uint16_t(int64Op(OP_B(inst))));
        else
        {
            RegisterA64 temp1 = tempInt64(OP_A(inst));
            RegisterA64 temp2 = tempInt64(OP_B(inst));
            build.sub(inst.regA64, temp1, temp2);
        }
        break;
    case IrCmd::MUL_INT64:
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst), OP_B(inst)});
        {
            RegisterA64 temp1 = tempInt64(OP_A(inst));
            RegisterA64 temp2 = tempInt64(OP_B(inst));
            build.mul(inst.regA64, temp1, temp2);
        }
        break;
    case IrCmd::DIV_INT64:
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst), OP_B(inst)});
        {
            RegisterA64 temp1 = tempInt64(OP_A(inst));
            RegisterA64 temp2 = tempInt64(OP_B(inst));
            build.sdiv(inst.regA64, temp1, temp2);
        }
        break;
    case IrCmd::IDIV_INT64:
        // floored division: q = a / b, then if ((a ^ b) < 0 && a % b != 0) q -= 1
        inst.regA64 = regs.allocReg(KindA64::x, index); // can't reuse: both operands needed for remainder and sign test
        {
            RegisterA64 temp1 = tempInt64(OP_A(inst));
            RegisterA64 temp2 = tempInt64(OP_B(inst));
            RegisterA64 tempRem = regs.allocTemp(KindA64::x);
            RegisterA64 tempAdj = regs.allocTemp(KindA64::x);
            RegisterA64 tempSign = regs.allocTemp(KindA64::x);

            build.sdiv(inst.regA64, temp1, temp2); // result = a / b
            build.mov(tempRem, inst.regA64);       // copy quotient; rem requires dst to initially hold quotient
            build.rem(tempRem, temp1, temp2);

            build.sub(tempAdj, inst.regA64, uint16_t(1)); // adjusted = result - 1

            build.eor(tempSign, temp1, temp2); // sign check: negative if a and b have opposite signs
            build.cmp(tempSign, uint16_t(0));
            build.csel(tempAdj, tempAdj, inst.regA64, ConditionA64::Less); // (opposite signs) ? result-1 : result

            build.cmp(tempRem, uint16_t(0));
            build.csel(inst.regA64, tempAdj, inst.regA64, ConditionA64::NotEqual); // (remainder != 0) ? tempAdj : result
        }
        break;
    case IrCmd::CHECK_DIV_INT64:
    {
        Label fresh; // used when guard aborts execution or jumps to a VM exit
        Label& fail = getTargetLabel(OP_C(inst), index, fresh);

        // guard against divide by zero
        RegisterA64 regB = tempInt64(OP_B(inst));
        build.cbz(regB, fail);

        // guard against if a is -2^63 and b is -1
        RegisterA64 regA = tempInt64(OP_A(inst));
        RegisterA64 tempRotate = regs.allocTemp(KindA64::x);

        // bit trick, if we are integer.minsigned (0x8000000000000000), then if we rotate by 63, we will get 1
        build.ror(tempRotate, regA, 63);

        build.cmp(tempRotate, uint16_t(1));

        // nzcv = 0000 EQ
        // nzcv = 0001 NE
        build.ccmn(regB, 1, getConditionInt64(IrCondition::Equal), 1);
        build.b(getConditionInt64(IrCondition::Equal), fail);

        finalizeTargetLabel(OP_C(inst), index, fresh);
        break;
    }
    case IrCmd::UDIV_INT64:
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst), OP_B(inst)});
        {
            RegisterA64 temp1 = tempInt64(OP_A(inst));
            RegisterA64 temp2 = tempInt64(OP_B(inst));
            build.udiv(inst.regA64, temp1, temp2);
        }
        break;
    case IrCmd::REM_INT64:
        inst.regA64 = regs.allocReg(KindA64::x, index);
        {
            RegisterA64 temp1 = tempInt64(OP_A(inst));
            RegisterA64 temp2 = tempInt64(OP_B(inst));
            build.sdiv(inst.regA64, temp1, temp2);
            build.rem(inst.regA64, temp1, temp2);
        }
        break;
    case IrCmd::MOD_INT64:
        // floored modulo: rem = a % b (C truncated); if (rem != 0 && sign(rem) != sign(b)) rem += b
        inst.regA64 = regs.allocReg(KindA64::x, index); // can't reuse: dividend (temp1) needed after sdiv
        {
            RegisterA64 temp1 = tempInt64(OP_A(inst));
            RegisterA64 temp2 = tempInt64(OP_B(inst));
            RegisterA64 tempRem = regs.allocTemp(KindA64::x);
            RegisterA64 tempAdj = regs.allocTemp(KindA64::x);

            build.sdiv(inst.regA64, temp1, temp2); // quotient = a / b
            build.mov(tempRem, inst.regA64);       // tempRem = quotient
            build.rem(tempRem, temp1, temp2);      // tempRem = C-style remainder

            build.add(tempAdj, tempRem, temp2);     // tempAdj = rem + b (floored candidate)
            build.eor(inst.regA64, tempRem, temp2); // sign check: negative if signs differ

            build.cmp(inst.regA64, uint16_t(0));
            build.csel(tempAdj, tempAdj, tempRem, ConditionA64::Less); // if signs differ then rem+b else rem

            build.cmp(tempRem, uint16_t(0));
            build.csel(inst.regA64, tempAdj, tempRem, ConditionA64::NotEqual); // if rem != 0 then adjusted else 0
        }
        break;
    case IrCmd::UREM_INT64:
        inst.regA64 = regs.allocReg(KindA64::x, index);
        {
            RegisterA64 temp1 = tempInt64(OP_A(inst));
            RegisterA64 temp2 = tempInt64(OP_B(inst));
            build.udiv(inst.regA64, temp1, temp2);
            build.rem(inst.regA64, temp1, temp2);
        }
        break;
    case IrCmd::SEXTI8_INT:
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst)});

        build.sbfx(inst.regA64, regOp(OP_A(inst)), 0, 8); // sextb
        break;
    case IrCmd::SEXTI16_INT:
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst)});

        build.sbfx(inst.regA64, regOp(OP_A(inst)), 0, 16); // sexth
        break;
    case IrCmd::ADD_NUM:
    {
        inst.regA64 = regs.allocReuse(KindA64::d, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 temp1 = tempDouble(OP_A(inst));
        RegisterA64 temp2 = tempDouble(OP_B(inst));
        build.fadd(inst.regA64, temp1, temp2);
        break;
    }
    case IrCmd::SUB_NUM:
    {
        inst.regA64 = regs.allocReuse(KindA64::d, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 temp1 = tempDouble(OP_A(inst));
        RegisterA64 temp2 = tempDouble(OP_B(inst));
        build.fsub(inst.regA64, temp1, temp2);
        break;
    }
    case IrCmd::MUL_NUM:
    {
        inst.regA64 = regs.allocReuse(KindA64::d, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 temp1 = tempDouble(OP_A(inst));
        RegisterA64 temp2 = tempDouble(OP_B(inst));
        build.fmul(inst.regA64, temp1, temp2);
        break;
    }
    case IrCmd::DIV_NUM:
    {
        inst.regA64 = regs.allocReuse(KindA64::d, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 temp1 = tempDouble(OP_A(inst));
        RegisterA64 temp2 = tempDouble(OP_B(inst));
        build.fdiv(inst.regA64, temp1, temp2);
        break;
    }
    case IrCmd::IDIV_NUM:
    {
        inst.regA64 = regs.allocReuse(KindA64::d, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 temp1 = tempDouble(OP_A(inst));
        RegisterA64 temp2 = tempDouble(OP_B(inst));
        build.fdiv(inst.regA64, temp1, temp2);
        build.frintm(inst.regA64, inst.regA64);
        break;
    }
    case IrCmd::MOD_NUM:
    {
        inst.regA64 = regs.allocReg(KindA64::d, index); // can't allocReuse because both A and B are used twice
        RegisterA64 temp1 = tempDouble(OP_A(inst));
        RegisterA64 temp2 = tempDouble(OP_B(inst));
        build.fdiv(inst.regA64, temp1, temp2);
        build.frintm(inst.regA64, inst.regA64);
        build.fmul(inst.regA64, inst.regA64, temp2);
        build.fsub(inst.regA64, temp1, inst.regA64);
        break;
    }
    case IrCmd::MULADD_NUM:
    {
        RegisterA64 tempA = tempDouble(OP_A(inst));
        RegisterA64 tempB = tempDouble(OP_B(inst));
        RegisterA64 tempC = tempDouble(OP_C(inst));

        if ((build.features & Feature_AdvSIMD) != 0)
        {
            inst.regA64 = regs.allocReuse(KindA64::d, index, {OP_C(inst)});
            if (inst.regA64 != tempC)
                build.fmov(inst.regA64, tempC);
            build.fmla(inst.regA64, tempB, tempA);
        }
        else
        {
            inst.regA64 = regs.allocReg(KindA64::d, index);
            build.fmul(inst.regA64, tempB, tempA);
            build.fadd(inst.regA64, inst.regA64, tempC);
        }
        break;
    }
    case IrCmd::MIN_NUM:
    {
        inst.regA64 = regs.allocReuse(KindA64::d, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 temp1 = tempDouble(OP_A(inst));
        RegisterA64 temp2 = tempDouble(OP_B(inst));
        build.fcmp(temp1, temp2);
        build.fcsel(inst.regA64, temp1, temp2, getConditionFP(IrCondition::Less));
        break;
    }
    case IrCmd::MAX_NUM:
    {
        inst.regA64 = regs.allocReuse(KindA64::d, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 temp1 = tempDouble(OP_A(inst));
        RegisterA64 temp2 = tempDouble(OP_B(inst));
        build.fcmp(temp1, temp2);
        build.fcsel(inst.regA64, temp1, temp2, getConditionFP(IrCondition::Greater));
        break;
    }
    case IrCmd::UNM_NUM:
    {
        inst.regA64 = regs.allocReuse(KindA64::d, index, {OP_A(inst)});
        RegisterA64 temp = tempDouble(OP_A(inst));
        build.fneg(inst.regA64, temp);
        break;
    }
    case IrCmd::FLOOR_NUM:
    {
        inst.regA64 = regs.allocReuse(KindA64::d, index, {OP_A(inst)});
        RegisterA64 temp = tempDouble(OP_A(inst));
        build.frintm(inst.regA64, temp);
        break;
    }
    case IrCmd::CEIL_NUM:
    {
        inst.regA64 = regs.allocReuse(KindA64::d, index, {OP_A(inst)});
        RegisterA64 temp = tempDouble(OP_A(inst));
        build.frintp(inst.regA64, temp);
        break;
    }
    case IrCmd::ROUND_NUM:
    {
        inst.regA64 = regs.allocReuse(KindA64::d, index, {OP_A(inst)});
        RegisterA64 temp = tempDouble(OP_A(inst));
        build.frinta(inst.regA64, temp);
        break;
    }
    case IrCmd::SQRT_NUM:
    {
        inst.regA64 = regs.allocReuse(KindA64::d, index, {OP_A(inst)});
        RegisterA64 temp = tempDouble(OP_A(inst));
        build.fsqrt(inst.regA64, temp);
        break;
    }
    case IrCmd::ABS_NUM:
    {
        inst.regA64 = regs.allocReuse(KindA64::d, index, {OP_A(inst)});
        RegisterA64 temp = tempDouble(OP_A(inst));
        build.fabs(inst.regA64, temp);
        break;
    }
    case IrCmd::SIGN_NUM:
    {
        inst.regA64 = regs.allocReuse(KindA64::d, index, {OP_A(inst)});

        RegisterA64 temp = tempDouble(OP_A(inst));
        RegisterA64 temp0 = regs.allocTemp(KindA64::d);
        RegisterA64 temp1 = regs.allocTemp(KindA64::d);

        build.fcmpz(temp);
        build.fmov(temp0, 0.0);
        build.fmov(temp1, 1.0);
        build.fcsel(inst.regA64, temp1, temp0, getConditionFP(IrCondition::Greater));
        build.fmov(temp1, -1.0);
        build.fcsel(inst.regA64, temp1, inst.regA64, getConditionFP(IrCondition::Less));
        break;
    }
    case IrCmd::ADD_FLOAT:
    {
        inst.regA64 = regs.allocReuse(KindA64::s, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 temp1 = tempFloat(OP_A(inst));
        RegisterA64 temp2 = tempFloat(OP_B(inst));
        build.fadd(inst.regA64, temp1, temp2);
        break;
    }
    case IrCmd::SUB_FLOAT:
    {
        inst.regA64 = regs.allocReuse(KindA64::s, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 temp1 = tempFloat(OP_A(inst));
        RegisterA64 temp2 = tempFloat(OP_B(inst));
        build.fsub(inst.regA64, temp1, temp2);
        break;
    }
    case IrCmd::MUL_FLOAT:
    {
        inst.regA64 = regs.allocReuse(KindA64::s, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 temp1 = tempFloat(OP_A(inst));
        RegisterA64 temp2 = tempFloat(OP_B(inst));
        build.fmul(inst.regA64, temp1, temp2);
        break;
    }
    case IrCmd::DIV_FLOAT:
    {
        inst.regA64 = regs.allocReuse(KindA64::s, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 temp1 = tempFloat(OP_A(inst));
        RegisterA64 temp2 = tempFloat(OP_B(inst));
        build.fdiv(inst.regA64, temp1, temp2);
        break;
    }
    case IrCmd::MIN_FLOAT:
    {
        inst.regA64 = regs.allocReuse(KindA64::s, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 temp1 = tempFloat(OP_A(inst));
        RegisterA64 temp2 = tempFloat(OP_B(inst));
        build.fcmp(temp1, temp2);
        build.fcsel(inst.regA64, temp1, temp2, getConditionFP(IrCondition::Less));
        break;
    }
    case IrCmd::MAX_FLOAT:
    {
        inst.regA64 = regs.allocReuse(KindA64::s, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 temp1 = tempFloat(OP_A(inst));
        RegisterA64 temp2 = tempFloat(OP_B(inst));
        build.fcmp(temp1, temp2);
        build.fcsel(inst.regA64, temp1, temp2, getConditionFP(IrCondition::Greater));
        break;
    }
    case IrCmd::UNM_FLOAT:
    {
        inst.regA64 = regs.allocReuse(KindA64::s, index, {OP_A(inst)});
        RegisterA64 temp = tempFloat(OP_A(inst));
        build.fneg(inst.regA64, temp);
        break;
    }
    case IrCmd::FLOOR_FLOAT:
    {
        inst.regA64 = regs.allocReuse(KindA64::s, index, {OP_A(inst)});
        RegisterA64 temp = tempFloat(OP_A(inst));
        build.frintm(inst.regA64, temp);
        break;
    }
    case IrCmd::CEIL_FLOAT:
    {
        inst.regA64 = regs.allocReuse(KindA64::s, index, {OP_A(inst)});
        RegisterA64 temp = tempFloat(OP_A(inst));
        build.frintp(inst.regA64, temp);
        break;
    }
    case IrCmd::SQRT_FLOAT:
    {
        inst.regA64 = regs.allocReuse(KindA64::s, index, {OP_A(inst)});
        RegisterA64 temp = tempFloat(OP_A(inst));
        build.fsqrt(inst.regA64, temp);
        break;
    }
    case IrCmd::ABS_FLOAT:
    {
        inst.regA64 = regs.allocReuse(KindA64::s, index, {OP_A(inst)});
        RegisterA64 temp = tempFloat(OP_A(inst));
        build.fabs(inst.regA64, temp);
        break;
    }
    case IrCmd::SIGN_FLOAT:
    {
        inst.regA64 = regs.allocReuse(KindA64::s, index, {OP_A(inst)});

        RegisterA64 temp = tempFloat(OP_A(inst));
        RegisterA64 temp0 = regs.allocTemp(KindA64::s);
        RegisterA64 temp1 = regs.allocTemp(KindA64::s);

        build.fcmpz(temp);
        build.fmov(temp0, 0.0f);
        build.fmov(temp1, 1.0f);
        build.fcsel(inst.regA64, temp1, temp0, getConditionFP(IrCondition::Greater));
        build.fmov(temp1, -1.0f);
        build.fcsel(inst.regA64, temp1, inst.regA64, getConditionFP(IrCondition::Less));
        break;
    }
    case IrCmd::SELECT_NUM:
    {
        inst.regA64 = regs.allocReuse(KindA64::d, index, {OP_A(inst), OP_B(inst), OP_C(inst), OP_D(inst)});

        RegisterA64 temp1 = tempDouble(OP_A(inst));
        RegisterA64 temp2 = tempDouble(OP_B(inst));
        RegisterA64 temp3 = tempDouble(OP_C(inst));
        RegisterA64 temp4 = tempDouble(OP_D(inst));

        build.fcmp(temp3, temp4);
        build.fcsel(inst.regA64, temp2, temp1, getConditionFP(IrCondition::Equal));
        break;
    }
    case IrCmd::SELECT_INT64:
    {
        IrCondition cond = conditionOp(OP_E(inst));

        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst), OP_B(inst), OP_C(inst), OP_D(inst)});

        RegisterA64 temp1 = tempInt64(OP_A(inst));
        RegisterA64 temp2 = tempInt64(OP_B(inst));
        RegisterA64 temp3 = tempInt64(OP_C(inst));
        RegisterA64 temp4 = tempInt64(OP_D(inst));

        build.cmp(temp3, temp4);
        build.csel(inst.regA64, temp2, temp1, getConditionInt64(cond));
        break;
    }
    case IrCmd::SELECT_VEC:
    {
        // `OP_B(inst)` cannot be reused for return value, because it can be overwritten with A before the first usage
        inst.regA64 = regs.allocReuse(KindA64::q, index, {OP_A(inst), OP_C(inst), OP_D(inst)});

        RegisterA64 temp1 = regOp(OP_A(inst));
        RegisterA64 temp2 = regOp(OP_B(inst));
        RegisterA64 temp3 = regOp(OP_C(inst));
        RegisterA64 temp4 = regOp(OP_D(inst));

        RegisterA64 mask = regs.allocTemp(KindA64::q);

        // Evaluate predicate and calculate mask.
        build.fcmeq_4s(mask, temp3, temp4);
        // mov A to res register
        build.mov(inst.regA64, temp1);
        // If numbers are equal override A with B in res register.
        build.bit(inst.regA64, temp2, mask);
        break;
    }
    case IrCmd::SELECT_IF_TRUTHY:
    {
        inst.regA64 = regs.allocReg(KindA64::q, index);

        // Place lhs as the result, we will overwrite it with rhs if 'A' is falsy later
        build.mov(inst.regA64, regOp(OP_B(inst)));

        // Get rhs register early, so a potential restore happens on both sides of a conditional control flow
        RegisterA64 c = regOp(OP_C(inst));

        RegisterA64 temp = regs.allocTemp(KindA64::w);
        Label exit;

        // Check falsiness directly from tag (NIL = 0xffffff80, FALSE = 0xffffff81)
        build.umov_4s(temp, regOp(OP_A(inst)), 3);
        emitTestFalsyTagA64(build, temp, temp);
        build.b(ConditionA64::UnsignedGreater, exit); // Keep lhs if 'A' is truthy

        build.mov(inst.regA64, c);

        build.setLabel(exit);
        break;
    }
    case IrCmd::MULADD_VEC:
    {
        RegisterA64 tempA = regOp(OP_A(inst));
        RegisterA64 tempB = regOp(OP_B(inst));
        RegisterA64 tempC = regOp(OP_C(inst));

        if ((build.features & Feature_AdvSIMD) != 0)
        {
            inst.regA64 = regs.allocReuse(KindA64::q, index, {OP_C(inst)});
            if (inst.regA64 != tempC)
                build.mov(inst.regA64, tempC);
            build.fmla(inst.regA64, tempB, tempA);
        }
        else
        {
            inst.regA64 = regs.allocReg(KindA64::q, index);
            build.fmul(inst.regA64, tempB, tempA);
            build.fadd(inst.regA64, inst.regA64, tempC);
        }
        break;
    }
    case IrCmd::ADD_VEC:
    {
        inst.regA64 = regs.allocReuse(KindA64::q, index, {OP_A(inst), OP_B(inst)});

        build.fadd(inst.regA64, regOp(OP_A(inst)), regOp(OP_B(inst)));
        break;
    }
    case IrCmd::SUB_VEC:
    {
        inst.regA64 = regs.allocReuse(KindA64::q, index, {OP_A(inst), OP_B(inst)});

        build.fsub(inst.regA64, regOp(OP_A(inst)), regOp(OP_B(inst)));
        break;
    }
    case IrCmd::MUL_VEC:
    {
        inst.regA64 = regs.allocReuse(KindA64::q, index, {OP_A(inst), OP_B(inst)});

        build.fmul(inst.regA64, regOp(OP_A(inst)), regOp(OP_B(inst)));
        break;
    }
    case IrCmd::DIV_VEC:
    {
        inst.regA64 = regs.allocReuse(KindA64::q, index, {OP_A(inst), OP_B(inst)});

        build.fdiv(inst.regA64, regOp(OP_A(inst)), regOp(OP_B(inst)));
        break;
    }
    case IrCmd::IDIV_VEC:
    {
        inst.regA64 = regs.allocReuse(KindA64::q, index, {OP_A(inst), OP_B(inst)});

        build.fdiv(inst.regA64, regOp(OP_A(inst)), regOp(OP_B(inst)));
        build.frintm(inst.regA64, inst.regA64);
        break;
    }
    case IrCmd::UNM_VEC:
    {
        inst.regA64 = regs.allocReuse(KindA64::q, index, {OP_A(inst)});

        build.fneg(inst.regA64, regOp(OP_A(inst)));
        break;
    }
    case IrCmd::MIN_VEC:
    {
        inst.regA64 = regs.allocReuse(KindA64::q, index, {OP_A(inst), OP_B(inst)});

        RegisterA64 temp1 = regOp(OP_A(inst));
        RegisterA64 temp2 = regOp(OP_B(inst));

        RegisterA64 mask = regs.allocTemp(KindA64::q);

        // b > a == a < b
        build.fcmgt_4s(mask, temp2, temp1);

        // If A is already at the target, select B where mask is 0
        if (inst.regA64 == temp1)
        {
            build.bif(inst.regA64, temp2, mask);
        }
        else
        {
            // Store B at the target unless it's there, select A where mask is 1
            if (inst.regA64 != temp2)
                build.mov(inst.regA64, temp2);

            build.bit(inst.regA64, temp1, mask);
        }
        break;
    }
    case IrCmd::MAX_VEC:
    {
        inst.regA64 = regs.allocReuse(KindA64::q, index, {OP_A(inst), OP_B(inst)});

        RegisterA64 temp1 = regOp(OP_A(inst));
        RegisterA64 temp2 = regOp(OP_B(inst));

        RegisterA64 mask = regs.allocTemp(KindA64::q);

        build.fcmgt_4s(mask, temp1, temp2);

        // If A is already at the target, select B where mask is 0
        if (inst.regA64 == temp1)
        {
            build.bif(inst.regA64, temp2, mask);
        }
        else
        {
            // Store B at the target unless it's there, select A where mask is 1
            if (inst.regA64 != temp2)
                build.mov(inst.regA64, temp2);

            build.bit(inst.regA64, temp1, mask);
        }
        break;
    }
    case IrCmd::FLOOR_VEC:
    {
        inst.regA64 = regs.allocReuse(KindA64::q, index, {OP_A(inst)});

        build.frintm(inst.regA64, regOp(OP_A(inst)));
        break;
    }
    case IrCmd::CEIL_VEC:
    {
        inst.regA64 = regs.allocReuse(KindA64::q, index, {OP_A(inst)});

        build.frintp(inst.regA64, regOp(OP_A(inst)));
        break;
    }
    case IrCmd::ABS_VEC:
    {
        inst.regA64 = regs.allocReuse(KindA64::q, index, {OP_A(inst)});
        build.fabs(inst.regA64, regOp(OP_A(inst)));
        break;
    }
    case IrCmd::DOT_VEC:
    {
        inst.regA64 = regs.allocReg(KindA64::s, index);

        RegisterA64 temp = regs.allocTemp(KindA64::q);
        RegisterA64 temps = castReg(KindA64::s, temp);
#if LUA_VECTOR_SIZE == 4
        RegisterA64 tempw = regs.allocTemp(KindA64::q);
        RegisterA64 tempws = castReg(KindA64::s, tempw);
#endif

        build.fmul(temp, regOp(OP_A(inst)), regOp(OP_B(inst)));

        if (LUA_VECTOR_SIZE == 4 || FFlag::LuauCodegenMultiLaneDot)
        {
            int lanes = intOp(OP_C(inst));
            CODEGEN_ASSERT(lanes == 3 || lanes == 4);

            if (lanes == 4)
            {
#if LUA_VECTOR_SIZE == 4
                // Match the VM's left-to-right four-lane reduction.
                build.dup_4s(tempw, temp, 3);
                build.faddp(inst.regA64, temps); // x+y
                build.dup_4s(temp, temp, 2);
                build.fadd(inst.regA64, inst.regA64, temps);  // +z
                build.fadd(inst.regA64, inst.regA64, tempws); // +w
#else
                build.faddp(temp, temp, temp);   // x+y, z+w
                build.faddp(inst.regA64, temps); // (x+y) + (z+w)
#endif
            }
            else
            {
                build.faddp(inst.regA64, temps); // x+y
                build.dup_4s(temp, temp, 2);
                build.fadd(inst.regA64, inst.regA64, temps); // +z
            }
        }
        else
        {
            build.faddp(inst.regA64, temps); // x+y
            build.dup_4s(temp, temp, 2);
            build.fadd(inst.regA64, inst.regA64, temps); // +z
        }
        break;
    }
    case IrCmd::EXTRACT_VEC:
    {
        inst.regA64 = regs.allocReg(KindA64::s, index);

        if (intOp(OP_B(inst)) == 0)
        {
            // Lane vN.s[0] can just be read directly as sN
            build.fmov(inst.regA64, castReg(KindA64::s, regOp(OP_A(inst))));
        }
        else
        {
            build.dup_4s(inst.regA64, regOp(OP_A(inst)), intOp(OP_B(inst)));
        }
        break;
    }
    case IrCmd::NOT_ANY:
    {
        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            // other cases should've been constant folded
            CODEGEN_ASSERT(tagOp(OP_A(inst)) == LUA_TBOOLEAN);
            inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_B(inst)});
            if (OP_B(inst).kind == IrOpKind::Constant)
                build.mov(inst.regA64, intOp(OP_B(inst)) == 0 ? 1 : 0);
            else
                build.eor(inst.regA64, regOp(OP_B(inst)), 1);
        }
        else
        {
            inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst)});
            emitTestFalsyTagA64(build, inst.regA64, regOp(OP_A(inst)));
            build.cset(inst.regA64, ConditionA64::UnsignedLessEqual);
        }
        break;
    }
    case IrCmd::CMP_INT:
    {
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst), OP_B(inst)});

        IrCondition cond = conditionOp(OP_C(inst));

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            if (unsigned(intOp(OP_A(inst))) <= AssemblyBuilderA64::kMaxImmediate)
                build.cmp(regOp(OP_B(inst)), uint16_t(intOp(OP_A(inst))));
            else
                build.cmp(regOp(OP_B(inst)), tempInt(OP_A(inst)));

            build.cset(inst.regA64, getInverseCondition(getConditionInt(cond)));
        }
        else if (OP_A(inst).kind == IrOpKind::Inst)
        {
            if (unsigned(intOp(OP_B(inst))) <= AssemblyBuilderA64::kMaxImmediate)
                build.cmp(regOp(OP_A(inst)), uint16_t(intOp(OP_B(inst))));
            else
                build.cmp(regOp(OP_A(inst)), tempInt(OP_B(inst)));

            build.cset(inst.regA64, getConditionInt(cond));
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        break;
    }
    case IrCmd::CMP_INT64:
    {
        inst.regA64 = regs.allocReg(KindA64::w, index);

        IrCondition cond = conditionOp(OP_C(inst));

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            if (uint64_t(int64Op(OP_A(inst))) <= AssemblyBuilderA64::kMaxImmediate)
                build.cmp(regOp(OP_B(inst)), uint16_t(int64Op(OP_A(inst))));
            else
                build.cmp(regOp(OP_B(inst)), tempInt64(OP_A(inst)));

            build.cset(inst.regA64, getInverseCondition(getConditionInt64(cond)));
        }
        else if (OP_A(inst).kind == IrOpKind::Inst)
        {
            if (OP_B(inst).kind == IrOpKind::Constant && uint64_t(int64Op(OP_B(inst))) <= AssemblyBuilderA64::kMaxImmediate)
                build.cmp(regOp(OP_A(inst)), uint16_t(int64Op(OP_B(inst))));
            else
                build.cmp(regOp(OP_A(inst)), tempInt64(OP_B(inst)));

            build.cset(inst.regA64, getConditionInt64(cond));
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        break;
    }
    case IrCmd::CMP_ANY:
    {
        CODEGEN_ASSERT(OP_A(inst).kind == IrOpKind::VmReg && OP_B(inst).kind == IrOpKind::VmReg);
        IrCondition cond = conditionOp(OP_C(inst));

        inst.regA64 = regs.allocReg(KindA64::w, index);

        Label skip, exit;

        // For equality comparison, 'luaV_equalval' expects tag to be equal before the call
        if (cond == IrCondition::Equal)
        {
            static_assert(
                offsetof(TValue, value) == 0 && offsetof(TValue, extra) == 8 && offsetof(TValue, tt) == 12 && sizeof(TValue) == 16,
                "CMP_ANY inline fast path expects 16-byte TValue with value@0, extra@8, tt@12"
            );
            static_assert(
                offsetof(LuauExtState, ludmt) % 8 == 0 && offsetof(LuauExtState, ludmt) <= AddressA64::kMaxOffset * 8,
                "LuauExtState::ludmt must fit in scaled 8-byte A64 immediate offset"
            );
            static_assert(LUA_UDATA_CAP_NO_MT == (1u << 1), "LUA_UDATA_CAP_NO_MT bit index mismatch");

            RegisterA64 tempaX = regs.allocTemp(KindA64::x);
            RegisterA64 tempbX = regs.allocTemp(KindA64::x);
            RegisterA64 tmpX = regs.allocTemp(KindA64::x);
            RegisterA64 tempa = castReg(KindA64::w, tempaX);
            RegisterA64 tempb = castReg(KindA64::w, tempbX);
            RegisterA64 tmpW = castReg(KindA64::w, tmpX);

            int regA = vmRegOp(OP_A(inst));
            int regB = vmRegOp(OP_B(inst));

            emitLoadTagA64(build, tempaX, mem(rBase, regA * int(sizeof(TValue)) + kTagLoadOffset));
            emitLoadTagA64(build, tempbX, mem(rBase, regB * int(sizeof(TValue)) + kTagLoadOffset));
            build.cmp(tempa, tempb);

            Label sameTag, doCall;
            build.b(ConditionA64::Equal, sameTag);

#if LUA_VECTOR_DOUBLE == 0
            Label checkUdata;
            // Two vectors with different w lanes have different raw tt words and still need luaV_equalval (e.g. +0.0 vs -0.0).
            emitTestVectorTagA64(build, tempa);
            build.b(ConditionA64::CarrySet, checkUdata);

            emitTestVectorTagA64(build, tempb);
            build.b(ConditionA64::CarryClear, doCall);
            build.b(skip);

            build.setLabel(checkUdata);
#endif
            Label checkObject, checkLud;
            // Two userdata values with distinct fast/extra/generic tags may still share a metatable with __eq.
            emitJumpIfNotUdataTagA64(build, tmpW, tempa, checkObject);
            if (function.envInfo.hasNoMtUdata)
            {
                // If either operand is an immutable userdata with LUA_UDATA_CAP_NO_MT and distinct raw tags,
                // get_compTM is NULL and distinct raw tags guarantee distinct Udata* pointers.
                Label checkAExtra, checkB, checkBExtra;
                build.add(tmpW, tempa, uint16_t(0u - LUA_NANTAG_FAST_UDATA_BASE));
                build.cmp(tmpW, uint16_t(LUA_NANTAG_FAST_UDATA_COUNT));
                build.b(ConditionA64::UnsignedLess, checkAExtra);
                build.cmn(tempa, uint16_t(0u - LUA_NANTAG_UDATA_EXTRA));
                build.b(ConditionA64::NotEqual, checkB);

                build.setLabel(checkAExtra);
                build.ldr(tmpW, mem(rBase, regA * int(sizeof(TValue)) + int(offsetof(TValue, extra))));
                build.tbnz(tmpW, 9, skip);

                build.setLabel(checkB);
                emitJumpIfNotUdataTagA64(build, tmpW, tempb, skip);
                build.add(tmpW, tempb, uint16_t(0u - LUA_NANTAG_FAST_UDATA_BASE));
                build.cmp(tmpW, uint16_t(LUA_NANTAG_FAST_UDATA_COUNT));
                build.b(ConditionA64::UnsignedLess, checkBExtra);
                build.cmn(tempb, uint16_t(0u - LUA_NANTAG_UDATA_EXTRA));
                build.b(ConditionA64::NotEqual, doCall);

                build.setLabel(checkBExtra);
                build.ldr(tmpW, mem(rBase, regB * int(sizeof(TValue)) + int(offsetof(TValue, extra))));
                build.tbnz(tmpW, 9, skip);
                build.b(doCall);
            }
            else
            {
                emitJumpIfUdataTagA64(build, tmpW, tempb, doCall);
                build.b(skip);
            }

            build.setLabel(checkObject);
            // Two LuauObject instances with distinct fast/generic class slots may share an inherited __eq metamethod.
            emitJumpIfNotObjectTagA64(build, tempa, checkLud);
            emitJumpIfObjectTagA64(build, tempb, doCall);
            build.b(skip);

            build.setLabel(checkLud);
            // Two fast inline value userdata with distinct tags may still share a metatable with __eq.
            build.add(tempa, tempa, uint16_t(0u - LUA_NANTAG_FAST_LUD_BASE));
            build.cmp(tempa, uint16_t(LUA_NANTAG_FAST_LUD_COUNT));
            build.b(ConditionA64::UnsignedGreaterEqual, skip);
            build.add(tempb, tempb, uint16_t(0u - LUA_NANTAG_FAST_LUD_BASE));
            build.cmp(tempb, uint16_t(LUA_NANTAG_FAST_LUD_COUNT));
            build.b(ConditionA64::UnsignedGreaterEqual, skip);
            // Neither tag can invoke __eq if ext is absent or either tag's metatable lacks TM_EQ.
            build.ldr(tmpX, mem(rGlobalState, int32_t(offsetof(global_State, ext))));
            build.cbz(tmpX, skip);
            build.add(tempaX, tmpX, tempaX, 3);
            build.ldr(tempaX, mem(tempaX, int32_t(offsetof(LuauExtState, ludmt))));
            build.cbz(tempaX, skip);
            build.ldrb(tempa, mem(tempaX, int32_t(offsetof(LuaTable, tmcache))));
            build.tbnz(tempa, TM_EQ, skip);
            build.add(tempbX, tmpX, tempbX, 3);
            build.ldr(tempbX, mem(tempbX, int32_t(offsetof(LuauExtState, ludmt))));
            build.cbz(tempbX, skip);
            build.ldrb(tempb, mem(tempbX, int32_t(offsetof(LuaTable, tmcache))));
            build.tbnz(tempb, TM_EQ, skip);
            build.b(doCall);

            Label fastLudSameTag, fastLudCmp96;
            build.setLabel(fastLudSameTag);
            // tmpX already holds (a.tt - LUA_NANTAG_FAST_LUD_BASE) in 0..31 (zero-extended by 32-bit add).
            build.ldr(tempaX, mem(rGlobalState, int32_t(offsetof(global_State, ext))));
            build.cbz(tempaX, fastLudCmp96);
            build.add(tempaX, tempaX, tmpX, 3);
            build.ldr(tempaX, mem(tempaX, int32_t(offsetof(LuauExtState, ludmt))));
            build.cbz(tempaX, fastLudCmp96);
            build.ldrb(tempa, mem(tempaX, int32_t(offsetof(LuaTable, tmcache))));
            build.tbz(tempa, TM_EQ, doCall);

            build.setLabel(fastLudCmp96);
            build.ldr(tempaX, mem(rBase, regA * int(sizeof(TValue))));
            build.ldr(tempbX, mem(rBase, regB * int(sizeof(TValue))));
            build.cmp(tempaX, tempbX);
            build.b(ConditionA64::NotEqual, skip);
            // 8-byte aligned comparison of {extra, tt}; a.tt == b.tt already holds on sameTag.
            build.ldr(tempaX, mem(rBase, regA * int(sizeof(TValue)) + int(offsetof(TValue, extra))));
            build.ldr(tempbX, mem(rBase, regB * int(sizeof(TValue)) + int(offsetof(TValue, extra))));
            build.cmp(tempaX, tempbX);
            build.cset(inst.regA64, ConditionA64::Equal);
            build.b(exit);

            Label noMtUdataSameTag;
            if (function.envInfo.hasNoMtUdata)
            {
                build.setLabel(noMtUdataSameTag);
                build.ldr(tempa, mem(rBase, regA * int(sizeof(TValue)) + int(offsetof(TValue, extra))));
                build.ldr(tempb, mem(rBase, regB * int(sizeof(TValue)) + int(offsetof(TValue, extra))));
                build.orr(tmpW, tempa, tempb);
                build.tbz(tmpW, 9, doCall);
                build.ldr(tempaX, mem(rBase, regA * int(sizeof(TValue))));
                build.ldr(tempbX, mem(rBase, regB * int(sizeof(TValue))));
                build.cmp(tempaX, tempbX);
                build.cset(inst.regA64, ConditionA64::Equal);
                build.b(exit);
            }

            build.setLabel(sameTag);
            build.add(tmpW, tempa, uint16_t(0u - LUA_NANTAG_FAST_LUD_BASE));
            build.cmp(tmpW, uint16_t(LUA_NANTAG_FAST_LUD_COUNT));
            build.b(ConditionA64::UnsignedLess, fastLudSameTag);
            if (function.envInfo.hasNoMtUdata)
            {
                build.add(tmpW, tempa, uint16_t(0u - LUA_NANTAG_FAST_UDATA_BASE));
                build.cmp(tmpW, uint16_t(LUA_NANTAG_FAST_UDATA_COUNT));
                build.b(ConditionA64::UnsignedLess, noMtUdataSameTag);
                build.cmn(tempa, uint16_t(0u - LUA_NANTAG_UDATA_EXTRA));
                build.b(ConditionA64::Equal, noMtUdataSameTag);
            }

            build.setLabel(doCall);
            regs.freeTemp(tmpX);
            regs.freeTemp(tempbX);
            regs.freeTemp(tempaX);
        }

        // We have reserved the result register, so we can free it now so it is not recorded in the spill sequence
        regs.freeReg(inst.regA64);

        size_t spills = regs.spill(index, {}, /* keepLazyLocations */ true);

        build.mov(x0, rState);
        build.add(x1, rBase, uint16_t(vmRegOp(OP_A(inst)) * sizeof(TValue)));
        build.add(x2, rBase, uint16_t(vmRegOp(OP_B(inst)) * sizeof(TValue)));

        if (cond == IrCondition::LessEqual)
            build.ldr(x3, mem(rNativeContext, offsetof(NativeContext, luaV_lessequal)));
        else if (cond == IrCondition::Less)
            build.ldr(x3, mem(rNativeContext, offsetof(NativeContext, luaV_lessthan)));
        else if (cond == IrCondition::Equal)
            build.ldr(x3, mem(rNativeContext, offsetof(NativeContext, luaV_equalval)));
        else
            CODEGEN_ASSERT(!"Unsupported condition");

        build.blr(x3);

        if (inst.regA64 != w0)
            build.mov(inst.regA64, w0);

        inst.regA64 = regs.takeReg(inst.regA64, index);

        emitUpdateBase(build);

        regs.restore(spills);

        if (cond == IrCondition::Equal)
        {
            build.b(exit);
            build.setLabel(skip);

            build.mov(inst.regA64, 0);
            build.setLabel(exit);
        }

        // In case we made a call, skip high register bits clear, only consumer is JUMP_CMP_INT which doesn't read them
        break;
    }
    case IrCmd::CMP_TAG:
    {
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst), OP_B(inst)});

        IrCondition cond = conditionOp(OP_C(inst));
        CODEGEN_ASSERT(cond == IrCondition::Equal || cond == IrCondition::NotEqual);
        RegisterA64 aReg = noreg;
        RegisterA64 bReg = noreg;

        if (OP_A(inst).kind == IrOpKind::Inst)
        {
            aReg = regOp(OP_A(inst));
        }
        else if (OP_A(inst).kind == IrOpKind::VmReg)
        {
            RegisterA64 aRegX = regs.allocTemp(KindA64::x);
            emitLoadTagA64(build, aRegX, tempAddr(OP_A(inst), kTagLoadOffset));
            aReg = castReg(KindA64::w, aRegX);
        }
        else
        {
            CODEGEN_ASSERT(OP_A(inst).kind == IrOpKind::Constant);
        }

        if (OP_B(inst).kind == IrOpKind::Inst)
        {
            bReg = regOp(OP_B(inst));
        }
        else if (OP_B(inst).kind == IrOpKind::VmReg)
        {
            RegisterA64 bRegX = regs.allocTemp(KindA64::x);
            emitLoadTagA64(build, bRegX, tempAddr(OP_B(inst), kTagLoadOffset));
            bReg = castReg(KindA64::w, bRegX);
        }
        else
        {
            CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::Constant);
        }

        if (OP_A(inst).kind == IrOpKind::Constant || OP_B(inst).kind == IrOpKind::Constant)
        {
            uint8_t ctag = OP_A(inst).kind == IrOpKind::Constant ? tagOp(OP_A(inst)) : tagOp(OP_B(inst));
            RegisterA64 r = OP_A(inst).kind == IrOpKind::Constant ? bReg : aReg;
            if (ctag == LUA_TLIGHTUSERDATA)
            {
                RegisterA64 tmp = regs.allocTemp(KindA64::w);
                emitCmpLudTagA64(build, inst.regA64, tmp, r, cond == IrCondition::Equal);
            }
            else if (ctag == LUA_TUSERDATA)
            {
                RegisterA64 tmp = regs.allocTemp(KindA64::w);
                emitCmpUdataTagA64(build, inst.regA64, tmp, r, cond == IrCondition::Equal);
            }
            else if (ctag == LUA_TOBJECT)
            {
                RegisterA64 tmp = regs.allocTemp(KindA64::w);
                emitCmpObjectTagA64(build, inst.regA64, tmp, r, cond == IrCondition::Equal);
            }
            else
            {
                ConditionA64 eqCond = emitTestConstTag(r, ctag);
                build.cset(inst.regA64, cond == IrCondition::Equal ? eqCond : ConditionA64(int(eqCond) ^ 1));
            }
        }
        else
        {
            Label done;
            RegisterA64 decA = regs.allocTemp(KindA64::w);
            RegisterA64 decB = regs.allocTemp(KindA64::w);
            RegisterA64 tmp = regs.allocTemp(KindA64::w);

            build.cmp(aReg, bReg);
            build.b(ConditionA64::Equal, done);

            emitDecodeTagA64(build, decA, tmp, aReg);
            emitDecodeTagA64(build, decB, tmp, bReg);
            build.cmp(decA, decB);

            build.setLabel(done);
            build.cset(inst.regA64, getConditionInt(cond));
        }
        break;
    }
    case IrCmd::CMP_SPLIT_TVALUE:
    {
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst), OP_B(inst)});

        // Second operand of this instruction must be a constant
        // Without a constant type, we wouldn't know the correct way to compare the values at lowering time
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::Constant);

        IrCondition cond = conditionOp(OP_E(inst));
        CODEGEN_ASSERT(cond == IrCondition::Equal || cond == IrCondition::NotEqual);

        // Check tag equality first
        RegisterA64 temp = regs.allocTemp(KindA64::w);

        if (OP_A(inst).kind != IrOpKind::Constant)
        {
            ConditionA64 eqCond = emitTestConstTag(regOp(OP_A(inst)), tagOp(OP_B(inst)));
            build.cset(temp, cond == IrCondition::Equal ? eqCond : ConditionA64(int(eqCond) ^ 1));
        }
        else
        {
            // Constant folding had to handle different constant tags
            CODEGEN_ASSERT(tagOp(OP_A(inst)) == tagOp(OP_B(inst)));
        }

        if (tagOp(OP_B(inst)) == LUA_TBOOLEAN)
        {
            if (OP_C(inst).kind == IrOpKind::Constant)
            {
                CODEGEN_ASSERT(intOp(OP_C(inst)) == 0 || intOp(OP_C(inst)) == 1);
                build.cmp(regOp(OP_D(inst)), uint16_t(intOp(OP_C(inst)))); // swapped arguments
            }
            else if (OP_D(inst).kind == IrOpKind::Constant)
            {
                CODEGEN_ASSERT(intOp(OP_D(inst)) == 0 || intOp(OP_D(inst)) == 1);
                build.cmp(regOp(OP_C(inst)), uint16_t(intOp(OP_D(inst))));
            }
            else
            {
                build.cmp(regOp(OP_C(inst)), regOp(OP_D(inst)));
            }

            build.cset(inst.regA64, getConditionInt(cond));
        }
        else if (tagOp(OP_B(inst)) == LUA_TSTRING)
        {
            build.cmp(regOp(OP_C(inst)), regOp(OP_D(inst)));
            build.cset(inst.regA64, getConditionInt(cond));
        }
        else if (tagOp(OP_B(inst)) == LUA_TNUMBER)
        {
            RegisterA64 temp1 = tempDouble(OP_C(inst));
            RegisterA64 temp2 = tempDouble(OP_D(inst));

            build.fcmp(temp1, temp2);
            build.cset(inst.regA64, getConditionFP(cond));
        }
        else
        {
            CODEGEN_ASSERT(!"unsupported type tag in CMP_SPLIT_TVALUE");
        }

        if (OP_A(inst).kind != IrOpKind::Constant)
        {
            if (cond == IrCondition::Equal)
                build.and_(inst.regA64, inst.regA64, temp);
            else
                build.orr(inst.regA64, inst.regA64, temp);
        }
        break;
    }
    case IrCmd::JUMP:
        if (OP_A(inst).kind == IrOpKind::Undef || OP_A(inst).kind == IrOpKind::VmExit)
        {
            Label fresh;
            build.b(getTargetLabel(OP_A(inst), index, fresh));
            finalizeTargetLabel(OP_A(inst), index, fresh);
        }
        else
        {
            jumpOrFallthrough(blockOp(OP_A(inst)), next);
        }
        break;
    case IrCmd::JUMP_IF_TRUTHY:
    {
        RegisterA64 tempX = regs.allocTemp(KindA64::x);
        RegisterA64 temp = castReg(KindA64::w, tempX);
        emitLoadTagA64(build, tempX, tempAddr(OP_A(inst), kTagLoadOffset));
        emitTestFalsyTagA64(build, temp, temp);
        emitCondBranch(ConditionA64::UnsignedGreater, OP_B(inst), OP_C(inst), next);
        break;
    }
    case IrCmd::JUMP_IF_FALSY:
    {
        RegisterA64 tempX = regs.allocTemp(KindA64::x);
        RegisterA64 temp = castReg(KindA64::w, tempX);
        emitLoadTagA64(build, tempX, tempAddr(OP_A(inst), kTagLoadOffset));
        emitTestFalsyTagA64(build, temp, temp);
        emitCondBranch(ConditionA64::UnsignedLessEqual, OP_B(inst), OP_C(inst), next);
        break;
    }
    case IrCmd::JUMP_EQ_LCLOSURE:
    {
        RegisterA64 tempX = regs.allocTemp(KindA64::x);
        RegisterA64 temp = castReg(KindA64::w, tempX);
        emitLoadTagA64(build, tempX, tempAddr(OP_A(inst), kTagLoadOffset));
        build.cmn(temp, uint16_t(0u - LUA_NANTAG_LCLOSURE));
        emitCondBranch(ConditionA64::Equal, OP_B(inst), OP_C(inst), next);
        break;
    }
    case IrCmd::JUMP_EQ_TAG:
    {
        RegisterA64 aReg = noreg;
        RegisterA64 bReg = noreg;

        if (OP_A(inst).kind == IrOpKind::Inst)
        {
            aReg = regOp(OP_A(inst));
        }
        else if (OP_A(inst).kind == IrOpKind::VmReg)
        {
            RegisterA64 aRegX = regs.allocTemp(KindA64::x);
            emitLoadTagA64(build, aRegX, tempAddr(OP_A(inst), kTagLoadOffset));
            aReg = castReg(KindA64::w, aRegX);
        }
        else
        {
            CODEGEN_ASSERT(OP_A(inst).kind == IrOpKind::Constant);
        }

        if (OP_B(inst).kind == IrOpKind::Inst)
        {
            bReg = regOp(OP_B(inst));
        }
        else if (OP_B(inst).kind == IrOpKind::VmReg)
        {
            RegisterA64 bRegX = regs.allocTemp(KindA64::x);
            emitLoadTagA64(build, bRegX, tempAddr(OP_B(inst), kTagLoadOffset));
            bReg = castReg(KindA64::w, bRegX);
        }
        else
        {
            CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::Constant);
        }

        if (OP_A(inst).kind == IrOpKind::Constant || OP_B(inst).kind == IrOpKind::Constant)
        {
            uint8_t ctag = OP_A(inst).kind == IrOpKind::Constant ? tagOp(OP_A(inst)) : tagOp(OP_B(inst));
            RegisterA64 r = OP_A(inst).kind == IrOpKind::Constant ? bReg : aReg;
            if (ctag == LUA_TLIGHTUSERDATA)
            {
                RegisterA64 tmp = regs.allocTemp(KindA64::w);
                if (isFallthroughBlock(blockOp(OP_D(inst)), next))
                {
                    emitJumpIfLudTagA64(build, tmp, r, labelOp(OP_C(inst)));
                    jumpOrFallthrough(blockOp(OP_D(inst)), next);
                }
                else
                {
                    emitJumpIfNotLudTagA64(build, tmp, r, labelOp(OP_D(inst)));
                    jumpOrFallthrough(blockOp(OP_C(inst)), next);
                }
            }
            else if (ctag == LUA_TUSERDATA)
            {
                RegisterA64 tmp = regs.allocTemp(KindA64::w);
                if (isFallthroughBlock(blockOp(OP_D(inst)), next))
                {
                    emitJumpIfUdataTagA64(build, tmp, r, labelOp(OP_C(inst)));
                    jumpOrFallthrough(blockOp(OP_D(inst)), next);
                }
                else
                {
                    emitJumpIfNotUdataTagA64(build, tmp, r, labelOp(OP_D(inst)));
                    jumpOrFallthrough(blockOp(OP_C(inst)), next);
                }
            }
            else if (ctag == LUA_TOBJECT)
            {
                if (isFallthroughBlock(blockOp(OP_D(inst)), next))
                {
                    emitJumpIfObjectTagA64(build, r, labelOp(OP_C(inst)));
                    jumpOrFallthrough(blockOp(OP_D(inst)), next);
                }
                else
                {
                    emitJumpIfNotObjectTagA64(build, r, labelOp(OP_D(inst)));
                    jumpOrFallthrough(blockOp(OP_C(inst)), next);
                }
            }
            else
            {
                ConditionA64 eqCond = emitTestConstTag(r, ctag);
                emitCondBranch(eqCond, OP_C(inst), OP_D(inst), next);
            }
        }
        else
        {
            RegisterA64 decA = regs.allocTemp(KindA64::w);
            RegisterA64 decB = regs.allocTemp(KindA64::w);
            RegisterA64 tmp = regs.allocTemp(KindA64::w);

            build.cmp(aReg, bReg);
            build.b(ConditionA64::Equal, labelOp(OP_C(inst)));

            emitDecodeTagA64(build, decA, tmp, aReg);
            emitDecodeTagA64(build, decB, tmp, bReg);
            build.cmp(decA, decB);
            emitCondBranch(ConditionA64::Equal, OP_C(inst), OP_D(inst), next);
        }
        break;
    }
    case IrCmd::JUMP_CMP_INT:
    {
        IrCondition cond = conditionOp(OP_C(inst));

        if (cond == IrCondition::Equal && intOp(OP_B(inst)) == 0)
        {
            build.cbz(regOp(OP_A(inst)), labelOp(OP_D(inst)));
        }
        else if (cond == IrCondition::NotEqual && intOp(OP_B(inst)) == 0)
        {
            build.cbnz(regOp(OP_A(inst)), labelOp(OP_D(inst)));
        }
        else
        {
            CODEGEN_ASSERT(unsigned(intOp(OP_B(inst))) <= AssemblyBuilderA64::kMaxImmediate);
            build.cmp(regOp(OP_A(inst)), uint16_t(intOp(OP_B(inst))));
            build.b(getConditionInt(cond), labelOp(OP_D(inst)));
        }
        jumpOrFallthrough(blockOp(OP_E(inst)), next);
        break;
    }
    case IrCmd::JUMP_CMP_INT64:
    {
        IrCondition cond = conditionOp(OP_C(inst));

        // Constant propagation can place a constant on either side and every form below compares against the right
        // operand, so the operands are swapped and the condition inverted, like CMP_INT64 does. Equal and NotEqual
        // are unchanged by that inversion, so the zero forms below still test the original condition.
        IrOp lhs = OP_A(inst);
        IrOp rhs = OP_B(inst);
        bool swapped = lhs.kind == IrOpKind::Constant;

        if (swapped)
        {
            lhs = OP_B(inst);
            rhs = OP_A(inst);
        }

        if (cond == IrCondition::Equal && rhs.kind == IrOpKind::Constant && int64Op(rhs) == 0)
        {
            build.cbz(regOp(lhs), labelOp(OP_D(inst)));
        }
        else if (cond == IrCondition::NotEqual && rhs.kind == IrOpKind::Constant && int64Op(rhs) == 0)
        {
            build.cbnz(regOp(lhs), labelOp(OP_D(inst)));
        }
        else
        {
            if (rhs.kind == IrOpKind::Constant && uint64_t(int64Op(rhs)) <= AssemblyBuilderA64::kMaxImmediate)
                build.cmp(regOp(lhs), uint16_t(int64Op(rhs)));
            else
                build.cmp(regOp(lhs), tempInt64(rhs));

            ConditionA64 cc = getConditionInt64(cond);
            build.b(swapped ? getInverseCondition(cc) : cc, labelOp(OP_D(inst)));
        }
        jumpOrFallthrough(blockOp(OP_E(inst)), next);
        break;
    }
    case IrCmd::JUMP_EQ_POINTER:
        build.cmp(regOp(OP_A(inst)), regOp(OP_B(inst)));
        build.b(ConditionA64::Equal, labelOp(OP_C(inst)));
        jumpOrFallthrough(blockOp(OP_D(inst)), next);
        break;
    case IrCmd::JUMP_CMP_NUM:
    {
        IrCondition cond = conditionOp(OP_C(inst));

        if (OP_B(inst).kind == IrOpKind::Constant && doubleOp(OP_B(inst)) == 0.0)
        {
            RegisterA64 temp = tempDouble(OP_A(inst));

            build.fcmpz(temp);
        }
        else
        {
            RegisterA64 temp1 = tempDouble(OP_A(inst));
            RegisterA64 temp2 = tempDouble(OP_B(inst));

            build.fcmp(temp1, temp2);
        }

        build.b(getConditionFP(cond), labelOp(OP_D(inst)));
        jumpOrFallthrough(blockOp(OP_E(inst)), next);
        break;
    }
    case IrCmd::JUMP_CMP_FLOAT:
    {
        IrCondition cond = conditionOp(OP_C(inst));

        if (OP_B(inst).kind == IrOpKind::Constant && float(doubleOp(OP_B(inst))) == 0.0f)
        {
            RegisterA64 temp = tempFloat(OP_A(inst));

            build.fcmpz(temp);
        }
        else
        {
            RegisterA64 temp1 = tempFloat(OP_A(inst));
            RegisterA64 temp2 = tempFloat(OP_B(inst));

            build.fcmp(temp1, temp2);
        }

        build.b(getConditionFP(cond), labelOp(OP_D(inst)));
        jumpOrFallthrough(blockOp(OP_E(inst)), next);
        break;
    }
    case IrCmd::JUMP_FORN_LOOP_COND:
    {
        RegisterA64 index = tempDouble(OP_A(inst));
        RegisterA64 limit = tempDouble(OP_B(inst));
        RegisterA64 step = tempDouble(OP_C(inst));

        Label direct;

        // step > 0
        build.fcmpz(step);
        build.b(getConditionFP(IrCondition::Greater), direct);

        // !(limit <= index)
        build.fcmp(limit, index);
        build.b(getConditionFP(IrCondition::NotLessEqual), labelOp(OP_E(inst)));
        build.b(labelOp(OP_D(inst)));

        // !(index <= limit)
        build.setLabel(direct);

        build.fcmp(index, limit);
        build.b(getConditionFP(IrCondition::NotLessEqual), labelOp(OP_E(inst)));
        jumpOrFallthrough(blockOp(OP_D(inst)), next);
        break;
    }
    // IrCmd::JUMP_SLOT_MATCH implemented below
    case IrCmd::TABLE_LEN:
    {
        RegisterA64 reg = regOp(OP_A(inst)); // note: we need to call regOp before spill so that we don't do redundant reloads
        regs.spill(index, {reg});
        build.mov(x0, reg);
        build.ldr(x1, mem(rNativeContext, offsetof(NativeContext, luaH_getn)));
        build.blr(x1);

        inst.regA64 = regs.takeReg(w0, index);

        build.ubfx(inst.regA64, inst.regA64, 0, 32); // Ensure high register bits are cleared
        break;
    }
    case IrCmd::STRING_LEN:
    {
        inst.regA64 = regs.allocReg(KindA64::w, index);

        build.ldr(inst.regA64, mem(regOp(OP_A(inst)), offsetof(TString, len)));
        break;
    }
    case IrCmd::TABLE_SETNUM:
    {
        // note: we need to call regOp before spill so that we don't do redundant reloads
        RegisterA64 table = regOp(OP_A(inst));
        RegisterA64 key = regOp(OP_B(inst));
        RegisterA64 temp = regs.allocTemp(KindA64::w);

        regs.spill(index, {table, key});

        if (w1 != key)
        {
            build.mov(x1, table);
            build.mov(w2, key);
        }
        else
        {
            build.mov(temp, w1);
            build.mov(x1, table);
            build.mov(w2, temp);
        }

        build.mov(x0, rState);
        build.ldr(x3, mem(rNativeContext, offsetof(NativeContext, luaH_setnum)));
        build.blr(x3);
        inst.regA64 = regs.takeReg(x0, index);
        break;
    }
    case IrCmd::NEW_TABLE:
    {
        regs.spill(index);
        build.mov(x0, rState);
        build.mov(x1, uintOp(OP_A(inst)));
        build.mov(x2, uintOp(OP_B(inst)));
        build.ldr(x3, mem(rNativeContext, offsetof(NativeContext, luaH_new)));
        build.blr(x3);
        inst.regA64 = regs.takeReg(x0, index);
        break;
    }
    case IrCmd::DUP_TABLE:
    {
        RegisterA64 reg = regOp(OP_A(inst)); // note: we need to call regOp before spill so that we don't do redundant reloads
        regs.spill(index, {reg});
        build.mov(x1, reg);
        build.mov(x0, rState);
        build.ldr(x2, mem(rNativeContext, offsetof(NativeContext, luaH_clone)));
        build.blr(x2);
        inst.regA64 = regs.takeReg(x0, index);
        break;
    }
    case IrCmd::LOAD_UPVAL_CLASS:
    {
        inst.regA64 = regs.allocReg(KindA64::x, index);
        RegisterA64 tempW = regs.allocTemp(KindA64::w);

        Label fresh; // used when guard aborts execution or jumps to a VM exit
        Label& fail = getTargetLabel(OP_B(inst), index, fresh);

        int upvalOffset = int(offsetof(Closure, l.uprefs) + sizeof(TValue) * vmUpvalueOp(OP_A(inst)));
        if (unsigned(upvalOffset) <= AssemblyBuilderA64::kMaxImmediate)
        {
            build.add(inst.regA64, rClosure, uint16_t(upvalOffset));
        }
        else
        {
            build.mov(inst.regA64, upvalOffset);
            build.add(inst.regA64, rClosure, inst.regA64);
        }

        Label skip;
        build.ldr(tempW, mem(inst.regA64, offsetof(TValue, tt)));
        emitCompareTagA64(build, tempW, LUA_TUPVAL);
        build.b(ConditionA64::NotEqual, skip);

        build.ldr(inst.regA64, mem(inst.regA64, offsetof(TValue, value.gc)));
        build.ldr(inst.regA64, mem(inst.regA64, offsetof(UpVal, v)));
        build.ldr(tempW, mem(inst.regA64, offsetof(TValue, tt)));

        build.setLabel(skip);

        emitCompareTagA64(build, tempW, LUA_TCLASS);
        build.b(ConditionA64::NotEqual, fail);

        build.ldr(inst.regA64, mem(inst.regA64, offsetof(TValue, value.gc)));

        finalizeTargetLabel(OP_B(inst), index, fresh);
        break;
    }
    case IrCmd::TRY_NUM_TO_INDEX:
    {
        inst.regA64 = regs.allocReg(KindA64::w, index);
        RegisterA64 temp1 = tempDouble(OP_A(inst));
        Label fresh; // used when guard aborts execution or jumps to a VM exit
        Label& fail = getTargetLabel(OP_B(inst), index, fresh);

        if (build.features & Feature_JSCVT)
        {
            build.fjcvtzs(inst.regA64, temp1); // fjcvtzs sets PSTATE.Z (equal) iff conversion is exact
            build.b(ConditionA64::NotEqual, fail);
        }
        else
        {
            RegisterA64 temp2 = regs.allocTemp(KindA64::d);

            build.fcvtzs(inst.regA64, temp1);
            build.scvtf(temp2, inst.regA64);
            build.fcmp(temp1, temp2);
            build.b(ConditionA64::NotEqual, fail);
        }
        finalizeTargetLabel(OP_B(inst), index, fresh);
        break;
    }
    case IrCmd::TRY_CALL_FASTGETTM:
    {
        RegisterA64 temp1 = regs.allocTemp(KindA64::x);
        RegisterA64 temp2 = regs.allocTemp(KindA64::w);

        build.ldr(temp1, mem(regOp(OP_A(inst)), offsetof(LuaTable, metatable)));
        build.cbz(temp1, labelOp(OP_C(inst))); // no metatable

        build.ldrb(temp2, mem(temp1, offsetof(LuaTable, tmcache)));
        build.tst(temp2, 1 << intOp(OP_B(inst)));             // can't use tbz/tbnz because their jump offsets are too short
        build.b(ConditionA64::NotEqual, labelOp(OP_C(inst))); // Equal = Zero after tst; tmcache caches *absence* of metamethods

        inst.regA64 = regs.allocReg(KindA64::x, index);

        Label uncached, skip;
        build.ldrb(temp2, mem(temp1, offsetof(LuaTable, readonly)));
        build.tst(temp2, 2);
        build.b(ConditionA64::Equal, uncached);
        build.ldr(inst.regA64, mem(temp1, offsetof(LuaTable, array)));
        build.sub(inst.regA64, inst.regA64, uint16_t((1 + intOp(OP_B(inst))) * sizeof(TValue)));
        build.b(skip);
        build.setLabel(uncached);

        // we have reserved the result register, so we can free it now so it is not recorded in the spill sequence
        regs.freeReg(inst.regA64);

        size_t spills = regs.spill(index, {temp1}, /* keepLazyLocations */ true);

        build.mov(x0, temp1);
        build.mov(w1, intOp(OP_B(inst)));
        build.ldr(x2, mem(rGlobalState, offsetof(global_State, tmname) + intOp(OP_B(inst)) * sizeof(TString*)));
        build.ldr(x3, mem(rNativeContext, offsetof(NativeContext, luaT_gettm)));
        build.blr(x3);

        if (inst.regA64 != x0)
            build.mov(inst.regA64, x0);

        inst.regA64 = regs.takeReg(inst.regA64, index);

        regs.restore(spills); // need to restore before skip so that registers are in a consistent state

        build.cbz(inst.regA64, labelOp(OP_C(inst))); // no tag method
        build.setLabel(skip);
        break;
    }
    case IrCmd::NEW_USERDATA:
    {
        regs.spill(index);
        build.mov(x0, rState);
        build.mov(x1, intOp(OP_A(inst)));
        build.mov(x2, intOp(OP_B(inst)));
        build.ldr(x3, mem(rNativeContext, offsetof(NativeContext, newUserdata)));
        build.blr(x3);
        inst.regA64 = regs.takeReg(x0, index);
        break;
    }
    case IrCmd::STORE_DOUBLE_VEC:
#if LUA_VECTOR_DOUBLE == 1
    {
        int ra = vmRegOp(OP_A(inst));
        bool knownVec = (inst.doubleVecHint == DoubleVecHint::Vector);
        RegisterA64 lane = regs.allocTemp(KindA64::x);

        if (knownVec)
        {
            build.ldr(lane, mem(rBase, ra * sizeof(TValue) + offsetof(TValue, value)));
        }
        else
        {
            build.ldr(lane, mem(rState, offsetof(lua_State, stacklanes)));

            ColdVecStub stub;
            stub.kind = ColdVecStubKind::EnsureStackLanes;
            stub.outReg = lane;
            stub.pcpos = currBcPos;
            snapshotColdRegs(stub.liveGprMask, stub.liveSimdMask, lane);
            build.cbz(lane, stub.self);
            stub.resume = build.setLabel();
            coldVecStubs.push_back(stub);

            RegisterA64 tmp = regs.allocTemp(KindA64::x);
            build.ldr(tmp, mem(rState, offsetof(lua_State, stack)));
            build.sub(tmp, rBase, tmp);
            if (ra != 0)
                build.add(tmp, tmp, uint16_t(ra * sizeof(TValue)));
            build.add(lane, lane, tmp, 1);
            regs.freeTemp(tmp);
        }

        // Store register operands before constant operands so no temporary SIMD register competes with regOp restores under LimitRegs.
        for (int k = 0; k < 4; ++k)
        {
            IrOp comp = getOp(inst, 1 + k);
            if (comp.kind == IrOpKind::Inst)
                build.str(regOp(comp), mem(lane, k * 8));
        }

        RegisterA64 tmpD = noreg;
        RegisterA64 tmpX = noreg;
        bool hasLastConst = false;
        uint64_t lastConstBits = 0;
        for (int k = 0; k < 4; ++k)
        {
            IrOp comp = getOp(inst, 1 + k);
            if (comp.kind == IrOpKind::Constant)
            {
                double val = doubleOp(comp);
                uint64_t bits = getDoubleBits(val);
                if (bits == 0)
                {
                    build.str(xzr, mem(lane, k * 8));
                }
                else
                {
                    if (tmpD == noreg)
                        tmpD = regs.allocTemp(KindA64::d);
                    if (!hasLastConst || lastConstBits != bits)
                    {
                        if (AssemblyBuilderA64::isFmovSupportedFp64(val))
                            build.fmov(tmpD, val);
                        else
                        {
                            if (tmpX == noreg)
                                tmpX = regs.allocTemp(KindA64::x);
                            emitConstDoubleToRegA64(build, tmpD, tmpX, val);
                        }
                        hasLastConst = true;
                        lastConstBits = bits;
                    }
                    build.str(tmpD, mem(lane, k * 8));
                }
            }
        }
        if (tmpD != noreg)
            regs.freeTemp(tmpD);
        if (tmpX != noreg)
            regs.freeTemp(tmpX);

        if (!knownVec)
        {
            RegisterA64 tagTmp = regs.allocTemp(KindA64::x);
            build.str(lane, mem(rBase, ra * sizeof(TValue) + offsetof(TValue, value)));
            emitStoreTagImmA64(build, tagTmp, mem(rBase, ra * sizeof(TValue) + kTagLoadOffset), LUA_TVECTOR);
        }
        break;
    }
#else
        CODEGEN_ASSERT(!"STORE_DOUBLE_VEC is only used when LUA_VECTOR_DOUBLE == 1");
        break;
#endif
    case IrCmd::INT64_TO_NUM:
    {
        inst.regA64 = regs.allocReg(KindA64::d, index);
        RegisterA64 temp = tempInt64(OP_A(inst));
        build.scvtf(inst.regA64, temp);
        break;
    }
    case IrCmd::INT_TO_NUM:
    {
        inst.regA64 = regs.allocReg(KindA64::d, index);
        RegisterA64 temp = tempInt(OP_A(inst));
        build.scvtf(inst.regA64, temp);
        break;
    }
    case IrCmd::UINT_TO_NUM:
    {
        inst.regA64 = regs.allocReg(KindA64::d, index);
        RegisterA64 temp = tempInt(OP_A(inst));
        build.ucvtf(inst.regA64, temp);
        break;
    }
    case IrCmd::UINT_TO_FLOAT:
    {
        inst.regA64 = regs.allocReg(KindA64::s, index);
        RegisterA64 temp = tempInt(OP_A(inst));
        build.ucvtf(inst.regA64, temp);
        break;
    }
    case IrCmd::NUM_TO_INT:
    {
        inst.regA64 = regs.allocReg(KindA64::w, index);
        RegisterA64 temp = tempDouble(OP_A(inst));
        build.fcvtzs(inst.regA64, temp);
        break;
    }
    case IrCmd::NUM_TO_INT64:
    {
        inst.regA64 = regs.allocReg(KindA64::x, index);
        RegisterA64 temp = tempDouble(OP_A(inst));
        build.fcvtzs(inst.regA64, temp);
        break;
    }
    case IrCmd::NUM_TO_UINT:
    {
        inst.regA64 = regs.allocReg(KindA64::w, index);
        RegisterA64 temp = tempDouble(OP_A(inst));
        // note: we don't use fcvtzu for consistency with C++ code
        build.fcvtzs(castReg(KindA64::x, inst.regA64), temp);
        break;
    }
    case IrCmd::FLOAT_TO_NUM:
        inst.regA64 = regs.allocReg(KindA64::d, index);

        build.fcvt(inst.regA64, regOp(OP_A(inst)));
        break;
    case IrCmd::NUM_TO_FLOAT:
        inst.regA64 = regs.allocReg(KindA64::s, index);

        build.fcvt(inst.regA64, regOp(OP_A(inst)));
        break;
    case IrCmd::FLOAT_TO_VEC:
    {
        inst.regA64 = regs.allocReg(KindA64::q, index);

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            float value = float(doubleOp(OP_A(inst)));
            uint32_t asU32;
            static_assert(sizeof(asU32) == sizeof(value), "Expecting float to be 32-bit");
            memcpy(&asU32, &value, sizeof(value));

            if (AssemblyBuilderA64::isFmovSupportedFp32(value))
            {
                build.fmov(inst.regA64, value);
            }
            else
            {
                RegisterA64 temp = regs.allocTemp(KindA64::x);

#if LUA_VECTOR_DOUBLE == 0
                uint32_t vec[4] = {asU32, asU32, asU32, asU32};
#else
                uint32_t vec[4] = {asU32, asU32, asU32, LUA_VECTOR_SIZE == 4 ? asU32 : 0};
#endif
                build.adr(temp, vec, sizeof(vec), 4);
                build.ldr(inst.regA64, temp);
            }
        }
        else
        {
            RegisterA64 temp = tempFloat(OP_A(inst));

            build.dup_4s(inst.regA64, castReg(KindA64::q, temp), 0);
        }
        break;
    }
    case IrCmd::BUILD_VEC:
#if LUA_VECTOR_DOUBLE == 0
        inst.regA64 = regs.allocReg(KindA64::q, index);
        packFloat4(inst.regA64, OP_A(inst), OP_B(inst), OP_C(inst), OP_D(inst));
#else
        CODEGEN_ASSERT(!"BUILD_VEC is only used under (LUA_VECTOR_DOUBLE == 0)");
#endif
        break;
    case IrCmd::TAG_VECTOR:
    {
#if LUA_VECTOR_DOUBLE == 0
        inst.regA64 = regs.allocReuse(KindA64::q, index, {OP_A(inst)});
        RegisterA64 reg = regOp(OP_A(inst));
        if (vectorClampMaskOffset == 0)
        {
            uint32_t mask[4] = {0xffffffffu, 0xffffffffu, 0xffffffffu, LUA_NANTAG_MAX_INLINE_W};
            vectorClampMaskOffset = build.allocateConst16(mask);
        }
        RegisterA64 tempMask = regs.allocTemp(KindA64::q);
        RegisterA64 tempAddr = build.canLoadDataLiteral(vectorClampMaskOffset) ? noreg : regs.allocTemp(KindA64::x);
        build.ldrData16(tempMask, vectorClampMaskOffset, tempAddr);
        build.umin_4s(inst.regA64, reg, tempMask);
#else
        CODEGEN_ASSERT(!"TAG_VECTOR is only used for inline float vectors");
#endif
        break;
    }
    case IrCmd::TRUNCATE_UINT:
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst)});

        build.ubfx(castReg(KindA64::x, inst.regA64), castReg(KindA64::x, regOp(OP_A(inst))), 0, 32); // explicit uxtw
        break;
    case IrCmd::ADJUST_STACK_TO_REG:
    {
        RegisterA64 temp = regs.allocTemp(KindA64::x);

        if (OP_B(inst).kind == IrOpKind::Constant)
        {
            build.add(temp, rBase, uint16_t((vmRegOp(OP_A(inst)) + intOp(OP_B(inst))) * sizeof(TValue)));
            build.str(temp, mem(rState, offsetof(lua_State, top)));
        }
        else if (OP_B(inst).kind == IrOpKind::Inst)
        {
            build.add(temp, rBase, uint16_t(vmRegOp(OP_A(inst)) * sizeof(TValue)));
            build.add(temp, temp, regOp(OP_B(inst)), kTValueSizeLog2); // implicit uxtw
            build.str(temp, mem(rState, offsetof(lua_State, top)));
        }
        else
            CODEGEN_ASSERT(!"Unsupported instruction form");
        break;
    }
    case IrCmd::ADJUST_STACK_TO_TOP:
    {
        RegisterA64 temp = regs.allocTemp(KindA64::x);
        build.ldr(temp, mem(rState, offsetof(lua_State, ci)));
        build.ldr(temp, mem(temp, offsetof(CallInfo, top)));
        build.str(temp, mem(rState, offsetof(lua_State, top)));
        break;
    }
    case IrCmd::FASTCALL:
        regs.spill(index);

        error |= !emitBuiltin(build, function, regs, uintOp(OP_A(inst)), vmRegOp(OP_B(inst)), vmRegOp(OP_C(inst)), intOp(OP_D(inst)));
        break;
    case IrCmd::INVOKE_FASTCALL:
    {
        // We might need a temporary and we have to preserve it over the spill
        RegisterA64 temp = regs.allocTemp(KindA64::q);
        regs.spill(index, {temp});

        build.mov(x0, rState);
        build.add(x1, rBase, uint16_t(vmRegOp(OP_B(inst)) * sizeof(TValue)));
        build.add(x2, rBase, uint16_t(vmRegOp(OP_C(inst)) * sizeof(TValue)));
        build.mov(w3, intOp(OP_G(inst))); // nresults

        // 'E' argument can only be produced by LOP_FASTCALL3 lowering
        if (OP_E(inst).kind != IrOpKind::Undef)
        {
            CODEGEN_ASSERT(intOp(OP_F(inst)) == 3);

            build.ldr(x4, mem(rState, offsetof(lua_State, top)));

#if LUA_VECTOR_DOUBLE == 1
            auto copyFastcallArg = [&](int srcReg, int dstSlot)
            {
                Label vecCopy, done;
                emitLoadTagA64(build, x5, mem(rBase, srcReg * sizeof(TValue) + kTagLoadOffset));
                emitCompareTagA64(build, w5, LUA_TVECTOR);
                build.b(ConditionA64::Equal, vecCopy);
                build.ldr(temp, mem(rBase, srcReg * sizeof(TValue)));
                build.str(temp, mem(x4, dstSlot * sizeof(TValue)));
                build.b(done);

                build.setLabel(vecCopy);
                // Source is a live stack vector on L, so L->stacklanes is guaranteed non-null.
                // Destination L->top[dstSlot] is strictly past all frame registers, so src and dst never overlap.
                build.ldr(x5, mem(rState, offsetof(lua_State, stacklanes)));
                build.ldr(x6, mem(rState, offsetof(lua_State, stack)));
                build.sub(x6, x4, x6);
                if (dstSlot != 0)
                    build.add(x6, x6, uint16_t(dstSlot * sizeof(TValue)));
                build.add(x5, x5, x6, 1);
                build.ldr(x6, mem(rBase, srcReg * sizeof(TValue) + offsetof(TValue, value)));
                build.ldr(temp, mem(x6, 0));
                build.str(temp, mem(x5, 0));
                build.ldr(temp, mem(x6, 16));
                build.str(temp, mem(x5, 16));
                build.str(x5, mem(x4, dstSlot * sizeof(TValue) + offsetof(TValue, value)));
                emitStoreTagImmA64(build, x6, mem(x4, dstSlot * sizeof(TValue) + kTagLoadOffset), LUA_TVECTOR);

                build.setLabel(done);
            };
            copyFastcallArg(vmRegOp(OP_D(inst)), 0);
            copyFastcallArg(vmRegOp(OP_E(inst)), 1);
#else
            build.ldr(temp, mem(rBase, vmRegOp(OP_D(inst)) * sizeof(TValue)));
            build.str(temp, mem(x4, 0));

            build.ldr(temp, mem(rBase, vmRegOp(OP_E(inst)) * sizeof(TValue)));
            build.str(temp, mem(x4, sizeof(TValue)));
#endif
        }
        else
        {
            if (OP_D(inst).kind == IrOpKind::VmReg)
                build.add(x4, rBase, uint16_t(vmRegOp(OP_D(inst)) * sizeof(TValue)));
            else if (OP_D(inst).kind == IrOpKind::VmConst)
                emitAddOffset(build, x4, rConstants, vmConstOp(OP_D(inst)) * sizeof(TValue));
            else
                CODEGEN_ASSERT(OP_D(inst).kind == IrOpKind::Undef);
        }

        // nparams
        if (intOp(OP_F(inst)) == LUA_MULTRET)
        {
            // L->top - (ra + 1)
            build.ldr(x5, mem(rState, offsetof(lua_State, top)));
            build.sub(x5, x5, rBase);
            build.sub(x5, x5, uint16_t((vmRegOp(OP_B(inst)) + 1) * sizeof(TValue)));
            build.lsr(x5, x5, kTValueSizeLog2);
        }
        else
            build.mov(w5, intOp(OP_F(inst)));

        build.ldr(x6, mem(rNativeContext, offsetof(NativeContext, luauF_table) + uintOp(OP_A(inst)) * sizeof(luau_FastFunction)));
        build.blr(x6);

        inst.regA64 = regs.takeReg(w0, index);
        // Skipping high register bits clear, only consumer is CHECK_FASTCALL_RES which doesn't read them
        break;
    }
    case IrCmd::CHECK_FASTCALL_RES:
    {
        Label fresh; // used when guard aborts execution or jumps to a VM exit
        build.cmp(regOp(OP_A(inst)), uint16_t(0));
        build.b(ConditionA64::Less, getTargetLabel(OP_B(inst), index, fresh));
        finalizeTargetLabel(OP_B(inst), index, fresh);
        break;
    }

    case IrCmd::INVOKE_FASTPCALL:
    {
        regs.spill(index);

        // fastPcallSetup(L, ra, pfid, nparams, nresults)
        build.mov(x0, rState);
        build.add(x1, rBase, uint16_t(vmRegOp(OP_A(inst)) * sizeof(TValue)));
        build.mov(w2, uintOp(OP_B(inst)));
        build.mov(w3, intOp(OP_C(inst)));
        build.mov(w4, intOp(OP_D(inst)));
        build.ldr(x5, mem(rNativeContext, offsetof(NativeContext, fastPcallSetup)));
        build.blr(x5);

        emitUpdateBase(build);

        Label cont;

        build.cmp(w0, uint16_t(0));
        build.b(ConditionA64::Less, cont);                        // Continue to next instruction on -1
        build.b(ConditionA64::Greater, helpers.exitNoContinueVm); // Yield on 1

        // Continue Luau call on 0
        emitDispatchLuauCall(build, helpers);

        build.setLabel(cont);
        break;
    }
    case IrCmd::INVOKE_NAMECALL:
        regs.spill(index);
        emitFallback(build, offsetof(NativeContext, callNamecall), uintOp(OP_A(inst)));

        // reentry with x0=closure (NULL implies C function; CALL_FALLBACK_YIELD will trigger exit)
        build.cbnz(x0, helpers.continueCall);
        break;
    case IrCmd::DO_ARITH:
        regs.spill(index);
        build.mov(x0, rState);
        build.add(x1, rBase, uint16_t(vmRegOp(OP_A(inst)) * sizeof(TValue)));

        if (OP_B(inst).kind == IrOpKind::VmConst)
            emitAddOffset(build, x2, rConstants, vmConstOp(OP_B(inst)) * sizeof(TValue));
        else
            build.add(x2, rBase, uint16_t(vmRegOp(OP_B(inst)) * sizeof(TValue)));

        if (OP_C(inst).kind == IrOpKind::VmConst)
            emitAddOffset(build, x3, rConstants, vmConstOp(OP_C(inst)) * sizeof(TValue));
        else
            build.add(x3, rBase, uint16_t(vmRegOp(OP_C(inst)) * sizeof(TValue)));

        switch (TMS(intOp(OP_D(inst))))
        {
        case TM_ADD:
            build.ldr(x4, mem(rNativeContext, offsetof(NativeContext, luaV_doarithadd)));
            break;
        case TM_SUB:
            build.ldr(x4, mem(rNativeContext, offsetof(NativeContext, luaV_doarithsub)));
            break;
        case TM_MUL:
            build.ldr(x4, mem(rNativeContext, offsetof(NativeContext, luaV_doarithmul)));
            break;
        case TM_DIV:
            build.ldr(x4, mem(rNativeContext, offsetof(NativeContext, luaV_doarithdiv)));
            break;
        case TM_IDIV:
            build.ldr(x4, mem(rNativeContext, offsetof(NativeContext, luaV_doarithidiv)));
            break;
        case TM_MOD:
            build.ldr(x4, mem(rNativeContext, offsetof(NativeContext, luaV_doarithmod)));
            break;
        case TM_POW:
            build.ldr(x4, mem(rNativeContext, offsetof(NativeContext, luaV_doarithpow)));
            break;
        case TM_UNM:
            build.ldr(x4, mem(rNativeContext, offsetof(NativeContext, luaV_doarithunm)));
            break;
        default:
            CODEGEN_ASSERT(!"Invalid doarith helper operation tag");
            break;
        }

        build.blr(x4);

        emitUpdateBase(build);
        break;
    case IrCmd::DO_LEN:
        regs.spill(index);
        build.mov(x0, rState);
        build.add(x1, rBase, uint16_t(vmRegOp(OP_A(inst)) * sizeof(TValue)));
        build.add(x2, rBase, uint16_t(vmRegOp(OP_B(inst)) * sizeof(TValue)));
        build.ldr(x3, mem(rNativeContext, offsetof(NativeContext, luaV_dolen)));
        build.blr(x3);

        emitUpdateBase(build);
        break;
    case IrCmd::CONSTRUCT:
        regs.spill(index);
        build.mov(x0, rState);
        build.add(x1, rBase, uint16_t(vmRegOp(OP_A(inst)) * sizeof(TValue)));
        build.add(x2, rBase, uint16_t(vmRegOp(OP_B(inst)) * sizeof(TValue)));
        build.mov(w3, uintOp(OP_C(inst)));
        build.ldr(x4, mem(rNativeContext, offsetof(NativeContext, luaR_tryconstructobject)));
        build.blr(x4);

        emitUpdateBase(build);
        break;
    case IrCmd::GET_TABLE:
        regs.spill(index);
        build.mov(x0, rState);
        build.add(x1, rBase, uint16_t(vmRegOp(OP_B(inst)) * sizeof(TValue)));

        if (OP_C(inst).kind == IrOpKind::VmReg)
            build.add(x2, rBase, uint16_t(vmRegOp(OP_C(inst)) * sizeof(TValue)));
        else if (OP_C(inst).kind == IrOpKind::Constant)
        {
            TValue n = {};
            setnvalue(&n, uintOp(OP_C(inst)));
            build.adr(x2, &n, sizeof(n), 8);
        }
        else
            CODEGEN_ASSERT(!"Unsupported instruction form");

        build.add(x3, rBase, uint16_t(vmRegOp(OP_A(inst)) * sizeof(TValue)));
        build.ldr(x4, mem(rNativeContext, offsetof(NativeContext, luaV_gettable)));
        build.blr(x4);

        emitUpdateBase(build);
        break;
    case IrCmd::SET_TABLE:
        regs.spill(index);
        build.mov(x0, rState);
        build.add(x1, rBase, uint16_t(vmRegOp(OP_B(inst)) * sizeof(TValue)));

        if (OP_C(inst).kind == IrOpKind::VmReg)
            build.add(x2, rBase, uint16_t(vmRegOp(OP_C(inst)) * sizeof(TValue)));
        else if (OP_C(inst).kind == IrOpKind::Constant)
        {
            TValue n = {};
            setnvalue(&n, uintOp(OP_C(inst)));
            build.adr(x2, &n, sizeof(n), 8);
        }
        else
            CODEGEN_ASSERT(!"Unsupported instruction form");

        build.add(x3, rBase, uint16_t(vmRegOp(OP_A(inst)) * sizeof(TValue)));
        build.ldr(x4, mem(rNativeContext, offsetof(NativeContext, luaV_settable)));
        build.blr(x4);

        emitUpdateBase(build);
        break;
    case IrCmd::GET_CACHED_IMPORT:
    {
        regs.spill(index);

        Label skip, exit;

        RegisterA64 tempTag = regs.allocTemp(KindA64::w);

        AddressA64 addrConstTag = tempAddr(OP_B(inst), offsetof(TValue, tt));
        build.ldr(tempTag, addrConstTag);

        // If the constant for the import is set, we will use it directly, otherwise we have to call an import path lookup function
        emitJumpIfNotNilA64(build, tempTag, skip);

        {
            build.mov(x0, rState);
            build.add(x1, rBase, uint16_t(vmRegOp(OP_A(inst)) * sizeof(TValue)));
            build.mov(w2, importOp(OP_C(inst)));
            build.mov(w3, uintOp(OP_D(inst)));
            build.ldr(x4, mem(rNativeContext, offsetof(NativeContext, getImport)));
            build.blr(x4);

            emitUpdateBase(build);
            build.b(exit);
        }

        build.setLabel(skip);

        RegisterA64 tempTv = regs.allocTemp(KindA64::q);

        AddressA64 addrConst = tempAddr(OP_B(inst), 0);
        build.ldr(tempTv, addrConst);

#if LUA_VECTOR_DOUBLE == 1
        emitCompareTagA64(build, tempTag, LUA_TVECTOR);

        ColdVecStub stub;
        stub.kind = ColdVecStubKind::CopyVec2Stack;
        stub.srcValReg = tempTv;
        stub.dstDisp = vmRegOp(OP_A(inst));
        stub.pcpos = currBcPos;
        snapshotColdRegs(stub.liveGprMask, stub.liveSimdMask, tempTag);
        stub.liveSimdMask &= ~(1u << tempTv.index);

        build.b(ConditionA64::Equal, stub.self);
        AddressA64 addrReg = tempAddr(OP_A(inst), 0);
        build.str(tempTv, addrReg);
        stub.resume = build.setLabel();
        coldVecStubs.push_back(stub);
#else
        AddressA64 addrReg = tempAddr(OP_A(inst), 0);
        build.str(tempTv, addrReg);
#endif

        build.setLabel(exit);
        break;
    }
    case IrCmd::CONCAT:
        regs.spill(index);
        build.mov(x0, rState);
        build.mov(w1, uintOp(OP_B(inst)));
        build.mov(w2, vmRegOp(OP_A(inst)) + uintOp(OP_B(inst)) - 1);
        build.ldr(x3, mem(rNativeContext, offsetof(NativeContext, luaV_concat)));
        build.blr(x3);

        emitUpdateBase(build);
        break;
    case IrCmd::GET_UPVALUE:
    {
        inst.regA64 = regs.allocReg(KindA64::q, index);

        RegisterA64 temp1 = regs.allocTemp(KindA64::x);
        RegisterA64 temp2 = regs.allocTemp(KindA64::w);

        build.add(temp1, rClosure, uint16_t(offsetof(Closure, l.uprefs) + sizeof(TValue) * vmUpvalueOp(OP_A(inst))));

        // uprefs[] is either an actual value, or it points to UpVal object which has a pointer to value
        Label skip;
        build.ldr(temp2, mem(temp1, offsetof(TValue, tt)));
        emitCompareTagA64(build, temp2, LUA_TUPVAL);
        build.b(ConditionA64::NotEqual, skip);

        // UpVal.v points to the value (either on stack, or on heap inside each UpVal, but we can deref it unconditionally)
        build.ldr(temp1, mem(temp1, offsetof(TValue, value.gc)));
        build.ldr(temp1, mem(temp1, offsetof(UpVal, v)));

        build.setLabel(skip);

        build.ldr(inst.regA64, temp1);
        break;
    }
    case IrCmd::SET_UPVALUE:
    {
        RegisterA64 temp1 = regs.allocTemp(KindA64::x);
        RegisterA64 temp2 = regs.allocTemp(KindA64::x);

        // UpVal*
        build.ldr(temp1, mem(rClosure, offsetof(Closure, l.uprefs) + sizeof(TValue) * vmUpvalueOp(OP_A(inst)) + offsetof(TValue, value.gc)));

#if LUA_VECTOR_DOUBLE == 1
        if (inst.doubleVecHint != DoubleVecHint::NonVector)
        {
            RegisterA64 value = regOp(OP_B(inst));
            ColdVecStub stub;
            stub.kind = ColdVecStubKind::CopyVec2Upval;
            stub.ownerReg = temp1;
            stub.srcValReg = value;
            stub.pcpos = currBcPos;
            if (inst.doubleVecHint == DoubleVecHint::Vector)
            {
                snapshotColdRegs(stub.liveGprMask, stub.liveSimdMask, temp2);
                build.b(stub.self);
            }
            else
            {
                emitCompareDoubleVecTagAndJump(stub, OP_B(inst), value, index, temp2);
                build.ldr(temp2, mem(temp1, offsetof(UpVal, v)));
                build.str(value, temp2);
            }

            stub.resume = build.setLabel();
            coldVecStubs.push_back(stub);
        }
        else
#endif
        {
            build.ldr(temp2, mem(temp1, offsetof(UpVal, v)));
            build.str(regOp(OP_B(inst)), temp2);
        }

        if (OP_C(inst).kind == IrOpKind::Undef || isGCO(tagOp(OP_C(inst))))
        {
            RegisterA64 value = regOp(OP_B(inst));

            Label skip;
            checkObjectBarrierConditions(temp1, temp2, value, OP_B(inst), OP_C(inst).kind == IrOpKind::Undef ? -1 : tagOp(OP_C(inst)), skip);

            size_t spills = regs.spill(index, {temp1, value}, /* keepLazyLocations */ true);

            build.mov(x1, temp1);
            build.mov(x0, rState);
            build.fmov(x2, castReg(KindA64::d, value));
            build.ldr(x3, mem(rNativeContext, offsetof(NativeContext, luaC_barrierf)));
            build.blr(x3);

            regs.restore(spills); // need to restore before skip so that registers are in a consistent state

            // note: no emitUpdateBase necessary because luaC_ barriers do not reallocate stack
            build.setLabel(skip);
        }
        break;
    }
    case IrCmd::CHECK_TAG:
    {
        Label fresh; // used when guard aborts execution or jumps to a VM exit
        Label& fail = getTargetLabel(OP_C(inst), index, fresh);
        uint8_t ctag = tagOp(OP_B(inst));

        if (ctag == LUA_TLIGHTUSERDATA)
        {
            RegisterA64 tmp = regs.allocTemp(KindA64::w);
            emitJumpIfNotLudTagA64(build, tmp, regOp(OP_A(inst)), fail);
        }
        else if (ctag == LUA_TUSERDATA)
        {
            // CHECK_TAG(..., LUA_TUSERDATA) guards real heap Udata* consumers; exclude fat handles.
            RegisterA64 tmp = regs.allocTemp(KindA64::w);
            emitJumpIfNotRealUdataTagA64(build, tmp, regOp(OP_A(inst)), fail);
        }
        else if (ctag == LUA_TOBJECT)
        {
            emitJumpIfNotObjectTagA64(build, regOp(OP_A(inst)), fail);
        }
        else
        {
            ConditionA64 eqCond = emitTestConstTag(regOp(OP_A(inst)), ctag);
            build.b(ConditionA64(int(eqCond) ^ 1), fail);
        }

        finalizeTargetLabel(OP_C(inst), index, fresh);
        break;
    }
    case IrCmd::CHECK_TRUTHY:
    {
        // Constant tags which don't require boolean value check should've been removed in constant folding
        CODEGEN_ASSERT(OP_A(inst).kind != IrOpKind::Constant || tagOp(OP_A(inst)) == LUA_TBOOLEAN);

        Label fresh; // used when guard aborts execution or jumps to a VM exit
        Label& target = getTargetLabel(OP_C(inst), index, fresh);

        if (OP_A(inst).kind != IrOpKind::Constant)
        {
            RegisterA64 tmp = regs.allocTemp(KindA64::w);
            emitTestFalsyTagA64(build, tmp, regOp(OP_A(inst)));
            build.b(ConditionA64::UnsignedLessEqual, target);
        }
        else if (OP_B(inst).kind != IrOpKind::Constant)
        {
            build.cbz(regOp(OP_B(inst)), target);
        }
        else if (intOp(OP_B(inst)) == 0)
        {
            build.b(target);
        }

        finalizeTargetLabel(OP_C(inst), index, fresh);
        break;
    }
    case IrCmd::CHECK_READONLY:
    {
        Label fresh; // used when guard aborts execution or jumps to a VM exit
        RegisterA64 temp = regs.allocTemp(KindA64::w);
        build.ldrb(temp, mem(regOp(OP_A(inst)), offsetof(LuaTable, readonly)));
        build.cbnz(temp, getTargetLabel(OP_B(inst), index, fresh));
        finalizeTargetLabel(OP_B(inst), index, fresh);
        break;
    }
    case IrCmd::CHECK_NO_METATABLE:
    {
        Label fresh; // used when guard aborts execution or jumps to a VM exit
        RegisterA64 temp = regs.allocTemp(KindA64::x);
        build.ldr(temp, mem(regOp(OP_A(inst)), offsetof(LuaTable, metatable)));
        build.cbnz(temp, getTargetLabel(OP_B(inst), index, fresh));
        finalizeTargetLabel(OP_B(inst), index, fresh);
        break;
    }
    case IrCmd::CHECK_SAFE_ENV:
    {
        checkSafeEnv(OP_A(inst), index, next);
        break;
    }
    case IrCmd::CHECK_YIELDABLE:
    {
        Label fresh;
        Label& fail = getTargetLabel(OP_A(inst), index, fresh);

        RegisterA64 temp1 = regs.allocTemp(KindA64::w);
        RegisterA64 temp2 = regs.allocTemp(KindA64::w);

        build.ldrh(temp1, mem(rState, offsetof(lua_State, nCcalls)));
        build.ldrh(temp2, mem(rState, offsetof(lua_State, baseCcalls)));
        build.cmp(temp1, temp2);
        build.b(ConditionA64::Greater, fail);

        finalizeTargetLabel(OP_A(inst), index, fresh);
        break;
    }
    case IrCmd::CHECK_ARRAY_SIZE:
    {
        Label fresh; // used when guard aborts execution or jumps to a VM exit
        Label& fail = getTargetLabel(OP_C(inst), index, fresh);

        RegisterA64 temp = regs.allocTemp(KindA64::w);
        build.ldr(temp, mem(regOp(OP_A(inst)), offsetof(LuaTable, sizearray)));

        if (OP_B(inst).kind == IrOpKind::Inst)
        {
            build.cmp(temp, regOp(OP_B(inst)));
            build.b(ConditionA64::UnsignedLessEqual, fail);
        }
        else if (OP_B(inst).kind == IrOpKind::Constant)
        {
            if (intOp(OP_B(inst)) == 0)
            {
                build.cbz(temp, fail);
            }
            else if (size_t(intOp(OP_B(inst))) <= AssemblyBuilderA64::kMaxImmediate)
            {
                build.cmp(temp, uint16_t(intOp(OP_B(inst))));
                build.b(ConditionA64::UnsignedLessEqual, fail);
            }
            else
            {
                RegisterA64 temp2 = regs.allocTemp(KindA64::w);
                build.mov(temp2, intOp(OP_B(inst)));
                build.cmp(temp, temp2);
                build.b(ConditionA64::UnsignedLessEqual, fail);
            }
        }
        else
            CODEGEN_ASSERT(!"Unsupported instruction form");

        finalizeTargetLabel(OP_C(inst), index, fresh);
        break;
    }
    case IrCmd::JUMP_SLOT_MATCH:
    case IrCmd::CHECK_SLOT_MATCH:
    {
        Label fresh; // used when guard aborts execution or jumps to a VM exit
        const IrOp& mismatchOp = inst.cmd == IrCmd::JUMP_SLOT_MATCH ? OP_D(inst) : OP_C(inst);
        Label& mismatch = inst.cmd == IrCmd::JUMP_SLOT_MATCH ? (mismatchOp.kind == IrOpKind::Undef ? fresh : labelOp(mismatchOp))
                                                             : getTargetLabel(mismatchOp, index, fresh);

        RegisterA64 temp1 = regs.allocTemp(KindA64::x);
        RegisterA64 temp1w = castReg(KindA64::w, temp1);
        RegisterA64 temp2 = regs.allocTemp(KindA64::x);
        // Resolve constant address BEFORE restoring nodeReg so tempAddr cannot spill nodeReg under LimitRegs between branches.
        AddressA64 addr = tempAddr(OP_B(inst), offsetof(TValue, value));
        RegisterA64 nodeReg = regOp(OP_A(inst));
        if (inst.cmd == IrCmd::CHECK_SLOT_MATCH && mismatchOp.kind == IrOpKind::Block && blockOp(mismatchOp).kind == IrBlockKind::ExitSync)
        {
            exitSyncInstIdx = index;
            exitSyncAllocToken = regs.getAllocToken();
        }

        static_assert(offsetof(LuaNode, key.value) == offsetof(LuaNode, key) && kOffsetOfTKeyTagNext >= 8 && kOffsetOfTKeyTagNext < 16);
        build.ldp(temp1, temp2, mem(nodeReg, offsetof(LuaNode, key))); // load key.value into temp1 and key.tt (alongside other bits) into temp2
        build.ubfx(temp2, temp2, (kOffsetOfTKeyTagNext - 8) * 8, kTKeyTagBits); // .tt is right before .next, and 8 bytes are skipped by ldp
        build.cmp(temp2, uint16_t(LUA_TSTRING));
        build.b(ConditionA64::NotEqual, mismatch);

        build.ldr(temp2, addr);
        build.cmp(temp1, temp2);
        build.b(ConditionA64::NotEqual, mismatch);

        emitLoadTagA64(build, temp1, mem(nodeReg, offsetof(LuaNode, val) + kTagLoadOffset));
        emitJumpIfNilA64(build, temp1w, mismatch);

        if (inst.cmd == IrCmd::JUMP_SLOT_MATCH)
        {
            jumpOrFallthrough(blockOp(OP_C(inst)), next);
            if (fresh.id)
                emitAbort(build, fresh);
        }
        else
        {
            finalizeTargetLabel(mismatchOp, index, fresh);
        }
        break;
    }
    case IrCmd::CHECK_NODE_NO_NEXT:
    {
        Label fresh; // used when guard aborts execution or jumps to a VM exit
        RegisterA64 temp = regs.allocTemp(KindA64::w);

        build.ldr(temp, mem(regOp(OP_A(inst)), offsetof(LuaNode, key) + kOffsetOfTKeyTagNext));
        build.lsr(temp, temp, kTKeyTagBits);
        build.cbnz(temp, getTargetLabel(OP_B(inst), index, fresh));
        finalizeTargetLabel(OP_B(inst), index, fresh);
        break;
    }
    case IrCmd::CHECK_NODE_VALUE:
    {
        Label fresh; // used when guard aborts execution or jumps to a VM exit
        RegisterA64 temp = regs.allocTemp(KindA64::x);
        RegisterA64 tempw = castReg(KindA64::w, temp);

        emitLoadTagA64(build, temp, mem(regOp(OP_A(inst)), offsetof(LuaNode, val) + kTagLoadOffset));
        emitJumpIfNilA64(build, tempw, getTargetLabel(OP_B(inst), index, fresh));
        finalizeTargetLabel(OP_B(inst), index, fresh);
        break;
    }
    case IrCmd::CHECK_BUFFER_LEN:
    {
        int minOffset = intOp(OP_C(inst));
        int maxOffset = intOp(OP_D(inst));
        CODEGEN_ASSERT(minOffset < maxOffset);
        CODEGEN_ASSERT(minOffset >= -int(AssemblyBuilderA64::kMaxImmediate) && minOffset <= int(AssemblyBuilderA64::kMaxImmediate));

        int accessSize = maxOffset - minOffset;
        CODEGEN_ASSERT(accessSize > 0 && accessSize <= int(AssemblyBuilderA64::kMaxImmediate));

        // For jumps to exit sync blocks to work, we need the same register allocation state at each potential taken branch
        RegisterA64 regA = OP_A(inst).kind == IrOpKind::Inst ? regOp(OP_A(inst)) : noreg;
        RegisterA64 regB = OP_B(inst).kind == IrOpKind::Inst ? regOp(OP_B(inst)) : noreg;
        RegisterA64 regE = OP_E(inst).kind != IrOpKind::Undef ? regOp(OP_E(inst)) : noreg;
        RegisterA64 tempW1 = regs.allocTemp(KindA64::w);
        RegisterA64 tempW2 = regs.allocTemp(KindA64::w);
        RegisterA64 tempD = regs.allocTemp(KindA64::d);

        // Validate that we don't allocate anything else in this multi-branch instruction lowering
        exitSyncInstIdx = index;
        exitSyncAllocToken = regs.getAllocToken();

        Label fresh; // used when guard aborts execution or jumps to a VM exit
        Label& target = getTargetLabel(OP_F(inst), index, fresh);

        // Check if we are acting not only as a guard for the size, but as a guard that offset represents an exact integer
        if (OP_E(inst).kind != IrOpKind::Undef)
        {
            CODEGEN_ASSERT(getCmdValueKind(function.instOp(OP_B(inst)).cmd) == IrValueKind::Int);
            CODEGEN_ASSERT(!producesDirtyHighRegisterBits(function.instOp(OP_B(inst)).cmd)); // Ensure that high register bits are cleared

            if ((build.features & Feature_JSCVT) != 0)
            {
                RegisterA64 temp = tempW1;

                build.fjcvtzs(temp, regE); // fjcvtzs sets PSTATE.Z (equal) iff conversion is exact
                build.b(ConditionA64::NotEqual, target);
            }
            else
            {
                RegisterA64 temp = tempD;

                build.scvtf(temp, regB);
                build.fcmp(regE, temp);
                build.b(ConditionA64::NotEqual, target);
            }
        }

        RegisterA64 temp = tempW1;
        build.ldr(temp, mem(regA, offsetof(Buffer, len)));

        if (OP_B(inst).kind == IrOpKind::Inst)
        {
            CODEGEN_ASSERT(!producesDirtyHighRegisterBits(function.instOp(OP_B(inst)).cmd)); // Ensure that high register bits are cleared

            if (accessSize == 1 && minOffset == 0)
            {
                // fails if offset >= len
                build.cmp(temp, regB);
                build.b(ConditionA64::UnsignedLessEqual, target);
            }
            else if (minOffset >= 0 && maxOffset <= int(AssemblyBuilderA64::kMaxImmediate))
            {
                // fails if offset + size > len; we compute it as len - offset < size
                RegisterA64 tempx = castReg(KindA64::x, temp);
                build.sub(tempx, tempx, regB); // implicit uxtw
                build.cmp(tempx, uint16_t(maxOffset));
                build.b(ConditionA64::Less, target); // note: this is a signed 64-bit comparison so that out of bounds offset fails
            }
            else
            {
                RegisterA64 tempx = castReg(KindA64::x, temp);
                RegisterA64 temp2 = castReg(KindA64::x, tempW2);

                // Get the base offset in 32 bits
                if (minOffset >= 0)
                    build.add(castReg(KindA64::w, temp2), regB, uint16_t(minOffset));
                else
                    build.sub(castReg(KindA64::w, temp2), regB, uint16_t(-minOffset));

                // fail if uint64_t(uint32_t(offset + minOffset)) + accessSize > length
                build.add(temp2, temp2, uint16_t(accessSize));
                build.cmp(temp2, tempx);
                build.b(ConditionA64::UnsignedGreater, target);
            }
        }
        else if (OP_B(inst).kind == IrOpKind::Constant)
        {
            int offset = intOp(OP_B(inst));
            int endOffset = maxOffset;
            ConditionA64 failCond = ConditionA64::UnsignedLess;

            // Constant folding can take care of it, but for safety we avoid overflow/underflow cases here
            if (offset < 0 || offset + minOffset < 0 || unsigned(offset) + unsigned(endOffset) >= unsigned(INT_MAX))
            {
                build.b(target);
            }
            else if (offset + endOffset <= int(AssemblyBuilderA64::kMaxImmediate))
            {
                build.cmp(temp, uint16_t(offset + endOffset));
                build.b(failCond, target);
            }
            else
            {
                RegisterA64 temp2 = tempW2;
                build.mov(temp2, offset + endOffset);
                build.cmp(temp, temp2);
                build.b(failCond, target);
            }
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        finalizeTargetLabel(OP_F(inst), index, fresh);
        break;
    }
    case IrCmd::CHECK_USERDATA_TAG:
    {
        CODEGEN_ASSERT(unsigned(intOp(OP_B(inst))) <= AssemblyBuilderA64::kMaxImmediate);

        Label fresh; // used when guard aborts execution or jumps to a VM exit
        Label& fail = getTargetLabel(OP_C(inst), index, fresh);
        RegisterA64 temp = regs.allocTemp(KindA64::w);
        build.ldrb(temp, mem(regOp(OP_A(inst)), offsetof(Udata, tag)));
        build.cmp(temp, uint16_t(intOp(OP_B(inst))));
        build.b(ConditionA64::NotEqual, fail);
        finalizeTargetLabel(OP_C(inst), index, fresh);
        break;
    }
    case IrCmd::CHECK_FAST_UDATA_TAG:
    {
        int tag = intOp(OP_B(inst));
        CODEGEN_ASSERT(function.envInfo.isUdataImmutable(tag));
        uint8_t slot = function.envInfo.udataFastSlot[tag];

        Label fresh; // used when guard aborts execution or jumps to a VM exit
        Label& fail = getTargetLabel(OP_C(inst), index, fresh);
        if (slot < LUA_UTAG_FAST_SLOTS)
        {
            RegisterA64 tempX = regs.allocTemp(KindA64::x);
            RegisterA64 tempW = castReg(KindA64::w, tempX);
            emitLoadTagA64(build, tempX, tempAddr(OP_A(inst), kTagLoadOffset));
            build.cmn(tempW, uint16_t(0u - (LUA_NANTAG_FAST_UDATA_BASE | uint32_t(slot))));
            build.b(ConditionA64::NotEqual, fail);
        }
        else
        {
            RegisterA64 tempX = regs.allocTemp(KindA64::x);
            RegisterA64 tempW = castReg(KindA64::w, tempX);
            RegisterA64 tagX = regs.allocTemp(KindA64::x);
            RegisterA64 tagW = castReg(KindA64::w, tagX);
            build.ldr(tempX, tempAddr(OP_A(inst), offsetof(TValue, extra)));
            build.lsr(tagX, tempX, 32);
            build.cmn(tagW, uint16_t(0u - LUA_NANTAG_UDATA_EXTRA));
            build.b(ConditionA64::NotEqual, fail);
            build.ubfx(tempW, tempW, 0, 8);
            build.cmp(tempW, uint16_t(tag));
            build.b(ConditionA64::NotEqual, fail);
        }
        finalizeTargetLabel(OP_C(inst), index, fresh);
        break;
    }
    case IrCmd::CHECK_FAST_LUD_TAG:
    {
        int tag = intOp(OP_B(inst));
        CODEGEN_ASSERT(unsigned(tag) < LUA_LUTAG_FAST_LIMIT);

        Label fresh; // used when guard aborts execution or jumps to a VM exit
        Label& fail = getTargetLabel(OP_C(inst), index, fresh);
        RegisterA64 tempX = regs.allocTemp(KindA64::x);
        RegisterA64 tempW = castReg(KindA64::w, tempX);
        emitLoadTagA64(build, tempX, tempAddr(OP_A(inst), kTagLoadOffset));
        build.cmn(tempW, uint16_t(0u - (LUA_NANTAG_FAST_LUD_BASE | uint32_t(tag))));
        build.b(ConditionA64::NotEqual, fail);
        finalizeTargetLabel(OP_C(inst), index, fresh);
        break;
    }
    case IrCmd::CHECK_FATHANDLE_KIND:
    {
        int kind = intOp(OP_B(inst));
        CODEGEN_ASSERT(unsigned(kind) < LUA_FATHANDLE_KIND_LIMIT);

        Label fresh; // used when guard aborts execution or jumps to a VM exit
        Label& fail = getTargetLabel(OP_C(inst), index, fresh);
        RegisterA64 tempX = regs.allocTemp(KindA64::x);
        RegisterA64 tempW = castReg(KindA64::w, tempX);
        emitLoadTagA64(build, tempX, tempAddr(OP_A(inst), kTagLoadOffset));
        build.cmn(tempW, uint16_t(0u - (LUA_NANTAG_FATHANDLE_BASE | uint32_t(kind))));
        build.b(ConditionA64::NotEqual, fail);
        finalizeTargetLabel(OP_C(inst), index, fresh);
        break;
    }
    case IrCmd::CHECK_FAST_OBJECT_SLOT:
    {
        int slot = intOp(OP_B(inst));
        CODEGEN_ASSERT(unsigned(slot) < LUA_OBJECT_FAST_SLOTS);

        Label fresh; // used when guard aborts execution or jumps to a VM exit
        Label& fail = getTargetLabel(OP_C(inst), index, fresh);
        RegisterA64 tempX = regs.allocTemp(KindA64::x);
        RegisterA64 tempW = castReg(KindA64::w, tempX);
        emitLoadTagA64(build, tempX, tempAddr(OP_A(inst), kTagLoadOffset));
        build.cmn(tempW, uint16_t(0u - (LUA_NANTAG_FAST_OBJECT_BASE | uint32_t(slot))));
        build.b(ConditionA64::NotEqual, fail);
        finalizeTargetLabel(OP_C(inst), index, fresh);
        break;
    }
    case IrCmd::CHECK_OBJECT_CLASS:
    {
        Label fresh; // used when guard aborts execution or jumps to a VM exit
        Label& fail = getTargetLabel(OP_C(inst), index, fresh);

        RegisterA64 cls = regOp(OP_B(inst));
        RegisterA64 tempTagX = regs.allocTemp(KindA64::x);
        RegisterA64 tempTagW = castReg(KindA64::w, tempTagX);
        RegisterA64 tempFastTagW = regs.allocTemp(KindA64::w);

        build.ldr(tempFastTagW, mem(cls, offsetof(LuauClass, fasttag)));
        emitLoadTagA64(build, tempTagX, tempAddr(OP_A(inst), kTagLoadOffset));
        build.cmp(tempTagW, tempFastTagW);
        build.b(ConditionA64::NotEqual, fail);

        finalizeTargetLabel(OP_C(inst), index, fresh);
        break;
    }
    case IrCmd::CHECK_CMP_NUM:
    {
        IrCondition cond = conditionOp(OP_C(inst));
        Label fresh; // used when guard aborts execution or jumps to a VM exit
        Label& fail = getTargetLabel(OP_D(inst), index, fresh);

        RegisterA64 tempA = tempDouble(OP_A(inst));

        build.fcmp(tempA, tempDouble(OP_B(inst)));
        build.b(getConditionFP(getNegatedCondition(cond)), fail);

        finalizeTargetLabel(OP_D(inst), index, fresh);
        break;
    }
    case IrCmd::CHECK_CMP_INT:
    {
        IrCondition cond = conditionOp(OP_C(inst));

        Label fresh; // used when guard aborts execution or jumps to a VM exit
        Label& fail = getTargetLabel(OP_D(inst), index, fresh);

        if (cond == IrCondition::Equal && intOp(OP_B(inst)) == 0)
        {
            build.cbnz(regOp(OP_A(inst)), fail);
        }
        else if (cond == IrCondition::NotEqual && intOp(OP_B(inst)) == 0)
        {
            build.cbz(regOp(OP_A(inst)), fail);
        }
        else
        {
            RegisterA64 tempA = tempInt(OP_A(inst));

            if (OP_B(inst).kind == IrOpKind::Constant && unsigned(intOp(OP_B(inst))) <= AssemblyBuilderA64::kMaxImmediate)
                build.cmp(tempA, uint16_t(intOp(OP_B(inst))));
            else
                build.cmp(tempA, tempInt(OP_B(inst)));

            build.b(getConditionInt(getNegatedCondition(cond)), fail);
        }
        finalizeTargetLabel(OP_D(inst), index, fresh);
        break;
    }
    case IrCmd::CHECK_CMP_INT64:
    {
        IrCondition cond = conditionOp(OP_C(inst));

        Label fresh; // used when guard aborts execution or jumps to a VM exit
        Label& fail = getTargetLabel(OP_D(inst), index, fresh);

        if (cond == IrCondition::Equal && OP_B(inst).kind == IrOpKind::Constant && int64Op(OP_B(inst)) == 0)
        {
            build.cbnz(regOp(OP_A(inst)), fail);
        }
        else if (cond == IrCondition::NotEqual && OP_B(inst).kind == IrOpKind::Constant && int64Op(OP_B(inst)) == 0)
        {
            build.cbz(regOp(OP_A(inst)), fail);
        }
        else
        {
            RegisterA64 tempA = tempInt64(OP_A(inst));

            if (OP_B(inst).kind == IrOpKind::Constant && uint64_t(int64Op(OP_B(inst))) <= AssemblyBuilderA64::kMaxImmediate)
                build.cmp(tempA, uint16_t(int64Op(OP_B(inst))));
            else
                build.cmp(tempA, tempInt64(OP_B(inst)));

            build.b(getConditionInt64(getNegatedCondition(cond)), fail);
        }
        finalizeTargetLabel(OP_D(inst), index, fresh);
        break;
    }
    case IrCmd::INTERRUPT:
    {
        regs.spill(index);

        Label self;

        build.ldr(x0, mem(rGlobalState, offsetof(global_State, cb.interrupt)));
        build.cbnz(x0, self);

        Label next = build.setLabel();

        interruptHandlers.push_back({self, uintOp(OP_A(inst)), next});
        break;
    }
    case IrCmd::CHECK_GC:
    {
        RegisterA64 temp1 = regs.allocTemp(KindA64::x);
        RegisterA64 temp2 = regs.allocTemp(KindA64::x);

        static_assert(offsetof(global_State, totalbytes) == offsetof(global_State, GCthreshold) + sizeof(global_State::GCthreshold));
        Label skip;
        build.ldp(temp1, temp2, mem(rGlobalState, offsetof(global_State, GCthreshold)));
        build.cmp(temp1, temp2);
        build.b(ConditionA64::UnsignedGreater, skip);

        size_t spills = regs.spill(index, {}, /* keepLazyLocations */ true);

        build.mov(x0, rState);
        build.mov(w1, 1);
        build.ldr(x2, mem(rNativeContext, offsetof(NativeContext, luaC_step)));
        build.blr(x2);

        emitUpdateBase(build);

        regs.restore(spills); // need to restore before skip so that registers are in a consistent state

        build.setLabel(skip);
        break;
    }
    case IrCmd::UPDATE_COUNTERS:
    {
        const IrCounterSet& counterSet = function.counterSets[uintOp(OP_A(inst))];

        if (counterSet.counters.empty())
            break;

        RegisterA64 base = regs.allocTemp(KindA64::x);
        RegisterA64 slot = regs.allocTemp(KindA64::x);
        RegisterA64 temp1 = regs.allocTemp(KindA64::w);
        RegisterA64 temp2 = regs.allocTemp(KindA64::w);

        // Get counter slots
        build.ldr(base, mem(rState, offsetof(lua_State, ci)));
        build.ldr(base, mem(base, offsetof(CallInfo, p)));
        build.ldr(base, mem(base, offsetof(Proto, execdata)));

        for (const IrEntryCounter& counter : counterSet.counters)
        {
            int vmReg = vmRegOp(counter.operand);

            // {uint32_t kind, uint32_t pcpos, uint32_t count, uint32_t metadata}
            function.extraNativeData.push_back(uint32_t(counter.kind));
            function.extraNativeData.push_back(counter.pcpos);
            uint32_t counterIndex = uint32_t(function.extraNativeData.size());
            function.extraNativeData.push_back(0);

            emitAddOffset(build, slot, base, size_t(function.proto->sizecode + counterIndex) * 4);

            switch (counter.kind)
            {
            case CodeGenCounter::VmRegTagMismatch:
            {
                // Counter high part is used for metadata, currently { uint8_t expectedTag + 1, uint8_t vmReg, uint16_t tagMask }
                static_assert(LUA_T_COUNT <= 16, "tag mask has to fit into 16 bits");
                uint32_t expectedTag = counter.expectedTag == kUnknownTag ? 0 : counter.expectedTag + 1;
                function.extraNativeData.push_back((expectedTag << 24) | (vmReg << 16));

                // Increment (32 bit)
                build.ldr(temp2, mem(slot, 0));
                build.add(temp2, temp2, uint16_t(1));
                build.str(temp2, mem(slot, 0));

                // Record the tag in the tag mask
                RegisterA64 temp3 = regs.allocTemp(KindA64::w);
                build.ldr(temp1, mem(rBase, vmReg * sizeof(TValue) + offsetof(TValue, tt)));
                emitDecodeTagA64(build, temp3, temp2, temp1);
                build.mov(temp2, 1);
                build.lsl(temp2, temp2, temp3);
                build.ldr(temp1, mem(slot, 4));
                build.orr(temp1, temp1, temp2);
                build.str(temp1, mem(slot, 4));
                break;
            }
            case CodeGenCounter::VmRegUserdataTag:
            {
                // Counter high part is used for metadata, currently { uint8_t firstTag + 1, uint8_t vmReg, uint16_t flags }
                // Flag bit 0 is set to mark positions with different userdata
                function.extraNativeData.push_back(vmReg << 16);

                // Make sure it's actually a real heap userdata type (not a fat handle) and count a hit if it is
                Label skip, compare;
                build.ldr(temp1, mem(rBase, vmReg * sizeof(TValue) + offsetof(TValue, tt)));
                emitJumpIfNotRealUdataTagA64(build, temp2, temp1, skip);

                // Increment (32 bit)
                build.ldr(temp2, mem(slot, 0));
                build.add(temp2, temp2, uint16_t(1));
                build.str(temp2, mem(slot, 0));

                build.ldr(castReg(KindA64::x, temp1), mem(rBase, vmReg * sizeof(TValue) + offsetof(TValue, value.gc)));
                build.ldrb(temp1, mem(castReg(KindA64::x, temp1), offsetof(Udata, tag)));
                build.add(temp1, temp1, uint16_t(1));

                // If the value is not yet set we record it, if it changes we mark it as polymorphic
                build.ldrb(temp2, mem(slot, 7));
                build.cbnz(temp2, compare);
                build.strb(temp1, mem(slot, 7));
                build.b(skip);

                build.setLabel(compare);
                build.cmp(temp2, temp1);
                build.b(ConditionA64::Equal, skip);
                build.ldrb(temp2, mem(slot, 4));
                build.orr(temp2, temp2, 1u);
                build.strb(temp2, mem(slot, 4));

                build.setLabel(skip);
                break;
            }
            default:
                CODEGEN_ASSERT(!"unknown counter kind");
                break;
            }
        }
        break;
    }
    case IrCmd::BARRIER_OBJ:
    {
        RegisterA64 temp = regs.allocTemp(KindA64::x);
        RegisterA64 reg = regOp(OP_A(inst)); // note: we need to call regOp before spill so that we don't do redundant reloads
        RegisterA64 valReg = OP_B(inst).kind == IrOpKind::Inst ? regOp(OP_B(inst)) : noreg;

        Label skip;
        checkObjectBarrierConditions(reg, temp, valReg, OP_B(inst), OP_C(inst).kind == IrOpKind::Undef ? -1 : tagOp(OP_C(inst)), skip);

        if (OP_B(inst).kind == IrOpKind::Inst)
        {
            size_t spills = regs.spill(index, {reg, valReg}, /* keepLazyLocations */ true);
            build.mov(x1, reg);
            build.mov(x0, rState);
            build.fmov(x2, castReg(KindA64::d, valReg));
            build.ldr(x3, mem(rNativeContext, offsetof(NativeContext, luaC_barrierf)));
            build.blr(x3);
            regs.restore(spills); // need to restore before skip so that registers are in a consistent state
        }
        else
        {
            size_t spills = regs.spill(index, {reg}, /* keepLazyLocations */ true);
            build.mov(x1, reg);
            build.mov(x0, rState);
            build.ldr(x2, mem(rBase, vmRegOp(OP_B(inst)) * sizeof(TValue) + offsetof(TValue, value)));
            build.ldr(x3, mem(rNativeContext, offsetof(NativeContext, luaC_barrierf)));
            build.blr(x3);
            regs.restore(spills); // need to restore before skip so that registers are in a consistent state
        }

        // note: no emitUpdateBase necessary because luaC_ barriers do not reallocate stack
        build.setLabel(skip);
        break;
    }
    case IrCmd::BARRIER_TABLE_BACK:
    {
        Label skip;
        RegisterA64 temp = regs.allocTemp(KindA64::w);

        // isblack(obj2gco(t))
        build.ldrb(temp, mem(regOp(OP_A(inst)), offsetof(GCheader, marked)));
        build.tbz(temp, BLACKBIT, skip);

        RegisterA64 reg = regOp(OP_A(inst)); // note: we need to call regOp before spill so that we don't do redundant reloads
        size_t spills = regs.spill(index, {reg}, /* keepLazyLocations */ true);
        build.mov(x1, reg);
        build.mov(x0, rState);
        build.add(x2, x1, uint16_t(offsetof(LuaTable, gclist)));
        build.ldr(x3, mem(rNativeContext, offsetof(NativeContext, luaC_barrierback)));
        build.blr(x3);

        regs.restore(spills); // need to restore before skip so that registers are in a consistent state

        // note: no emitUpdateBase necessary because luaC_ barriers do not reallocate stack
        build.setLabel(skip);
        break;
    }
    case IrCmd::BARRIER_TABLE_FORWARD:
    {
        RegisterA64 temp = regs.allocTemp(KindA64::x);
        RegisterA64 reg = regOp(OP_A(inst)); // note: we need to call regOp before spill so that we don't do redundant reloads
        RegisterA64 valReg = OP_B(inst).kind == IrOpKind::Inst ? regOp(OP_B(inst)) : noreg;

        Label skip;
        checkObjectBarrierConditions(reg, temp, valReg, OP_B(inst), OP_C(inst).kind == IrOpKind::Undef ? -1 : tagOp(OP_C(inst)), skip);

        if (OP_B(inst).kind == IrOpKind::Inst)
        {
            size_t spills = regs.spill(index, {reg, valReg}, /* keepLazyLocations */ true);
            build.mov(x1, reg);
            build.mov(x0, rState);
            build.fmov(x2, castReg(KindA64::d, valReg));
            build.ldr(x3, mem(rNativeContext, offsetof(NativeContext, luaC_barriertable)));
            build.blr(x3);
            regs.restore(spills); // need to restore before skip so that registers are in a consistent state
        }
        else
        {
            AddressA64 addr = tempAddr(OP_B(inst), offsetof(TValue, value));
            size_t spills = regs.spill(index, {reg}, /* keepLazyLocations */ true);
            build.mov(x1, reg);
            build.mov(x0, rState);
            build.ldr(x2, addr);
            build.ldr(x3, mem(rNativeContext, offsetof(NativeContext, luaC_barriertable)));
            build.blr(x3);
            regs.restore(spills); // need to restore before skip so that registers are in a consistent state
        }

        // note: no emitUpdateBase necessary because luaC_ barriers do not reallocate stack
        build.setLabel(skip);
        break;
    }
    case IrCmd::SET_SAVEDPC:
    {
        RegisterA64 temp1 = regs.allocTemp(KindA64::x);
        RegisterA64 temp2 = regs.allocTemp(KindA64::x);

        emitAddOffset(build, temp1, rCode, uintOp(OP_A(inst)) * sizeof(Instruction));
        build.ldr(temp2, mem(rState, offsetof(lua_State, ci)));
        build.str(temp1, mem(temp2, offsetof(CallInfo, savedpc)));
        break;
    }
    case IrCmd::CLOSE_UPVALS:
    {
        Label skip;
        RegisterA64 temp1 = regs.allocTemp(KindA64::x);
        RegisterA64 temp2 = regs.allocTemp(KindA64::x);

        // L->openupval != 0
        build.ldr(temp1, mem(rState, offsetof(lua_State, openupval)));
        build.cbz(temp1, skip);

        // ra <= L->openupval->v
        build.ldr(temp1, mem(temp1, offsetof(UpVal, v)));
        build.add(temp2, rBase, uint16_t(vmRegOp(OP_A(inst)) * sizeof(TValue)));
        build.cmp(temp2, temp1);
        build.b(ConditionA64::UnsignedGreater, skip);

        size_t spills = regs.spill(index, {temp2}, /* keepLazyLocations */ true);
        build.mov(x1, temp2);
        build.mov(x0, rState);
        build.ldr(x2, mem(rNativeContext, offsetof(NativeContext, luaF_close)));
        build.blr(x2);

        regs.restore(spills); // need to restore before skip so that registers are in a consistent state

        build.setLabel(skip);
        break;
    }
    case IrCmd::CAPTURE:
        // no-op
        break;
    case IrCmd::SETLIST:
        regs.spill(index);
        emitFallback(build, offsetof(NativeContext, executeSETLIST), uintOp(OP_A(inst)));
        break;
    case IrCmd::CALL:
        regs.spill(index);
        // argtop = (nparams == LUA_MULTRET) ? L->top : ra + 1 + nparams;
        if (intOp(OP_B(inst)) == LUA_MULTRET)
            build.ldr(x2, mem(rState, offsetof(lua_State, top)));
        else
            build.add(x2, rBase, uint16_t((vmRegOp(OP_A(inst)) + 1 + intOp(OP_B(inst))) * sizeof(TValue)));

        // callFallback(L, ra, argtop, nresults)
        build.mov(x0, rState);
        build.add(x1, rBase, uint16_t(vmRegOp(OP_A(inst)) * sizeof(TValue)));
        build.mov(w3, intOp(OP_C(inst)));
        build.ldr(x4, mem(rNativeContext, offsetof(NativeContext, callFallback)));
        build.blr(x4);

        emitUpdateBase(build);

        // reentry with x0=closure (NULL implies C function; CALL_FALLBACK_YIELD will trigger exit)
        build.cbnz(x0, helpers.continueCall);
        break;
    case IrCmd::RETURN:
        regs.spill(index);

        if (function.variadic)
        {
            build.ldr(x1, mem(rState, offsetof(lua_State, ci)));
            build.ldr(x1, mem(x1, offsetof(CallInfo, func)));
        }
        else if (intOp(OP_B(inst)) != 1)
            build.sub(x1, rBase, uint16_t(sizeof(TValue))); // invariant: ci->func + 1 == ci->base for non-variadic frames

        if (intOp(OP_B(inst)) == 0)
        {
            build.mov(w2, 0);
            build.b(helpers.return_);
        }
        else if (intOp(OP_B(inst)) == 1 && !function.variadic)
        {
            // fast path: minimizes x1 adjustments
            // note that we skipped x1 computation for this specific case above
#if LUA_VECTOR_DOUBLE == 1
            if (inst.doubleVecHint == DoubleVecHint::NonVector)
            {
                build.ldr(q0, mem(rBase, vmRegOp(OP_A(inst)) * sizeof(TValue)));
                build.str(q0, mem(rBase, -int(sizeof(TValue))));
            }
            else
            {
                int ra = vmRegOp(OP_A(inst));
                Label vecCopy, copyDone;
                emitLoadTagA64(build, x5, mem(rBase, ra * sizeof(TValue) + kTagLoadOffset));
                emitCompareTagA64(build, w5, LUA_TVECTOR);
                build.b(ConditionA64::Equal, vecCopy);
                build.ldr(q0, mem(rBase, ra * sizeof(TValue)));
                build.str(q0, mem(rBase, -int(sizeof(TValue))));
                build.b(copyDone);

                build.setLabel(vecCopy);
                build.ldr(x5, mem(rState, offsetof(lua_State, stacklanes)));
                build.ldr(x6, mem(rState, offsetof(lua_State, stack)));
                build.sub(x6, rBase, x6);
                build.sub(x6, x6, uint16_t(sizeof(TValue)));
                build.add(x5, x5, x6, 1);
                build.ldr(x6, mem(rBase, ra * sizeof(TValue) + offsetof(TValue, value)));
                build.ldr(q0, mem(x6, 0));
                build.ldr(q1, mem(x6, 16));
                build.str(q0, mem(x5, 0));
                build.str(q1, mem(x5, 16));
                build.str(x5, mem(rBase, -int(sizeof(TValue)) + int(offsetof(TValue, value))));
                emitStoreTagImmA64(build, x6, mem(rBase, -int(sizeof(TValue)) + kTagLoadOffset), LUA_TVECTOR);

                build.setLabel(copyDone);
            }
#else
            build.ldr(q0, mem(rBase, vmRegOp(OP_A(inst)) * sizeof(TValue)));
            build.str(q0, mem(rBase, -int(sizeof(TValue))));
#endif
            build.mov(x1, rBase);
            build.mov(w2, 1);
            build.b(helpers.return_);
        }
        else if (intOp(OP_B(inst)) >= 1 && intOp(OP_B(inst)) <= 3)
        {
            for (int r = 0; r < intOp(OP_B(inst)); ++r)
            {
#if LUA_VECTOR_DOUBLE == 1
                if (inst.doubleVecHint == DoubleVecHint::NonVector)
                {
                    build.ldr(q0, mem(rBase, (vmRegOp(OP_A(inst)) + r) * sizeof(TValue)));
                    build.str(q0, mem(x1, sizeof(TValue), AddressKindA64::post));
                }
                else
                {
                    int srcReg = vmRegOp(OP_A(inst)) + r;
                    Label vecCopy, copyDone;
                    emitLoadTagA64(build, x5, mem(rBase, srcReg * sizeof(TValue) + kTagLoadOffset));
                    emitCompareTagA64(build, w5, LUA_TVECTOR);
                    build.b(ConditionA64::Equal, vecCopy);
                    build.ldr(q0, mem(rBase, srcReg * sizeof(TValue)));
                    build.str(q0, mem(x1, sizeof(TValue), AddressKindA64::post));
                    build.b(copyDone);

                    build.setLabel(vecCopy);
                    build.ldr(x5, mem(rState, offsetof(lua_State, stacklanes)));
                    build.ldr(x6, mem(rState, offsetof(lua_State, stack)));
                    build.sub(x6, x1, x6);
                    build.add(x5, x5, x6, 1);
                    build.ldr(x6, mem(rBase, srcReg * sizeof(TValue) + offsetof(TValue, value)));
                    build.ldr(q0, mem(x6, 0));
                    build.ldr(q1, mem(x6, 16));
                    build.str(q0, mem(x5, 0));
                    build.str(q1, mem(x5, 16));
                    build.str(x5, mem(x1, offsetof(TValue, value)));
                    emitStoreTagImmA64(build, x6, mem(x1, kTagLoadOffset), LUA_TVECTOR);
                    build.add(x1, x1, uint16_t(sizeof(TValue)));

                    build.setLabel(copyDone);
                }
#else
                build.ldr(q0, mem(rBase, (vmRegOp(OP_A(inst)) + r) * sizeof(TValue)));
                build.str(q0, mem(x1, sizeof(TValue), AddressKindA64::post));
#endif
            }
            build.mov(w2, intOp(OP_B(inst)));
            build.b(helpers.return_);
        }
        else
        {
            build.mov(w2, 0);

            // vali = ra
            build.add(x3, rBase, uint16_t(vmRegOp(OP_A(inst)) * sizeof(TValue)));

            // valend = (n == LUA_MULTRET) ? L->top : ra + n
            if (intOp(OP_B(inst)) == LUA_MULTRET)
                build.ldr(x4, mem(rState, offsetof(lua_State, top)));
            else
                build.add(x4, rBase, uint16_t((vmRegOp(OP_A(inst)) + intOp(OP_B(inst))) * sizeof(TValue)));

            Label repeatValueLoop, exitValueLoop;

            if (intOp(OP_B(inst)) == LUA_MULTRET)
            {
                build.cmp(x3, x4);
                build.b(ConditionA64::CarrySet, exitValueLoop); // CarrySet == UnsignedGreaterEqual
            }

#if LUA_VECTOR_DOUBLE == 1
            if (inst.doubleVecHint != DoubleVecHint::NonVector)
            {
                Label vecLoop, fastLoop;
                build.ldr(x5, mem(rState, offsetof(lua_State, stacklanes)));
                build.cbnz(x5, vecLoop);

                build.setLabel(fastLoop);
                build.ldr(q0, mem(x3, sizeof(TValue), AddressKindA64::post));
                build.str(q0, mem(x1, sizeof(TValue), AddressKindA64::post));
                build.add(w2, w2, uint16_t(1));
                build.cmp(x3, x4);
                build.b(ConditionA64::CarryClear, fastLoop); // CarryClear == UnsignedLess
                build.b(helpers.return_);

                build.setLabel(vecLoop);
            }
#endif

            build.setLabel(repeatValueLoop);
#if LUA_VECTOR_DOUBLE == 1
            if (inst.doubleVecHint == DoubleVecHint::NonVector)
            {
                build.ldr(q0, mem(x3, sizeof(TValue), AddressKindA64::post));
                build.str(q0, mem(x1, sizeof(TValue), AddressKindA64::post));
            }
            else
            {
                Label vecCopy, elemDone;
                emitLoadTagA64(build, x5, mem(x3, kTagLoadOffset));
                emitCompareTagA64(build, w5, LUA_TVECTOR);
                build.b(ConditionA64::Equal, vecCopy);
                build.ldr(q0, mem(x3, 0));
                build.str(q0, mem(x1, 0));
                build.b(elemDone);

                build.setLabel(vecCopy);
                build.ldr(x5, mem(rState, offsetof(lua_State, stacklanes)));
                build.ldr(x6, mem(rState, offsetof(lua_State, stack)));
                build.sub(x6, x1, x6);
                build.add(x5, x5, x6, 1);
                build.ldr(x6, mem(x3, offsetof(TValue, value)));
                build.ldr(q0, mem(x6, 0));
                build.ldr(q1, mem(x6, 16));
                build.str(q0, mem(x5, 0));
                build.str(q1, mem(x5, 16));
                build.str(x5, mem(x1, offsetof(TValue, value)));
                emitStoreTagImmA64(build, x6, mem(x1, kTagLoadOffset), LUA_TVECTOR);

                build.setLabel(elemDone);
                build.add(x3, x3, uint16_t(sizeof(TValue)));
                build.add(x1, x1, uint16_t(sizeof(TValue)));
            }
#else
            build.ldr(q0, mem(x3, sizeof(TValue), AddressKindA64::post));
            build.str(q0, mem(x1, sizeof(TValue), AddressKindA64::post));
#endif
            build.add(w2, w2, uint16_t(1));
            build.cmp(x3, x4);
            build.b(ConditionA64::CarryClear, repeatValueLoop); // CarryClear == UnsignedLess

            build.setLabel(exitValueLoop);
            build.b(helpers.return_);
        }
        break;
    case IrCmd::FORGLOOP:
    {
        // register layout: ra + 1 = table, ra + 2 = internal index, ra + 3 .. ra + aux = iteration variables
        regs.spill(index);

        int ra = vmRegOp(OP_A(inst));
        int aux = intOp(OP_B(inst));

        // ipairs-style traversal is handled in IR
        CODEGEN_ASSERT(aux >= 0);

        // clear extra variables since we might have more than two
        if (aux > 2)
        {
            emitLoadTagImm64A64(build, x6, LUA_TNIL);
            for (int i = 2; i < aux; ++i)
                emitStoreTagRegA64(build, x6, mem(rBase, (ra + 3 + i) * sizeof(TValue) + kTagLoadOffset));
        }

        // x1 = table and w2 = index are also the second and third arguments of the node
        // fallback below, so the array walk leaves them where the call already wants them
        build.ldr(x1, mem(rBase, (ra + 1) * sizeof(TValue) + offsetof(TValue, value.gc)));
        build.ldr(w2, mem(rBase, (ra + 2) * sizeof(TValue) + offsetof(TValue, value.p)));

        // x4 = &array[index]
        build.ldr(x4, mem(x1, offsetof(LuaTable, array)));
        build.add(x4, x4, w2, kTValueSizeLog2); // implicit uxtw

        Label skipArray, skipArrayNil;

        // first we advance index through the array portion
        // while (unsigned(index) < unsigned(sizearray))
        Label arrayLoop = build.setLabel();
        build.ldr(w6, mem(x1, offsetof(LuaTable, sizearray)));
        build.cmp(w2, w6);
        build.b(ConditionA64::UnsignedGreaterEqual, skipArray);

        // if element is nil, we increment the index; if it's not, we still need 'index + 1' inside
        build.add(w2, w2, uint16_t(1));

        emitLoadTagA64(build, x6, mem(x4, kTagLoadOffset));
        emitJumpIfNilA64(build, w6, skipArrayNil);

        // setpvalue(ra + 2, reinterpret_cast<void*>(uintptr_t(index + 1)), LU_TAG_ITERATOR);
        build.str(w2, mem(rBase, (ra + 2) * sizeof(TValue) + offsetof(TValue, value.p)));
        // Extra should already be set to LU_TAG_ITERATOR
        // Tag should already be set to lightuserdata

        // setnvalue(ra + 3, double(index + 1));
        build.scvtf(d0, w2);
        build.str(d0, mem(rBase, (ra + 3) * sizeof(TValue) + offsetof(TValue, value.n)));
        emitStoreTagImmA64(build, x5, mem(rBase, (ra + 3) * sizeof(TValue) + kTagLoadOffset), LUA_TNUMBER);

        // setobj2s(L, ra + 4, e);
#if LUA_VECTOR_DOUBLE == 1
        {
            Label copyVec;
            emitCompareTagA64(build, w6, LUA_TVECTOR);
            build.b(ConditionA64::Equal, copyVec);
            build.ldr(q0, mem(x4, 0));
            build.str(q0, mem(rBase, (ra + 4) * sizeof(TValue)));
            build.b(labelOp(OP_C(inst)));

            build.setLabel(copyVec);
            emitSetSavedPcA64(build, x0, x3, currBcPos);
            build.mov(x0, rState);
            build.add(x1, rBase, uint16_t((ra + 4) * sizeof(TValue)));
            build.ldr(x2, mem(x4, offsetof(TValue, value)));
            build.ldr(x3, mem(rNativeContext, offsetof(NativeContext, copyVecPtr2Stack)));
            build.blr(x3);
            build.b(labelOp(OP_C(inst)));
        }
#else
        build.ldr(q0, mem(x4, 0));
        build.str(q0, mem(rBase, (ra + 4) * sizeof(TValue)));

        build.b(labelOp(OP_C(inst)));
#endif

        build.setLabel(skipArrayNil);
        // index already incremented, advance to next array element
        build.add(x4, x4, uint16_t(sizeof(TValue)));
        build.b(arrayLoop);

        build.setLabel(skipArray);
        // the array is exhausted, so the node part is what is left
#if LUA_VECTOR_DOUBLE == 1
        emitSetSavedPcA64(build, x0, x5, currBcPos);
#endif
        build.mov(x0, rState);
        build.add(x3, rBase, uint16_t(ra * sizeof(TValue)));
        build.ldr(x5, mem(rNativeContext, offsetof(NativeContext, forgLoopNodeIter)));
        build.blr(x5);
        // note: no emitUpdateBase necessary because forgLoopNodeIter does not reallocate stack
        build.cbnz(w0, labelOp(OP_C(inst)));

        jumpOrFallthrough(blockOp(OP_D(inst)), next);
        break;
    }
    case IrCmd::FORGLOOP_FALLBACK:
        regs.spill(index);
        build.mov(x0, rState);
        build.mov(w1, vmRegOp(OP_A(inst)));
        build.mov(w2, intOp(OP_B(inst)));
        build.ldr(x3, mem(rNativeContext, offsetof(NativeContext, forgLoopNonTableFallback)));
        build.blr(x3);

        emitUpdateBase(build);

        build.cmp(w0, uint16_t(0));
        build.b(ConditionA64::Less, helpers.exitNoContinueVm);
        build.b(ConditionA64::Greater, labelOp(OP_C(inst)));

        jumpOrFallthrough(blockOp(OP_D(inst)), next);
        break;
    case IrCmd::FORGPREP_XNEXT_FALLBACK:
        regs.spill(index);
        build.mov(x0, rState);
        build.add(x1, rBase, uint16_t(vmRegOp(OP_B(inst)) * sizeof(TValue)));
        build.mov(w2, uintOp(OP_A(inst)) + 1);
        build.ldr(x3, mem(rNativeContext, offsetof(NativeContext, forgPrepXnextFallback)));
        build.blr(x3);
        // note: no emitUpdateBase necessary because forgPrepXnextFallback does not reallocate stack
        jumpOrFallthrough(blockOp(OP_C(inst)), next);
        break;
    case IrCmd::COVERAGE:
    {
        RegisterA64 temp1 = regs.allocTemp(KindA64::x);
        RegisterA64 temp2 = regs.allocTemp(KindA64::w);
        RegisterA64 temp3 = regs.allocTemp(KindA64::w);

        build.mov(temp1, uintOp(OP_A(inst)) * sizeof(Instruction));
        build.ldr(temp2, mem(rCode, temp1));

        // increments E (high 24 bits); if the result overflows a 23-bit counter, high bit becomes 1
        // note: cmp can be eliminated with adds but we aren't concerned with code size for coverage
        build.add(temp3, temp2, uint16_t(256));
        build.cmp(temp3, uint16_t(0));
        build.csel(temp2, temp2, temp3, ConditionA64::Less);

        build.str(temp2, mem(rCode, temp1));
        break;
    }

        // Full instruction fallbacks
    case IrCmd::FALLBACK_GETGLOBAL:
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmConst);

        regs.spill(index);
        emitFallback(build, offsetof(NativeContext, executeGETGLOBAL), uintOp(OP_A(inst)));
        break;
    case IrCmd::FALLBACK_SETGLOBAL:
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmConst);

        regs.spill(index);
        emitFallback(build, offsetof(NativeContext, executeSETGLOBAL), uintOp(OP_A(inst)));
        break;
    case IrCmd::FALLBACK_GETTABLEKS:
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_D(inst).kind == IrOpKind::VmConst);

        regs.spill(index);
        emitFallback(build, offsetof(NativeContext, executeGETTABLEKS), uintOp(OP_A(inst)));
        break;
    case IrCmd::FALLBACK_SETTABLEKS:
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_D(inst).kind == IrOpKind::VmConst);

        regs.spill(index);
        emitFallback(build, offsetof(NativeContext, executeSETTABLEKS), uintOp(OP_A(inst)));
        break;
    case IrCmd::FALLBACK_NAMECALL:
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_D(inst).kind == IrOpKind::VmConst);

        regs.spill(index);
        emitFallback(build, offsetof(NativeContext, executeNAMECALL), uintOp(OP_A(inst)));
        break;
    case IrCmd::FALLBACK_PREPVARARGS:
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::Constant);

        regs.spill(index);
        emitFallback(build, offsetof(NativeContext, executePREPVARARGS), uintOp(OP_A(inst)));
        break;
    case IrCmd::FALLBACK_GETVARARGS:
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::Constant);

        regs.spill(index);
        build.mov(x0, rState);

        if (intOp(OP_C(inst)) == LUA_MULTRET)
        {
            emitAddOffset(build, x1, rCode, uintOp(OP_A(inst)) * sizeof(Instruction));
            build.mov(x2, rBase);
            build.mov(w3, vmRegOp(OP_B(inst)));
            build.ldr(x4, mem(rNativeContext, offsetof(NativeContext, executeGETVARARGSMultRet)));
            build.blr(x4);

            emitUpdateBase(build);
        }
        else
        {
            build.mov(x1, rBase);
            build.mov(w2, vmRegOp(OP_B(inst)));
            build.mov(w3, intOp(OP_C(inst)));
            build.ldr(x4, mem(rNativeContext, offsetof(NativeContext, executeGETVARARGSConst)));
            build.blr(x4);

            // note: no emitUpdateBase necessary because executeGETVARARGSConst does not reallocate stack
        }
        break;
    case IrCmd::NEWCLOSURE:
    {
        RegisterA64 reg = regOp(OP_B(inst)); // note: we need to call regOp before spill so that we don't do redundant reloads

        regs.spill(index, {reg});
        build.mov(x2, reg);

        build.mov(x0, rState);
        build.mov(w1, uintOp(OP_A(inst)));

        build.ldr(x3, mem(rState, offsetof(lua_State, ci)));
        build.ldr(x3, mem(x3, offsetof(CallInfo, p)));
        build.ldr(x3, mem(x3, offsetof(Proto, p)));

        unsigned protoIndex = uintOp(OP_C(inst)); // 0..32767
        int protoOffset = int(sizeof(Proto*) * protoIndex);

        if (protoIndex <= AddressA64::kMaxOffset)
        {
            build.ldr(x3, mem(x3, protoOffset));
        }
        else
        {
            build.mov(x4, protoOffset);
            build.ldr(x3, mem(x3, x4));
        }

        build.ldr(x4, mem(rNativeContext, offsetof(NativeContext, luaF_newLclosure)));
        build.blr(x4);

        inst.regA64 = regs.takeReg(x0, index);
        break;
    }
    case IrCmd::FALLBACK_DUPCLOSURE:
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmConst);

        regs.spill(index);
        emitFallback(build, offsetof(NativeContext, executeDUPCLOSURE), uintOp(OP_A(inst)));
        break;
    case IrCmd::FALLBACK_FORGPREP:
        regs.spill(index);
        emitFallback(build, offsetof(NativeContext, executeFORGPREP), uintOp(OP_A(inst)));
        jumpOrFallthrough(blockOp(OP_C(inst)), next);
        break;

    // Pseudo instructions
    case IrCmd::NOP:
    case IrCmd::SUBSTITUTE:
    case IrCmd::MARK_USED:
    case IrCmd::MARK_DEAD:
        CODEGEN_ASSERT(!"Pseudo instructions should not be lowered");
        break;

    case IrCmd::BITAND_INT64:
    {
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 temp1 = tempInt64(OP_A(inst));
        RegisterA64 temp2 = tempInt64(OP_B(inst));
        build.and_(inst.regA64, temp1, temp2);
        break;
    }
    case IrCmd::BITXOR_INT64:
    {
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 temp1 = tempInt64(OP_A(inst));
        RegisterA64 temp2 = tempInt64(OP_B(inst));
        build.eor(inst.regA64, temp1, temp2);
        break;
    }
    case IrCmd::BITOR_INT64:
    {
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 temp1 = tempInt64(OP_A(inst));
        RegisterA64 temp2 = tempInt64(OP_B(inst));
        build.orr(inst.regA64, temp1, temp2);
        break;
    }
    case IrCmd::BITNOT_INT64:
    {
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst)});
        RegisterA64 temp = tempInt64(OP_A(inst));
        build.mvn_(inst.regA64, temp);
        break;
    }
    case IrCmd::BITLSHIFT_INT64:
    {
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 source = tempInt64(OP_A(inst));
        RegisterA64 amount = tempInt64(OP_B(inst));
        RegisterA64 temp = regs.allocTemp(KindA64::x);

        Label done, negative, outOfRange;

        // (amount + 63) > 126 = |amount| > 63
        build.add(temp, amount, uint16_t(63));
        build.cmp(temp, uint16_t(126));
        build.b(ConditionA64::UnsignedGreater, outOfRange);

        // check sign of amount
        build.cmp(amount, uint16_t(0));
        build.b(ConditionA64::Less, negative);

        // left shift
        build.lsl(inst.regA64, source, amount);
        build.b(done);

        // right shift by -amount
        build.setLabel(negative);
        build.neg(temp, amount);
        build.lsr(inst.regA64, source, temp);
        build.b(done);

        build.setLabel(outOfRange);
        build.mov(inst.regA64, 0);

        build.setLabel(done);
        break;
    }
    case IrCmd::BITRSHIFT_INT64:
    {
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 source = tempInt64(OP_A(inst));
        RegisterA64 amount = tempInt64(OP_B(inst));
        RegisterA64 temp = regs.allocTemp(KindA64::x);

        Label done, negative, outOfRange;

        // (amount + 63) > 126 = |amount| > 63
        build.add(temp, amount, uint16_t(63));
        build.cmp(temp, uint16_t(126));
        build.b(ConditionA64::UnsignedGreater, outOfRange);

        // check sign of amount
        build.cmp(amount, uint16_t(0));
        build.b(ConditionA64::Less, negative);

        // unsigned right shift
        build.lsr(inst.regA64, source, amount);
        build.b(done);

        // left shift by -amount
        build.setLabel(negative);
        build.neg(temp, amount);
        build.lsl(inst.regA64, source, temp);
        build.b(done);

        build.setLabel(outOfRange);
        build.mov(inst.regA64, 0);

        build.setLabel(done);
        break;
    }
    case IrCmd::BITARSHIFT_INT64:
    {
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 source = tempInt64(OP_A(inst));
        RegisterA64 amount = tempInt64(OP_B(inst));
        RegisterA64 temp = regs.allocTemp(KindA64::x);

        Label done, negative, outOfRangePositive, outOfRangeNegative;

        // amount > 63 (arithmetic right shift fills with sign)
        build.cmp(amount, uint16_t(63));
        build.b(ConditionA64::Greater, outOfRangePositive);

        // add 63, if < 0 then amount < -63
        build.add(temp, amount, uint16_t(63));
        build.cmp(temp, uint16_t(0));
        build.b(ConditionA64::Less, outOfRangeNegative);

        // check sign of amount
        build.cmp(amount, uint16_t(0));
        build.b(ConditionA64::Less, negative);

        // arithmetic right shift that sign extends
        build.asr(inst.regA64, source, amount);
        build.b(done);

        // left shift by -amount (unsigned)
        build.setLabel(negative);
        build.neg(temp, amount);
        build.lsl(inst.regA64, source, temp);
        build.b(done);

        // amount > 63 = sign-fill (n < 0 ? -1 : 0)
        build.setLabel(outOfRangePositive);
        build.asr(inst.regA64, source, uint8_t(63));
        build.b(done);

        // amount < -63 = result is 0
        build.setLabel(outOfRangeNegative);
        build.mov(inst.regA64, 0);

        build.setLabel(done);
        break;
    }
    case IrCmd::BITLROTATE_INT64:
    {
        inst.regA64 = regs.allocReg(KindA64::x, index); // can't reuse A or B because either could be clobbered by neg
        RegisterA64 source = tempInt64(OP_A(inst));
        RegisterA64 amount = tempInt64(OP_B(inst));
        // left rotate = rotate by negative
        build.neg(inst.regA64, amount);
        build.ror(inst.regA64, source, inst.regA64);
        break;
    }
    case IrCmd::BITRROTATE_INT64:
    {
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst), OP_B(inst)});
        RegisterA64 source = tempInt64(OP_A(inst));
        RegisterA64 amount = tempInt64(OP_B(inst));
        build.ror(inst.regA64, source, amount);
        break;
    }
    case IrCmd::BITCOUNTLZ_INT64:
    {
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst)});
        RegisterA64 temp = tempInt64(OP_A(inst));
        build.clz(inst.regA64, temp);
        break;
    }
    case IrCmd::BITCOUNTRZ_INT64:
    {
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst)});
        RegisterA64 temp = tempInt64(OP_A(inst));
        build.rbit(inst.regA64, temp);
        build.clz(inst.regA64, inst.regA64);
        break;
    }
    case IrCmd::BYTESWAP_INT64:
    {
        inst.regA64 = regs.allocReuse(KindA64::x, index, {OP_A(inst)});
        RegisterA64 temp = tempInt64(OP_A(inst));
        build.rev(inst.regA64, temp);
        break;
    }
    case IrCmd::BITAND_UINT:
    {
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst), OP_B(inst)});
        if (OP_A(inst).kind == IrOpKind::Inst && OP_B(inst).kind == IrOpKind::Constant &&
            AssemblyBuilderA64::isMaskSupported(unsigned(intOp(OP_B(inst)))))
            build.and_(inst.regA64, regOp(OP_A(inst)), unsigned(intOp(OP_B(inst))));
        else
        {
            RegisterA64 temp1 = tempUint(OP_A(inst));
            RegisterA64 temp2 = tempUint(OP_B(inst));
            build.and_(inst.regA64, temp1, temp2);
        }
        break;
    }
    case IrCmd::BITXOR_UINT:
    {
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst), OP_B(inst)});
        if (OP_A(inst).kind == IrOpKind::Inst && OP_B(inst).kind == IrOpKind::Constant &&
            AssemblyBuilderA64::isMaskSupported(unsigned(intOp(OP_B(inst)))))
            build.eor(inst.regA64, regOp(OP_A(inst)), unsigned(intOp(OP_B(inst))));
        else
        {
            RegisterA64 temp1 = tempUint(OP_A(inst));
            RegisterA64 temp2 = tempUint(OP_B(inst));
            build.eor(inst.regA64, temp1, temp2);
        }
        break;
    }
    case IrCmd::BITOR_UINT:
    {
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst), OP_B(inst)});
        if (OP_A(inst).kind == IrOpKind::Inst && OP_B(inst).kind == IrOpKind::Constant &&
            AssemblyBuilderA64::isMaskSupported(unsigned(intOp(OP_B(inst)))))
            build.orr(inst.regA64, regOp(OP_A(inst)), unsigned(intOp(OP_B(inst))));
        else
        {
            RegisterA64 temp1 = tempUint(OP_A(inst));
            RegisterA64 temp2 = tempUint(OP_B(inst));
            build.orr(inst.regA64, temp1, temp2);
        }
        break;
    }
    case IrCmd::BITNOT_UINT:
    {
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst)});
        RegisterA64 temp = tempUint(OP_A(inst));
        build.mvn_(inst.regA64, temp);
        break;
    }
    case IrCmd::BITLSHIFT_UINT:
    {
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst), OP_B(inst)});
        if (OP_A(inst).kind == IrOpKind::Inst && OP_B(inst).kind == IrOpKind::Constant)
            build.lsl(inst.regA64, regOp(OP_A(inst)), uint8_t(unsigned(intOp(OP_B(inst))) & 31));
        else
        {
            RegisterA64 temp1 = tempUint(OP_A(inst));
            RegisterA64 temp2 = tempUint(OP_B(inst));
            build.lsl(inst.regA64, temp1, temp2);
        }
        break;
    }
    case IrCmd::BITRSHIFT_UINT:
    {
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst), OP_B(inst)});
        if (OP_A(inst).kind == IrOpKind::Inst && OP_B(inst).kind == IrOpKind::Constant)
            build.lsr(inst.regA64, regOp(OP_A(inst)), uint8_t(unsigned(intOp(OP_B(inst))) & 31));
        else
        {
            RegisterA64 temp1 = tempUint(OP_A(inst));
            RegisterA64 temp2 = tempUint(OP_B(inst));
            build.lsr(inst.regA64, temp1, temp2);
        }
        break;
    }
    case IrCmd::BITARSHIFT_UINT:
    {
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst), OP_B(inst)});
        if (OP_A(inst).kind == IrOpKind::Inst && OP_B(inst).kind == IrOpKind::Constant)
            build.asr(inst.regA64, regOp(OP_A(inst)), uint8_t(unsigned(intOp(OP_B(inst))) & 31));
        else
        {
            RegisterA64 temp1 = tempUint(OP_A(inst));
            RegisterA64 temp2 = tempUint(OP_B(inst));
            build.asr(inst.regA64, temp1, temp2);
        }
        break;
    }
    case IrCmd::BITLROTATE_UINT:
    {
        if (OP_A(inst).kind == IrOpKind::Inst && OP_B(inst).kind == IrOpKind::Constant)
        {
            inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst)});
            build.ror(inst.regA64, regOp(OP_A(inst)), uint8_t((32 - unsigned(intOp(OP_B(inst)))) & 31));
        }
        else
        {
            inst.regA64 = regs.allocReg(KindA64::w, index); // can't reuse A or B because either could be clobbered by neg
            RegisterA64 temp1 = tempUint(OP_A(inst));
            RegisterA64 temp2 = tempUint(OP_B(inst));
            build.neg(inst.regA64, temp2);
            build.ror(inst.regA64, temp1, inst.regA64);
        }
        break;
    }
    case IrCmd::BITRROTATE_UINT:
    {
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst), OP_B(inst)});
        if (OP_A(inst).kind == IrOpKind::Inst && OP_B(inst).kind == IrOpKind::Constant)
            build.ror(inst.regA64, regOp(OP_A(inst)), uint8_t(unsigned(intOp(OP_B(inst))) & 31));
        else
        {
            RegisterA64 temp1 = tempUint(OP_A(inst));
            RegisterA64 temp2 = tempUint(OP_B(inst));
            build.ror(inst.regA64, temp1, temp2);
        }
        break;
    }
    case IrCmd::BITCOUNTLZ_UINT:
    {
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst)});
        RegisterA64 temp = tempUint(OP_A(inst));
        build.clz(inst.regA64, temp);
        break;
    }
    case IrCmd::BITCOUNTRZ_UINT:
    {
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst)});
        RegisterA64 temp = tempUint(OP_A(inst));
        build.rbit(inst.regA64, temp);
        build.clz(inst.regA64, inst.regA64);
        break;
    }
    case IrCmd::BYTESWAP_UINT:
    {
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_A(inst)});
        RegisterA64 temp = tempUint(OP_A(inst));
        build.rev(inst.regA64, temp);
        break;
    }
    case IrCmd::INVOKE_LIBM:
    {
        if (HAS_OP_C(inst))
        {
            bool isInt = (OP_C(inst).kind == IrOpKind::Constant) ? constOp(OP_C(inst)).kind == IrConstKind::Int
                                                                 : getCmdValueKind(function.instOp(OP_C(inst)).cmd) == IrValueKind::Int;

            RegisterA64 temp1 = tempDouble(OP_B(inst));
            RegisterA64 temp2 = isInt ? tempInt(OP_C(inst)) : tempDouble(OP_C(inst));
            RegisterA64 temp3 = isInt ? noreg : regs.allocTemp(KindA64::d); // note: spill() frees all registers so we need to avoid alloc after spill
            regs.spill(index, {temp1, temp2});

            if (isInt)
            {
                build.fmov(d0, temp1);
                build.mov(w0, temp2);
            }
            else if (d0 != temp2)
            {
                build.fmov(d0, temp1);
                build.fmov(d1, temp2);
            }
            else
            {
                build.fmov(temp3, d0);
                build.fmov(d0, temp1);
                build.fmov(d1, temp3);
            }
        }
        else
        {
            RegisterA64 temp1 = tempDouble(OP_B(inst));
            regs.spill(index, {temp1});
            build.fmov(d0, temp1);
        }

        build.ldr(x1, mem(rNativeContext, getNativeContextOffset(uintOp(OP_A(inst)))));
        build.blr(x1);
        inst.regA64 = regs.takeReg(d0, index);
        break;
    }
    case IrCmd::CALL_ATOMIC_NOGC_NUM:
    {
        RegisterA64 arg = regOp(OP_B(inst));
        regs.spill(index, {arg});
        build.add(x2, arg, uint16_t(offsetof(Udata, data)));
        build.mov(x0, rState);
        build.adr(x1, uint64_t(int64Op(OP_D(inst))));
        build.ldr(x1, x1);
        build.adr(x3, uint64_t(int64Op(OP_A(inst))));
        build.ldr(x3, x3);
        build.blr(x3);
        inst.regA64 = regs.takeReg(d0, index);
        break;
    }
    case IrCmd::CALL_ATOMIC_NOGC_INT:
    {
        RegisterA64 arg = regOp(OP_B(inst));
        regs.spill(index, {arg});
        build.add(x2, arg, uint16_t(offsetof(Udata, data)));
        build.mov(x0, rState);
        build.adr(x1, uint64_t(int64Op(OP_D(inst))));
        build.ldr(x1, x1);
        build.adr(x3, uint64_t(int64Op(OP_A(inst))));
        build.ldr(x3, x3);
        build.blr(x3);
        inst.regA64 = regs.takeReg(w0, index);
        break;
    }
    case IrCmd::CALL_ATOMIC_GC:
    {
        RegisterA64 self = regOp(OP_B(inst));
        regs.spill(index, {self});
        build.add(x3, self, uint16_t(offsetof(Udata, data)));
        build.mov(x0, rState);
        build.adr(x1, uint64_t(int64Op(OP_A(inst))));
        build.ldr(x1, x1);
        build.adr(x2, uint64_t(int64Op(OP_D(inst))));
        build.ldr(x2, x2);
        build.mov(x4, uint16_t(vmRegOp(OP_C(inst))));
        build.adr(x5, uint64_t(reinterpret_cast<int64_t>(&callAtomicGc)));
        build.ldr(x5, x5);
        build.blr(x5);
        build.ldr(rBase, mem(rState, offsetof(lua_State, base))); // the callee may have reallocated the stack
        break;
    }
    case IrCmd::CALL_ATOMIC_GC_GATED:
    {
        RegisterA64 self = regOp(OP_B(inst));
        regs.spill(index, {self});
        build.add(x3, self, uint16_t(offsetof(Udata, data)));
        build.mov(x0, rState);
        build.adr(x1, uint64_t(int64Op(OP_A(inst))));
        build.ldr(x1, x1);
        build.adr(x2, uint64_t(int64Op(OP_D(inst))));
        build.ldr(x2, x2);
        build.mov(x4, uint16_t(vmRegOp(OP_C(inst))));
        build.adr(x5, uint64_t(reinterpret_cast<int64_t>(&callAtomicGcGated)));
        build.ldr(x5, x5);
        build.blr(x5);
        build.ldr(rBase, mem(rState, offsetof(lua_State, base))); // the callee may have reallocated the stack
        inst.regA64 = regs.takeReg(w0, index);
        break;
    }
    case IrCmd::CALL_ATOMIC_NOGC_VEC:
    {
        CODEGEN_ASSERT(LUA_VECTOR_DOUBLE == 0);
        RegisterA64 self = regOp(OP_B(inst));
        regs.spill(index, {self});
        build.add(x2, self, uint16_t(offsetof(Udata, data)));
        build.add(x3, rBase, uint16_t(vmRegOp(OP_C(inst)) * sizeof(TValue)));
        build.mov(x0, rState);
        build.adr(x1, uint64_t(int64Op(OP_D(inst))));
        build.ldr(x1, x1);
        build.adr(x4, uint64_t(int64Op(OP_A(inst))));
        build.ldr(x4, x4);
        build.blr(x4);
        break;
    }
    case IrCmd::CALL_ATOMIC_NOGC_BOXED:
    {
        // Ordered so neither source is clobbered
        RegisterA64 self = regOp(OP_B(inst));
        RegisterA64 out = regOp(OP_C(inst));
        regs.spill(index, {self, out});
        if (self == x3 && out == x2)
        {
            build.add(x4, x2, uint16_t(offsetof(Udata, data)));
            build.add(x2, x3, uint16_t(offsetof(Udata, data)));
            build.mov(x3, x4);
        }
        else if (out == x2)
        {
            build.add(x3, out, uint16_t(offsetof(Udata, data)));
            build.add(x2, self, uint16_t(offsetof(Udata, data)));
        }
        else
        {
            build.add(x2, self, uint16_t(offsetof(Udata, data)));
            build.add(x3, out, uint16_t(offsetof(Udata, data)));
        }
        build.mov(x0, rState);
        build.adr(x1, uint64_t(int64Op(OP_D(inst))));
        build.ldr(x1, x1);
        build.adr(x4, uint64_t(int64Op(OP_A(inst))));
        build.ldr(x4, x4);
        build.blr(x4);
        break;
    }
    case IrCmd::GET_TYPE:
    {
        inst.regA64 = regs.allocReg(KindA64::x, index);

        CODEGEN_ASSERT(sizeof(TString*) == 8);

        if (OP_A(inst).kind == IrOpKind::Inst)
        {
            RegisterA64 temp1 = regs.allocTemp(KindA64::w);
            RegisterA64 temp2 = regs.allocTemp(KindA64::w);
            emitDecodeTagA64(build, temp2, temp1, regOp(OP_A(inst)));
            build.add(inst.regA64, rGlobalState, temp2, 3); // implicit uxtw
        }
        else if (OP_A(inst).kind == IrOpKind::Constant)
            build.add(inst.regA64, rGlobalState, uint16_t(tagOp(OP_A(inst)) * 8));
        else
            CODEGEN_ASSERT(!"Unsupported instruction form");

        build.ldr(inst.regA64, mem(inst.regA64, offsetof(global_State, ttname)));
        break;
    }
    case IrCmd::GET_TYPEOF:
    {
        regs.spill(index);
        build.mov(x0, rState);
        build.add(x1, rBase, uint16_t(vmRegOp(OP_A(inst)) * sizeof(TValue)));
        build.ldr(x2, mem(rNativeContext, offsetof(NativeContext, luaT_objtypenamestr)));
        build.blr(x2);

        inst.regA64 = regs.takeReg(x0, index);
        break;
    }

    case IrCmd::FINDUPVAL:
    {
        regs.spill(index);
        build.mov(x0, rState);
        build.add(x1, rBase, uint16_t(vmRegOp(OP_A(inst)) * sizeof(TValue)));
        build.ldr(x2, mem(rNativeContext, offsetof(NativeContext, luaF_findupval)));
        build.blr(x2);

        inst.regA64 = regs.takeReg(x0, index);
        break;
    }

    case IrCmd::BUFFER_READI8:
    {
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_B(inst)});
        AddressA64 addr = tempAddrBuffer(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)));

        build.ldrsb(inst.regA64, addr);
        break;
    }

    case IrCmd::BUFFER_READU8:
    {
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_B(inst)});
        AddressA64 addr = tempAddrBuffer(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)));

        build.ldrb(inst.regA64, addr);
        break;
    }

    case IrCmd::BUFFER_WRITEI8:
    {
        RegisterA64 temp = tempInt(OP_C(inst));
        AddressA64 addr = tempAddrBuffer(OP_A(inst), OP_B(inst), tagOp(OP_D(inst)));

        build.strb(temp, addr);
        break;
    }

    case IrCmd::BUFFER_READI16:
    {
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_B(inst)});
        AddressA64 addr = tempAddrBuffer(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)));

        build.ldrsh(inst.regA64, addr);
        break;
    }

    case IrCmd::BUFFER_READU16:
    {
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_B(inst)});
        AddressA64 addr = tempAddrBuffer(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)));

        build.ldrh(inst.regA64, addr);
        break;
    }

    case IrCmd::BUFFER_WRITEI16:
    {
        RegisterA64 temp = tempInt(OP_C(inst));
        AddressA64 addr = tempAddrBuffer(OP_A(inst), OP_B(inst), tagOp(OP_D(inst)));

        build.strh(temp, addr);
        break;
    }

    case IrCmd::BUFFER_READI32:
    {
        inst.regA64 = regs.allocReuse(KindA64::w, index, {OP_B(inst)});
        AddressA64 addr = tempAddrBuffer(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)));

        build.ldr(inst.regA64, addr);
        break;
    }

    case IrCmd::BUFFER_WRITEI32:
    {
        RegisterA64 temp = tempInt(OP_C(inst));
        AddressA64 addr = tempAddrBuffer(OP_A(inst), OP_B(inst), tagOp(OP_D(inst)));

        build.str(temp, addr);
        break;
    }

    case IrCmd::BUFFER_READF32:
    {
        inst.regA64 = regs.allocReg(KindA64::s, index);
        AddressA64 addr = tempAddrBuffer(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)));

        build.ldr(inst.regA64, addr);
        break;
    }

    case IrCmd::BUFFER_WRITEF32:
    {
        RegisterA64 temp = tempFloat(OP_C(inst));
        AddressA64 addr = tempAddrBuffer(OP_A(inst), OP_B(inst), tagOp(OP_D(inst)));

        build.str(temp, addr);
        break;
    }

    case IrCmd::BUFFER_READVECTOR:
    {
        int count = intOp(OP_D(inst));
        CODEGEN_ASSERT(count == 2 || count == 3 || (LUA_VECTOR_SIZE == 4 && count == 4));
        inst.regA64 = regs.allocReg(KindA64::q, index);

        AddressA64 addr = tempAddrBuffer(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)));
        // materialize an exact byte pointer so per-lane offsets (0/8) are always small and encodable regardless of a large constant index
        RegisterA64 base = regs.allocTemp(KindA64::x);
        build.add(base, addr.base, uint16_t(addr.data));

        if (count == 4)
        {
            build.ldr(inst.regA64, mem(base, 0));
        }
        else
        {
            // loading into the 'd' view zeroes the upper 64 bits, so a 2-component read is already [x, y, 0, 0]
            build.ldr(castReg(KindA64::d, inst.regA64), mem(base, 0));

            if (count == 3)
            {
                RegisterA64 tempz = regs.allocTemp(KindA64::q);
                build.ldr(castReg(KindA64::s, tempz), mem(base, 8));
                build.ins_4s(inst.regA64, 2, tempz, 0); // z into lane 2
            }
        }
        break;
    }

    case IrCmd::BUFFER_WRITEVECTOR:
    {
        int count = intOp(OP_E(inst));
        CODEGEN_ASSERT(count == 2 || count == 3 || (LUA_VECTOR_SIZE == 4 && count == 4));
        RegisterA64 value = regOp(OP_C(inst));

        AddressA64 addr = tempAddrBuffer(OP_A(inst), OP_B(inst), tagOp(OP_D(inst)));
        RegisterA64 base = regs.allocTemp(KindA64::x);
        build.add(base, addr.base, uint16_t(addr.data));

        if (count == 4)
        {
            build.str(value, mem(base, 0));
        }
        else
        {
            build.str(castReg(KindA64::d, value), mem(base, 0)); // x, y

            if (count == 3)
            {
                RegisterA64 tempz = regs.allocTemp(KindA64::q);
                build.dup_4s(tempz, value, 2); // broadcast lane 2 (z)
                build.str(castReg(KindA64::s, tempz), mem(base, 8));
            }
        }
        break;
    }

    case IrCmd::BUFFER_READF64:
    {
        inst.regA64 = regs.allocReg(KindA64::d, index);
        AddressA64 addr = tempAddrBuffer(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)));

        build.ldr(inst.regA64, addr);
        break;
    }

    case IrCmd::BUFFER_WRITEF64:
    {
        RegisterA64 temp = tempDouble(OP_C(inst));
        AddressA64 addr = tempAddrBuffer(OP_A(inst), OP_B(inst), tagOp(OP_D(inst)));

        build.str(temp, addr);
        break;
    }

    case IrCmd::BUFFER_READI64:
    {
        inst.regA64 = regs.allocReg(KindA64::x, index);
        AddressA64 addr = tempAddrBuffer(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)));

        build.ldr(inst.regA64, addr);
        break;
    }

    case IrCmd::BUFFER_WRITEI64:
    {
        RegisterA64 temp = tempInt64(OP_C(inst));
        AddressA64 addr = tempAddrBuffer(OP_A(inst), OP_B(inst), tagOp(OP_D(inst)));

        build.str(temp, addr);
        break;
    }

    case IrCmd::BUFFER_READF32X4:
    {
        inst.regA64 = regs.allocReg(KindA64::q, index);
        AddressA64 addr = tempAddrBuffer(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)));

        build.ldr(inst.regA64, addr);
        break;
    }
    case IrCmd::BUFFER_WRITEF32X4:
    {
        AddressA64 addr = tempAddrBuffer(OP_A(inst), OP_B(inst), tagOp(OP_D(inst)));

        build.str(regOp(OP_C(inst)), addr);
        break;
    }

    case IrCmd::JUMP_CMP_PROTOID:
    {
        LUAU_ASSERT(OP_A(inst).kind == IrOpKind::Inst && OP_B(inst).kind == IrOpKind::Constant);
        RegisterA64 temp = regs.allocTemp(KindA64::x);
        RegisterA64 tempw = castReg(KindA64::w, temp);

        // Caller (JUMP_EQ_LCLOSURE) guarantees OP_A is a Lua closure (!isC).
        // Load Proto and compare funid
        build.ldr(temp, mem(regOp(OP_A(inst)), offsetof(Closure, l.p)));
        build.ldr(tempw, mem(temp, offsetof(Proto, funid)));
        unsigned protoId = uintOp(OP_B(inst));
        if (protoId <= AssemblyBuilderA64::kMaxImmediate)
            build.cmp(tempw, static_cast<uint16_t>(protoId));
        else
        {
            RegisterA64 temp2 = regs.allocTemp(KindA64::w);
            build.mov(temp2, protoId);
            build.cmp(tempw, temp2);
        }

        build.b(ConditionA64::NotEqual, labelOp(OP_D(inst)));

        jumpOrFallthrough(blockOp(OP_C(inst)), next);
        break;
    }

    case IrCmd::JUMP_IF_DENSE_VEC:
    {
#if LUA_VECTOR_DOUBLE == 1
        static_assert(
            (MARK_VEC_DENSE_ARRAY & (MARK_VEC_DENSE_ARRAY - 1)) == 0 && MARK_VEC_DENSE_ARRAY != 0,
            "A64 tst immediate expects single-bit MARK_VEC_DENSE_ARRAY"
        );
        RegisterA64 tmp = regs.allocTemp(KindA64::w);
        build.ldrb(tmp, mem(regOp(OP_A(inst)), int32_t(offsetof(LuaTable, marked))));
        build.tst(tmp, uint32_t(MARK_VEC_DENSE_ARRAY)); // can't use tbz/tbnz because their jump offsets are too short
        if (isFallthroughBlock(blockOp(OP_C(inst)), next))
        {
            build.b(ConditionA64::NotEqual, labelOp(OP_B(inst)));
            jumpOrFallthrough(blockOp(OP_C(inst)), next);
        }
        else
        {
            build.b(ConditionA64::Equal, labelOp(OP_C(inst)));
            jumpOrFallthrough(blockOp(OP_B(inst)), next);
        }
#else
        CODEGEN_ASSERT(!"JUMP_IF_DENSE_VEC is only used when LUA_VECTOR_DOUBLE == 1");
#endif
        break;
    }

    case IrCmd::GET_DENSE_VEC:
    {
#if LUA_VECTOR_DOUBLE == 1
        static_assert(
            (MARK_VEC_DENSE_ARRAY & (MARK_VEC_DENSE_ARRAY - 1)) == 0 && MARK_VEC_DENSE_ARRAY != 0,
            "A64 tst immediate expects single-bit MARK_VEC_DENSE_ARRAY"
        );
        static_assert(((DENSE_DOUBLE_HOLE_BITS >> 16) & 0xffffffffULL) == 0, "A64 hole bits must fit in two movz/movk chunks");
        Label& fail = labelOp(OP_D(inst));
        int ra = vmRegOp(OP_C(inst));
        bool hasConstIdx = OP_B(inst).kind == IrOpKind::Constant;
        int constIdx = hasConstIdx ? intOp(OP_B(inst)) : 0;

        if (hasConstIdx && constIdx < 0)
        {
            build.b(fail);
            break;
        }

        RegisterA64 table = regOp(OP_A(inst));
        RegisterA64 idxReg = hasConstIdx ? noreg : regOp(OP_B(inst));
        RegisterA64 tmp1 = regs.allocTemp(KindA64::x);
        RegisterA64 tmp2 = regs.allocTemp(KindA64::x);
        RegisterA64 tmp3 = regs.allocTemp(KindA64::x);
        RegisterA64 qtmp = regs.allocTemp(KindA64::q);
        RegisterA64 tmp1W = castReg(KindA64::w, tmp1);
        RegisterA64 tmp2W = castReg(KindA64::w, tmp2);
        RegisterA64 tmp3W = castReg(KindA64::w, tmp3);

        build.ldrb(tmp1W, mem(table, int32_t(offsetof(LuaTable, marked))));
        build.tst(tmp1W, uint32_t(MARK_VEC_DENSE_ARRAY)); // can't use tbz because its jump offset is too short
        build.b(ConditionA64::Equal, fail);

        build.ldr(tmp1, mem(table, int32_t(offsetof(LuaTable, array))));
        build.ldr(tmp2W, mem(tmp1, int32_t(offsetof(DenseVecArrayHeader, capacity))));
        if (hasConstIdx)
        {
            if (size_t(constIdx) <= AssemblyBuilderA64::kMaxImmediate)
            {
                build.cmp(tmp2W, uint16_t(constIdx));
            }
            else
            {
                build.mov(tmp3W, constIdx);
                build.cmp(tmp2W, tmp3W);
            }
        }
        else
        {
            build.cmp(tmp2W, idxReg);
        }
        build.b(ConditionA64::UnsignedLessEqual, fail);

        if (hasConstIdx)
        {
            size_t disp = sizeof(DenseVecArrayHeader) + size_t(constIdx) * sizeof(DoubleVectorLanes);
            if (disp <= AssemblyBuilderA64::kMaxImmediate)
            {
                build.add(tmp1, tmp1, uint16_t(disp));
            }
            else if (disp <= size_t(INT32_MAX))
            {
                build.mov(tmp2, int(disp));
                build.add(tmp1, tmp1, tmp2);
            }
            else
            {
                build.add(tmp1, tmp1, uint16_t(sizeof(DenseVecArrayHeader)));
                build.mov(tmp2W, constIdx);
                build.add(tmp1, tmp1, tmp2, 5);
            }
        }
        else
        {
            build.add(tmp1, tmp1, uint16_t(sizeof(DenseVecArrayHeader)));
            build.mov(tmp2W, idxReg);
            build.add(tmp1, tmp1, tmp2, 5);
        }

        build.ldr(tmp2, mem(tmp1, 0));
        build.movz(tmp3, uint16_t(DENSE_DOUBLE_HOLE_BITS & 0xffffu), 0);
        build.movk(tmp3, uint16_t((DENSE_DOUBLE_HOLE_BITS >> 48) & 0xffffu), 48);
        build.cmp(tmp2, tmp3);
        build.b(ConditionA64::Equal, fail);

        Label needAlloc, doCopy;
        emitLoadTagA64(build, tmp3, mem(rBase, ra * int(sizeof(TValue)) + kTagLoadOffset));
        emitCompareTagA64(build, tmp3W, LUA_TVECTOR);
        build.b(ConditionA64::NotEqual, needAlloc);

        build.ldr(tmp2, mem(rBase, ra * int(sizeof(TValue)) + int(offsetof(TValue, value))));
        build.b(doCopy);

        build.setLabel(needAlloc);
        build.ldr(tmp2, mem(rState, int32_t(offsetof(lua_State, stacklanes))));

        ColdVecStub stub;
        stub.kind = ColdVecStubKind::EnsureStackLanes;
        stub.outReg = tmp2;
        stub.pcpos = currBcPos;
        snapshotColdRegs(stub.liveGprMask, stub.liveSimdMask, tmp2, tmp3);
        stub.liveSimdMask &= ~(1u << qtmp.index);
        build.cbz(tmp2, stub.self);
        stub.resume = build.setLabel();
        coldVecStubs.push_back(stub);

        build.ldr(tmp3, mem(rState, int32_t(offsetof(lua_State, stack))));
        build.sub(tmp3, rBase, tmp3);
        if (ra != 0)
            build.add(tmp3, tmp3, uint16_t(ra * sizeof(TValue)));
        build.add(tmp2, tmp2, tmp3, 1);
        build.str(tmp2, mem(rBase, ra * int(sizeof(TValue)) + int(offsetof(TValue, value))));
        emitStoreTagImmA64(build, tmp3, mem(rBase, ra * int(sizeof(TValue)) + kTagLoadOffset), LUA_TVECTOR);

        build.setLabel(doCopy);
        build.ldr(qtmp, mem(tmp1, 0));
        build.str(qtmp, mem(tmp2, 0));
        build.ldr(qtmp, mem(tmp1, 16));
        build.str(qtmp, mem(tmp2, 16));
#else
        CODEGEN_ASSERT(!"GET_DENSE_VEC is only used when LUA_VECTOR_DOUBLE == 1");
#endif
        break;
    }

    case IrCmd::SET_DENSE_VEC:
    {
#if LUA_VECTOR_DOUBLE == 1
        static_assert(
            (MARK_VEC_DENSE_ARRAY & (MARK_VEC_DENSE_ARRAY - 1)) == 0 && MARK_VEC_DENSE_ARRAY != 0,
            "A64 tst immediate expects single-bit MARK_VEC_DENSE_ARRAY"
        );
        static_assert(((DENSE_DOUBLE_HOLE_BITS >> 16) & 0xffffffffULL) == 0, "A64 hole bits must fit in two movz/movk chunks");
        Label& fail = labelOp(OP_D(inst));
        int ra = vmRegOp(OP_C(inst));
        bool hasConstIdx = OP_B(inst).kind == IrOpKind::Constant;
        int constIdx = hasConstIdx ? intOp(OP_B(inst)) : 0;

        if (hasConstIdx && constIdx < 0)
        {
            build.b(fail);
            break;
        }

        RegisterA64 table = regOp(OP_A(inst));
        RegisterA64 idxReg = hasConstIdx ? noreg : regOp(OP_B(inst));
        RegisterA64 tmp1 = regs.allocTemp(KindA64::x);
        RegisterA64 tmp2 = regs.allocTemp(KindA64::x);
        RegisterA64 tmp3 = regs.allocTemp(KindA64::x);
        RegisterA64 qtmp = regs.allocTemp(KindA64::q);
        RegisterA64 tmp1W = castReg(KindA64::w, tmp1);
        RegisterA64 tmp2W = castReg(KindA64::w, tmp2);
        RegisterA64 tmp3W = castReg(KindA64::w, tmp3);

        build.ldrb(tmp1W, mem(table, int32_t(offsetof(LuaTable, marked))));
        build.tst(tmp1W, uint32_t(MARK_VEC_DENSE_ARRAY)); // can't use tbz because its jump offset is too short
        build.b(ConditionA64::Equal, fail);

        build.ldrb(tmp1W, mem(table, int32_t(offsetof(LuaTable, readonly))));
        build.cbnz(tmp1W, fail);

        build.ldr(tmp1, mem(table, int32_t(offsetof(LuaTable, metatable))));
        build.cbnz(tmp1, fail);

        emitLoadTagA64(build, tmp1, mem(rBase, ra * int(sizeof(TValue)) + kTagLoadOffset));
        emitCompareTagA64(build, tmp1W, LUA_TVECTOR);
        build.b(ConditionA64::NotEqual, fail);

        build.ldr(tmp2, mem(rBase, ra * int(sizeof(TValue)) + int(offsetof(TValue, value))));
        build.ldr(tmp1, mem(tmp2, 0));
        build.movz(tmp3, uint16_t(DENSE_DOUBLE_HOLE_BITS & 0xffffu), 0);
        build.movk(tmp3, uint16_t((DENSE_DOUBLE_HOLE_BITS >> 48) & 0xffffu), 48);
        build.cmp(tmp1, tmp3);
        build.b(ConditionA64::Equal, fail);

        build.ldr(tmp1, mem(table, int32_t(offsetof(LuaTable, array))));
        build.ldr(tmp3W, mem(tmp1, int32_t(offsetof(DenseVecArrayHeader, capacity))));
        if (hasConstIdx)
        {
            if (size_t(constIdx) <= AssemblyBuilderA64::kMaxImmediate)
            {
                build.cmp(tmp3W, uint16_t(constIdx));
            }
            else
            {
                build.mov(tmp2W, constIdx);
                build.cmp(tmp3W, tmp2W);
            }
        }
        else
        {
            build.cmp(tmp3W, idxReg);
        }
        build.b(ConditionA64::UnsignedLessEqual, fail);

        if (hasConstIdx && size_t(constIdx) > AssemblyBuilderA64::kMaxImmediate)
            build.ldr(tmp2, mem(rBase, ra * int(sizeof(TValue)) + int(offsetof(TValue, value))));

        if (hasConstIdx)
        {
            size_t disp = sizeof(DenseVecArrayHeader) + size_t(constIdx) * sizeof(DoubleVectorLanes);
            if (disp <= AssemblyBuilderA64::kMaxImmediate)
            {
                build.add(tmp1, tmp1, uint16_t(disp));
            }
            else if (disp <= size_t(INT32_MAX))
            {
                build.mov(tmp3, int(disp));
                build.add(tmp1, tmp1, tmp3);
            }
            else
            {
                build.add(tmp1, tmp1, uint16_t(sizeof(DenseVecArrayHeader)));
                build.mov(tmp3W, constIdx);
                build.add(tmp1, tmp1, tmp3, 5);
            }
        }
        else
        {
            build.add(tmp1, tmp1, uint16_t(sizeof(DenseVecArrayHeader)));
            build.mov(tmp3W, idxReg);
            build.add(tmp1, tmp1, tmp3, 5);
        }

        build.ldr(qtmp, mem(tmp2, 0));
        build.str(qtmp, mem(tmp1, 0));
        build.ldr(qtmp, mem(tmp2, 16));
        build.str(qtmp, mem(tmp1, 16));
#else
        CODEGEN_ASSERT(!"SET_DENSE_VEC is only used when LUA_VECTOR_DOUBLE == 1");
#endif
        break;
    }

    case IrCmd::FALLBACK_NEWCLASS:
        LUAU_ASSERT(FFlag::DebugLuauUserDefinedClassesRuntime);
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmReg || OP_C(inst).kind == IrOpKind::Undef);

        regs.spill(index);
        emitFallback(build, offsetof(NativeContext, executeNEWCLASS), uintOp(OP_A(inst)));
        break;

    case IrCmd::FALLBACK_NEWCLASSMEMBER:
        LUAU_ASSERT(FFlag::DebugLuauUserDefinedClassesRuntime);
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmReg);

        regs.spill(index);
        emitFallback(build, offsetof(NativeContext, executeNEWCLASSMEMBER), uintOp(OP_A(inst)));
        break;

    case IrCmd::FALLBACK_GETPRIVATEFIELD:
        LUAU_ASSERT(FFlag::DebugLuauUserDefinedClassesRuntime);
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_D(inst).kind == IrOpKind::Constant);

        regs.spill(index);
        emitFallback(build, offsetof(NativeContext, executeGETPRIVATEFIELD), uintOp(OP_A(inst)));
        break;

    case IrCmd::FALLBACK_SETPRIVATEFIELD:
        LUAU_ASSERT(FFlag::DebugLuauUserDefinedClassesRuntime);
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmReg);

        regs.spill(index);
        emitFallback(build, offsetof(NativeContext, executeSETPRIVATEFIELD), uintOp(OP_A(inst)));
        break;

        // To handle unsupported instructions, add "case IrCmd::OP" and make sure to set error = true!
    }

    valueTracker.afterInstLowering(inst, index);

    regs.currInstIdx = kInvalidInstIdx;

    regs.freeLastUseRegs(inst, index);
    regs.freeTempRegs();

    // Free register if there is no user of the result
    if (inst.lastUse == 0 && hasResult(inst.cmd))
    {
        regs.freeReg(inst.regA64);
        inst.regA64 = noreg;
    }
}

void IrLoweringA64::startBlock(const IrBlock& curr)
{
#if LUA_VECTOR_DOUBLE == 1
    cachedTagSrcInst = kInvalidInstIdx;
    cachedTagInst = kInvalidInstIdx;
#endif
    if (curr.startpc != kBlockNoStartPc)
        allocAndIncrementCounterAt(
            curr.kind == IrBlockKind::Fallback ? CodeGenCounter::FallbackBlockExecuted : CodeGenCounter::RegularBlockExecuted, curr.startpc
        );

    if (curr.kind == IrBlockKind::ExitSync)
    {
        uint32_t blockIdx = function.getBlockIndex(curr);
        regs.setupExitSyncEntry(blockIdx);

        // With register state restored, we can restore value location tracking
        valueTracker.setupExitSyncEntry(blockIdx);
    }
}

void IrLoweringA64::finishBlock(const IrBlock& curr, const IrBlock& next)
{
    if (!regs.spills.empty())
    {
        // If we have spills remaining, we have to immediately lower the successor block
        for (uint32_t predIdx : predecessors(function.cfg, function.getBlockIndex(next)))
            CODEGEN_ASSERT(predIdx == function.getBlockIndex(curr) || function.blocks[predIdx].kind == IrBlockKind::Dead);

        // And the next block cannot be a join block in cfg
        CODEGEN_ASSERT(next.useCount == 1);
    }
}

void IrLoweringA64::finishFunction()
{
    if (logger && logger->options.includeAssembly)
        logger->formatAppend("; interrupt handlers\n");

    for (InterruptHandler& handler : interruptHandlers)
    {
        build.setLabel(handler.self);
        build.mov(x0, (handler.pcpos + 1) * sizeof(Instruction));
        build.adr(x1, handler.next);
        build.b(helpers.interrupt);
    }

    if (logger && logger->options.includeAssembly)
        logger->formatAppend("; exit handlers\n");

    for (ExitHandler& handler : exitHandlers)
    {
        if (handler.pcpos == kVmExitEntryGuardPc)
        {
            build.setLabel(handler.self);

            allocAndIncrementCounterAt(CodeGenCounter::VmExitTaken, ~0u);

            build.b(helpers.exitContinueVmClearNativeFlag);
        }
        else
        {
            build.setLabel(handler.self);

            allocAndIncrementCounterAt(CodeGenCounter::VmExitTaken, handler.pcpos);

            build.mov(x0, handler.pcpos * sizeof(Instruction));
            build.b(helpers.updatePcAndContinueInVm);
        }
    }

#if LUA_VECTOR_DOUBLE == 1
    emitColdVecStubs();
#endif

    // An undefined instruction is placed after the function to be used as an aborting jump offset
    function.endLocation = build.getLabelOffset(build.setLabel());
    build.udf();

    if (stats)
    {
        if (error)
            stats->loweringErrors++;

        if (regs.error)
            stats->regAllocErrors++;
    }
}

#if LUA_VECTOR_DOUBLE == 1
void IrLoweringA64::snapshotColdRegs(uint32_t& liveGprMask, uint32_t& liveSimdMask, RegisterA64 excludeGpr1, RegisterA64 excludeGpr2) const
{
    liveGprMask = regs.gpr.base & ~regs.gpr.free;
    if (excludeGpr1 != noreg)
        liveGprMask &= ~(1u << excludeGpr1.index);
    if (excludeGpr2 != noreg)
        liveGprMask &= ~(1u << excludeGpr2.index);

    liveSimdMask = regs.simd.base & ~regs.simd.free;
}

void IrLoweringA64::emitCompareDoubleVecTagAndJump(ColdVecStub& stub, IrOp valOp, RegisterA64 srcVal, uint32_t index, RegisterA64 excludeGpr)
{
    if (cachedTagSrcInst == valOp.index && cachedTagInst != kInvalidInstIdx)
    {
        IrInst& tagInst = function.instructions[cachedTagInst];
        if (tagInst.lastUse >= index && !tagInst.spilled && !tagInst.needsReload && tagInst.regA64 != noreg)
        {
            emitCompareTagA64(build, tagInst.regA64, LUA_TVECTOR);
            snapshotColdRegs(stub.liveGprMask, stub.liveSimdMask, excludeGpr);
            build.b(ConditionA64::Equal, stub.self);
            return;
        }
    }

    RegisterA64 tagTmp = excludeGpr != noreg ? castReg(KindA64::w, excludeGpr) : regs.allocTemp(KindA64::w);
    build.umov_4s(tagTmp, srcVal, 3);
    emitCompareTagA64(build, tagTmp, LUA_TVECTOR);
    snapshotColdRegs(stub.liveGprMask, stub.liveSimdMask, excludeGpr == noreg ? tagTmp : excludeGpr);
    build.b(ConditionA64::Equal, stub.self);
    if (excludeGpr == noreg)
        regs.freeTemp(tagTmp);
}

void IrLoweringA64::emitColdVecStubs()
{
    if (coldVecStubs.empty())
        return;

    if (logger && logger->options.includeAssembly)
        logger->formatAppend("; owner-local double vector cold stubs\n");

    for (ColdVecStub& stub : coldVecStubs)
    {
        build.setLabel(stub.self);

        switch (stub.kind)
        {
        case ColdVecStubKind::EnsureStackLanes:
        {
            emitSaveColdRegsA64(build, stub.liveGprMask, stub.liveSimdMask);
            emitSetSavedPcA64(build, x0, x1, stub.pcpos);
            build.mov(x0, rState);
            build.ldr(x4, mem(rNativeContext, offsetof(NativeContext, ensureStackLanes)));
            build.blr(x4);
            if (stub.outReg != x0)
                build.mov(stub.outReg, x0);
            emitRestoreColdRegsA64(build, stub.liveGprMask, stub.liveSimdMask);
            build.b(stub.resume);
            break;
        }
        case ColdVecStubKind::GetTableArrLanes:
        {
            uint32_t saveGpr = stub.liveGprMask | (1u << stub.ownerReg.index);
            emitSaveColdRegsA64(build, saveGpr, stub.liveSimdMask);
            emitSetSavedPcA64(build, x0, x1, stub.pcpos);
            build.mov(x0, rState);
            loadColdGprA64(build, x1, stub.ownerReg, saveGpr);
            build.ldr(x4, mem(rNativeContext, offsetof(NativeContext, getTableArrLanes)));
            build.blr(x4);
            if (stub.outReg != x0)
                build.mov(stub.outReg, x0);
            emitRestoreColdRegsA64(build, stub.liveGprMask, stub.liveSimdMask);
            build.b(stub.resume);
            break;
        }
        case ColdVecStubKind::CopyVec2Stack:
        {
            uint32_t fastGpr = stub.liveGprMask & kFastScratchGprA64;
            emitSaveColdRegsA64(build, fastGpr, 0);
            emitSetSavedPcA64(build, x0, x1, stub.pcpos);

            if (unsigned(stub.dstDisp * sizeof(TValue)) <= AssemblyBuilderA64::kMaxImmediate)
            {
                build.add(x0, rBase, uint16_t(stub.dstDisp * sizeof(TValue)));
            }
            else
            {
                build.mov(x0, int32_t(stub.dstDisp * sizeof(TValue)));
                build.add(x0, rBase, x0);
            }
            build.fmov(x1, castReg(KindA64::d, stub.srcValReg));
            build.bl(helpers.copyVec2Stack);

            emitRestoreColdRegsA64(build, fastGpr, 0);
            build.b(stub.resume);
            break;
        }
        case ColdVecStubKind::CopyVec2Heap:
        {
            uint32_t inputGpr = 0;
            if (stub.ownerReg != noreg)
                inputGpr |= (1u << stub.ownerReg.index);
            if (stub.dstBaseReg != noreg)
                inputGpr |= (1u << stub.dstBaseReg.index);
            if (stub.arrLanesReg != noreg)
                inputGpr |= (1u << stub.arrLanesReg.index);

            uint32_t fastSaveGpr = (stub.liveGprMask | inputGpr) & kFastScratchGprA64;
            uint32_t fastRestoreGpr = stub.liveGprMask & kFastScratchGprA64;

            emitSaveColdRegsA64(build, fastSaveGpr, 0);
            emitSetSavedPcA64(build, x0, x1, stub.pcpos);
            loadColdGprA64(build, x0, stub.dstBaseReg, fastSaveGpr);
            if (stub.dstDisp != 0)
                emitAddImmInPlaceA64(build, x0, x1, stub.dstDisp);
            loadColdGprA64(build, x1, stub.ownerReg, fastSaveGpr);
            build.fmov(x2, castReg(KindA64::d, stub.srcValReg));
            if (stub.arrLanesReg != noreg)
                loadColdGprA64(build, x3, stub.arrLanesReg, fastSaveGpr);

            Label* helperTarget = nullptr;
            switch (stub.ownerKind)
            {
            case StoreOwnerKind::TableArr:
                helperTarget = stub.arrLanesReg != noreg ? &helpers.copyVec2TableArrWithLanes : &helpers.copyVec2TableArr;
                break;
            case StoreOwnerKind::TableNode:
                helperTarget = &helpers.copyVec2TableNode;
                break;
            case StoreOwnerKind::TableGeneric:
                helperTarget = &helpers.copyVec2TableGeneric;
                break;
            case StoreOwnerKind::Closure:
                helperTarget = &helpers.copyVec2Closure;
                break;
            case StoreOwnerKind::Object:
                helperTarget = &helpers.copyVec2Object;
                break;
            default:
                CODEGEN_ASSERT(!"Unexpected StoreOwnerKind in CopyVec2Heap");
                break;
            }

            build.bl(*helperTarget);
            emitRestoreColdRegsA64(build, fastRestoreGpr, 0);
            build.b(stub.resume);
            break;
        }
        case ColdVecStubKind::CopyVec2Upval:
        {
            uint32_t saveAllGpr = stub.liveGprMask | (1u << stub.ownerReg.index);
            uint32_t fastSaveGpr = saveAllGpr & kFastScratchGprA64;
            uint32_t fastRestoreGpr = stub.liveGprMask & kFastScratchGprA64;

            emitSaveColdRegsA64(build, fastSaveGpr, 0);
            emitSetSavedPcA64(build, x0, x1, stub.pcpos);
            loadColdGprA64(build, x0, stub.ownerReg, fastSaveGpr);
            build.fmov(x1, castReg(KindA64::d, stub.srcValReg));
            build.bl(helpers.copyVec2Upval);
            emitRestoreColdRegsA64(build, fastRestoreGpr, 0);
            build.b(stub.resume);
            break;
        }
        }
    }
}
#endif

bool IrLoweringA64::hasError() const
{
    return error || regs.error;
}

bool IrLoweringA64::isFallthroughBlock(const IrBlock& target, const IrBlock& next)
{
    return target.start == next.start;
}

void IrLoweringA64::jumpOrFallthrough(IrBlock& target, const IrBlock& next)
{
    if (!isFallthroughBlock(target, next))
        build.b(target.label);
}

Label& IrLoweringA64::getTargetLabel(IrOp op, uint32_t index, Label& fresh)
{
    if (op.kind == IrOpKind::Undef)
        return fresh;

    if (op.kind == IrOpKind::VmExit)
    {
        if (uint32_t* index = exitHandlerMap.find(vmExitOp(op)))
            return exitHandlers[*index].self;

        return fresh;
    }

    return labelOp(op);
}

void IrLoweringA64::finalizeTargetLabel(IrOp op, uint32_t index, Label& fresh)
{
    if (op.kind == IrOpKind::Undef)
    {
        emitAbort(build, fresh);
    }
    else if (op.kind == IrOpKind::Block && blockOp(op).kind == IrBlockKind::ExitSync)
    {
        // Multi-branch instructions must capture exitSyncAllocToken before the first branch to verify all sync exit branches have same state
        if (exitSyncInstIdx == index)
            CODEGEN_ASSERT(exitSyncAllocToken == regs.getAllocToken());

        // Snapshot current register/spill locations of values the exit sync block needs, and release registers at last use
        VmExitSyncInfo* syncInfo = function.vmExitInfo.find(index);
        CODEGEN_ASSERT(syncInfo);

        for (auto argOp : syncInfo->argOps)
            regs.recordAndFreeLastUse(op.index, function.instOp(argOp), index);
    }
    else if (op.kind == IrOpKind::VmExit && fresh.id != 0)
    {
        exitHandlerMap[vmExitOp(op)] = uint32_t(exitHandlers.size());
        exitHandlers.push_back({fresh, vmExitOp(op)});
    }
}

void IrLoweringA64::checkSafeEnv(IrOp target, uint32_t index, const IrBlock& next)
{
    Label fresh; // used when guard aborts execution or jumps to a VM exit
    RegisterA64 temp = regs.allocTemp(KindA64::x);
    RegisterA64 tempw = castReg(KindA64::w, temp);
    build.ldr(temp, mem(rClosure, offsetof(Closure, env)));
    build.ldrb(tempw, mem(temp, offsetof(LuaTable, safeenv)));
    build.cbz(tempw, getTargetLabel(target, index, fresh));
    finalizeTargetLabel(target, index, fresh);
}

void IrLoweringA64::allocAndIncrementCounterAt(CodeGenCounter kind, uint32_t pcpos)
{
    if (!function.recordCounters)
        return;

    if (logger && logger->options.includeAssembly)
        logger->formatAppend("; counter kind %u at pcpos %d\n", unsigned(kind), pcpos);

    // {uint32_t, uint32_t, uint64_t}
    function.extraNativeData.push_back(unsigned(kind));
    function.extraNativeData.push_back(pcpos);
    incrementCounterAt(function.extraNativeData.size());
    function.extraNativeData.push_back(0);
    function.extraNativeData.push_back(0);
}

void IrLoweringA64::incrementCounterAt(size_t offset)
{
    RegisterA64 temp1 = regs.allocTemp(KindA64::x);
    RegisterA64 temp2 = regs.allocTemp(KindA64::x);

    // Get counter slot
    build.ldr(temp1, mem(rState, offsetof(lua_State, ci)));
    build.ldr(temp1, mem(temp1, offsetof(CallInfo, p)));
    build.ldr(temp1, mem(temp1, offsetof(Proto, execdata)));
    emitAddOffset(build, temp2, temp1, (unsigned(function.proto->sizecode) + offset) * 4);

    // Increment
    build.ldr(temp1, temp2);
    build.add(temp1, temp1, uint16_t(1));
    build.str(temp1, temp2);

    regs.freeTemp(temp1);
    regs.freeTemp(temp2);
}

#if LUA_VECTOR_DOUBLE == 0
void IrLoweringA64::packFloat4(RegisterA64 dst, IrOp x, IrOp y, IrOp z, IrOp w)
{
    auto getConstBits = [&](IrOp op, uint32_t& bits) -> bool
    {
        if (op.kind != IrOpKind::Constant)
            return false;
        bits = getFloatBits(float(doubleOp(op)));
        return true;
    };

    uint32_t bx = 0, by = 0, bz = 0, bw = 0;
    if (getConstBits(x, bx) && getConstBits(y, by) && getConstBits(z, bz) && getConstBits(w, bw))
    {
        if (bx == 0 && by == 0 && bz == 0 && bw == 0)
        {
            build.fmov(castReg(KindA64::d, dst), xzr);
        }
        else
        {
            RegisterA64 temp = regs.allocTemp(KindA64::x);
            uint32_t vec[4] = {bx, by, bz, bw};
            build.adr(temp, vec, sizeof(vec), 4);
            build.ldr(dst, temp);
            regs.freeTemp(temp);
        }
        return;
    }

    // Parallel NEON pack: dst = [x, y, ?, ?], zw = [z, w, ?, ?], dst = [x, y, z, w].
    RegisterA64 rx = tempFloat(x);
    RegisterA64 ry = tempFloat(y);
    build.zip1_4s(dst, castReg(KindA64::q, rx), castReg(KindA64::q, ry));
    if (x.kind != IrOpKind::Inst)
        regs.freeTemp(rx);
    if (y.kind != IrOpKind::Inst)
        regs.freeTemp(ry);

    RegisterA64 rz = tempFloat(z);
    RegisterA64 rw = tempFloat(w);
    RegisterA64 zw = z.kind != IrOpKind::Inst ? castReg(KindA64::q, rz) : regs.allocTemp(KindA64::q);
    build.zip1_4s(zw, castReg(KindA64::q, rz), castReg(KindA64::q, rw));
    build.zip1_2d(dst, dst, zw);
    if (z.kind != IrOpKind::Inst)
        regs.freeTemp(rz);
    else
        regs.freeTemp(zw);
    if (w.kind != IrOpKind::Inst)
        regs.freeTemp(rw);
}
#endif

void IrLoweringA64::checkObjectBarrierConditions(RegisterA64 object, RegisterA64 temp, RegisterA64 ra, IrOp raOp, int ratag, Label& skip)
{
    RegisterA64 tempw = castReg(KindA64::w, temp);

    // iscollectable(ra)
    if (ratag == -1 || !isGCO(ratag))
    {
        if (raOp.kind == IrOpKind::Inst)
        {
            build.umov_4s(tempw, ra, 3);
        }
        else
        {
            emitLoadTagA64(build, temp, tempAddr(raOp, kTagLoadOffset, temp));
        }

        emitCheckCollectableA64(build, tempw, skip);
    }

    // isblack(obj2gco(o))
    build.ldrb(tempw, mem(object, offsetof(GCheader, marked)));
    build.tbz(tempw, BLACKBIT, skip);

    // iswhite(gcvalue(ra))
    if (raOp.kind == IrOpKind::Inst)
    {
        build.fmov(temp, castReg(KindA64::d, ra));
    }
    else
    {
        AddressA64 addr = tempAddr(raOp, offsetof(TValue, value), temp);
        build.ldr(temp, addr);
    }

    build.ldrb(tempw, mem(temp, offsetof(GCheader, marked)));
    build.tst(tempw, bit2mask(WHITE0BIT, WHITE1BIT));
    build.b(ConditionA64::Equal, skip); // Equal = Zero after tst
}

RegisterA64 IrLoweringA64::tempDouble(IrOp op)
{
    if (op.kind == IrOpKind::Inst)
        return regOp(op);
    else if (op.kind == IrOpKind::Constant)
    {
        double val = doubleOp(op);
        RegisterA64 temp = regs.allocTemp(KindA64::d);

        if (AssemblyBuilderA64::isFmovSupportedFp64(val))
            build.fmov(temp, val);
        else
            emitConstDoubleToRegA64(build, temp, regs.allocTemp(KindA64::x), val);

        return temp;
    }
    else
    {
        CODEGEN_ASSERT(!"Unsupported instruction form");
        return noreg;
    }
}

RegisterA64 IrLoweringA64::tempFloat(IrOp op)
{
    if (op.kind == IrOpKind::Inst)
        return regOp(op);
    else if (op.kind == IrOpKind::Constant)
    {
        float val = float(doubleOp(op));

        if (AssemblyBuilderA64::isFmovSupportedFp32(val))
        {
            RegisterA64 temp = regs.allocTemp(KindA64::s);
            build.fmov(temp, val);
            return temp;
        }
        else
        {
            RegisterA64 temp = regs.allocTemp(KindA64::s);

            uint32_t vali = getFloatBits(val);

            if (vali == 0)
            {
                build.fmov(temp, wzr);
            }
            else if ((vali & 0xffff) == 0)
            {
                RegisterA64 temp2 = regs.allocTemp(KindA64::w);

                build.movz(temp2, uint16_t(vali >> 16), 16);
                build.fmov(temp, temp2);
            }
            else
            {
                RegisterA64 temp2 = regs.allocTemp(KindA64::x);

                build.adr(temp2, val);
                build.ldr(temp, temp2);
            }

            return temp;
        }
    }
    else
    {
        CODEGEN_ASSERT(!"Unsupported instruction form");
        return noreg;
    }
}

RegisterA64 IrLoweringA64::tempInt(IrOp op)
{
    if (op.kind == IrOpKind::Inst)
        return regOp(op);
    else if (op.kind == IrOpKind::Constant)
    {
        RegisterA64 temp = regs.allocTemp(KindA64::w);
        build.mov(temp, intOp(op));
        return temp;
    }
    else
    {
        CODEGEN_ASSERT(!"Unsupported instruction form");
        return noreg;
    }
}

RegisterA64 IrLoweringA64::tempInt64(IrOp op)
{
    if (op.kind == IrOpKind::Inst)
        return regOp(op);
    else if (op.kind == IrOpKind::Constant)
    {
        RegisterA64 temp = regs.allocTemp(KindA64::x);
        uint64_t u = uint64_t(int64Op(op));

        // Count non-zero halfwords (movz path) vs non-0xFFFF halfwords (movn path)
        int movzCount = 0;
        int movnCount = 0;
        for (int shift = 0; shift < 64; shift += 16)
        {
            uint16_t hw = uint16_t(u >> shift);
            if (hw != 0)
                movzCount++;
            if (hw != 0xFFFF)
                movnCount++;
        }

        if (movzCount <= movnCount)
        {
            // movz path: emit movz for first non-zero halfword, movk for rest
            bool first = true;
            for (int shift = 0; shift < 64; shift += 16)
            {
                uint16_t hw = uint16_t(u >> shift);
                if (hw != 0)
                {
                    if (first)
                    {
                        build.movz(temp, hw, shift);
                        first = false;
                    }
                    else
                    {
                        build.movk(temp, hw, shift);
                    }
                }
            }

            if (first)
                build.movz(temp, 0);
        }
        else
        {
            // movn path: use movn for first non-0xFFFF halfword, movk for rest
            bool first = true;
            for (int shift = 0; shift < 64; shift += 16)
            {
                uint16_t hw = uint16_t(u >> shift);
                if (hw != 0xFFFF)
                {
                    if (first)
                    {
                        build.movn(temp, uint16_t(~hw), shift);
                        first = false;
                    }
                    else
                    {
                        build.movk(temp, hw, shift);
                    }
                }
            }

            if (first)
                build.movn(temp, 0);
        }

        return temp;
    }
    else
    {
        CODEGEN_ASSERT(!"Unsupported instruction form");
        return noreg;
    }
}

RegisterA64 IrLoweringA64::tempUint(IrOp op)
{
    if (op.kind == IrOpKind::Inst)
        return regOp(op);
    else if (op.kind == IrOpKind::Constant)
    {
        RegisterA64 temp = regs.allocTemp(KindA64::w);
        build.mov(temp, unsigned(intOp(op)));
        return temp;
    }
    else
    {
        CODEGEN_ASSERT(!"Unsupported instruction form");
        return noreg;
    }
}

AddressA64 IrLoweringA64::tempAddr(IrOp op, int offset, RegisterA64 tempStorage)
{
    // This is needed to tighten the bounds checks in the VmConst case below
    CODEGEN_ASSERT(offset % 4 == 0);
    // Full encoded range is wider depending on the load size, but this assertion helps establish a smaller guaranteed working range [0..4096)
    CODEGEN_ASSERT(offset >= 0 && unsigned(offset / 4) <= AssemblyBuilderA64::kMaxImmediate);

    if (op.kind == IrOpKind::VmReg)
    {
        return mem(rBase, vmRegOp(op) * sizeof(TValue) + offset);
    }
    else if (op.kind == IrOpKind::VmConst)
    {
        size_t constantOffset = vmConstOp(op) * sizeof(TValue) + offset;

        // Note: cumulative offset is guaranteed to be divisible by 4; we can use that to expand the useful range that doesn't require temporaries
        if (constantOffset / 4 <= AddressA64::kMaxOffset)
            return mem(rConstants, int(constantOffset));

        RegisterA64 temp = tempStorage == noreg ? regs.allocTemp(KindA64::x) : tempStorage;
        CODEGEN_ASSERT(temp.kind == KindA64::x && "temp storage, when provided, must be an 'x' register");

        emitAddOffset(build, temp, rConstants, constantOffset);
        return temp;
    }
    // If we have a register, we assume it's a pointer to TValue
    else if (op.kind == IrOpKind::Inst)
    {
        CODEGEN_ASSERT(getCmdValueKind(function.instOp(op).cmd) == IrValueKind::Pointer);
        return mem(regOp(op), offset);
    }
    else
    {
        CODEGEN_ASSERT(!"Unsupported instruction form");
        return noreg;
    }
}

AddressA64 IrLoweringA64::tempAddrBuffer(IrOp bufferOp, IrOp indexOp, uint8_t tag)
{
    CODEGEN_ASSERT(tag == LUA_TUSERDATA || tag == LUA_TBUFFER || tag == LUA_TVECTOR);
    int dataOffset = tag == LUA_TBUFFER ? offsetof(Buffer, data) : tag == LUA_TVECTOR ? 0 : offsetof(Udata, data);

    if (indexOp.kind == IrOpKind::Inst)
    {
        CODEGEN_ASSERT(!producesDirtyHighRegisterBits(function.instOp(indexOp).cmd));

        RegisterA64 temp = regs.allocTemp(KindA64::x);
        build.add(temp, regOp(bufferOp), regOp(indexOp)); // implicit uxtw
        return mem(temp, dataOffset);
    }
    else if (indexOp.kind == IrOpKind::Constant)
    {
        // Since the resulting address may be used to load any size, including 1 byte, from an unaligned offset, we are limited by unscaled
        // encoding
        if (unsigned(intOp(indexOp)) + dataOffset <= 255)
            return mem(regOp(bufferOp), int(intOp(indexOp) + dataOffset));

        // indexOp can only be negative in dead code (since offsets are checked); this avoids assertion in emitAddOffset
        if (intOp(indexOp) < 0)
            return mem(regOp(bufferOp), dataOffset);

        RegisterA64 temp = regs.allocTemp(KindA64::x);
        emitAddOffset(build, temp, regOp(bufferOp), size_t(intOp(indexOp)));
        return mem(temp, dataOffset);
    }
    else
    {
        CODEGEN_ASSERT(!"Unsupported instruction form");
        return noreg;
    }
}

RegisterA64 IrLoweringA64::regOp(IrOp op)
{
    IrInst& inst = function.instOp(op);

    if (inst.spilled || inst.needsReload)
        regs.restoreReg(inst);

    CODEGEN_ASSERT(inst.regA64 != noreg);
    return inst.regA64;
}

IrConst IrLoweringA64::constOp(IrOp op) const
{
    return function.constOp(op);
}

uint8_t IrLoweringA64::tagOp(IrOp op) const
{
    return function.tagOp(op);
}

int IrLoweringA64::intOp(IrOp op) const
{
    return function.intOp(op);
}

int64_t IrLoweringA64::int64Op(IrOp op) const
{
    return function.int64Op(op);
}

unsigned IrLoweringA64::uintOp(IrOp op) const
{
    return function.uintOp(op);
}

unsigned IrLoweringA64::importOp(IrOp op) const
{
    return function.importOp(op);
}

double IrLoweringA64::doubleOp(IrOp op) const
{
    return function.doubleOp(op);
}

IrBlock& IrLoweringA64::blockOp(IrOp op) const
{
    return function.blockOp(op);
}

Label& IrLoweringA64::labelOp(IrOp op) const
{
    return blockOp(op).label;
}

ConditionA64 IrLoweringA64::emitTestConstTag(RegisterA64 srcW, uint8_t ctag)
{
#if LUA_VECTOR_DOUBLE == 0
    if (ctag == LUA_TVECTOR)
    {
        emitTestVectorTagA64(build, srcW);
        return ConditionA64::CarryClear;
    }
#endif
    if (ctag == LUA_TBOOLEAN)
    {
        RegisterA64 tmp = regs.allocTemp(KindA64::w);
        emitTestBoolTagA64(build, tmp, srcW);
        return ConditionA64::Equal;
    }
    if (ctag == LUA_TFUNCTION)
    {
        RegisterA64 tmp = regs.allocTemp(KindA64::w);
        emitTestFuncTagA64(build, tmp, srcW);
        return ConditionA64::Equal;
    }
    emitCompareTagA64(build, srcW, ctag);
    return ConditionA64::Equal;
}

void IrLoweringA64::emitCondBranch(ConditionA64 cond, IrOp trueOp, IrOp falseOp, const IrBlock& next)
{
    if (isFallthroughBlock(blockOp(falseOp), next))
    {
        build.b(cond, labelOp(trueOp));
        jumpOrFallthrough(blockOp(falseOp), next);
    }
    else
    {
        build.b(ConditionA64(int(cond) ^ 1), labelOp(falseOp));
        jumpOrFallthrough(blockOp(trueOp), next);
    }
}

} // namespace A64
} // namespace CodeGen
} // namespace Luau
