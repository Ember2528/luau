// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#include "IrLoweringX64.h"

#include "Luau/CodeGenOptions.h"
#include "Luau/DenseHash.h"
#include "Luau/IrCallWrapperX64.h"
#include "Luau/IrData.h"
#include "Luau/IrUtils.h"
#include "Luau/LoweringStats.h"

#include "BitUtils.h"
#include "CodeGenUtils.h"
#include "EmitBuiltinsX64.h"
#include "EmitCommonX64.h"
#include "EmitInstructionX64.h"
#include "NativeState.h"

#include "lstate.h"
#include "lgc.h"

LUAU_FASTFLAG(LuauCodegenMultiLaneDot)
LUAU_FASTFLAG(DebugLuauUserDefinedClassesRuntime)

namespace Luau
{
namespace CodeGen
{
namespace X64
{

static ConditionX64 negateTagCondX64(ConditionX64 cond)
{
    if (cond == ConditionX64::Below)
        return ConditionX64::AboveEqual;
    if (cond == ConditionX64::AboveEqual)
        return ConditionX64::Below;
    if (cond == ConditionX64::BelowEqual)
        return ConditionX64::Above;
    if (cond == ConditionX64::Above)
        return ConditionX64::BelowEqual;
    return getNegatedCondition(cond);
}

#if LUA_VECTOR_DOUBLE == 1
static bool canInterfereWithMemoryTag(IrCmd cmd)
{
    if (hasSideEffects(cmd))
    {
        switch (cmd)
        {
        case IrCmd::CHECK_TAG:
        case IrCmd::CHECK_READONLY:
        case IrCmd::CHECK_NO_METATABLE:
        case IrCmd::CHECK_SAFE_ENV:
        case IrCmd::CHECK_YIELDABLE:
        case IrCmd::CHECK_ARRAY_SIZE:
        case IrCmd::CHECK_SLOT_MATCH:
        case IrCmd::CHECK_NODE_NO_NEXT:
        case IrCmd::CHECK_NODE_VALUE:
        case IrCmd::CHECK_BUFFER_LEN:
        case IrCmd::CHECK_USERDATA_TAG:
        case IrCmd::CHECK_FAST_UDATA_TAG:
        case IrCmd::CHECK_FAST_LUD_TAG:
        case IrCmd::CHECK_FATHANDLE_KIND:
        case IrCmd::CHECK_FAST_OBJECT_SLOT:
        case IrCmd::CHECK_OBJECT_CLASS:
        case IrCmd::CHECK_CMP_NUM:
        case IrCmd::CHECK_CMP_INT:
        case IrCmd::CHECK_CMP_INT64:
        case IrCmd::CHECK_TRUTHY:
        case IrCmd::CHECK_DIV_INT64:
        case IrCmd::CHECK_FASTCALL_RES:
        case IrCmd::SET_SAVEDPC:
            return false;
        default:
            return true;
        }
    }

    switch (cmd)
    {
    case IrCmd::TABLE_SETNUM:
    case IrCmd::NEW_TABLE:
    case IrCmd::DUP_TABLE:
    case IrCmd::NEW_USERDATA:
    case IrCmd::NEWCLOSURE:
    case IrCmd::TRY_CALL_FASTGETTM:
    case IrCmd::CMP_ANY:
    case IrCmd::GET_TABLE_ARR_LANES:
        return true;
    default:
        return false;
    }
}

static void loadColdGprX64(AssemblyBuilderX64& build, RegisterX64 dst, RegisterX64 input, uint16_t savedGprMask)
{
    CODEGEN_ASSERT(dst.size == SizeX64::qword && input != noreg);
    RegisterX64 inputQ = qwordReg(input);
    if (savedGprMask & (1u << inputQ.index))
        build.mov(dst, qword[sColdSaveArea + coldGprSlotOffsetX64(inputQ.index)]);
    else if (dst != inputQ)
        build.mov(dst, inputQ);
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

IrLoweringX64::IrLoweringX64(LogBuilder* logger, AssemblyBuilderX64& build, ModuleHelpers& helpers, IrFunction& function, LoweringStats* stats)
    : logger(logger)
    , build(build)
    , helpers(helpers)
    , function(function)
    , stats(stats)
    , regs(logger, build, function, stats)
    , valueTracker(logger, function)

{
    valueTracker.setRestoreCallback(
        &regs,
        [](void* context, IrInst& inst)
        {
            ((IrRegAllocX64*)context)->restore(inst, false);
        }
    );

    build.align(kFunctionAlignment, X64::AlignmentDataX64::Ud2);
}

void IrLoweringX64::lowerInst(IrInst& inst, uint32_t index, const IrBlock& next)
{
    regs.currInstIdx = index;

    valueTracker.beforeInstLowering(inst);

    switch (inst.cmd)
    {
    case IrCmd::LOAD_TAG:
        inst.regX64 = regs.allocReg(SizeX64::dword, index);

        if (OP_A(inst).kind == IrOpKind::VmReg)
            build.mov(inst.regX64, luauRegTag(vmRegOp(OP_A(inst))));
        else if (OP_A(inst).kind == IrOpKind::VmConst)
            build.mov(inst.regX64, luauConstantTag(vmConstOp(OP_A(inst))));
        else if (OP_A(inst).kind == IrOpKind::Inst && getCmdValueKind(function.instOp(OP_A(inst)).cmd) == IrValueKind::Tvalue)
        {
            build.vpextrd(inst.regX64, regOp(OP_A(inst)), 3);
#if LUA_VECTOR_DOUBLE == 1
            cachedTagSrcInst = OP_A(inst).index;
            cachedTagInst = index;
#endif
        }
        // If we have a pointer register, we assume it's a pointer to TValue
        else if (OP_A(inst).kind == IrOpKind::Inst)
            build.mov(inst.regX64, dword[regOp(OP_A(inst)) + offsetof(TValue, tt)]);
        else
            CODEGEN_ASSERT(!"Unsupported instruction form");
        break;
    case IrCmd::LOAD_POINTER:
        inst.regX64 = regs.allocReg(SizeX64::qword, index);

        if (OP_A(inst).kind == IrOpKind::VmReg)
            build.mov(inst.regX64, luauRegValue(vmRegOp(OP_A(inst))));
        else if (OP_A(inst).kind == IrOpKind::VmConst)
            build.mov(inst.regX64, luauConstantValue(vmConstOp(OP_A(inst))));
        else if (OP_A(inst).kind == IrOpKind::Inst && getCmdValueKind(function.instOp(OP_A(inst)).cmd) == IrValueKind::Tvalue)
            build.vmovq(inst.regX64, regOp(OP_A(inst)));
        // If we have a pointer register, we assume it's a pointer to TValue
        else if (OP_A(inst).kind == IrOpKind::Inst)
            build.mov(inst.regX64, qword[regOp(OP_A(inst)) + offsetof(TValue, value)]);
        else
            CODEGEN_ASSERT(!"Unsupported instruction form");
        break;
    case IrCmd::LOAD_DOUBLE:
        if (OP_A(inst).kind == IrOpKind::Inst && getCmdValueKind(function.instOp(OP_A(inst)).cmd) == IrValueKind::Tvalue)
        {
            inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});
            RegisterX64 src = regOp(OP_A(inst));
            if (inst.regX64 != src)
                build.vmovapd(inst.regX64, src);
        }
        else
        {
            inst.regX64 = regs.allocReg(SizeX64::xmmword, index);

            if (OP_A(inst).kind == IrOpKind::VmReg)
                build.vmovsd(inst.regX64, luauRegValue(vmRegOp(OP_A(inst))));
            else if (OP_A(inst).kind == IrOpKind::VmConst)
                build.vmovsd(inst.regX64, luauConstantValue(vmConstOp(OP_A(inst))));
            else
                CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        break;
    case IrCmd::LOAD_INT:
        inst.regX64 = regs.allocReg(SizeX64::dword, index);

        if (OP_A(inst).kind == IrOpKind::Inst && getCmdValueKind(function.instOp(OP_A(inst)).cmd) == IrValueKind::Tvalue)
            build.vpextrd(inst.regX64, regOp(OP_A(inst)), 0);
        else
            build.mov(inst.regX64, luauRegValueInt(vmRegOp(OP_A(inst))));
        break;
    case IrCmd::LOAD_FLOAT:
        inst.regX64 = regs.allocReg(SizeX64::xmmword, index);

        if (OP_A(inst).kind == IrOpKind::VmReg)
            build.vmovss(inst.regX64, dword[rBase + vmRegOp(OP_A(inst)) * sizeof(TValue) + offsetof(TValue, value) + intOp(OP_B(inst))]);
        else if (OP_A(inst).kind == IrOpKind::VmConst)
            build.vmovss(inst.regX64, dword[rConstants + vmConstOp(OP_A(inst)) * sizeof(TValue) + offsetof(TValue, value) + intOp(OP_B(inst))]);
        else
            CODEGEN_ASSERT(!"Unsupported instruction form");
        break;
    case IrCmd::LOAD_INLINE_INT:
    {
        static_assert(offsetof(TValue, value) == 0 && offsetof(TValue, extra) == 8, "LOAD_INLINE_INT expects value at 0 and extra at 8");
        inst.regX64 = regs.allocReg(SizeX64::dword, index);
        int offset = intOp(OP_B(inst));
        int width = intOp(OP_C(inst));
        int disp = vmRegOp(OP_A(inst)) * int(sizeof(TValue)) + offset;
        if (width == 1)
            build.movzx(inst.regX64, byte[rBase + disp]);
        else if (width == 2)
            build.movzx(inst.regX64, word[rBase + disp]);
        else if (width == 4)
            build.mov(inst.regX64, dword[rBase + disp]);
        else
            CODEGEN_ASSERT(!"Unsupported LOAD_INLINE_INT width");
        break;
    }
    case IrCmd::LOAD_TVALUE:
    {
        inst.regX64 = regs.allocReg(SizeX64::xmmword, index);

        int addrOffset = HAS_OP_B(inst) ? intOp(OP_B(inst)) : 0;

        if (OP_A(inst).kind == IrOpKind::VmReg)
            build.vmovups(inst.regX64, luauReg(vmRegOp(OP_A(inst))));
        else if (OP_A(inst).kind == IrOpKind::VmConst)
            build.vmovups(inst.regX64, luauConstant(vmConstOp(OP_A(inst))));
        else if (OP_A(inst).kind == IrOpKind::Inst)
            build.vmovups(inst.regX64, xmmword[regOp(OP_A(inst)) + addrOffset]);
        else
            CODEGEN_ASSERT(!"Unsupported instruction form");
        break;
    }
    case IrCmd::LOAD_ENV:
        inst.regX64 = regs.allocReg(SizeX64::qword, index);

        build.mov(inst.regX64, sClosure);
        build.mov(inst.regX64, qword[inst.regX64 + offsetof(Closure, env)]);
        break;
    case IrCmd::GET_ARR_ADDR:
        if (OP_B(inst).kind == IrOpKind::Inst)
        {
            inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_B(inst)});

            if (dwordReg(inst.regX64) != regOp(OP_B(inst)))
                build.mov(dwordReg(inst.regX64), regOp(OP_B(inst)));

            build.shl(dwordReg(inst.regX64), kTValueSizeLog2);
            build.add(inst.regX64, qword[regOp(OP_A(inst)) + offsetof(LuaTable, array)]);
        }
        else if (OP_B(inst).kind == IrOpKind::Constant)
        {
            inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});

            build.mov(inst.regX64, qword[regOp(OP_A(inst)) + offsetof(LuaTable, array)]);

            if (intOp(OP_B(inst)) != 0)
                build.lea(inst.regX64, addr[inst.regX64 + intOp(OP_B(inst)) * sizeof(TValue)]);
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        break;
    case IrCmd::GET_TABLE_ARR_LANES:
#if LUA_VECTOR_DOUBLE == 1
    {
        RegisterX64 table = regOp(OP_A(inst));
        inst.regX64 = regs.allocReg(SizeX64::qword, index);
        ScopedRegX64 globalTmp{regs, SizeX64::qword};

        ColdVecStub stub;
        stub.kind = ColdVecStubKind::GetTableArrLanes;
        stub.outReg = inst.regX64;
        stub.ownerReg = table;
        stub.pcpos = currBcPos;
        snapshotColdRegs(stub.liveGprMask, stub.liveXmmMask, inst.regX64, globalTmp.reg);

        Label checkSlot1, done;
        build.mov(globalTmp.reg, qword[rState + offsetof(lua_State, global)]);
        build.cmp(qword[globalTmp.reg + offsetof(global_State, lastlanetable)], table);
        build.jcc(ConditionX64::NotEqual, checkSlot1);
        build.mov(inst.regX64, qword[globalTmp.reg + offsetof(global_State, lasttablelanes)]);
        build.test(inst.regX64, inst.regX64);
        build.jcc(ConditionX64::NotZero, done);
        build.jmp(stub.self);

        build.setLabel(checkSlot1);
        build.cmp(qword[globalTmp.reg + offsetof(global_State, lastlanetable) + sizeof(void*)], table);
        build.jcc(ConditionX64::NotEqual, stub.self);
        build.mov(inst.regX64, qword[globalTmp.reg + offsetof(global_State, lasttablelanes) + sizeof(void*)]);
        build.test(inst.regX64, inst.regX64);
        build.jcc(ConditionX64::Zero, stub.self);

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
        inst.regX64 = regs.allocReg(SizeX64::qword, index);

        ScopedRegX64 tmp{regs, SizeX64::qword};

        getTableNodeAtCachedSlot(build, tmp.reg, inst.regX64, regOp(OP_A(inst)), uintOp(OP_B(inst)));
        break;
    }
    case IrCmd::GET_HASH_NODE_ADDR:
    {
        // Custom bit shift value can only be placed in cl
        ScopedRegX64 shiftTmp{regs, regs.takeReg(rcx, kInvalidInstIdx)};

        inst.regX64 = regs.allocReg(SizeX64::qword, index);

        ScopedRegX64 tmp{regs, SizeX64::qword};

        build.mov(inst.regX64, qword[regOp(OP_A(inst)) + offsetof(LuaTable, node)]);
        build.mov(dwordReg(tmp.reg), 1);
        build.mov(byteReg(shiftTmp.reg), byte[regOp(OP_A(inst)) + offsetof(LuaTable, lsizenode)]);
        build.shl(dwordReg(tmp.reg), byteReg(shiftTmp.reg));
        build.dec(dwordReg(tmp.reg));
        build.and_(dwordReg(tmp.reg), uintOp(OP_B(inst)));
        build.shl(tmp.reg, kLuaNodeSizeLog2);
        build.add(inst.regX64, tmp.reg);
        break;
    };
    case IrCmd::GET_CLOSURE_UPVAL_ADDR:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});

        if (OP_A(inst).kind == IrOpKind::Undef)
        {
            build.mov(inst.regX64, sClosure);
        }
        else
        {
            RegisterX64 cl = regOp(OP_A(inst));
            if (inst.regX64 != cl)
                build.mov(inst.regX64, cl);
        }

        build.add(inst.regX64, offsetof(Closure, l.uprefs) + sizeof(TValue) * vmUpvalueOp(OP_B(inst)));
        break;
    }
    case IrCmd::GET_OBJECT_MEMBER_ADDR:
    {
        if (HAS_OP_C(inst))
        {
            RegisterX64 obj = regOp(OP_A(inst));
            RegisterX64 cls = regOp(OP_C(inst));
            inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_C(inst), OP_A(inst)});
            if (inst.regX64 != obj)
            {
                build.mov(dwordReg(inst.regX64), dword[cls + offsetof(LuauClass, ownprivatefieldsstart)]);
                build.shl(inst.regX64, kTValueSizeLog2);
                build.add(inst.regX64, qword[obj + offsetof(LuauObject, members)]);
                if (int offset = intOp(OP_B(inst)))
                    build.add(inst.regX64, int32_t(offset * sizeof(TValue)));
            }
            else
            {
                ScopedRegX64 tmp{regs, SizeX64::qword};
                build.mov(dwordReg(tmp.reg), dword[cls + offsetof(LuauClass, ownprivatefieldsstart)]);
                build.shl(tmp.reg, kTValueSizeLog2);
                build.mov(inst.regX64, qword[obj + offsetof(LuauObject, members)]);
                if (int offset = intOp(OP_B(inst)))
                    build.lea(inst.regX64, addr[inst.regX64 + tmp.reg + int32_t(offset * sizeof(TValue))]);
                else
                    build.add(inst.regX64, tmp.reg);
            }
        }
        else
        {
            inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});
            build.mov(inst.regX64, qword[regOp(OP_A(inst)) + offsetof(LuauObject, members)]);
            if (int offset = intOp(OP_B(inst)))
                build.add(inst.regX64, int32_t(offset * sizeof(TValue)));
        }
        break;
    }
    case IrCmd::GET_CLASS_PRIVATE_STATIC_ADDR:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});
        build.mov(inst.regX64, qword[regOp(OP_A(inst)) + offsetof(LuauClass, privatestaticmembers)]);
        if (int offset = intOp(OP_B(inst)))
            build.add(inst.regX64, int32_t(offset * sizeof(TValue)));
        break;
    }
    case IrCmd::STORE_TAG:
        if (OP_B(inst).kind == IrOpKind::Constant)
        {
            if (tagOp(OP_B(inst)) == LUA_TNIL)
            {
                // Write a full 16-byte nil TValue so subsequent 16-byte LOAD_TVALUE ops avoid a 4B->16B STLF stall.
                uint32_t nilTValue[4] = {0, 0, 0, luai_encodenantag(LUA_TNIL)};
                ScopedRegX64 tmp{regs, SizeX64::xmmword};
                build.vmovups(tmp.reg, build.bytes(nilTValue, sizeof(nilTValue), 16));
                if (OP_A(inst).kind == IrOpKind::Inst)
                    build.vmovups(xmmword[regOp(OP_A(inst))], tmp.reg);
                else
                    build.vmovups(luauReg(vmRegOp(OP_A(inst))), tmp.reg);
                break;
            }
            if (tagOp(OP_B(inst)) == LUA_TUSERDATA)
            {
                if (function.envInfo.hasImmutableUdata)
                {
                    ScopedRegX64 ptr{regs, SizeX64::qword};
                    ScopedRegX64 packQ{regs, SizeX64::qword};
                    ScopedRegX64 tmpQ{regs, SizeX64::qword};
                    if (OP_A(inst).kind == IrOpKind::Inst)
                    {
                        build.mov(ptr.reg, qword[regOp(OP_A(inst)) + offsetof(TValue, value)]);
                        emitLoadUdataTagAndExtraX64(build, packQ.reg, tmpQ.reg, ptr.reg);
                        build.mov(qword[regOp(OP_A(inst)) + offsetof(TValue, extra)], packQ.reg);
                    }
                    else
                    {
                        build.mov(ptr.reg, luauRegValue(vmRegOp(OP_A(inst))));
                        emitLoadUdataTagAndExtraX64(build, packQ.reg, tmpQ.reg, ptr.reg);
                        build.mov(qword[rBase + vmRegOp(OP_A(inst)) * sizeof(TValue) + offsetof(TValue, extra)], packQ.reg);
                    }
                    break;
                }
                function.bakedGenericNonImmUdataStore = true;
            }
#if LUA_VECTOR_DOUBLE == 0
            int32_t tagImm = tagOp(OP_B(inst)) == LUA_TVECTOR ? 0 : encodeTagImm(tagOp(OP_B(inst)));
#else
            int32_t tagImm = encodeTagImm(tagOp(OP_B(inst)));
#endif
            if (OP_A(inst).kind == IrOpKind::Inst)
                build.mov(dword[regOp(OP_A(inst)) + offsetof(TValue, tt)], tagImm);
            else
                build.mov(luauRegTag(vmRegOp(OP_A(inst))), tagImm);
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        break;
    case IrCmd::STORE_POINTER:
    {
        OperandX64 valueLhs =
            OP_A(inst).kind == IrOpKind::Inst ? qword[regOp(OP_A(inst)) + offsetof(TValue, value)] : luauRegValue(vmRegOp(OP_A(inst)));

        if (OP_B(inst).kind == IrOpKind::Constant)
        {
            CODEGEN_ASSERT(intOp(OP_B(inst)) == 0);
            build.mov(valueLhs, 0);
        }
        else if (OP_B(inst).kind == IrOpKind::Inst)
        {
            build.mov(valueLhs, regOp(OP_B(inst)));
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        break;
    }
    case IrCmd::STORE_EXTRA:
        if (OP_B(inst).kind == IrOpKind::Constant)
        {
            if (OP_A(inst).kind == IrOpKind::Inst)
                build.mov(dword[regOp(OP_A(inst)) + offsetof(TValue, extra)], intOp(OP_B(inst)));
            else
                build.mov(luauRegExtra(vmRegOp(OP_A(inst))), intOp(OP_B(inst)));
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        break;
    case IrCmd::STORE_DOUBLE:
    {
        OperandX64 valueLhs =
            OP_A(inst).kind == IrOpKind::Inst ? qword[regOp(OP_A(inst)) + offsetof(TValue, value)] : luauRegValue(vmRegOp(OP_A(inst)));

        if (OP_B(inst).kind == IrOpKind::Constant)
        {
            ScopedRegX64 tmp{regs, SizeX64::xmmword};

            build.vmovsd(tmp.reg, build.f64(doubleOp(OP_B(inst))));
            build.vmovsd(valueLhs, tmp.reg);
        }
        else if (OP_B(inst).kind == IrOpKind::Inst)
        {
            build.vmovsd(valueLhs, regOp(OP_B(inst)));
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        break;
    }
    case IrCmd::STORE_INT:
        if (OP_B(inst).kind == IrOpKind::Constant)
            build.mov(luauRegValueInt(vmRegOp(OP_A(inst))), intOp(OP_B(inst)));
        else if (OP_B(inst).kind == IrOpKind::Inst)
            build.mov(luauRegValueInt(vmRegOp(OP_A(inst))), regOp(OP_B(inst)));
        else
            CODEGEN_ASSERT(!"Unsupported instruction form");
        break;
    case IrCmd::STORE_VECTOR:
        storeFloat(luauRegValueVector(vmRegOp(OP_A(inst)), 0), OP_B(inst));
        storeFloat(luauRegValueVector(vmRegOp(OP_A(inst)), 1), OP_C(inst));
        storeFloat(luauRegValueVector(vmRegOp(OP_A(inst)), 2), OP_D(inst));

        if (HAS_OP_E(inst))
        {
#if LUA_VECTOR_DOUBLE == 0
            int32_t tagImm = tagOp(OP_E(inst)) == LUA_TVECTOR ? 0 : encodeTagImm(tagOp(OP_E(inst)));
#else
            int32_t tagImm = encodeTagImm(tagOp(OP_E(inst)));
#endif
            build.mov(luauRegTag(vmRegOp(OP_A(inst))), tagImm);
        }
        break;
    case IrCmd::STORE_TVALUE:
    {
        int addrOffset = HAS_OP_C(inst) ? intOp(OP_C(inst)) : 0;

#if LUA_VECTOR_DOUBLE == 1
        if (inst.doubleVecHint != DoubleVecHint::NonVector)
        {
            if (OP_A(inst).kind == IrOpKind::VmReg)
            {
                RegisterX64 srcVal = regOp(OP_B(inst));
                int ra = vmRegOp(OP_A(inst));

                ColdVecStub stub;
                stub.kind = ColdVecStubKind::CopyVec2Stack;
                stub.srcValReg = srcVal;
                stub.dstDisp = ra;
                stub.pcpos = currBcPos;

                if (inst.doubleVecHint == DoubleVecHint::Vector)
                {
                    snapshotColdRegs(stub.liveGprMask, stub.liveXmmMask);
                    build.jmp(stub.self);
                }
                else
                {
                    emitCompareDoubleVecTagAndJump(stub, OP_B(inst), srcVal, index);
                    build.vmovups(luauReg(ra), srcVal);
                }

                stub.resume = build.setLabel();
                coldVecStubs.push_back(stub);
                break;
            }
            else if (OP_A(inst).kind == IrOpKind::Inst)
            {
                RegisterX64 dstBase = regOp(OP_A(inst));
                RegisterX64 srcVal = regOp(OP_B(inst));
                RegisterX64 owner = regOp(OP_D(inst));
                StoreOwnerKind ownerKind = StoreOwnerKind(intOp(OP_E(inst)));
                RegisterX64 arrLanes = HAS_OP_F(inst) ? regOp(OP_F(inst)) : noreg;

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
                    snapshotColdRegs(stub.liveGprMask, stub.liveXmmMask);
                    build.jmp(stub.self);
                }
                else
                {
                    emitCompareDoubleVecTagAndJump(stub, OP_B(inst), srcVal, index);
                    build.vmovups(xmmword[dstBase + addrOffset], srcVal);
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

        if (OP_A(inst).kind == IrOpKind::VmReg)
            build.vmovups(luauReg(vmRegOp(OP_A(inst))), regOp(OP_B(inst)));
        else if (OP_A(inst).kind == IrOpKind::Inst)
            build.vmovups(xmmword[regOp(OP_A(inst)) + addrOffset], regOp(OP_B(inst)));
        else
            CODEGEN_ASSERT(!"Unsupported instruction form");
        break;
    }
    case IrCmd::STORE_SPLIT_TVALUE:
    {
        int addrOffset = HAS_OP_D(inst) ? intOp(OP_D(inst)) : 0;

        // Emit a single 16-byte store for heap destinations (where downstream GETTABLEKS/LOAD_TVALUE reads 16B)
        // so they forward without an 8B+4B->16B STLF stall. For VM registers, downstream consumers are typically
        // 4B CHECK_TAG and 8B LOAD_DOUBLE/LOAD_POINTER, so split 4B+8B avoids vpinsrd pressure and partial-offset STLF stalls.
        if (OP_A(inst).kind == IrOpKind::Inst)
        {
            uint8_t tag = tagOp(OP_B(inst));
            ScopedRegX64 xtmp{regs, SizeX64::xmmword};

            if ((tag == LUA_TBOOLEAN || tag == LUA_TNUMBER) && OP_C(inst).kind == IrOpKind::Constant)
            {
                int32_t encodedTag = tag == LUA_TBOOLEAN ? encodeBoolTagImm(intOp(OP_C(inst)) != 0) : encodeTagImm(tag);
                uint32_t tv[4] = {0, 0, 0, uint32_t(encodedTag)};
                if (tag == LUA_TBOOLEAN)
                {
                    tv[0] = uint32_t(intOp(OP_C(inst)) != 0);
                }
                else
                {
                    double d = doubleOp(OP_C(inst));
                    memcpy(tv, &d, sizeof(d));
                }
                build.vmovups(xtmp.reg, build.bytes(tv, sizeof(tv), 16));
            }
            else if (tag == LUA_TNUMBER)
            {
                build.vpinsrd(xtmp.reg, regOp(OP_C(inst)), build.i32(encodeTagImm(tag)), 3);
            }
            else if (tag == LUA_TBOOLEAN)
            {
                ScopedRegX64 tagTmp{regs, SizeX64::dword};
                build.mov(tagTmp.reg, regOp(OP_C(inst)));
                build.shl(tagTmp.reg, 4);
                build.or_(tagTmp.reg, int32_t(LUA_NANTAG_FALSE));
                build.vmovq(xtmp.reg, qwordReg(regOp(OP_C(inst))));
                build.vpinsrd(xtmp.reg, xtmp.reg, tagTmp.reg, 3);
            }
            else if (isGCO(tag) || (LUA_VECTOR_DOUBLE == 1 && tag == LUA_TVECTOR))
            {
                build.vmovq(xtmp.reg, qwordReg(regOp(OP_C(inst))));
                if (tag == LUA_TUSERDATA)
                {
                    uint32_t staticBits = 0;
                    uint32_t staticExtra = 0;
                    if (tryGetStaticUdataTagAndExtra(function, OP_C(inst), staticBits, staticExtra))
                    {
                        if (staticBits != LUA_NANTAG_USERDATA)
                            build.vpinsrd(xtmp.reg, xtmp.reg, build.i32(int32_t(staticExtra)), 2);
                        build.vpinsrd(xtmp.reg, xtmp.reg, build.i32(int32_t(staticBits)), 3);
                    }
                    else
                    {
                        ScopedRegX64 packQ{regs, SizeX64::qword};
                        ScopedRegX64 tmpQ{regs, SizeX64::qword};
                        emitLoadUdataTagAndExtraX64(build, packQ.reg, tmpQ.reg, regOp(OP_C(inst)));
                        build.vpinsrd(xtmp.reg, xtmp.reg, dwordReg(packQ.reg), 2);
                        build.shr(packQ.reg, 32);
                        build.vpinsrd(xtmp.reg, xtmp.reg, dwordReg(packQ.reg), 3);
                    }
                }
                else
                {
                    build.vpinsrd(xtmp.reg, xtmp.reg, build.i32(encodeTagImm(tag)), 3);
                }
            }
            else
            {
                CODEGEN_ASSERT(!"Unsupported instruction form");
            }
            build.vmovups(xmmword[regOp(OP_A(inst)) + addrOffset], xtmp.reg);
            break;
        }
        OperandX64 tagLhs =
            OP_A(inst).kind == IrOpKind::Inst ? dword[regOp(OP_A(inst)) + offsetof(TValue, tt) + addrOffset] : luauRegTag(vmRegOp(OP_A(inst)));

        if (tagOp(OP_B(inst)) == LUA_TBOOLEAN)
        {
            OperandX64 valueLhs = OP_A(inst).kind == IrOpKind::Inst ? dword[regOp(OP_A(inst)) + offsetof(TValue, value) + addrOffset]
                                                                    : luauRegValueInt(vmRegOp(OP_A(inst)));
            if (OP_C(inst).kind == IrOpKind::Constant)
            {
                bool bval = intOp(OP_C(inst)) != 0;
                build.mov(tagLhs, encodeBoolTagImm(bval));
                build.mov(valueLhs, int32_t(bval));
            }
            else
            {
                ScopedRegX64 tagTmp{regs, SizeX64::dword};
                build.mov(tagTmp.reg, regOp(OP_C(inst)));
                build.shl(tagTmp.reg, 4);
                build.or_(tagTmp.reg, int32_t(LUA_NANTAG_FALSE));
                build.mov(tagLhs, tagTmp.reg);
                build.mov(valueLhs, regOp(OP_C(inst)));
            }
        }
        else if (tagOp(OP_B(inst)) == LUA_TNUMBER)
        {
            build.mov(tagLhs, encodeTagImm(tagOp(OP_B(inst))));
            OperandX64 valueLhs = OP_A(inst).kind == IrOpKind::Inst ? qword[regOp(OP_A(inst)) + offsetof(TValue, value) + addrOffset]
                                                                    : luauRegValue(vmRegOp(OP_A(inst)));

            if (OP_C(inst).kind == IrOpKind::Constant)
            {
                ScopedRegX64 tmp{regs, SizeX64::xmmword};

                build.vmovsd(tmp.reg, build.f64(doubleOp(OP_C(inst))));
                build.vmovsd(valueLhs, tmp.reg);
            }
            else
            {
                build.vmovsd(valueLhs, regOp(OP_C(inst)));
            }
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
                        OperandX64 extraLhs = OP_A(inst).kind == IrOpKind::Inst
                                                  ? dword[regOp(OP_A(inst)) + offsetof(TValue, extra) + addrOffset]
                                                  : dword[rBase + vmRegOp(OP_A(inst)) * sizeof(TValue) + offsetof(TValue, extra)];
                        build.mov(extraLhs, int32_t(staticExtra));
                    }
                    build.mov(tagLhs, int32_t(staticBits));
                }
                else
                {
                    ScopedRegX64 packQ{regs, SizeX64::qword};
                    ScopedRegX64 tmpQ{regs, SizeX64::qword};
                    emitLoadUdataTagAndExtraX64(build, packQ.reg, tmpQ.reg, regOp(OP_C(inst)));
                    OperandX64 hiLhs = OP_A(inst).kind == IrOpKind::Inst
                                           ? qword[regOp(OP_A(inst)) + offsetof(TValue, extra) + addrOffset]
                                           : qword[rBase + vmRegOp(OP_A(inst)) * sizeof(TValue) + offsetof(TValue, extra)];
                    build.mov(hiLhs, packQ.reg);
                }
            }
            else
            {
                build.mov(tagLhs, encodeTagImm(tagOp(OP_B(inst))));
            }
            OperandX64 valueLhs = OP_A(inst).kind == IrOpKind::Inst ? qword[regOp(OP_A(inst)) + offsetof(TValue, value) + addrOffset]
                                                                    : luauRegValue(vmRegOp(OP_A(inst)));
            build.mov(valueLhs, regOp(OP_C(inst)));
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        break;
    }
    case IrCmd::ADD_INT:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst)});

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            build.lea(inst.regX64, addr[regOp(OP_B(inst)) + intOp(OP_A(inst))]);
        }
        else if (OP_A(inst).kind == IrOpKind::Inst)
        {
            if (inst.regX64 == regOp(OP_A(inst)))
            {
                if (OP_B(inst).kind == IrOpKind::Inst)
                    build.add(inst.regX64, regOp(OP_B(inst)));
                else if (intOp(OP_B(inst)) == 1)
                    build.inc(inst.regX64);
                else
                    build.add(inst.regX64, intOp(OP_B(inst)));
            }
            else
            {
                if (OP_B(inst).kind == IrOpKind::Inst)
                    build.lea(inst.regX64, addr[regOp(OP_A(inst)) + regOp(OP_B(inst))]);
                else
                    build.lea(inst.regX64, addr[regOp(OP_A(inst)) + intOp(OP_B(inst))]);
            }
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        break;
    }
    case IrCmd::ADD_INT64:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            int64_t value = int64Op(OP_A(inst));

            if (value >= INT32_MIN && value <= INT32_MAX)
            {
                build.lea(inst.regX64, addr[regOp(OP_B(inst)) + int32_t(value)]);
            }
            else
            {
                build.mov64(inst.regX64, value);
                build.add(inst.regX64, regOp(OP_B(inst)));
            }
        }
        else if (OP_A(inst).kind == IrOpKind::Inst)
        {
            if (inst.regX64 == regOp(OP_A(inst)))
            {
                if (OP_B(inst).kind == IrOpKind::Inst)
                    build.add(inst.regX64, regOp(OP_B(inst)));
                else if (int64Op(OP_B(inst)) == 1)
                    build.inc(inst.regX64);
                else
                {
                    int64_t value = int64Op(OP_B(inst));

                    if (value >= INT32_MIN && value <= INT32_MAX)
                    {
                        build.add(inst.regX64, int32_t(value));
                    }
                    else
                    {
                        ScopedRegX64 tmp{regs, SizeX64::qword};
                        build.mov64(tmp.reg, value);
                        build.add(inst.regX64, tmp.reg);
                    }
                }
            }
            else
            {
                if (OP_B(inst).kind == IrOpKind::Inst)
                {
                    build.lea(inst.regX64, addr[regOp(OP_A(inst)) + regOp(OP_B(inst))]);
                }
                else
                {
                    int64_t value = int64Op(OP_B(inst));

                    if (value >= INT32_MIN && value <= INT32_MAX)
                    {
                        build.lea(inst.regX64, addr[regOp(OP_A(inst)) + int32_t(value)]);
                    }
                    else
                    {
                        build.mov64(inst.regX64, value);
                        build.add(inst.regX64, regOp(OP_A(inst)));
                    }
                }
            }
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }

        break;
    }
    case IrCmd::SUB_INT:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst)});

        if (OP_A(inst).kind == IrOpKind::Inst)
        {
            if (OP_B(inst).kind == IrOpKind::Constant)
            {
                if (inst.regX64 != regOp(OP_A(inst)))
                    build.lea(inst.regX64, addr[regOp(OP_A(inst)) - intOp(OP_B(inst))]);
                else
                    build.sub(inst.regX64, intOp(OP_B(inst)));
            }
            else
            {
                // If result reuses the source, we can subtract in place, otherwise we need to setup our initial value
                if (inst.regX64 != regOp(OP_A(inst)))
                    build.mov(inst.regX64, regOp(OP_A(inst)));

                build.sub(inst.regX64, regOp(OP_B(inst)));
            }
        }
        else if (OP_B(inst).kind == IrOpKind::Inst)
        {
            build.mov(inst.regX64, intOp(OP_A(inst)));
            build.sub(inst.regX64, regOp(OP_B(inst)));
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        break;
    case IrCmd::SUB_INT64:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});

        if (OP_A(inst).kind == IrOpKind::Inst)
        {
            if (OP_B(inst).kind == IrOpKind::Constant)
            {
                int64_t value = int64Op(OP_B(inst));

                if (value >= INT32_MIN && value <= INT32_MAX)
                {
                    if (inst.regX64 != regOp(OP_A(inst)))
                        build.lea(inst.regX64, addr[regOp(OP_A(inst)) - int32_t(value)]);
                    else
                        build.sub(inst.regX64, int32_t(value));
                }
                else
                {
                    ScopedRegX64 tmp{regs, SizeX64::qword};
                    build.mov64(tmp.reg, value);

                    if (inst.regX64 != regOp(OP_A(inst)))
                        build.mov(inst.regX64, regOp(OP_A(inst)));

                    build.sub(inst.regX64, tmp.reg);
                }
            }
            else
            {
                // If result reuses the source, we can subtract in place, otherwise we need to setup our initial value
                if (inst.regX64 != regOp(OP_A(inst)))
                    build.mov(inst.regX64, regOp(OP_A(inst)));

                build.sub(inst.regX64, regOp(OP_B(inst)));
            }
        }
        else if (OP_B(inst).kind == IrOpKind::Inst)
        {
            build.mov64(inst.regX64, int64Op(OP_A(inst)));
            build.sub(inst.regX64, regOp(OP_B(inst)));
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        break;
    case IrCmd::SEXTI8_INT:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst)});

        build.movsx(inst.regX64, byteReg(regOp(OP_A(inst))));
        break;
    case IrCmd::SEXTI16_INT:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst)});

        build.movsx(inst.regX64, wordReg(regOp(OP_A(inst))));
        break;
    case IrCmd::ADD_NUM:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            ScopedRegX64 tmp{regs, SizeX64::xmmword};

            build.vmovsd(tmp.reg, memRegDoubleOp(OP_A(inst)));
            build.vaddsd(inst.regX64, tmp.reg, memRegDoubleOp(OP_B(inst)));
        }
        else
        {
            build.vaddsd(inst.regX64, regOp(OP_A(inst)), memRegDoubleOp(OP_B(inst)));
        }
        break;
    case IrCmd::SUB_NUM:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            ScopedRegX64 tmp{regs, SizeX64::xmmword};

            build.vmovsd(tmp.reg, memRegDoubleOp(OP_A(inst)));
            build.vsubsd(inst.regX64, tmp.reg, memRegDoubleOp(OP_B(inst)));
        }
        else
        {
            build.vsubsd(inst.regX64, regOp(OP_A(inst)), memRegDoubleOp(OP_B(inst)));
        }
        break;
    case IrCmd::MUL_NUM:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            ScopedRegX64 tmp{regs, SizeX64::xmmword};

            build.vmovsd(tmp.reg, memRegDoubleOp(OP_A(inst)));
            build.vmulsd(inst.regX64, tmp.reg, memRegDoubleOp(OP_B(inst)));
        }
        else
        {
            build.vmulsd(inst.regX64, regOp(OP_A(inst)), memRegDoubleOp(OP_B(inst)));
        }
        break;
    case IrCmd::MUL_INT64:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});

        build.mov(inst.regX64, memRegInt64Op(OP_A(inst)));
        build.imul(inst.regX64, memRegInt64Op(OP_B(inst)));
        break;
    case IrCmd::DIV_NUM:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            ScopedRegX64 tmp{regs, SizeX64::xmmword};

            build.vmovsd(tmp.reg, memRegDoubleOp(OP_A(inst)));
            build.vdivsd(inst.regX64, tmp.reg, memRegDoubleOp(OP_B(inst)));
        }
        else
        {
            build.vdivsd(inst.regX64, regOp(OP_A(inst)), memRegDoubleOp(OP_B(inst)));
        }
        break;
    case IrCmd::DIV_INT64:
    {
        // idiv clobbers rax (quotient) and rdx (remainder)
        ScopedRegX64 divRax{regs};
        ScopedRegX64 divRdx{regs};
        divRax.take(rax);
        divRdx.take(rdx);

        build.mov(rax, memRegInt64Op(OP_A(inst)));
        build.cqo(); // sign-extend RAX into RDX:RAX
        build.idiv(memRegInt64Op(OP_B(inst)));

        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst), OP_B(inst)});
        build.mov(inst.regX64, rax);
        break;
    }
    case IrCmd::IDIV_NUM:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            ScopedRegX64 tmp{regs, SizeX64::xmmword};

            build.vmovsd(tmp.reg, memRegDoubleOp(OP_A(inst)));
            build.vdivsd(inst.regX64, tmp.reg, memRegDoubleOp(OP_B(inst)));
        }
        else
        {
            build.vdivsd(inst.regX64, regOp(OP_A(inst)), memRegDoubleOp(OP_B(inst)));
        }
        build.vroundsd(inst.regX64, inst.regX64, inst.regX64, RoundingModeX64::RoundToNegativeInfinity);
        break;
    case IrCmd::IDIV_INT64:
    {
        // idiv clobbers rax (quotient) and rdx (remainder)
        ScopedRegX64 divRax{regs};
        divRax.take(rax);
        ScopedRegX64 divRdx{regs};
        divRdx.take(rdx);
        ScopedRegX64 tempB{regs, SizeX64::qword};

        build.mov(tempB.reg, memRegInt64Op(OP_B(inst)));

        // idiv divides RDX:RAX by operand; quotient in RAX, remainder in RDX
        build.mov(rax, memRegInt64Op(OP_A(inst)));
        build.cqo(); // sign-extend RAX into RDX:RAX
        build.idiv(tempB.reg);

        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst), OP_B(inst)});
        build.mov(inst.regX64, rax); // start with truncated quotient

        Label done;
        build.test(rdx, rdx);
        build.jcc(ConditionX64::Equal, done); // remainder == 0, no adjustment needed

        build.xor_(rdx, tempB.reg);
        build.jcc(ConditionX64::GreaterEqual, done); // same sign, no adjustment

        build.sub(inst.regX64, 1); // floor adjustment
        build.setLabel(done);

        break;
    }
    case IrCmd::UDIV_INT64:
    {
        // div clobbers rax (quotient) and rdx (remainder)
        ScopedRegX64 divRax{regs};
        ScopedRegX64 divRdx{regs};
        divRax.take(rax);
        divRdx.take(rdx);

        build.mov(rax, memRegInt64Op(OP_A(inst)));
        build.xor_(rdx, rdx); // zero-extend RAX into RDX:RAX
        build.div(memRegInt64Op(OP_B(inst)));

        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst), OP_B(inst)});
        build.mov(inst.regX64, rax);
        break;
    }
    case IrCmd::REM_INT64:
    {
        // idiv clobbers rax (quotient) and rdx (remainder)
        ScopedRegX64 divRax{regs};
        ScopedRegX64 divRdx{regs};
        divRax.take(rax);
        divRdx.take(rdx);
        ScopedRegX64 tempB{regs, SizeX64::qword};
        ScopedRegX64 tempA{regs, SizeX64::qword};
        build.mov(tempA.reg, memRegInt64Op(OP_A(inst)));
        build.mov(tempB.reg, memRegInt64Op(OP_B(inst)));

        // guard against dividend == INT64_MIN && divisor == -1 (signed overflow)
        // if that occurs, we must return 0
        Label skip, done;
        ScopedRegX64 tmpMin{regs, SizeX64::qword};

        build.cmp(tempB.reg, -1);
        build.jcc(ConditionX64::NotEqual, skip);

        build.mov(rdx, 0);
        build.mov64(tmpMin.reg, INT64_MIN);
        build.cmp(tempA.reg, tmpMin.reg);
        build.jcc(ConditionX64::Equal, done);

        build.setLabel(skip);

        build.mov(rax, tempA.reg);
        build.cqo(); // sign-extend RAX into RDX:RAX
        build.idiv(tempB.reg);

        build.setLabel(done);
        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst), OP_B(inst)});
        build.mov(inst.regX64, rdx);
        break;
    }
    case IrCmd::UREM_INT64:
    {
        // div clobbers rax (quotient) and rdx (remainder)
        ScopedRegX64 divRax{regs};
        ScopedRegX64 divRdx{regs};
        divRax.take(rax);
        divRdx.take(rdx);

        build.mov(rax, memRegInt64Op(OP_A(inst)));
        build.xor_(rdx, rdx); // zero-extend RAX into RDX:RAX
        build.div(memRegInt64Op(OP_B(inst)));

        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst), OP_B(inst)});
        build.mov(inst.regX64, rdx);
        break;
    }
    case IrCmd::MULADD_NUM:
    {
        if ((build.features & Feature_FMA3) != 0)
        {
            if (OP_A(inst).kind != IrOpKind::Inst)
            {
                inst.regX64 = regs.allocReg(SizeX64::xmmword, index);
                build.vmovsd(inst.regX64, memRegDoubleOp(OP_A(inst)));
            }
            else
            {
                inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});
                RegisterX64 aReg = regOp(OP_A(inst));
                if (inst.regX64 != aReg)
                    build.vmovupd(inst.regX64, aReg);
            }

            ScopedRegX64 optBTmp{regs};
            RegisterX64 bReg{};

            if (OP_B(inst).kind == IrOpKind::Constant)
            {
                optBTmp.alloc(SizeX64::xmmword);

                build.vmovsd(optBTmp.reg, memRegDoubleOp(OP_B(inst)));
                bReg = optBTmp.reg;
            }
            else
            {
                bReg = regOp(OP_B(inst));
            }

            build.vfmadd213pd(inst.regX64, bReg, memRegDoubleOp(OP_C(inst)));
        }
        else
        {
            inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

            if (OP_A(inst).kind != IrOpKind::Inst && OP_B(inst).kind != IrOpKind::Inst)
            {
                build.vmovsd(inst.regX64, memRegDoubleOp(OP_A(inst)));
                build.vmulsd(inst.regX64, inst.regX64, memRegDoubleOp(OP_B(inst)));
            }
            else if (OP_A(inst).kind == IrOpKind::Inst)
            {
                build.vmulsd(inst.regX64, regOp(OP_A(inst)), memRegDoubleOp(OP_B(inst)));
            }
            else
            {
                CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::Inst);
                build.vmulsd(inst.regX64, regOp(OP_B(inst)), memRegDoubleOp(OP_A(inst)));
            }

            build.vaddsd(inst.regX64, inst.regX64, memRegDoubleOp(OP_C(inst)));
        }
        break;
    }
    case IrCmd::MOD_NUM:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        ScopedRegX64 optLhsTmp{regs};
        RegisterX64 lhs;

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            optLhsTmp.alloc(SizeX64::xmmword);

            build.vmovsd(optLhsTmp.reg, memRegDoubleOp(OP_A(inst)));
            lhs = optLhsTmp.reg;
        }
        else
        {
            lhs = regOp(OP_A(inst));
        }

        if (OP_B(inst).kind == IrOpKind::Inst)
        {
            ScopedRegX64 tmp{regs, SizeX64::xmmword};

            build.vdivsd(tmp.reg, lhs, memRegDoubleOp(OP_B(inst)));
            build.vroundsd(tmp.reg, tmp.reg, tmp.reg, RoundingModeX64::RoundToNegativeInfinity);
            build.vmulsd(tmp.reg, tmp.reg, memRegDoubleOp(OP_B(inst)));
            build.vsubsd(inst.regX64, lhs, tmp.reg);
        }
        else
        {
            ScopedRegX64 tmp1{regs, SizeX64::xmmword};
            ScopedRegX64 tmp2{regs, SizeX64::xmmword};

            build.vmovsd(tmp1.reg, memRegDoubleOp(OP_B(inst)));
            build.vdivsd(tmp2.reg, lhs, tmp1.reg);
            build.vroundsd(tmp2.reg, tmp2.reg, tmp2.reg, RoundingModeX64::RoundToNegativeInfinity);
            build.vmulsd(tmp1.reg, tmp2.reg, tmp1.reg);
            build.vsubsd(inst.regX64, lhs, tmp1.reg);
        }
        break;
    }
    case IrCmd::MOD_INT64:
    {
        // idiv clobbers rax (quotient) and rdx (remainder)
        ScopedRegX64 divRax{regs};
        divRax.take(rax);
        ScopedRegX64 divRdx{regs};
        divRdx.take(rdx);
        ScopedRegX64 tempB{regs, SizeX64::qword};
        ScopedRegX64 tempA{regs, SizeX64::qword};
        build.mov(tempA.reg, memRegInt64Op(OP_A(inst)));
        build.mov(tempB.reg, memRegInt64Op(OP_B(inst)));

        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst), OP_B(inst)});

        // guard against dividend == INT64_MIN && divisor == -1 (signed overflow)
        // if that occurs, we must return 0
        Label skip, done;
        ScopedRegX64 tmpMin{regs, SizeX64::qword};

        build.cmp(tempB.reg, -1);
        build.jcc(ConditionX64::NotEqual, skip);

        build.mov(inst.regX64, 0);
        build.mov64(tmpMin.reg, INT64_MIN);
        build.cmp(tempA.reg, tmpMin.reg);
        build.jcc(ConditionX64::Equal, done);

        build.setLabel(skip);

        build.mov(rax, tempA.reg);
        build.cqo();
        build.idiv(tempB.reg);

        build.mov(inst.regX64, rdx);

        build.test(rdx, rdx);
        build.jcc(ConditionX64::Equal, done);

        build.xor_(rdx, tempB.reg);
        build.jcc(ConditionX64::GreaterEqual, done);

        build.add(inst.regX64, tempB.reg);
        build.setLabel(done);

        break;
    }
    case IrCmd::MIN_NUM:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            ScopedRegX64 tmp{regs, SizeX64::xmmword};

            build.vmovsd(tmp.reg, memRegDoubleOp(OP_A(inst)));
            build.vminsd(inst.regX64, tmp.reg, memRegDoubleOp(OP_B(inst)));
        }
        else
        {
            build.vminsd(inst.regX64, regOp(OP_A(inst)), memRegDoubleOp(OP_B(inst)));
        }
        break;
    case IrCmd::MAX_NUM:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            ScopedRegX64 tmp{regs, SizeX64::xmmword};

            build.vmovsd(tmp.reg, memRegDoubleOp(OP_A(inst)));
            build.vmaxsd(inst.regX64, tmp.reg, memRegDoubleOp(OP_B(inst)));
        }
        else
        {
            build.vmaxsd(inst.regX64, regOp(OP_A(inst)), memRegDoubleOp(OP_B(inst)));
        }
        break;
    case IrCmd::UNM_NUM:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        build.vxorpd(inst.regX64, regOp(OP_A(inst)), build.f64(-0.0));
        break;
    }
    case IrCmd::FLOOR_NUM:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        build.vroundsd(inst.regX64, inst.regX64, memRegDoubleOp(OP_A(inst)), RoundingModeX64::RoundToNegativeInfinity);
        break;
    case IrCmd::CEIL_NUM:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        build.vroundsd(inst.regX64, inst.regX64, memRegDoubleOp(OP_A(inst)), RoundingModeX64::RoundToPositiveInfinity);
        break;
    case IrCmd::ROUND_NUM:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        ScopedRegX64 tmp1{regs, SizeX64::xmmword};
        ScopedRegX64 tmp2{regs, SizeX64::xmmword};

        if (OP_A(inst).kind != IrOpKind::Inst)
            build.vmovsd(inst.regX64, memRegDoubleOp(OP_A(inst)));
        else if (regOp(OP_A(inst)) != inst.regX64)
            build.vmovsd(inst.regX64, inst.regX64, regOp(OP_A(inst)));

        build.vandpd(tmp1.reg, inst.regX64, build.f64x2(-0.0, -0.0));
        build.vmovsd(tmp2.reg, build.i64(0x3fdfffffffffffff)); // 0.49999999999999994
        build.vorpd(tmp1.reg, tmp1.reg, tmp2.reg);
        build.vaddsd(inst.regX64, inst.regX64, tmp1.reg);
        build.vroundsd(inst.regX64, inst.regX64, inst.regX64, RoundingModeX64::RoundToZero);
        break;
    }
    case IrCmd::SQRT_NUM:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        build.vsqrtsd(inst.regX64, inst.regX64, memRegDoubleOp(OP_A(inst)));
        break;
    case IrCmd::ABS_NUM:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst)
            build.vmovsd(inst.regX64, memRegDoubleOp(OP_A(inst)));
        else if (regOp(OP_A(inst)) != inst.regX64)
            build.vmovsd(inst.regX64, inst.regX64, regOp(OP_A(inst)));

        build.vandpd(inst.regX64, inst.regX64, build.i64(~(1LL << 63)));
        break;
    case IrCmd::SIGN_NUM:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        ScopedRegX64 tmp0{regs, SizeX64::xmmword};
        ScopedRegX64 tmp1{regs, SizeX64::xmmword};
        ScopedRegX64 tmp2{regs, SizeX64::xmmword};

        build.vxorpd(tmp0.reg, tmp0.reg, tmp0.reg);

        // Set tmp1 to -1 if arg < 0, else 0
        build.vcmpltsd(tmp1.reg, regOp(OP_A(inst)), tmp0.reg);
        build.vmovsd(tmp2.reg, build.f64(-1));
        build.vandpd(tmp1.reg, tmp1.reg, tmp2.reg);

        // Set mask bit to 1 if 0 < arg, else 0
        build.vcmpltsd(inst.regX64, tmp0.reg, regOp(OP_A(inst)));

        // Result = (mask-bit == 1) ? 1.0 : tmp1
        // If arg < 0 then tmp1 is -1 and mask-bit is 0, result is -1
        // If arg == 0 then tmp1 is 0 and mask-bit is 0, result is 0
        // If arg > 0 then tmp1 is 0 and mask-bit is 1, result is 1
        build.vblendvpd(inst.regX64, tmp1.reg, build.f64x2(1, 1), inst.regX64);
        break;
    }
    case IrCmd::ADD_FLOAT:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            ScopedRegX64 tmp{regs, SizeX64::xmmword};

            build.vmovss(tmp.reg, memRegFloatOp(OP_A(inst)));
            build.vaddss(inst.regX64, tmp.reg, memRegFloatOp(OP_B(inst)));
        }
        else
        {
            build.vaddss(inst.regX64, regOp(OP_A(inst)), memRegFloatOp(OP_B(inst)));
        }
        break;
    case IrCmd::SUB_FLOAT:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            ScopedRegX64 tmp{regs, SizeX64::xmmword};

            build.vmovss(tmp.reg, memRegFloatOp(OP_A(inst)));
            build.vsubss(inst.regX64, tmp.reg, memRegFloatOp(OP_B(inst)));
        }
        else
        {
            build.vsubss(inst.regX64, regOp(OP_A(inst)), memRegFloatOp(OP_B(inst)));
        }
        break;
    case IrCmd::MUL_FLOAT:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            ScopedRegX64 tmp{regs, SizeX64::xmmword};

            build.vmovss(tmp.reg, memRegFloatOp(OP_A(inst)));
            build.vmulss(inst.regX64, tmp.reg, memRegFloatOp(OP_B(inst)));
        }
        else
        {
            build.vmulss(inst.regX64, regOp(OP_A(inst)), memRegFloatOp(OP_B(inst)));
        }
        break;
    case IrCmd::DIV_FLOAT:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            ScopedRegX64 tmp{regs, SizeX64::xmmword};

            build.vmovss(tmp.reg, memRegFloatOp(OP_A(inst)));
            build.vdivss(inst.regX64, tmp.reg, memRegFloatOp(OP_B(inst)));
        }
        else
        {
            build.vdivss(inst.regX64, regOp(OP_A(inst)), memRegFloatOp(OP_B(inst)));
        }
        break;
    case IrCmd::MIN_FLOAT:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            ScopedRegX64 tmp{regs, SizeX64::xmmword};

            build.vmovss(tmp.reg, memRegFloatOp(OP_A(inst)));
            build.vminss(inst.regX64, tmp.reg, memRegFloatOp(OP_B(inst)));
        }
        else
        {
            build.vminss(inst.regX64, regOp(OP_A(inst)), memRegFloatOp(OP_B(inst)));
        }
        break;
    case IrCmd::MAX_FLOAT:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            ScopedRegX64 tmp{regs, SizeX64::xmmword};

            build.vmovss(tmp.reg, memRegFloatOp(OP_A(inst)));
            build.vmaxss(inst.regX64, tmp.reg, memRegFloatOp(OP_B(inst)));
        }
        else
        {
            build.vmaxss(inst.regX64, regOp(OP_A(inst)), memRegFloatOp(OP_B(inst)));
        }
        break;
    case IrCmd::UNM_FLOAT:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        build.vxorps(inst.regX64, regOp(OP_A(inst)), build.f32(-0.0));
        break;
    }
    case IrCmd::FLOOR_FLOAT:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        build.vroundss(inst.regX64, inst.regX64, memRegFloatOp(OP_A(inst)), RoundingModeX64::RoundToNegativeInfinity);
        break;
    case IrCmd::CEIL_FLOAT:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        build.vroundss(inst.regX64, inst.regX64, memRegFloatOp(OP_A(inst)), RoundingModeX64::RoundToPositiveInfinity);
        break;
    case IrCmd::SQRT_FLOAT:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        build.vsqrtss(inst.regX64, inst.regX64, memRegFloatOp(OP_A(inst)));
        break;
    case IrCmd::ABS_FLOAT:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst)
            build.vmovss(inst.regX64, memRegFloatOp(OP_A(inst)));
        else if (regOp(OP_A(inst)) != inst.regX64)
            build.vmovss(inst.regX64, inst.regX64, regOp(OP_A(inst)));

        build.vandps(inst.regX64, inst.regX64, build.i32(0x7fffffff));
        break;
    case IrCmd::SIGN_FLOAT:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        ScopedRegX64 tmp0{regs, SizeX64::xmmword};
        ScopedRegX64 tmp1{regs, SizeX64::xmmword};
        ScopedRegX64 tmp2{regs, SizeX64::xmmword};

        build.vxorps(tmp0.reg, tmp0.reg, tmp0.reg);

        // Set tmp1 to -1 if arg < 0, else 0
        build.vcmpltss(tmp1.reg, regOp(OP_A(inst)), tmp0.reg);
        build.vmovss(tmp2.reg, build.f32(-1.0f));
        build.vandps(tmp1.reg, tmp1.reg, tmp2.reg);

        // Set mask bit to 1 if 0 < arg, else 0
        build.vcmpltss(inst.regX64, tmp0.reg, regOp(OP_A(inst)));

        // Result = (mask-bit == 1) ? 1.0 : tmp1
        // If arg < 0 then tmp1 is -1 and mask-bit is 0, result is -1
        // If arg == 0 then tmp1 is 0 and mask-bit is 0, result is 0
        // If arg > 0 then tmp1 is 0 and mask-bit is 1, result is 1
        build.vblendvps(inst.regX64, tmp1.reg, build.f32x4(1, 1, 1, 1), inst.regX64);
        break;
    }
    case IrCmd::SELECT_NUM:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_C(inst), OP_D(inst)}); // can't reuse b if a is a memory operand

        ScopedRegX64 tmp{regs, SizeX64::xmmword};

        if (OP_C(inst).kind == IrOpKind::Inst)
            build.vcmpeqsd(tmp.reg, regOp(OP_C(inst)), memRegDoubleOp(OP_D(inst)));
        else
        {
            build.vmovsd(tmp.reg, memRegDoubleOp(OP_C(inst)));
            build.vcmpeqsd(tmp.reg, tmp.reg, memRegDoubleOp(OP_D(inst)));
        }

        if (OP_A(inst).kind == IrOpKind::Inst)
            build.vblendvpd(inst.regX64, regOp(OP_A(inst)), memRegDoubleOp(OP_B(inst)), tmp.reg);
        else
        {
            build.vmovsd(inst.regX64, memRegDoubleOp(OP_A(inst)));
            build.vblendvpd(inst.regX64, inst.regX64, memRegDoubleOp(OP_B(inst)), tmp.reg);
        }
        break;
    }
    case IrCmd::SELECT_INT64:
    {
        // Select B if C cond D, otherwise select A
        // A, B: int64 (endpoints), C, D: int64 (condition arguments), E: condition
        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});

        IrCondition cond = conditionOp(OP_E(inst));

        // Start with falseVal (A), conditionally replace with trueVal (B)
        build.mov(inst.regX64, memRegInt64Op(OP_A(inst)));

        ScopedRegX64 tmp{regs, SizeX64::qword};
        // Compare C vs D
        if (OP_C(inst).kind == IrOpKind::Inst)
            build.cmp(regOp(OP_C(inst)), memRegInt64Op(OP_D(inst)));
        else
        {
            build.mov(tmp.reg, memRegInt64Op(OP_C(inst)));
            build.cmp(tmp.reg, memRegInt64Op(OP_D(inst)));
        }

        // If condition is true, select B instead
        build.cmov(getConditionInt(cond), inst.regX64, memRegInt64Op(OP_B(inst)));

        break;
    }
    case IrCmd::SELECT_VEC:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_C(inst), OP_D(inst)});

        build.vcmpeqps(inst.regX64, regOp(OP_C(inst)), regOp(OP_D(inst)));
        build.vblendvps(inst.regX64, regOp(OP_A(inst)), regOp(OP_B(inst)), inst.regX64);

        break;
    }
    case IrCmd::SELECT_IF_TRUTHY:
    {
        inst.regX64 = regs.allocReg(SizeX64::xmmword, index); // No reuse since multiple inputs can be shared

        // Place lhs as the result, we will overwrite it with rhs if 'A' is falsy later
        build.vmovaps(inst.regX64, regOp(OP_B(inst)));

        // Get rhs register early, so a potential restore happens on both sides of a conditional control flow
        RegisterX64 c = regOp(OP_C(inst));

        ScopedRegX64 tmp{regs, SizeX64::dword};
        Label exit;

        // Check falsiness directly from tag (NIL = 0xffffff80, FALSE = 0xffffff81)
        build.vpextrd(tmp.reg, regOp(OP_A(inst)), 3);
        emitTestFalsyTagX64(build, tmp.reg, tmp.reg);
        build.jcc(ConditionX64::Above, exit); // Keep lhs if 'A' is truthy

        build.vmovaps(inst.regX64, c);

        build.setLabel(exit);
        break;
    }
    case IrCmd::ADD_VEC:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        RegisterX64 tmpa = regOp(OP_A(inst));
        RegisterX64 tmpb = (OP_A(inst) == OP_B(inst)) ? tmpa : regOp(OP_B(inst));

        build.vaddps(inst.regX64, tmpa, tmpb);
        break;
    }
    case IrCmd::SUB_VEC:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        RegisterX64 tmpa = regOp(OP_A(inst));
        RegisterX64 tmpb = (OP_A(inst) == OP_B(inst)) ? tmpa : regOp(OP_B(inst));

        build.vsubps(inst.regX64, tmpa, tmpb);
        break;
    }
    case IrCmd::MUL_VEC:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        RegisterX64 tmpa = regOp(OP_A(inst));
        RegisterX64 tmpb = (OP_A(inst) == OP_B(inst)) ? tmpa : regOp(OP_B(inst));

        build.vmulps(inst.regX64, tmpa, tmpb);
        break;
    }
    case IrCmd::DIV_VEC:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        RegisterX64 tmpa = regOp(OP_A(inst));
        RegisterX64 tmpb = (OP_A(inst) == OP_B(inst)) ? tmpa : regOp(OP_B(inst));

        build.vdivps(inst.regX64, tmpa, tmpb);
        break;
    }
    case IrCmd::IDIV_VEC:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        RegisterX64 tmpa = regOp(OP_A(inst));
        RegisterX64 tmpb = (OP_A(inst) == OP_B(inst)) ? tmpa : regOp(OP_B(inst));

        build.vdivps(inst.regX64, tmpa, tmpb);
        build.vroundps(inst.regX64, inst.regX64, RoundingModeX64::RoundToNegativeInfinity);
        break;
    }
    case IrCmd::MULADD_VEC:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        RegisterX64 tmpa = regOp(OP_A(inst));
        RegisterX64 tmpb = regOp(OP_B(inst));
        RegisterX64 tmpc = regOp(OP_C(inst));

        if ((build.features & Feature_FMA3) != 0)
        {
            if (inst.regX64 != tmpa)
                build.vmovups(inst.regX64, tmpa);

            build.vfmadd213ps(inst.regX64, tmpb, tmpc);
        }
        else
        {
            build.vmulps(inst.regX64, tmpa, tmpb);
            build.vaddps(inst.regX64, inst.regX64, tmpc);
        }

        break;
    }
    case IrCmd::UNM_VEC:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        build.vxorpd(inst.regX64, regOp(OP_A(inst)), build.f32x4(-0.0, -0.0, -0.0, -0.0));
        break;
    }
    case IrCmd::MIN_VEC:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        RegisterX64 tmpa = regOp(OP_A(inst));
        RegisterX64 tmpb = (OP_A(inst) == OP_B(inst)) ? tmpa : regOp(OP_B(inst));

        build.vminps(inst.regX64, tmpa, tmpb);
        break;
    }
    case IrCmd::MAX_VEC:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        RegisterX64 tmpa = regOp(OP_A(inst));
        RegisterX64 tmpb = (OP_A(inst) == OP_B(inst)) ? tmpa : regOp(OP_B(inst));

        build.vmaxps(inst.regX64, tmpa, tmpb);
        break;
    }
    case IrCmd::FLOOR_VEC:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        build.vroundps(inst.regX64, regOp(OP_A(inst)), RoundingModeX64::RoundToNegativeInfinity);
        break;
    }
    case IrCmd::CEIL_VEC:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        build.vroundps(inst.regX64, regOp(OP_A(inst)), RoundingModeX64::RoundToPositiveInfinity);
        break;
    }
    case IrCmd::ABS_VEC:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        build.vandps(inst.regX64, regOp(OP_A(inst)), build.u32x4(0x7fffffff, 0x7fffffff, 0x7fffffff, 0x7fffffff));
        break;
    }
    case IrCmd::DOT_VEC:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst), OP_B(inst)});

        RegisterX64 tmpa = regOp(OP_A(inst));
        RegisterX64 tmpb = (OP_A(inst) == OP_B(inst)) ? tmpa : regOp(OP_B(inst));

        if (LUA_VECTOR_SIZE == 4 || FFlag::LuauCodegenMultiLaneDot)
        {
            int lanes = intOp(OP_C(inst));
            CODEGEN_ASSERT(lanes == 3 || lanes == 4);

            if (lanes == 4)
            {
#if LUA_VECTOR_SIZE == 4
                // Match the VM's left-to-right four-lane reduction.
                ScopedRegX64 products{regs, SizeX64::xmmword};
                ScopedRegX64 lane{regs, SizeX64::xmmword};
                build.vmulps(products.reg, tmpa, tmpb);
                build.vpshufps(lane.reg, products.reg, products.reg, 0x55);
                build.vaddss(inst.regX64, products.reg, lane.reg);
                build.vpshufps(lane.reg, products.reg, products.reg, 0xaa);
                build.vaddss(inst.regX64, inst.regX64, lane.reg);
                build.vpshufps(lane.reg, products.reg, products.reg, 0xff);
                build.vaddss(inst.regX64, inst.regX64, lane.reg);
#else
                build.vdpps(inst.regX64, tmpa, tmpb, 0xf1);
#endif
            }
            else
            {
                build.vdpps(inst.regX64, tmpa, tmpb, 0x71); // 0x7 = 0b0111, sum first 3 products into first float
            }
        }
        else
        {
            build.vdpps(inst.regX64, tmpa, tmpb, 0x71); // 7 = 0b0111, sum first 3 products into first float
        }
        break;
    }
    case IrCmd::EXTRACT_VEC:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        build.vpshufps(inst.regX64, regOp(OP_A(inst)), regOp(OP_A(inst)), intOp(OP_B(inst)));
        break;
    }
    case IrCmd::NOT_ANY:
    {
        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            // Other cases should've been constant folded
            CODEGEN_ASSERT(tagOp(OP_A(inst)) == LUA_TBOOLEAN);
            inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_B(inst)});

            if (OP_B(inst).kind == IrOpKind::Constant)
            {
                build.mov(inst.regX64, intOp(OP_B(inst)) == 0 ? 1 : 0);
            }
            else
            {
                if (inst.regX64 != regOp(OP_B(inst)))
                    build.mov(inst.regX64, regOp(OP_B(inst)));
                build.xor_(inst.regX64, 1);
            }
        }
        else
        {
            inst.regX64 = regs.allocReg(SizeX64::dword, index);
            ScopedRegX64 tmp{regs, SizeX64::dword};
            build.xor_(inst.regX64, inst.regX64);
            emitTestFalsyTagX64(build, tmp.reg, regOp(OP_A(inst)));
            build.setcc(ConditionX64::BelowEqual, byteReg(inst.regX64));
        }
        break;
    }
    case IrCmd::CMP_INT:
    {
        // Cannot reuse operand registers as a target because we have to modify it before the comparison
        inst.regX64 = regs.allocReg(SizeX64::dword, index);

        // We are going to operate on byte register, those do not clear high bits on write
        build.xor_(inst.regX64, inst.regX64);

        IrCondition cond = conditionOp(OP_C(inst));

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            build.cmp(regOp(OP_B(inst)), intOp(OP_A(inst)));
            build.setcc(getInverseCondition(getConditionInt(cond)), byteReg(inst.regX64));
        }
        else if (OP_A(inst).kind == IrOpKind::Inst)
        {
            build.cmp(regOp(OP_A(inst)), intOp(OP_B(inst)));
            build.setcc(getConditionInt(cond), byteReg(inst.regX64));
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

        inst.regX64 = regs.allocReg(SizeX64::dword, index);

        Label skip, exit;

        // For equality comparison, 'luaV_equalval' expects tag to be equal before the call
        if (cond == IrCondition::Equal)
        {
            static_assert(
                offsetof(TValue, value) == 0 && offsetof(TValue, extra) == 8 && offsetof(TValue, tt) == 12 && sizeof(TValue) == 16,
                "CMP_ANY inline fast path expects 16-byte TValue with value@0, extra@8, tt@12"
            );

            ScopedRegX64 tmp{regs, SizeX64::dword};
            ScopedRegX64 tmp2{regs, SizeX64::dword};

            build.mov(tmp.reg, memRegTagOp(OP_A(inst)));
            build.cmp(memRegTagOp(OP_B(inst)), tmp.reg);

            Label sameTag, doCall;
            build.jcc(ConditionX64::Equal, sameTag);

#if LUA_VECTOR_DOUBLE == 0
            Label checkUdata;
            // Two vectors with different w lanes have different raw tt words and still need luaV_equalval (e.g. +0.0 vs -0.0).
            emitTestVectorTagX64(build, tmp.reg);
            build.jcc(ConditionX64::AboveEqual, checkUdata);

            emitTestVectorTagX64(build, memRegTagOp(OP_B(inst)));
            build.jcc(ConditionX64::Below, doCall);
            build.jmp(skip);

            build.setLabel(checkUdata);
#endif
            Label checkObject, checkLud;
            // Two userdata values with distinct fast/extra/generic tags may still share a metatable with __eq.
            emitJumpIfNotUdataTagX64(build, tmp.reg, tmp2.reg, tmp.reg, checkObject);
            if (function.envInfo.hasNoMtUdata)
            {
                // If either operand is an immutable userdata with LUA_UDATA_CAP_NO_MT and distinct raw tags,
                // get_compTM is NULL and distinct raw tags guarantee distinct Udata* pointers.
                Label checkAExtra, checkB, checkBExtra;
                build.lea(qwordReg(tmp2.reg), addr[qwordReg(tmp.reg) + int32_t(0u - LUA_NANTAG_FAST_UDATA_BASE)]);
                build.cmp(tmp2.reg, int32_t(LUA_NANTAG_FAST_UDATA_COUNT));
                build.jcc(ConditionX64::Below, checkAExtra);
                build.cmp(tmp.reg, int32_t(LUA_NANTAG_UDATA_EXTRA));
                build.jcc(ConditionX64::NotEqual, checkB);

                build.setLabel(checkAExtra);
                build.test(luauRegExtra(vmRegOp(OP_A(inst))), int32_t(LUA_UDATA_CAP_NO_MT << 8));
                build.jcc(ConditionX64::NotZero, skip);

                build.setLabel(checkB);
                emitJumpIfNotUdataTagX64(build, tmp.reg, tmp2.reg, memRegTagOp(OP_B(inst)), skip);
                build.lea(qwordReg(tmp2.reg), addr[qwordReg(tmp.reg) + int32_t(0u - LUA_NANTAG_FAST_UDATA_BASE)]);
                build.cmp(tmp2.reg, int32_t(LUA_NANTAG_FAST_UDATA_COUNT));
                build.jcc(ConditionX64::Below, checkBExtra);
                build.cmp(tmp.reg, int32_t(LUA_NANTAG_UDATA_EXTRA));
                build.jcc(ConditionX64::NotEqual, doCall);

                build.setLabel(checkBExtra);
                build.test(luauRegExtra(vmRegOp(OP_B(inst))), int32_t(LUA_UDATA_CAP_NO_MT << 8));
                build.jcc(ConditionX64::NotZero, skip);
                build.jmp(doCall);
            }
            else
            {
                emitJumpIfUdataTagX64(build, tmp.reg, tmp2.reg, memRegTagOp(OP_B(inst)), doCall);
                build.jmp(skip);
            }

            build.setLabel(checkObject);
            // Two LuauObject instances with distinct fast/generic class slots may share an inherited __eq metamethod.
            emitJumpIfNotObjectTagX64(build, tmp.reg, tmp.reg, checkLud);
            emitJumpIfObjectTagX64(build, tmp.reg, memRegTagOp(OP_B(inst)), doCall);
            build.jmp(skip);

            build.setLabel(checkLud);
            // Two fast inline value userdata with distinct tags may still share a metatable with __eq.
            build.sub(tmp.reg, int32_t(LUA_NANTAG_FAST_LUD_BASE));
            build.cmp(tmp.reg, int32_t(LUA_NANTAG_FAST_LUD_COUNT));
            build.jcc(ConditionX64::AboveEqual, skip);
            build.mov(tmp2.reg, memRegTagOp(OP_B(inst)));
            build.sub(tmp2.reg, int32_t(LUA_NANTAG_FAST_LUD_BASE));
            build.cmp(tmp2.reg, int32_t(LUA_NANTAG_FAST_LUD_COUNT));
            build.jcc(ConditionX64::AboveEqual, skip);
            // Neither tag can invoke __eq if ext is absent or either tag's metatable lacks TM_EQ.
            build.mov(qwordReg(inst.regX64), qword[rState + offsetof(lua_State, global)]);
            build.mov(qwordReg(inst.regX64), qword[qwordReg(inst.regX64) + int32_t(offsetof(global_State, ext))]);
            build.test(qwordReg(inst.regX64), qwordReg(inst.regX64));
            build.jcc(ConditionX64::Zero, skip);
            build.mov(qwordReg(tmp.reg), qword[qwordReg(inst.regX64) + qwordReg(tmp.reg) * 8 + int32_t(offsetof(LuauExtState, ludmt))]);
            build.test(qwordReg(tmp.reg), qwordReg(tmp.reg));
            build.jcc(ConditionX64::Zero, skip);
            build.test(byte[qwordReg(tmp.reg) + offsetof(LuaTable, tmcache)], 1 << TM_EQ);
            build.jcc(ConditionX64::NotZero, skip);
            build.mov(qwordReg(tmp2.reg), qword[qwordReg(inst.regX64) + qwordReg(tmp2.reg) * 8 + int32_t(offsetof(LuauExtState, ludmt))]);
            build.test(qwordReg(tmp2.reg), qwordReg(tmp2.reg));
            build.jcc(ConditionX64::Zero, skip);
            build.test(byte[qwordReg(tmp2.reg) + offsetof(LuaTable, tmcache)], 1 << TM_EQ);
            build.jcc(ConditionX64::NotZero, skip);
            build.jmp(doCall);

            Label fastLudSameTag, fastLudCmp96;
            build.setLabel(fastLudSameTag);
            // tmp.reg holds a.tt in 0xffffffa0..0xffffffbf; 32-bit and clears upper 32 bits of qwordReg(tmp.reg).
            build.and_(tmp.reg, LUA_NANTAG_FAST_LUD_COUNT - 1);
            build.mov(qwordReg(tmp2.reg), qword[rState + offsetof(lua_State, global)]);
            build.mov(qwordReg(tmp2.reg), qword[qwordReg(tmp2.reg) + int32_t(offsetof(global_State, ext))]);
            build.test(qwordReg(tmp2.reg), qwordReg(tmp2.reg));
            build.jcc(ConditionX64::Zero, fastLudCmp96);
            build.mov(qwordReg(tmp2.reg), qword[qwordReg(tmp2.reg) + qwordReg(tmp.reg) * 8 + int32_t(offsetof(LuauExtState, ludmt))]);
            build.test(qwordReg(tmp2.reg), qwordReg(tmp2.reg));
            build.jcc(ConditionX64::Zero, fastLudCmp96);
            build.test(byte[qwordReg(tmp2.reg) + offsetof(LuaTable, tmcache)], 1 << TM_EQ);
            build.jcc(ConditionX64::Zero, doCall);

            build.setLabel(fastLudCmp96);
            build.mov(qwordReg(tmp.reg), luauRegValue(vmRegOp(OP_A(inst))));
            build.cmp(qwordReg(tmp.reg), luauRegValue(vmRegOp(OP_B(inst))));
            build.jcc(ConditionX64::NotEqual, skip);
            build.xor_(inst.regX64, inst.regX64);
            // 8-byte aligned comparison of {extra, tt}; a.tt == b.tt already holds on sameTag.
            build.mov(qwordReg(tmp.reg), qword[rBase + vmRegOp(OP_A(inst)) * sizeof(TValue) + offsetof(TValue, extra)]);
            build.cmp(qwordReg(tmp.reg), qword[rBase + vmRegOp(OP_B(inst)) * sizeof(TValue) + offsetof(TValue, extra)]);
            build.setcc(ConditionX64::Equal, byteReg(inst.regX64));
            build.jmp(exit);

            Label noMtUdataSameTag;
            if (function.envInfo.hasNoMtUdata)
            {
                build.setLabel(noMtUdataSameTag);
                build.mov(tmp.reg, luauRegExtra(vmRegOp(OP_A(inst))));
                build.or_(tmp.reg, luauRegExtra(vmRegOp(OP_B(inst))));
                build.test(tmp.reg, int32_t(LUA_UDATA_CAP_NO_MT << 8));
                build.jcc(ConditionX64::Zero, doCall);
                build.xor_(inst.regX64, inst.regX64);
                build.mov(qwordReg(tmp.reg), luauRegValue(vmRegOp(OP_A(inst))));
                build.cmp(qwordReg(tmp.reg), luauRegValue(vmRegOp(OP_B(inst))));
                build.setcc(ConditionX64::Equal, byteReg(inst.regX64));
                build.jmp(exit);
            }

            build.setLabel(sameTag);
            build.lea(qwordReg(tmp2.reg), addr[qwordReg(tmp.reg) + int32_t(0u - LUA_NANTAG_FAST_LUD_BASE)]);
            build.cmp(tmp2.reg, int32_t(LUA_NANTAG_FAST_LUD_COUNT));
            build.jcc(ConditionX64::Below, fastLudSameTag);
            if (function.envInfo.hasNoMtUdata)
            {
                build.lea(qwordReg(tmp2.reg), addr[qwordReg(tmp.reg) + int32_t(0u - LUA_NANTAG_FAST_UDATA_BASE)]);
                build.cmp(tmp2.reg, int32_t(LUA_NANTAG_FAST_UDATA_COUNT));
                build.jcc(ConditionX64::Below, noMtUdataSameTag);
                build.cmp(tmp.reg, int32_t(LUA_NANTAG_UDATA_EXTRA));
                build.jcc(ConditionX64::Equal, noMtUdataSameTag);
            }

            build.setLabel(doCall);
        }

        {
            ScopedSpills spillGuard(regs);

            IrCallWrapperX64 callWrap(regs, build);
            callWrap.addArgument(SizeX64::qword, rState);
            callWrap.addArgument(SizeX64::qword, luauRegAddress(vmRegOp(OP_A(inst))));
            callWrap.addArgument(SizeX64::qword, luauRegAddress(vmRegOp(OP_B(inst))));
            callWrap.setResultRegister(inst.regX64, index);

            if (cond == IrCondition::LessEqual)
                callWrap.call(qword[rNativeContext + offsetof(NativeContext, luaV_lessequal)]);
            else if (cond == IrCondition::Less)
                callWrap.call(qword[rNativeContext + offsetof(NativeContext, luaV_lessthan)]);
            else if (cond == IrCondition::Equal)
                callWrap.call(qword[rNativeContext + offsetof(NativeContext, luaV_equalval)]);
            else
                CODEGEN_ASSERT(!"Unsupported condition");

            emitUpdateBase(build);
        }

        if (cond == IrCondition::Equal)
        {
            build.jmp(exit);
            build.setLabel(skip);

            build.xor_(inst.regX64, inst.regX64);
            build.setLabel(exit);
        }

        // If case we made a call, skip high register bits clear, only consumer is JUMP_CMP_INT which doesn't read them
        break;
    }
    case IrCmd::CMP_TAG:
    {
        // Cannot reuse operand registers as a target because we have to modify it before the comparison
        inst.regX64 = regs.allocReg(SizeX64::dword, index);

        // We are going to operate on byte register, those do not clear high bits on write
        build.xor_(inst.regX64, inst.regX64);

        IrCondition cond = conditionOp(OP_C(inst));
        CODEGEN_ASSERT(cond == IrCondition::Equal || cond == IrCondition::NotEqual);

        uint8_t ctag = tagOp(OP_B(inst));
        if (ctag == LUA_TLIGHTUSERDATA)
        {
            ScopedRegX64 tmp1{regs, SizeX64::dword};
            ScopedRegX64 tmp2{regs, SizeX64::dword};
            emitCmpLudTagX64(build, inst.regX64, tmp1.reg, tmp2.reg, memRegTagOp(OP_A(inst)), cond == IrCondition::Equal);
        }
        else if (ctag == LUA_TUSERDATA)
        {
            ScopedRegX64 tmp1{regs, SizeX64::dword};
            ScopedRegX64 tmp2{regs, SizeX64::dword};
            emitCmpUdataTagX64(build, inst.regX64, tmp1.reg, tmp2.reg, memRegTagOp(OP_A(inst)), cond == IrCondition::Equal);
        }
        else if (ctag == LUA_TOBJECT)
        {
            ScopedRegX64 tmp1{regs, SizeX64::dword};
            ScopedRegX64 tmp2{regs, SizeX64::dword};
            emitCmpObjectTagX64(build, inst.regX64, tmp1.reg, tmp2.reg, memRegTagOp(OP_A(inst)), cond == IrCondition::Equal);
        }
        else
        {
            ConditionX64 eqCond = emitTestConstTag(memRegTagOp(OP_A(inst)), ctag);
            build.setcc(cond == IrCondition::Equal ? eqCond : negateTagCondX64(eqCond), byteReg(inst.regX64));
        }
        break;
    }
    case IrCmd::CMP_SPLIT_TVALUE:
    {
        // Cannot reuse operand registers as a target because we have to modify it before the comparison
        inst.regX64 = regs.allocReg(SizeX64::dword, index);

        // Second operand of this instruction must be a constant
        // Without a constant type, we wouldn't know the correct way to compare the values at lowering time
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::Constant);

        // We are going to operate on byte registers, those do not clear high bits on write
        build.xor_(inst.regX64, inst.regX64);

        IrCondition cond = conditionOp(OP_E(inst));
        CODEGEN_ASSERT(cond == IrCondition::Equal || cond == IrCondition::NotEqual);

        // Check tag equality first
        ScopedRegX64 tmp1{regs, SizeX64::byte};

        if (OP_A(inst).kind != IrOpKind::Constant)
        {
            ConditionX64 eqCond = emitTestConstTag(regOp(OP_A(inst)), tagOp(OP_B(inst)));
            build.setcc(cond == IrCondition::Equal ? eqCond : negateTagCondX64(eqCond), byteReg(tmp1.reg));
        }
        else
        {
            // Constant folding had to handle different constant tags
            CODEGEN_ASSERT(tagOp(OP_A(inst)) == tagOp(OP_B(inst)));
        }

        if (tagOp(OP_B(inst)) == LUA_TBOOLEAN)
        {
            if (OP_C(inst).kind == IrOpKind::Constant)
                build.cmp(regOp(OP_D(inst)), intOp(OP_C(inst))); // swapped arguments
            else if (OP_D(inst).kind == IrOpKind::Constant)
                build.cmp(regOp(OP_C(inst)), intOp(OP_D(inst)));
            else
                build.cmp(regOp(OP_C(inst)), regOp(OP_D(inst)));

            build.setcc(getConditionInt(cond), byteReg(inst.regX64));
        }
        else if (tagOp(OP_B(inst)) == LUA_TSTRING)
        {
            build.cmp(regOp(OP_C(inst)), regOp(OP_D(inst)));
            build.setcc(getConditionInt(cond), byteReg(inst.regX64));
        }
        else if (tagOp(OP_B(inst)) == LUA_TNUMBER)
        {
            if (OP_C(inst).kind == IrOpKind::Constant)
                build.vucomisd(regOp(OP_D(inst)), memRegDoubleOp(OP_C(inst))); // swapped arguments
            else if (OP_D(inst).kind == IrOpKind::Constant)
                build.vucomisd(regOp(OP_C(inst)), memRegDoubleOp(OP_D(inst)));
            else
                build.vucomisd(regOp(OP_C(inst)), regOp(OP_D(inst)));

            if (OP_C(inst) == OP_D(inst))
            {
                // When numbers are the same, we only need to check parity to detect NaN
                if (cond == IrCondition::Equal)
                    build.setcc(ConditionX64::NotParity, byteReg(inst.regX64));
                else
                    build.setcc(ConditionX64::Parity, byteReg(inst.regX64));
            }
            else
            {
                ScopedRegX64 tmp2{regs, SizeX64::dword};

                if (cond == IrCondition::Equal)
                {
                    build.mov(tmp2.reg, 0);
                    build.setcc(ConditionX64::NotParity, byteReg(inst.regX64));
                    build.cmov(ConditionX64::NotEqual, inst.regX64, tmp2.reg);
                }
                else
                {
                    build.mov(tmp2.reg, 1);
                    build.setcc(ConditionX64::Parity, byteReg(inst.regX64));
                    build.cmov(ConditionX64::NotEqual, inst.regX64, tmp2.reg);
                }
            }
        }
        else
        {
            CODEGEN_ASSERT(!"unsupported type tag in CMP_SPLIT_TVALUE");
        }

        if (OP_A(inst).kind != IrOpKind::Constant)
        {
            if (cond == IrCondition::Equal)
                build.and_(byteReg(inst.regX64), byteReg(tmp1.reg));
            else
                build.or_(byteReg(inst.regX64), byteReg(tmp1.reg));
        }
        break;
    }
    case IrCmd::JUMP:
        jumpOrAbortOnUndef(OP_A(inst), index, next);
        break;
    case IrCmd::JUMP_IF_TRUTHY:
    {
        ScopedRegX64 tmp{regs, SizeX64::dword};
        emitTestFalsyTagX64(build, tmp.reg, luauRegTag(vmRegOp(OP_A(inst))));
        emitCondBranch(ConditionX64::Above, OP_B(inst), OP_C(inst), next);
        break;
    }
    case IrCmd::JUMP_IF_FALSY:
    {
        ScopedRegX64 tmp{regs, SizeX64::dword};
        emitTestFalsyTagX64(build, tmp.reg, luauRegTag(vmRegOp(OP_A(inst))));
        emitCondBranch(ConditionX64::BelowEqual, OP_B(inst), OP_C(inst), next);
        break;
    }
    case IrCmd::JUMP_EQ_LCLOSURE:
    {
        build.cmp(luauRegTag(vmRegOp(OP_A(inst))), int32_t(LUA_NANTAG_LCLOSURE));
        emitCondBranch(ConditionX64::Equal, OP_B(inst), OP_C(inst), next);
        break;
    }
    case IrCmd::JUMP_EQ_TAG:
    {
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::Inst || OP_B(inst).kind == IrOpKind::Constant);

        if (OP_A(inst).kind == IrOpKind::Constant || OP_B(inst).kind == IrOpKind::Constant)
        {
            uint8_t ctag = OP_A(inst).kind == IrOpKind::Constant ? tagOp(OP_A(inst)) : tagOp(OP_B(inst));
            IrOp other = OP_A(inst).kind == IrOpKind::Constant ? OP_B(inst) : OP_A(inst);
            if (ctag == LUA_TLIGHTUSERDATA)
            {
                ScopedRegX64 tmp{regs, SizeX64::dword};
                ScopedRegX64 tmp2{regs, SizeX64::dword};
                if (isFallthroughBlock(blockOp(OP_D(inst)), next))
                {
                    emitJumpIfLudTagX64(build, tmp.reg, tmp2.reg, memRegTagOp(other), labelOp(OP_C(inst)));
                    jumpOrFallthrough(blockOp(OP_D(inst)), next);
                }
                else
                {
                    emitJumpIfNotLudTagX64(build, tmp.reg, tmp2.reg, memRegTagOp(other), labelOp(OP_D(inst)));
                    jumpOrFallthrough(blockOp(OP_C(inst)), next);
                }
            }
            else if (ctag == LUA_TUSERDATA)
            {
                ScopedRegX64 tmp{regs, SizeX64::dword};
                ScopedRegX64 tmp2{regs, SizeX64::dword};
                if (isFallthroughBlock(blockOp(OP_D(inst)), next))
                {
                    emitJumpIfUdataTagX64(build, tmp.reg, tmp2.reg, memRegTagOp(other), labelOp(OP_C(inst)));
                    jumpOrFallthrough(blockOp(OP_D(inst)), next);
                }
                else
                {
                    emitJumpIfNotUdataTagX64(build, tmp.reg, tmp2.reg, memRegTagOp(other), labelOp(OP_D(inst)));
                    jumpOrFallthrough(blockOp(OP_C(inst)), next);
                }
            }
            else if (ctag == LUA_TOBJECT)
            {
                ScopedRegX64 tmp{regs, SizeX64::dword};
                if (isFallthroughBlock(blockOp(OP_D(inst)), next))
                {
                    emitJumpIfObjectTagX64(build, tmp.reg, memRegTagOp(other), labelOp(OP_C(inst)));
                    jumpOrFallthrough(blockOp(OP_D(inst)), next);
                }
                else
                {
                    emitJumpIfNotObjectTagX64(build, tmp.reg, memRegTagOp(other), labelOp(OP_D(inst)));
                    jumpOrFallthrough(blockOp(OP_C(inst)), next);
                }
            }
            else
            {
                ConditionX64 eqCond = emitTestConstTag(memRegTagOp(other), ctag);
                emitCondBranch(eqCond, OP_C(inst), OP_D(inst), next);
            }
        }
        else
        {
            ScopedRegX64 rawA{regs, SizeX64::dword};
            ScopedRegX64 decA{regs, SizeX64::dword};
            ScopedRegX64 tmp{regs, SizeX64::dword};

            build.cmp(memRegTagOp(OP_A(inst)), regOp(OP_B(inst)));
            build.jcc(ConditionX64::Equal, labelOp(OP_C(inst)));

            build.mov(rawA.reg, memRegTagOp(OP_A(inst)));
            emitDecodeTagX64(build, decA.reg, rawA.reg, tmp.reg);
            emitDecodeTagX64(build, rawA.reg, regOp(OP_B(inst)), tmp.reg);
            build.cmp(decA.reg, rawA.reg);
            emitCondBranch(ConditionX64::Equal, OP_C(inst), OP_D(inst), next);
        }
        break;
    }
    case IrCmd::JUMP_CMP_INT:
    {
        IrCondition cond = conditionOp(OP_C(inst));

        if ((cond == IrCondition::Equal || cond == IrCondition::NotEqual) && intOp(OP_B(inst)) == 0)
        {
            bool invert = cond == IrCondition::NotEqual;

            build.test(regOp(OP_A(inst)), regOp(OP_A(inst)));

            if (isFallthroughBlock(blockOp(OP_D(inst)), next))
            {
                build.jcc(invert ? ConditionX64::Zero : ConditionX64::NotZero, labelOp(OP_E(inst)));
                jumpOrFallthrough(blockOp(OP_D(inst)), next);
            }
            else
            {
                build.jcc(invert ? ConditionX64::NotZero : ConditionX64::Zero, labelOp(OP_D(inst)));
                jumpOrFallthrough(blockOp(OP_E(inst)), next);
            }
        }
        else
        {
            build.cmp(regOp(OP_A(inst)), intOp(OP_B(inst)));

            build.jcc(getConditionInt(cond), labelOp(OP_D(inst)));
            jumpOrFallthrough(blockOp(OP_E(inst)), next);
        }
        break;
    }
    case IrCmd::JUMP_CMP_INT64:
    {
        IrCondition cond = conditionOp(OP_C(inst));

        ConditionX64 cc = getConditionInt(cond);

        // Constant propagation can place a constant on either side and there is no form comparing an immediate
        // against a register, so the operands are swapped and the condition inverted, like CMP_INT64 does
        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            build.cmp(regOp(OP_B(inst)), memRegInt64Op(OP_A(inst)));
            cc = getInverseCondition(cc);
        }
        else
        {
            build.cmp(regOp(OP_A(inst)), memRegInt64Op(OP_B(inst)));
        }

        build.jcc(cc, labelOp(OP_D(inst)));
        jumpOrFallthrough(blockOp(OP_E(inst)), next);
        break;
    }
    case IrCmd::JUMP_EQ_POINTER:
        build.cmp(regOp(OP_A(inst)), regOp(OP_B(inst)));

        build.jcc(ConditionX64::Equal, labelOp(OP_C(inst)));
        jumpOrFallthrough(blockOp(OP_D(inst)), next);
        break;
    case IrCmd::JUMP_CMP_NUM:
    {
        IrCondition cond = conditionOp(OP_C(inst));

        ScopedRegX64 tmp{regs, SizeX64::xmmword};

        jumpOnNumberCmp(
            build, tmp.reg, memRegDoubleOp(OP_A(inst)), memRegDoubleOp(OP_B(inst)), cond, labelOp(OP_D(inst)), /* floatPrecision */ false
        );
        jumpOrFallthrough(blockOp(OP_E(inst)), next);
        break;
    }
    case IrCmd::JUMP_CMP_FLOAT:
    {
        IrCondition cond = conditionOp(OP_C(inst));

        ScopedRegX64 tmp{regs, SizeX64::xmmword};

        jumpOnNumberCmp(build, tmp.reg, memRegFloatOp(OP_A(inst)), memRegFloatOp(OP_B(inst)), cond, labelOp(OP_D(inst)), /* floatPrecision */ true);
        jumpOrFallthrough(blockOp(OP_E(inst)), next);
        break;
    }
    case IrCmd::JUMP_FORN_LOOP_COND:
    {
        ScopedRegX64 tmp1{regs, SizeX64::xmmword};
        ScopedRegX64 tmp2{regs, SizeX64::xmmword};
        ScopedRegX64 tmp3{regs, SizeX64::xmmword};

        RegisterX64 index = OP_A(inst).kind == IrOpKind::Inst ? regOp(OP_A(inst)) : tmp1.reg;
        RegisterX64 limit = OP_B(inst).kind == IrOpKind::Inst ? regOp(OP_B(inst)) : tmp2.reg;

        if (OP_A(inst).kind != IrOpKind::Inst)
            build.vmovsd(tmp1.reg, memRegDoubleOp(OP_A(inst)));

        if (OP_B(inst).kind != IrOpKind::Inst)
            build.vmovsd(tmp2.reg, memRegDoubleOp(OP_B(inst)));

        Label direct;

        // step > 0
        jumpOnNumberCmp(build, tmp3.reg, memRegDoubleOp(OP_C(inst)), build.f64(0.0), IrCondition::Greater, direct, /* floatPrecision */ false);

        // !(limit <= index)
        jumpOnNumberCmp(build, noreg, limit, index, IrCondition::NotLessEqual, labelOp(OP_E(inst)), /* floatPrecision */ false);
        build.jmp(labelOp(OP_D(inst)));

        // !(index <= limit)
        build.setLabel(direct);
        jumpOnNumberCmp(build, noreg, index, limit, IrCondition::NotLessEqual, labelOp(OP_E(inst)), /* floatPrecision */ false);
        jumpOrFallthrough(blockOp(OP_D(inst)), next);
        break;
    }
    case IrCmd::TABLE_LEN:
    {
        IrCallWrapperX64 callWrap(regs, build, index);
        callWrap.addArgument(SizeX64::qword, regOp(OP_A(inst)), OP_A(inst));
        callWrap.call(qword[rNativeContext + offsetof(NativeContext, luaH_getn)]);

        inst.regX64 = regs.takeReg(eax, index);

        build.mov(inst.regX64, inst.regX64); // Ensure high register bits are cleared
        break;
    }
    case IrCmd::TABLE_SETNUM:
    {
        IrCallWrapperX64 callWrap(regs, build, index);
        callWrap.addArgument(SizeX64::qword, rState);
        callWrap.addArgument(SizeX64::qword, regOp(OP_A(inst)), OP_A(inst));
        callWrap.addArgument(SizeX64::dword, regOp(OP_B(inst)), OP_B(inst));
        callWrap.call(qword[rNativeContext + offsetof(NativeContext, luaH_setnum)]);
        inst.regX64 = regs.takeReg(rax, index);
        break;
    }
    case IrCmd::STRING_LEN:
    {
        RegisterX64 ptr = regOp(OP_A(inst));
        inst.regX64 = regs.allocReg(SizeX64::dword, index);
        build.mov(inst.regX64, dword[ptr + offsetof(TString, len)]);
        break;
    }
    case IrCmd::NEW_TABLE:
    {
        IrCallWrapperX64 callWrap(regs, build, index);
        callWrap.addArgument(SizeX64::qword, rState);
        callWrap.addArgument(SizeX64::dword, int32_t(uintOp(OP_A(inst))));
        callWrap.addArgument(SizeX64::dword, int32_t(uintOp(OP_B(inst))));
        callWrap.call(qword[rNativeContext + offsetof(NativeContext, luaH_new)]);
        inst.regX64 = regs.takeReg(rax, index);
        break;
    }
    case IrCmd::DUP_TABLE:
    {
        IrCallWrapperX64 callWrap(regs, build, index);
        callWrap.addArgument(SizeX64::qword, rState);
        callWrap.addArgument(SizeX64::qword, regOp(OP_A(inst)), OP_A(inst));
        callWrap.call(qword[rNativeContext + offsetof(NativeContext, luaH_clone)]);
        inst.regX64 = regs.takeReg(rax, index);
        break;
    }
    case IrCmd::LOAD_UPVAL_CLASS:
    {
        inst.regX64 = regs.allocReg(SizeX64::qword, index);

        build.mov(inst.regX64, sClosure);
        build.add(inst.regX64, int32_t(offsetof(Closure, l.uprefs) + sizeof(TValue) * vmUpvalueOp(OP_A(inst))));

        Label skip;
        build.cmp(dword[inst.regX64 + offsetof(TValue, tt)], encodeTagImm(LUA_TUPVAL));
        build.jcc(ConditionX64::NotEqual, skip);

        build.mov(inst.regX64, qword[inst.regX64 + offsetof(TValue, value.gc)]);
        build.mov(inst.regX64, qword[inst.regX64 + offsetof(UpVal, v)]);

        build.setLabel(skip);

        build.cmp(dword[inst.regX64 + offsetof(TValue, tt)], encodeTagImm(LUA_TCLASS));
        jumpOrAbortOnUndef(ConditionX64::NotEqual, OP_B(inst), index, next);

        build.mov(inst.regX64, qword[inst.regX64 + offsetof(TValue, value.gc)]);
        break;
    }
    case IrCmd::TRY_NUM_TO_INDEX:
    {
        inst.regX64 = regs.allocReg(SizeX64::dword, index);

        ScopedRegX64 tmp{regs, SizeX64::xmmword};

        Label fresh;
        convertNumberToIndexOrJump(build, tmp.reg, regOp(OP_A(inst)), inst.regX64, getTargetLabel(OP_B(inst), index, fresh));
        if (OP_B(inst).kind == IrOpKind::Undef)
        {
            Label skip;
            build.jmp(skip);
            build.setLabel(fresh);
            build.ud2();
            build.setLabel(skip);
        }
        finalizeTargetLabel(OP_B(inst), index, fresh);
        break;
    }
    case IrCmd::TRY_CALL_FASTGETTM:
    {
        inst.regX64 = regs.allocReg(SizeX64::qword, index);

        ScopedRegX64 tmp{regs, SizeX64::qword};

        build.mov(tmp.reg, qword[regOp(OP_A(inst)) + offsetof(LuaTable, metatable)]);
        regs.freeLastUseReg(function.instOp(OP_A(inst)), index); // Release before the call if it's the last use

        build.test(tmp.reg, tmp.reg);
        build.jcc(ConditionX64::Zero, labelOp(OP_C(inst))); // No metatable

        build.test(byte[tmp.reg + offsetof(LuaTable, tmcache)], 1 << intOp(OP_B(inst)));
        build.jcc(ConditionX64::NotZero, labelOp(OP_C(inst))); // No tag method

        ScopedRegX64 tmp2{regs, SizeX64::qword};

        Label done;

        {
            ScopedSpills spillGuard(regs);

            Label uncached;
            build.test(byte[tmp.reg + offsetof(LuaTable, readonly)], 2);
            build.jcc(ConditionX64::Zero, uncached);
            build.mov(inst.regX64, qword[tmp.reg + offsetof(LuaTable, array)]);
            build.lea(inst.regX64, addr[inst.regX64 - int32_t((1 + intOp(OP_B(inst))) * sizeof(TValue))]);
            build.jmp(done);
            build.setLabel(uncached);

            build.mov(tmp2.reg, qword[rState + offsetof(lua_State, global)]);

            IrCallWrapperX64 callWrap(regs, build, index);
            callWrap.addArgument(SizeX64::qword, tmp);
            callWrap.addArgument(SizeX64::qword, intOp(OP_B(inst)));
            callWrap.addArgument(SizeX64::qword, qword[tmp2.release() + offsetof(global_State, tmname) + intOp(OP_B(inst)) * sizeof(TString*)]);
            callWrap.setResultRegister(inst.regX64, index);
            callWrap.call(qword[rNativeContext + offsetof(NativeContext, luaT_gettm)]);
        }

        build.test(inst.regX64, inst.regX64);
        build.jcc(ConditionX64::Zero, labelOp(OP_C(inst))); // No tag method

        build.setLabel(done);
        break;
    }
    case IrCmd::NEW_USERDATA:
    {
        IrCallWrapperX64 callWrap(regs, build, index);
        callWrap.addArgument(SizeX64::qword, rState);
        callWrap.addArgument(SizeX64::qword, intOp(OP_A(inst)));
        callWrap.addArgument(SizeX64::dword, intOp(OP_B(inst)));
        callWrap.call(qword[rNativeContext + offsetof(NativeContext, newUserdata)]);
        inst.regX64 = regs.takeReg(rax, index);
        break;
    }
    case IrCmd::STORE_DOUBLE_VEC:
#if LUA_VECTOR_DOUBLE == 1
    {
        int ra = vmRegOp(OP_A(inst));
        ScopedRegX64 lane{regs, SizeX64::qword};
        bool knownVec = (inst.doubleVecHint == DoubleVecHint::Vector);

        if (knownVec)
        {
            // Destination R[ra] is statically proven to hold a live LUA_TVECTOR whose value.p already points to its stacklanes slot.
            build.mov(lane.reg, luauRegValue(ra));
        }
        else
        {
            build.mov(lane.reg, qword[rState + offsetof(lua_State, stacklanes)]);
            build.test(lane.reg, lane.reg);

            ColdVecStub stub;
            stub.kind = ColdVecStubKind::EnsureStackLanes;
            stub.outReg = lane.reg;
            stub.pcpos = currBcPos;
            snapshotColdRegs(stub.liveGprMask, stub.liveXmmMask, lane.reg);
            build.jcc(ConditionX64::Zero, stub.self);
            stub.resume = build.setLabel();
            coldVecStubs.push_back(stub);

            ScopedRegX64 tmp{regs, SizeX64::qword};
            build.mov(tmp.reg, rBase);
            build.sub(tmp.reg, qword[rState + offsetof(lua_State, stack)]);
            build.lea(lane.reg, addr[lane.reg + tmp.reg * 2 + int32_t(ra * sizeof(DoubleVectorLanes))]);
        }

        // Store register operands before constant operands so no temporary XMM register competes with regOp restores under LimitRegs.
        for (int k = 0; k < 4; ++k)
        {
            IrOp comp = getOp(inst, 1 + k);
            if (comp.kind == IrOpKind::Inst)
                build.vmovsd(qword[lane.reg + k * 8], regOp(comp));
        }

        ScopedRegX64 tmpXmm{regs};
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
                    build.mov(qword[lane.reg + k * 8], 0);
                }
                else
                {
                    if (tmpXmm.reg == noreg)
                        tmpXmm.alloc(SizeX64::xmmword);
                    if (!hasLastConst || lastConstBits != bits)
                    {
                        build.vmovsd(tmpXmm.reg, build.f64(val));
                        hasLastConst = true;
                        lastConstBits = bits;
                    }
                    build.vmovsd(qword[lane.reg + k * 8], tmpXmm.reg);
                }
            }
        }

        if (!knownVec)
        {
            build.mov(luauRegValue(ra), lane.reg);
            build.mov(luauRegTag(ra), encodeTagImm(LUA_TVECTOR));
        }
        break;
    }
#else
        CODEGEN_ASSERT(!"STORE_DOUBLE_VEC is only used when LUA_VECTOR_DOUBLE == 1");
        break;
#endif
    case IrCmd::INT_TO_NUM:
        inst.regX64 = regs.allocReg(SizeX64::xmmword, index);

        build.vcvtsi2sd(inst.regX64, inst.regX64, regOp(OP_A(inst)));
        break;
    case IrCmd::UINT_TO_NUM:
        inst.regX64 = regs.allocReg(SizeX64::xmmword, index);

        // AVX has no uint->double conversion; the source must come from UINT op and they all should clear top 32 bits so we can usually
        // use 64-bit reg; the one exception is NUM_TO_UINT which doesn't clear top bits
        if (IrCmd source = function.instOp(OP_A(inst)).cmd; source == IrCmd::NUM_TO_UINT)
        {
            ScopedRegX64 tmp{regs, SizeX64::dword};
            build.mov(tmp.reg, regOp(OP_A(inst)));
            build.vcvtsi2sd(inst.regX64, inst.regX64, qwordReg(tmp.reg));
        }
        else
        {
            CODEGEN_ASSERT(source != IrCmd::SUBSTITUTE); // we don't process substitutions
            build.vcvtsi2sd(inst.regX64, inst.regX64, qwordReg(regOp(OP_A(inst))));
        }
        break;
    case IrCmd::UINT_TO_FLOAT:
        inst.regX64 = regs.allocReg(SizeX64::xmmword, index);

        // AVX has no uint->float conversion; the source must come from UINT op and they all should clear top 32 bits so we can usually
        // use 64-bit reg; the one exception is NUM_TO_UINT which doesn't clear top bits
        if (IrCmd source = function.instOp(OP_A(inst)).cmd; source == IrCmd::NUM_TO_UINT)
        {
            ScopedRegX64 tmp{regs, SizeX64::dword};
            build.mov(tmp.reg, regOp(OP_A(inst)));
            build.vcvtsi2ss(inst.regX64, inst.regX64, qwordReg(tmp.reg));
        }
        else
        {
            CODEGEN_ASSERT(source != IrCmd::SUBSTITUTE); // we don't process substitutions
            build.vcvtsi2ss(inst.regX64, inst.regX64, qwordReg(regOp(OP_A(inst))));
        }
        break;
    case IrCmd::NUM_TO_INT:
        inst.regX64 = regs.allocReg(SizeX64::dword, index);

        build.vcvttsd2si(inst.regX64, memRegDoubleOp(OP_A(inst)));
        break;
    case IrCmd::NUM_TO_UINT:
        inst.regX64 = regs.allocReg(SizeX64::dword, index);

        // Note: we perform 'uint64_t = (long long)double' for consistency with C++ code
        build.vcvttsd2si(qwordReg(inst.regX64), memRegDoubleOp(OP_A(inst)));
        break;

    case IrCmd::FLOAT_TO_NUM:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        build.vcvtss2sd(inst.regX64, inst.regX64, memRegDoubleOp(OP_A(inst)));
        break;

    case IrCmd::NUM_TO_FLOAT:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});

        build.vcvtsd2ss(inst.regX64, inst.regX64, memRegDoubleOp(OP_A(inst)));
        break;
    case IrCmd::FLOAT_TO_VEC:
        inst.regX64 = regs.allocReg(SizeX64::xmmword, index);

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            float value = float(doubleOp(OP_A(inst)));
            uint32_t asU32;
            static_assert(sizeof(asU32) == sizeof(value), "Expecting float to be 32-bit");
            memcpy(&asU32, &value, sizeof(value));

#if LUA_VECTOR_DOUBLE == 0
            build.vmovaps(inst.regX64, build.u32x4(asU32, asU32, asU32, asU32));
#else
            build.vmovaps(inst.regX64, build.u32x4(asU32, asU32, asU32, LUA_VECTOR_SIZE == 4 ? asU32 : 0));
#endif
        }
        else
        {
            build.vpshufps(inst.regX64, regOp(OP_A(inst)), regOp(OP_A(inst)), 0b00'00'00'00);
        }
        break;
    case IrCmd::BUILD_VEC:
#if LUA_VECTOR_DOUBLE == 0
        // Keep every scalar input intact, including repeated inputs and inputs restored below.
        inst.regX64 = regs.allocReg(SizeX64::xmmword, index);
        packFloat4(inst.regX64, OP_A(inst), OP_B(inst), OP_C(inst), OP_D(inst));
#else
        CODEGEN_ASSERT(!"BUILD_VEC is only used under (LUA_VECTOR_DOUBLE == 0)");
#endif
        break;
    case IrCmd::TAG_VECTOR:
#if LUA_VECTOR_DOUBLE == 0
        inst.regX64 = regs.allocRegOrReuse(SizeX64::xmmword, index, {OP_A(inst)});
        build.vpminud(inst.regX64, regOp(OP_A(inst)), vectorClampMaskOp());
#else
        CODEGEN_ASSERT(!"TAG_VECTOR is only used for inline float vectors");
#endif
        break;
    case IrCmd::TRUNCATE_UINT:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst)});

        // Might generate mov with the same source and destination register which is not a no-op
        build.mov(inst.regX64, regOp(OP_A(inst)));
        break;
    case IrCmd::ADJUST_STACK_TO_REG:
    {
        ScopedRegX64 tmp{regs, SizeX64::qword};

        if (OP_B(inst).kind == IrOpKind::Constant)
        {
            build.lea(tmp.reg, addr[rBase + (vmRegOp(OP_A(inst)) + intOp(OP_B(inst))) * sizeof(TValue)]);
            build.mov(qword[rState + offsetof(lua_State, top)], tmp.reg);
        }
        else if (OP_B(inst).kind == IrOpKind::Inst)
        {
            build.mov(dwordReg(tmp.reg), regOp(OP_B(inst)));
            build.shl(tmp.reg, kTValueSizeLog2);
            build.lea(tmp.reg, addr[rBase + tmp.reg + vmRegOp(OP_A(inst)) * sizeof(TValue)]);
            build.mov(qword[rState + offsetof(lua_State, top)], tmp.reg);
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        break;
    }
    case IrCmd::ADJUST_STACK_TO_TOP:
    {
        ScopedRegX64 tmp{regs, SizeX64::qword};
        build.mov(tmp.reg, qword[rState + offsetof(lua_State, ci)]);
        build.mov(tmp.reg, qword[tmp.reg + offsetof(CallInfo, top)]);
        build.mov(qword[rState + offsetof(lua_State, top)], tmp.reg);
        break;
    }

    case IrCmd::FASTCALL:
    {
        emitBuiltin(regs, build, uintOp(OP_A(inst)), vmRegOp(OP_B(inst)), vmRegOp(OP_C(inst)), intOp(OP_D(inst)));
        break;
    }
    case IrCmd::INVOKE_FASTCALL:
    {
        unsigned bfid = uintOp(OP_A(inst));

        OperandX64 args = 0;
        ScopedRegX64 argsAlt{regs};

        // 'E' argument can only be produced by LOP_FASTCALL3
        if (OP_E(inst).kind != IrOpKind::Undef)
        {
            CODEGEN_ASSERT(intOp(OP_F(inst)) == 3);

            ScopedRegX64 tmp{regs, SizeX64::xmmword};
            argsAlt.alloc(SizeX64::qword);

            build.mov(argsAlt.reg, qword[rState + offsetof(lua_State, top)]);

#if LUA_VECTOR_DOUBLE == 1
            ScopedRegX64 laneDst{regs, SizeX64::qword};
            ScopedRegX64 srcPtr{regs, SizeX64::qword};

            auto copyFastcallArg = [&](int srcReg, int dstSlot)
            {
                Label vecCopy, done;
                build.cmp(luauRegTag(srcReg), encodeTagImm(LUA_TVECTOR));
                build.jcc(ConditionX64::Equal, vecCopy);
                build.vmovups(tmp.reg, luauReg(srcReg));
                build.vmovups(xmmword[argsAlt.reg + dstSlot * int(sizeof(TValue))], tmp.reg);
                build.jmp(done);

                build.setLabel(vecCopy);
                // Source is a live stack vector on L, so L->stacklanes is guaranteed non-null.
                // Destination L->top[dstSlot] is strictly past all frame registers, so src and dst never overlap.
                build.mov(laneDst.reg, qword[rState + offsetof(lua_State, stacklanes)]);
                build.mov(srcPtr.reg, argsAlt.reg);
                build.sub(srcPtr.reg, qword[rState + offsetof(lua_State, stack)]);
                build.lea(laneDst.reg, addr[laneDst.reg + srcPtr.reg * 2 + int32_t(dstSlot * sizeof(DoubleVectorLanes))]);
                build.mov(srcPtr.reg, luauRegValue(srcReg));
                build.vmovups(tmp.reg, xmmword[srcPtr.reg]);
                build.vmovups(xmmword[laneDst.reg], tmp.reg);
                build.vmovups(tmp.reg, xmmword[srcPtr.reg + 16]);
                build.vmovups(xmmword[laneDst.reg + 16], tmp.reg);
                build.mov(qword[argsAlt.reg + dstSlot * int(sizeof(TValue)) + offsetof(TValue, value)], laneDst.reg);
                build.mov(dword[argsAlt.reg + dstSlot * int(sizeof(TValue)) + offsetof(TValue, tt)], encodeTagImm(LUA_TVECTOR));
                build.setLabel(done);
            };
            copyFastcallArg(vmRegOp(OP_D(inst)), 0);
            copyFastcallArg(vmRegOp(OP_E(inst)), 1);
#else
            build.vmovups(tmp.reg, luauReg(vmRegOp(OP_D(inst))));
            build.vmovups(xmmword[argsAlt.reg], tmp.reg);

            build.vmovups(tmp.reg, luauReg(vmRegOp(OP_E(inst))));
            build.vmovups(xmmword[argsAlt.reg + sizeof(TValue)], tmp.reg);
#endif
        }
        else
        {
            if (OP_D(inst).kind == IrOpKind::VmReg)
                args = luauRegAddress(vmRegOp(OP_D(inst)));
            else if (OP_D(inst).kind == IrOpKind::VmConst)
                args = luauConstantAddress(vmConstOp(OP_D(inst)));
            else
                CODEGEN_ASSERT(OP_D(inst).kind == IrOpKind::Undef);
        }

        int ra = vmRegOp(OP_B(inst));
        int arg = vmRegOp(OP_C(inst));
        int nparams = intOp(OP_F(inst));
        int nresults = intOp(OP_G(inst));

        IrCallWrapperX64 callWrap(regs, build, index);
        callWrap.addArgument(SizeX64::qword, rState);
        callWrap.addArgument(SizeX64::qword, luauRegAddress(ra));
        callWrap.addArgument(SizeX64::qword, luauRegAddress(arg));
        callWrap.addArgument(SizeX64::dword, nresults);

        if (OP_E(inst).kind != IrOpKind::Undef)
            callWrap.addArgument(SizeX64::qword, argsAlt);
        else
            callWrap.addArgument(SizeX64::qword, args);

        if (nparams == LUA_MULTRET)
        {
            RegisterX64 reg = callWrap.suggestNextArgumentRegister(SizeX64::qword);
            ScopedRegX64 tmp{regs, SizeX64::qword};

            // L->top - (ra + 1)
            build.mov(reg, qword[rState + offsetof(lua_State, top)]);
            build.lea(tmp.reg, addr[rBase + (ra + 1) * sizeof(TValue)]);
            build.sub(reg, tmp.reg);
            build.shr(reg, kTValueSizeLog2);

            callWrap.addArgument(SizeX64::dword, dwordReg(reg));
        }
        else
        {
            callWrap.addArgument(SizeX64::dword, nparams);
        }

        ScopedRegX64 func{regs, SizeX64::qword};
        build.mov(func.reg, qword[rNativeContext + offsetof(NativeContext, luauF_table) + bfid * sizeof(luau_FastFunction)]);

        callWrap.call(func.release());
        inst.regX64 = regs.takeReg(eax, index); // Result of a builtin call is returned in eax
        // Skipping high register bits clear, only consumer is CHECK_FASTCALL_RES which doesn't read them
        break;
    }
    case IrCmd::CHECK_FASTCALL_RES:
    {
        RegisterX64 res = regOp(OP_A(inst));

        build.test(res, res);                                            // test here will set SF=1 for a negative number and it always sets OF to 0
        jumpOrAbortOnUndef(ConditionX64::Less, OP_B(inst), index, next); // jl jumps if SF != OF
        break;
    }
    case IrCmd::INVOKE_FASTPCALL:
    {
        regs.assertAllFree();
        regs.assertNoSpills();

        IrCallWrapperX64 callWrap(regs, build, index);
        callWrap.addArgument(SizeX64::qword, rState);
        callWrap.addArgument(SizeX64::qword, luauRegAddress(vmRegOp(OP_A(inst))));
        callWrap.addArgument(SizeX64::dword, uintOp(OP_B(inst)));
        callWrap.addArgument(SizeX64::dword, intOp(OP_C(inst)));
        callWrap.addArgument(SizeX64::dword, intOp(OP_D(inst)));
        callWrap.call(qword[rNativeContext + offsetof(NativeContext, fastPcallSetup)]);

        emitUpdateBase(build);

        Label cont;

        build.test(eax, eax);
        build.jcc(ConditionX64::Less, cont);                        // Continue to next instruction on -1
        build.jcc(ConditionX64::Greater, helpers.exitNoContinueVm); // Yield on 1

        // Continue Luau call on 0
        emitDispatchLuauCall(build, helpers);

        build.setLabel(cont);
        break;
    }
    case IrCmd::INVOKE_NAMECALL:
    {
        regs.assertAllFree();
        regs.assertNoSpills();

        emitFallback(regs, build, offsetof(NativeContext, callNamecall), uintOp(OP_A(inst)));

        Label complete;
        build.test(rax, rax);
        build.jcc(ConditionX64::Zero, complete);
        build.test(al, 1); // Check for CALL_FALLBACK_YIELD using lowest bit (closure pointers are aligned so it is never set for them)
        build.jcc(ConditionX64::NotZero, helpers.exitNoContinueVm);
        emitDispatchLuauCall(build, helpers);

        build.setLabel(complete);
        break;
    }
    case IrCmd::DO_ARITH:
    {
        OperandX64 opb = OP_B(inst).kind == IrOpKind::VmReg ? luauRegAddress(vmRegOp(OP_B(inst))) : luauConstantAddress(vmConstOp(OP_B(inst)));
        OperandX64 opc = OP_C(inst).kind == IrOpKind::VmReg ? luauRegAddress(vmRegOp(OP_C(inst))) : luauConstantAddress(vmConstOp(OP_C(inst)));
        callArithHelper(regs, build, vmRegOp(OP_A(inst)), opb, opc, TMS(intOp(OP_D(inst))));
        break;
    }
    case IrCmd::DO_LEN:
        callLengthHelper(regs, build, vmRegOp(OP_A(inst)), vmRegOp(OP_B(inst)));
        break;
    case IrCmd::CONSTRUCT:
    {
        IrCallWrapperX64 callWrap(regs, build);
        callWrap.addArgument(SizeX64::qword, rState);
        callWrap.addArgument(SizeX64::qword, luauRegAddress(vmRegOp(OP_A(inst))));
        callWrap.addArgument(SizeX64::qword, luauRegAddress(vmRegOp(OP_B(inst))));
        callWrap.addArgument(SizeX64::dword, uintOp(OP_C(inst)));
        callWrap.call(qword[rNativeContext + offsetof(NativeContext, luaR_tryconstructobject)]);

        emitUpdateBase(build);
        break;
    }
    case IrCmd::GET_TABLE:
        if (OP_C(inst).kind == IrOpKind::VmReg)
        {
            callGetTable(regs, build, vmRegOp(OP_B(inst)), luauRegAddress(vmRegOp(OP_C(inst))), vmRegOp(OP_A(inst)));
        }
        else if (OP_C(inst).kind == IrOpKind::Constant)
        {
            TValue n = {};
            setnvalue(&n, uintOp(OP_C(inst)));
            callGetTable(regs, build, vmRegOp(OP_B(inst)), build.bytes(&n, sizeof(n)), vmRegOp(OP_A(inst)));
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        break;
    case IrCmd::SET_TABLE:
        if (OP_C(inst).kind == IrOpKind::VmReg)
        {
            callSetTable(regs, build, vmRegOp(OP_B(inst)), luauRegAddress(vmRegOp(OP_C(inst))), vmRegOp(OP_A(inst)));
        }
        else if (OP_C(inst).kind == IrOpKind::Constant)
        {
            TValue n = {};
            setnvalue(&n, uintOp(OP_C(inst)));
            callSetTable(regs, build, vmRegOp(OP_B(inst)), build.bytes(&n, sizeof(n)), vmRegOp(OP_A(inst)));
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        break;
    case IrCmd::GET_CACHED_IMPORT:
    {
        regs.assertAllFree();
        regs.assertNoSpills();

        Label skip, exit;

        // If the constant for the import is set, we will use it directly, otherwise we have to call an import path lookup function
        build.cmp(luauConstantTag(vmConstOp(OP_B(inst))), encodeTagImm(LUA_TNIL));
        build.jcc(ConditionX64::NotEqual, skip);

        {
            ScopedSpills spillGuard(regs);

            IrCallWrapperX64 callWrap(regs, build, index);
            callWrap.addArgument(SizeX64::qword, rState);
            callWrap.addArgument(SizeX64::qword, luauRegAddress(vmRegOp(OP_A(inst))));
            callWrap.addArgument(SizeX64::dword, importOp(OP_C(inst)));
            callWrap.addArgument(SizeX64::dword, uintOp(OP_D(inst)));
            callWrap.call(qword[rNativeContext + offsetof(NativeContext, getImport)]);

            emitUpdateBase(build);
        }

        build.jmp(exit);

        build.setLabel(skip);

        ScopedRegX64 tmp1{regs, SizeX64::xmmword};

        build.vmovups(tmp1.reg, luauConstant(vmConstOp(OP_B(inst))));
#if LUA_VECTOR_DOUBLE == 1
        ColdVecStub stub;
        stub.kind = ColdVecStubKind::CopyVec2Stack;
        stub.srcValReg = tmp1.reg;
        stub.dstDisp = vmRegOp(OP_A(inst));
        stub.pcpos = currBcPos;
        stub.liveGprMask = 0;
        stub.liveXmmMask = 0;

        build.cmp(luauConstantTag(vmConstOp(OP_B(inst))), encodeTagImm(LUA_TVECTOR));
        build.jcc(ConditionX64::Equal, stub.self);
        build.vmovups(luauReg(vmRegOp(OP_A(inst))), tmp1.reg);
        stub.resume = build.setLabel();
        coldVecStubs.push_back(stub);
#else
        build.vmovups(luauReg(vmRegOp(OP_A(inst))), tmp1.reg);
#endif
        build.setLabel(exit);
        break;
    }
    case IrCmd::CONCAT:
    {
        IrCallWrapperX64 callWrap(regs, build, index);
        callWrap.addArgument(SizeX64::qword, rState);
        callWrap.addArgument(SizeX64::dword, int32_t(uintOp(OP_B(inst))));
        callWrap.addArgument(SizeX64::dword, int32_t(vmRegOp(OP_A(inst)) + uintOp(OP_B(inst)) - 1));
        callWrap.call(qword[rNativeContext + offsetof(NativeContext, luaV_concat)]);

        emitUpdateBase(build);
        break;
    }
    case IrCmd::GET_UPVALUE:
    {
        inst.regX64 = regs.allocReg(SizeX64::xmmword, index);

        ScopedRegX64 tmp1{regs, SizeX64::qword};

        build.mov(tmp1.reg, sClosure);
        build.add(tmp1.reg, offsetof(Closure, l.uprefs) + sizeof(TValue) * vmUpvalueOp(OP_A(inst)));

        // uprefs[] is either an actual value, or it points to UpVal object which has a pointer to value
        Label skip;
        build.cmp(dword[tmp1.reg + offsetof(TValue, tt)], encodeTagImm(LUA_TUPVAL));
        build.jcc(ConditionX64::NotEqual, skip);

        // UpVal.v points to the value (either on stack, or on heap inside each UpVal, but we can deref it unconditionally)
        build.mov(tmp1.reg, qword[tmp1.reg + offsetof(TValue, value.gc)]);
        build.mov(tmp1.reg, qword[tmp1.reg + offsetof(UpVal, v)]);

        build.setLabel(skip);

        build.vmovups(inst.regX64, xmmword[tmp1.reg]);
        break;
    }
    case IrCmd::SET_UPVALUE:
    {
        ScopedRegX64 tmp1{regs, SizeX64::qword};
        ScopedRegX64 tmp2{regs, SizeX64::qword};

        build.mov(tmp1.reg, sClosure);
        build.mov(tmp2.reg, qword[tmp1.reg + offsetof(Closure, l.uprefs) + sizeof(TValue) * vmUpvalueOp(OP_A(inst)) + offsetof(TValue, value.gc)]);

#if LUA_VECTOR_DOUBLE == 1
        if (inst.doubleVecHint != DoubleVecHint::NonVector)
        {
            RegisterX64 srcVal = regOp(OP_B(inst));
            ColdVecStub stub;
            stub.kind = ColdVecStubKind::CopyVec2Upval;
            stub.ownerReg = tmp2.reg;
            stub.srcValReg = srcVal;
            stub.pcpos = currBcPos;

            if (inst.doubleVecHint == DoubleVecHint::Vector)
            {
                snapshotColdRegs(stub.liveGprMask, stub.liveXmmMask, tmp1.reg);
                build.jmp(stub.self);
            }
            else
            {
                emitCompareDoubleVecTagAndJump(stub, OP_B(inst), srcVal, index, tmp1.reg);
                build.mov(tmp1.reg, qword[tmp2.reg + offsetof(UpVal, v)]);
                build.vmovups(xmmword[tmp1.reg], srcVal);
            }

            stub.resume = build.setLabel();
            coldVecStubs.push_back(stub);
        }
        else
#endif
        {
            build.mov(tmp1.reg, qword[tmp2.reg + offsetof(UpVal, v)]);
            build.vmovups(xmmword[tmp1.reg], regOp(OP_B(inst)));
        }

        tmp1.free();

        if (OP_C(inst).kind == IrOpKind::Undef || isGCO(tagOp(OP_C(inst))))
        {
            callBarrierObject(
                regs, build, tmp2.release(), {}, regOp(OP_B(inst)), OP_B(inst), OP_C(inst).kind == IrOpKind::Undef ? -1 : tagOp(OP_C(inst))
            );
        }
        break;
    }
    case IrCmd::CHECK_TAG:
    {
        uint8_t ctag = tagOp(OP_B(inst));
        if (ctag == LUA_TLIGHTUSERDATA)
        {
            ScopedRegX64 tmp{regs, SizeX64::dword};
            ScopedRegX64 tmp2{regs, SizeX64::dword};
            OperandX64 src = memRegTagOp(OP_A(inst));
            if (src.cat != CategoryX64::reg || src.base != tmp.reg)
                build.mov(tmp.reg, src);
            Label isLud;
            build.lea(qwordReg(tmp2.reg), addr[qwordReg(tmp.reg) + int32_t(0u - LUA_NANTAG_FAST_LUD_BASE)]);
            build.cmp(tmp2.reg, int32_t(LUA_NANTAG_FAST_LUD_COUNT));
            build.jcc(ConditionX64::Below, isLud);
            build.cmp(tmp.reg, int32_t(LUA_NANTAG_LUD));
            jumpOrAbortOnUndef(ConditionX64::NotEqual, OP_C(inst), index, next);
            build.setLabel(isLud);
        }
        else if (ctag == LUA_TUSERDATA)
        {
            // CHECK_TAG(..., LUA_TUSERDATA) guards real heap Udata* consumers (CHECK_USERDATA_TAG / host userdata hooks),
            // so exclude GC-rooted fat handles (0xfffffff0..0xfffffff7) whose owner may not be a Udata*.
            ScopedRegX64 tmp{regs, SizeX64::dword};
            ScopedRegX64 tmp2{regs, SizeX64::dword};
            OperandX64 src = memRegTagOp(OP_A(inst));
            if (src.cat != CategoryX64::reg || src.base != tmp.reg)
                build.mov(tmp.reg, src);
            Label isUdata;
            build.lea(qwordReg(tmp2.reg), addr[qwordReg(tmp.reg) + int32_t(0u - LUA_NANTAG_FAST_UDATA_BASE)]);
            build.cmp(tmp2.reg, int32_t(LUA_NANTAG_FAST_UDATA_COUNT));
            build.jcc(ConditionX64::Below, isUdata);
            build.and_(tmp.reg, ~int32_t(LUA_NANTAG_SUB_BIT));
            build.cmp(tmp.reg, int32_t(LUA_NANTAG_USERDATA));
            jumpOrAbortOnUndef(ConditionX64::NotEqual, OP_C(inst), index, next);
            build.setLabel(isUdata);
        }
        else if (ctag == LUA_TOBJECT)
        {
            ScopedRegX64 tmp{regs, SizeX64::dword};
            OperandX64 src = memRegTagOp(OP_A(inst));
            if (src.cat != CategoryX64::reg || src.base != tmp.reg)
                build.mov(tmp.reg, src);
            Label isObject;
            build.cmp(tmp.reg, int32_t(LUA_NANTAG_FAST_OBJECT_BASE));
            build.jcc(ConditionX64::AboveEqual, isObject);
            build.cmp(tmp.reg, int32_t(LUA_NANTAG_OBJECT));
            jumpOrAbortOnUndef(ConditionX64::NotEqual, OP_C(inst), index, next);
            build.setLabel(isObject);
        }
        else
        {
            ConditionX64 eqCond = emitTestConstTag(memRegTagOp(OP_A(inst)), ctag);
            jumpOrAbortOnUndef(negateTagCondX64(eqCond), OP_C(inst), index, next);
        }
        break;
    }
    case IrCmd::CHECK_TRUTHY:
    {
        // Constant tags which don't require boolean value check should've been removed in constant folding
        CODEGEN_ASSERT(OP_A(inst).kind != IrOpKind::Constant || tagOp(OP_A(inst)) == LUA_TBOOLEAN);

        if (OP_A(inst).kind != IrOpKind::Constant)
        {
            ScopedRegX64 tmp{regs, SizeX64::dword};
            emitTestFalsyTagX64(build, tmp.reg, memRegTagOp(OP_A(inst)));
            jumpOrAbortOnUndef(ConditionX64::BelowEqual, OP_C(inst), index, next);
        }
        else if (OP_B(inst).kind != IrOpKind::Constant)
        {
            build.cmp(memRegUintOp(OP_B(inst)), 0);
            jumpOrAbortOnUndef(ConditionX64::Equal, OP_C(inst), index, next);
        }
        else if (intOp(OP_B(inst)) == 0)
        {
            jumpOrAbortOnUndef(OP_C(inst), index, next);
        }
        break;
    }
    case IrCmd::CHECK_READONLY:
        build.cmp(byte[regOp(OP_A(inst)) + offsetof(LuaTable, readonly)], 0);
        jumpOrAbortOnUndef(ConditionX64::NotEqual, OP_B(inst), index, next);
        break;
    case IrCmd::CHECK_NO_METATABLE:
        build.cmp(qword[regOp(OP_A(inst)) + offsetof(LuaTable, metatable)], 0);
        jumpOrAbortOnUndef(ConditionX64::NotEqual, OP_B(inst), index, next);
        break;
    case IrCmd::CHECK_SAFE_ENV:
    {
        checkSafeEnv(OP_A(inst), index, next);
        break;
    }
    case IrCmd::CHECK_YIELDABLE:
    {
        ScopedRegX64 tmp1{regs, SizeX64::dword};
        ScopedRegX64 tmp2{regs, SizeX64::dword};

        build.movzx(tmp1.reg, word[rState + offsetof(lua_State, nCcalls)]);
        build.movzx(tmp2.reg, word[rState + offsetof(lua_State, baseCcalls)]);
        build.cmp(tmp1.reg, tmp2.reg);
        jumpOrAbortOnUndef(ConditionX64::Above, OP_A(inst), index, next);
        break;
    }
    case IrCmd::CHECK_ARRAY_SIZE:
        if (OP_B(inst).kind == IrOpKind::Inst)
            build.cmp(dword[regOp(OP_A(inst)) + offsetof(LuaTable, sizearray)], regOp(OP_B(inst)));
        else if (OP_B(inst).kind == IrOpKind::Constant)
            build.cmp(dword[regOp(OP_A(inst)) + offsetof(LuaTable, sizearray)], intOp(OP_B(inst)));
        else
            CODEGEN_ASSERT(!"Unsupported instruction form");

        jumpOrAbortOnUndef(ConditionX64::BelowEqual, OP_C(inst), index, next);
        break;
    case IrCmd::JUMP_SLOT_MATCH:
    case IrCmd::CHECK_SLOT_MATCH:
    {
        Label fresh; // Used when guard aborts execution or jumps to a VM exit
        const IrOp& mismatchOp = inst.cmd == IrCmd::JUMP_SLOT_MATCH ? OP_D(inst) : OP_C(inst);
        Label& mismatch = inst.cmd == IrCmd::JUMP_SLOT_MATCH ? (mismatchOp.kind == IrOpKind::Undef ? fresh : labelOp(mismatchOp))
                                                             : getTargetLabel(mismatchOp, index, fresh);

        ScopedRegX64 tmp{regs, SizeX64::qword};
        RegisterX64 node = regOp(OP_A(inst));
        if (inst.cmd == IrCmd::CHECK_SLOT_MATCH && mismatchOp.kind == IrOpKind::Block && blockOp(mismatchOp).kind == IrBlockKind::ExitSync)
        {
            exitSyncInstIdx = index;
            exitSyncAllocToken = regs.getAllocToken();
        }

        // Check if node key tag is a string
        build.mov(dwordReg(tmp.reg), luauNodeKeyTag(node));
        build.and_(dwordReg(tmp.reg), kTKeyTagMask);
        build.cmp(dwordReg(tmp.reg), LUA_TSTRING);
        build.jcc(ConditionX64::NotEqual, mismatch);

        // Check that node key value matches the expected one
        build.mov(tmp.reg, luauConstantValue(vmConstOp(OP_B(inst))));
        build.cmp(tmp.reg, luauNodeKeyValue(node));
        build.jcc(ConditionX64::NotEqual, mismatch);

        // Check that node value is not nil
        build.cmp(dword[node + offsetof(LuaNode, val) + offsetof(TValue, tt)], encodeTagImm(LUA_TNIL));
        build.jcc(ConditionX64::Equal, mismatch);

        if (inst.cmd == IrCmd::JUMP_SLOT_MATCH)
        {
            jumpOrFallthrough(blockOp(OP_C(inst)), next);
        }
        else
        {
            if (mismatchOp.kind == IrOpKind::Undef)
            {
                Label skip;
                build.jmp(skip);
                build.setLabel(fresh);
                build.ud2();
                build.setLabel(skip);
            }
            finalizeTargetLabel(mismatchOp, index, fresh);
        }
        break;
    }
    case IrCmd::CHECK_NODE_NO_NEXT:
    {
        ScopedRegX64 tmp{regs, SizeX64::dword};

        build.mov(tmp.reg, dword[regOp(OP_A(inst)) + offsetof(LuaNode, key) + kOffsetOfTKeyTagNext]);
        build.shr(tmp.reg, kTKeyTagBits);
        jumpOrAbortOnUndef(ConditionX64::NotZero, OP_B(inst), index, next);
        break;
    }
    case IrCmd::CHECK_NODE_VALUE:
    {
        build.cmp(dword[regOp(OP_A(inst)) + offsetof(LuaNode, val) + offsetof(TValue, tt)], encodeTagImm(LUA_TNIL));
        jumpOrAbortOnUndef(ConditionX64::Equal, OP_B(inst), index, next);
        break;
    }
    case IrCmd::CHECK_BUFFER_LEN:
    {
        int minOffset = intOp(OP_C(inst));
        int maxOffset = intOp(OP_D(inst));
        CODEGEN_ASSERT(minOffset < maxOffset);

        int accessSize = maxOffset - minOffset;
        CODEGEN_ASSERT(accessSize > 0);

        // Determine which registers we will need
        bool hasIntegerCheck = OP_E(inst).kind != IrOpKind::Undef;
        bool needsExtendedBoundsRegs = OP_B(inst).kind == IrOpKind::Inst && !(accessSize == 1 && minOffset == 0);

        // For jumps to exit sync blocks to work, we need the same register allocation state at each potential taken branch
        RegisterX64 regA = OP_A(inst).kind == IrOpKind::Inst ? regOp(OP_A(inst)) : noreg;
        RegisterX64 regB = OP_B(inst).kind == IrOpKind::Inst ? regOp(OP_B(inst)) : noreg;
        RegisterX64 regE = hasIntegerCheck ? regOp(OP_E(inst)) : noreg;

        ScopedRegX64 tmpXmm{regs};
        ScopedRegX64 tmp1{regs};
        ScopedRegX64 tmp2{regs};

        if (hasIntegerCheck)
            tmpXmm.alloc(SizeX64::xmmword);

        if (needsExtendedBoundsRegs)
        {
            tmp1.alloc(SizeX64::qword);
            tmp2.alloc(SizeX64::dword);
        }

        Label fresh;

        // Check if we are acting not only as a guard for the size, but as a guard that offset represents an exact integer
        if (hasIntegerCheck)
        {
            CODEGEN_ASSERT(getCmdValueKind(function.instOp(OP_B(inst)).cmd) == IrValueKind::Int);
            CODEGEN_ASSERT(!producesDirtyHighRegisterBits(function.instOp(OP_B(inst)).cmd)); // Ensure that high register bits are cleared

            // Convert integer back to double
            build.vcvtsi2sd(tmpXmm.reg, tmpXmm.reg, regB);

            build.vucomisd(tmpXmm.reg, regE); // Sets ZF=1 if equal or NaN, PF=1 on NaN

            // We don't allow non-integer values
            jumpOrAbortOnUndefNoFinalize(ConditionX64::NotZero, OP_F(inst), index, next, fresh); // exit on ZF=0
            jumpOrAbortOnUndefNoFinalize(ConditionX64::Parity, OP_F(inst), index, next, fresh);  // exit on PF=1
        }

        if (OP_B(inst).kind == IrOpKind::Inst)
        {
            CODEGEN_ASSERT(!producesDirtyHighRegisterBits(function.instOp(OP_B(inst)).cmd)); // Ensure that high register bits are cleared

            if (accessSize == 1 && minOffset == 0)
            {
                // Simpler check for a single byte access
                build.cmp(dword[regA + offsetof(Buffer, len)], regB);
                jumpOrAbortOnUndefNoFinalize(ConditionX64::BelowEqual, OP_F(inst), index, next, fresh);
            }
            else
            {
                // To perform the bounds check using a single branch, we take index that is limited to a 32 bit int
                // Max offset is then added using a 64 bit addition
                // This will make sure that addition will not wrap around for values like 0xffffffff

                if (minOffset >= 0)
                {
                    build.lea(tmp1.reg, addr[qwordReg(regB) + maxOffset]);
                }
                else
                {
                    // When the min offset is negative, we subtract it from offset first (in 32 bits)
                    build.lea(dwordReg(tmp1.reg), addr[regB + minOffset]);

                    // And then add the full access size like before
                    build.lea(tmp1.reg, addr[tmp1.reg + accessSize]);
                }

                build.mov(tmp2.reg, dword[regA + offsetof(Buffer, len)]);
                build.cmp(qwordReg(tmp2.reg), tmp1.reg);
                jumpOrAbortOnUndefNoFinalize(ConditionX64::Below, OP_F(inst), index, next, fresh);
            }
        }
        else if (OP_B(inst).kind == IrOpKind::Constant)
        {
            int offset = intOp(OP_B(inst));

            int endOffset = maxOffset;

            // Constant folding can take care of it, but for safety we avoid overflow/underflow cases here
            if (offset < 0 || offset + minOffset < 0 || unsigned(offset) + unsigned(endOffset) >= unsigned(INT_MAX))
                jumpOrAbortOnUndefNoFinalize(ConditionX64::Count, OP_F(inst), index, next, fresh);
            else
                build.cmp(dword[regA + offsetof(Buffer, len)], offset + endOffset);

            jumpOrAbortOnUndefNoFinalize(ConditionX64::Below, OP_F(inst), index, next, fresh);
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
        build.cmp(byte[regOp(OP_A(inst)) + offsetof(Udata, tag)], intOp(OP_B(inst)));
        jumpOrAbortOnUndef(ConditionX64::NotEqual, OP_C(inst), index, next);
        break;
    }
    case IrCmd::CHECK_FAST_UDATA_TAG:
    {
        int tag = intOp(OP_B(inst));
        CODEGEN_ASSERT(function.envInfo.isUdataImmutable(tag));
        uint8_t slot = function.envInfo.udataFastSlot[tag];
        if (slot < LUA_UTAG_FAST_SLOTS)
        {
            build.cmp(luauRegTag(vmRegOp(OP_A(inst))), int32_t(LUA_NANTAG_FAST_UDATA_BASE | uint32_t(slot)));
            jumpOrAbortOnUndef(ConditionX64::NotEqual, OP_C(inst), index, next);
        }
        else
        {
            Label fresh;
            Label& fail = getTargetLabel(OP_C(inst), index, fresh);
            build.cmp(luauRegTag(vmRegOp(OP_A(inst))), int32_t(LUA_NANTAG_UDATA_EXTRA));
            build.jcc(ConditionX64::NotEqual, fail);
            build.cmp(byte[rBase + vmRegOp(OP_A(inst)) * sizeof(TValue) + offsetof(TValue, extra)], int32_t(tag));
            build.jcc(ConditionX64::NotEqual, fail);
            finalizeTargetLabel(OP_C(inst), index, fresh);
        }
        break;
    }
    case IrCmd::CHECK_FAST_LUD_TAG:
    {
        int tag = intOp(OP_B(inst));
        CODEGEN_ASSERT(unsigned(tag) < LUA_LUTAG_FAST_LIMIT);
        build.cmp(luauRegTag(vmRegOp(OP_A(inst))), int32_t(LUA_NANTAG_FAST_LUD_BASE | uint32_t(tag)));
        jumpOrAbortOnUndef(ConditionX64::NotEqual, OP_C(inst), index, next);
        break;
    }
    case IrCmd::CHECK_FATHANDLE_KIND:
    {
        int kind = intOp(OP_B(inst));
        CODEGEN_ASSERT(unsigned(kind) < LUA_FATHANDLE_KIND_LIMIT);
        build.cmp(luauRegTag(vmRegOp(OP_A(inst))), int32_t(LUA_NANTAG_FATHANDLE_BASE | uint32_t(kind)));
        jumpOrAbortOnUndef(ConditionX64::NotEqual, OP_C(inst), index, next);
        break;
    }
    case IrCmd::CHECK_FAST_OBJECT_SLOT:
    {
        int slot = intOp(OP_B(inst));
        CODEGEN_ASSERT(unsigned(slot) < LUA_OBJECT_FAST_SLOTS);
        build.cmp(luauRegTag(vmRegOp(OP_A(inst))), int32_t(LUA_NANTAG_FAST_OBJECT_BASE | uint32_t(slot)));
        jumpOrAbortOnUndef(ConditionX64::NotEqual, OP_C(inst), index, next);
        break;
    }
    case IrCmd::CHECK_OBJECT_CLASS:
    {
        RegisterX64 cls = regOp(OP_B(inst));
        ScopedRegX64 tmp{regs, SizeX64::dword};
        build.mov(tmp.reg, dword[cls + offsetof(LuauClass, fasttag)]);
        build.cmp(luauRegTag(vmRegOp(OP_A(inst))), tmp.reg);
        jumpOrAbortOnUndef(ConditionX64::NotEqual, OP_C(inst), index, next);
        break;
    }
    case IrCmd::CHECK_CMP_NUM:
    {
        IrCondition cond = conditionOp(OP_C(inst));

        Label fresh;
        Label& fail = getTargetLabel(OP_D(inst), index, fresh);

        ScopedRegX64 tmp{regs, SizeX64::xmmword};

        jumpOnNumberCmp(build, tmp.reg, memRegDoubleOp(OP_A(inst)), memRegDoubleOp(OP_B(inst)), getNegatedCondition(cond), fail, false);

        finalizeTargetLabel(OP_D(inst), index, fresh);
        break;
    }
    case IrCmd::CHECK_CMP_INT:
    {
        IrCondition cond = conditionOp(OP_C(inst));

        if ((cond == IrCondition::Equal || cond == IrCondition::NotEqual) && OP_B(inst).kind == IrOpKind::Constant && intOp(OP_B(inst)) == 0)
        {
            build.test(regOp(OP_A(inst)), regOp(OP_A(inst)));
            jumpOrAbortOnUndef(cond == IrCondition::Equal ? ConditionX64::NotZero : ConditionX64::Zero, OP_D(inst), index, next);
        }
        else if (OP_A(inst).kind == IrOpKind::Constant)
        {
            ScopedRegX64 tmp{regs, SizeX64::dword};
            build.mov(tmp.reg, memRegIntOp(OP_A(inst)));
            build.cmp(tmp.reg, memRegIntOp(OP_B(inst)));
            jumpOrAbortOnUndef(getConditionInt(getNegatedCondition(cond)), OP_D(inst), index, next);
        }
        else
        {
            build.cmp(regOp(OP_A(inst)), memRegIntOp(OP_B(inst)));
            jumpOrAbortOnUndef(getConditionInt(getNegatedCondition(cond)), OP_D(inst), index, next);
        }
        break;
    }
    case IrCmd::INTERRUPT:
    {
        unsigned pcpos = uintOp(OP_A(inst));

        // We unconditionally spill values here because that allows us to ignore register state when we synthesize interrupt handler
        // This can be changed in the future if we can somehow record interrupt handler code separately
        // Since interrupts are loop edges or call/ret, we don't have a significant opportunity for register reuse here anyway
        regs.preserveAndFreeInstValues();

        ScopedRegX64 tmp{regs, SizeX64::qword};

        Label self;

        build.mov(tmp.reg, qword[rState + offsetof(lua_State, global)]);
        build.cmp(qword[tmp.reg + offsetof(global_State, cb.interrupt)], 0);
        build.jcc(ConditionX64::NotEqual, self);

        Label next = build.setLabel();

        interruptHandlers.push_back({self, pcpos, next});
        break;
    }
    case IrCmd::CHECK_GC:
        callStepGc(regs, build);
        break;
    case IrCmd::UPDATE_COUNTERS:
    {
        const IrCounterSet& counterSet = function.counterSets[uintOp(OP_A(inst))];

        if (counterSet.counters.empty())
            break;

        ScopedRegX64 tmp{regs, SizeX64::qword};
        ScopedRegX64 tmp2{regs, SizeX64::dword};
        ScopedRegX64 tmp3{regs, SizeX64::dword};

        // Get counter slots
        build.mov(tmp.reg, qword[rState + offsetof(lua_State, ci)]);
        build.mov(tmp.reg, qword[tmp.reg + offsetof(CallInfo, p)]);
        build.mov(tmp.reg, qword[tmp.reg + offsetof(Proto, execdata)]);

        for (const IrEntryCounter& counter : counterSet.counters)
        {
            // {uint32_t kind, uint32_t pcpos, uint32_t count, uint32_t data}
            function.extraNativeData.push_back(uint32_t(counter.kind));
            function.extraNativeData.push_back(counter.pcpos);
            uint32_t counterIndex = uint32_t(function.extraNativeData.size());
            function.extraNativeData.push_back(0);

            switch (counter.kind)
            {
            case CodeGenCounter::VmRegTagMismatch:
            {
                // Counter high part is used for metadata, currently { uint8_t expectedTag + 1, uint8_t vmReg, uint16_t tagMask }
                uint32_t expectedTag = counter.expectedTag == kUnknownTag ? 0 : counter.expectedTag + 1;
                function.extraNativeData.push_back((expectedTag << 24) | (vmRegOp(counter.operand) << 16));

                // Increment counter (32 bit)
                build.inc(dword[tmp.reg + uint32_t(function.proto->sizecode + counterIndex) * 4]);

                // Record the tag in the tag mask
                OperandX64 metadata = dword[tmp.reg + uint32_t(function.proto->sizecode + counterIndex + 1) * 4];

                ScopedRegX64 rawTag{regs, SizeX64::dword};
                build.mov(rawTag.reg, luauRegTag(vmRegOp(counter.operand)));
                emitDecodeTagX64(build, tmp2.reg, rawTag.reg, tmp3.reg);
                build.mov(tmp3.reg, metadata);
                build.bts(tmp3.reg, tmp2.reg);
                build.mov(metadata, tmp3.reg);
                break;
            }
            case CodeGenCounter::VmRegUserdataTag:
            {
                // Counter high part is used for metadata, currently { uint8_t firstTag + 1, uint8_t vmReg, uint16_t flags }
                // Flag bit 0 is set to mark positions with different userdata
                function.extraNativeData.push_back(vmRegOp(counter.operand) << 16);

                uint32_t metadataOffset = uint32_t(function.proto->sizecode + counterIndex + 1) * 4;

                Label skip, compare;

                // Make sure it's actually a real heap userdata type (not a fat handle) and count a hit if it is
                {
                    ScopedRegX64 tmp3{regs, SizeX64::dword};
                    emitJumpIfNotRealUdataTagX64(build, tmp2.reg, tmp3.reg, luauRegTag(vmRegOp(counter.operand)), skip);
                }

                // Increment counter (32 bit)
                build.inc(dword[tmp.reg + uint32_t(function.proto->sizecode + counterIndex) * 4]);

                build.mov(qwordReg(tmp2.reg), luauRegValue(vmRegOp(counter.operand)));
                build.movzx(tmp2.reg, byte[qwordReg(tmp2.reg) + offsetof(Udata, tag)]);
                build.inc(tmp2.reg);

                // If the value is not yet set we record it, if it changes we mark it as polymorphic
                build.cmp(byte[tmp.reg + metadataOffset + 3], 0);
                build.jcc(ConditionX64::NotEqual, compare);
                build.mov(byte[tmp.reg + metadataOffset + 3], byteReg(tmp2.reg));

                build.setLabel(compare);
                build.cmp(byte[tmp.reg + metadataOffset + 3], byteReg(tmp2.reg));
                build.jcc(ConditionX64::Equal, skip);
                build.or_(byte[tmp.reg + metadataOffset], 1);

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
        RegisterX64 objReg = regOp(OP_A(inst));
        RegisterX64 valReg = OP_B(inst).kind == IrOpKind::Inst ? regOp(OP_B(inst)) : noreg;
        callBarrierObject(regs, build, objReg, OP_A(inst), valReg, OP_B(inst), OP_C(inst).kind == IrOpKind::Undef ? -1 : tagOp(OP_C(inst)));
        break;
    }
    case IrCmd::BARRIER_TABLE_BACK:
        callBarrierTableFast(regs, build, regOp(OP_A(inst)), OP_A(inst));
        break;
    case IrCmd::BARRIER_TABLE_FORWARD:
    {
        Label skip;

        ScopedRegX64 tmp{regs, SizeX64::qword};
        RegisterX64 objReg = regOp(OP_A(inst));
        RegisterX64 valReg = OP_B(inst).kind == IrOpKind::Inst ? regOp(OP_B(inst)) : noreg;

        checkObjectBarrierConditions(build, tmp.reg, objReg, valReg, OP_B(inst), OP_C(inst).kind == IrOpKind::Undef ? -1 : tagOp(OP_C(inst)), skip);

        {
            ScopedSpills spillGuard(regs);

            IrCallWrapperX64 callWrap(regs, build, index);
            callWrap.addArgument(SizeX64::qword, rState);
            callWrap.addArgument(SizeX64::qword, objReg, OP_A(inst));
            callWrap.addArgument(SizeX64::qword, tmp);
            callWrap.call(qword[rNativeContext + offsetof(NativeContext, luaC_barriertable)]);
        }

        build.setLabel(skip);
        break;
    }
    case IrCmd::SET_SAVEDPC:
    {
        ScopedRegX64 tmp1{regs, SizeX64::qword};
        ScopedRegX64 tmp2{regs, SizeX64::qword};

        build.mov(tmp2.reg, sCode);
        build.add(tmp2.reg, uintOp(OP_A(inst)) * sizeof(Instruction));
        build.mov(tmp1.reg, qword[rState + offsetof(lua_State, ci)]);
        build.mov(qword[tmp1.reg + offsetof(CallInfo, savedpc)], tmp2.reg);
        break;
    }
    case IrCmd::CLOSE_UPVALS:
    {
        Label next;
        ScopedRegX64 tmp1{regs, SizeX64::qword};
        ScopedRegX64 tmp2{regs, SizeX64::qword};

        // L->openupval != 0
        build.mov(tmp1.reg, qword[rState + offsetof(lua_State, openupval)]);
        build.test(tmp1.reg, tmp1.reg);
        build.jcc(ConditionX64::Zero, next);

        // ra <= L->openupval->v
        build.lea(tmp2.reg, addr[rBase + vmRegOp(OP_A(inst)) * sizeof(TValue)]);
        build.cmp(tmp2.reg, qword[tmp1.reg + offsetof(UpVal, v)]);
        build.jcc(ConditionX64::Above, next);

        tmp1.free();

        {
            ScopedSpills spillGuard(regs);

            IrCallWrapperX64 callWrap(regs, build, index);
            callWrap.addArgument(SizeX64::qword, rState);
            callWrap.addArgument(SizeX64::qword, tmp2);
            callWrap.call(qword[rNativeContext + offsetof(NativeContext, luaF_close)]);
        }

        build.setLabel(next);
        break;
    }
    case IrCmd::CAPTURE:
        // No-op right now
        break;

        // Fallbacks to non-IR instruction implementations
    case IrCmd::SETLIST:
        regs.assertAllFree();
        emitInstSetList(
            regs,
            build,
            vmRegOp(OP_B(inst)),
            vmRegOp(OP_C(inst)),
            intOp(OP_D(inst)),
            uintOp(OP_E(inst)),
            OP_F(inst).kind == IrOpKind::Undef ? -1 : int(uintOp(OP_F(inst))),
            uintOp(OP_A(inst))
        );
        break;
    case IrCmd::CALL:
        regs.assertAllFree();
        regs.assertNoSpills();
        emitInstCall(regs, build, helpers, vmRegOp(OP_A(inst)), intOp(OP_B(inst)), intOp(OP_C(inst)));
        break;
    case IrCmd::RETURN:
        regs.assertAllFree();
        regs.assertNoSpills();
        emitInstReturn(build, helpers, vmRegOp(OP_A(inst)), intOp(OP_B(inst)), function.variadic, inst.doubleVecHint == DoubleVecHint::NonVector);
        break;
    case IrCmd::FORGLOOP:
        regs.assertAllFree();
        emitInstForGLoop(
            regs,
            build,
            vmRegOp(OP_A(inst)),
            intOp(OP_B(inst)),
            labelOp(OP_C(inst)),
#if LUA_VECTOR_DOUBLE == 1
            currBcPos
#else
            kBlockNoStartPc
#endif
        );
        jumpOrFallthrough(blockOp(OP_D(inst)), next);
        break;
    case IrCmd::FORGLOOP_FALLBACK:
    {
        IrCallWrapperX64 callWrap(regs, build, index);
        callWrap.addArgument(SizeX64::qword, rState);
        callWrap.addArgument(SizeX64::dword, vmRegOp(OP_A(inst)));
        callWrap.addArgument(SizeX64::dword, intOp(OP_B(inst)));
        callWrap.call(qword[rNativeContext + offsetof(NativeContext, forgLoopNonTableFallback)]);

        emitUpdateBase(build);

        build.test(eax, eax);
        build.jcc(ConditionX64::Less, helpers.exitNoContinueVm);
        build.jcc(ConditionX64::Greater, labelOp(OP_C(inst)));

        jumpOrFallthrough(blockOp(OP_D(inst)), next);
        break;
    }
    case IrCmd::FORGPREP_XNEXT_FALLBACK:
    {
        IrCallWrapperX64 callWrap(regs, build, index);
        callWrap.addArgument(SizeX64::qword, rState);
        callWrap.addArgument(SizeX64::qword, luauRegAddress(vmRegOp(OP_B(inst))));
        callWrap.addArgument(SizeX64::dword, uintOp(OP_A(inst)) + 1);
        callWrap.call(qword[rNativeContext + offsetof(NativeContext, forgPrepXnextFallback)]);
        jumpOrFallthrough(blockOp(OP_C(inst)), next);
        break;
    }
    case IrCmd::COVERAGE:
    {
        ScopedRegX64 tmp1{regs, SizeX64::qword};
        ScopedRegX64 tmp2{regs, SizeX64::dword};
        ScopedRegX64 tmp3{regs, SizeX64::dword};

        build.mov(tmp1.reg, sCode);
        build.add(tmp1.reg, uintOp(OP_A(inst)) * sizeof(Instruction));

        // hits = LUAU_INSN_E(*pc)
        build.mov(tmp2.reg, dword[tmp1.reg]);
        build.sar(tmp2.reg, 8);

        // hits = (hits < (1 << 23) - 1) ? hits + 1 : hits;
        build.xor_(tmp3.reg, tmp3.reg);
        build.cmp(tmp2.reg, (1 << 23) - 1);
        build.setcc(ConditionX64::NotEqual, byteReg(tmp3.reg));
        build.add(tmp2.reg, tmp3.reg);

        // VM_PATCH_E(pc, hits);
        build.sal(tmp2.reg, 8);
        build.movzx(tmp3.reg, byte[tmp1.reg]);
        build.or_(tmp3.reg, tmp2.reg);
        build.mov(dword[tmp1.reg], tmp3.reg);
        break;
    }

        // Full instruction fallbacks
    case IrCmd::FALLBACK_GETGLOBAL:
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmConst);

        emitFallback(regs, build, offsetof(NativeContext, executeGETGLOBAL), uintOp(OP_A(inst)));
        break;
    case IrCmd::FALLBACK_SETGLOBAL:
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmConst);

        emitFallback(regs, build, offsetof(NativeContext, executeSETGLOBAL), uintOp(OP_A(inst)));
        break;
    case IrCmd::FALLBACK_GETTABLEKS:
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_D(inst).kind == IrOpKind::VmConst);

        emitFallback(regs, build, offsetof(NativeContext, executeGETTABLEKS), uintOp(OP_A(inst)));
        break;
    case IrCmd::FALLBACK_SETTABLEKS:
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_D(inst).kind == IrOpKind::VmConst);

        emitFallback(regs, build, offsetof(NativeContext, executeSETTABLEKS), uintOp(OP_A(inst)));
        break;
    case IrCmd::FALLBACK_NAMECALL:
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_D(inst).kind == IrOpKind::VmConst);

        emitFallback(regs, build, offsetof(NativeContext, executeNAMECALL), uintOp(OP_A(inst)));
        break;
    case IrCmd::FALLBACK_PREPVARARGS:
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::Constant);

        emitFallback(regs, build, offsetof(NativeContext, executePREPVARARGS), uintOp(OP_A(inst)));
        break;
    case IrCmd::FALLBACK_GETVARARGS:
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::Constant);

        if (intOp(OP_C(inst)) == LUA_MULTRET)
        {
            IrCallWrapperX64 callWrap(regs, build);
            callWrap.addArgument(SizeX64::qword, rState);

            RegisterX64 reg = callWrap.suggestNextArgumentRegister(SizeX64::qword);
            build.mov(reg, sCode);
            callWrap.addArgument(SizeX64::qword, addr[reg + uintOp(OP_A(inst)) * sizeof(Instruction)]);

            callWrap.addArgument(SizeX64::qword, rBase);
            callWrap.addArgument(SizeX64::dword, vmRegOp(OP_B(inst)));
            callWrap.call(qword[rNativeContext + offsetof(NativeContext, executeGETVARARGSMultRet)]);

            emitUpdateBase(build);
        }
        else
        {
            IrCallWrapperX64 callWrap(regs, build);
            callWrap.addArgument(SizeX64::qword, rState);
            callWrap.addArgument(SizeX64::qword, rBase);
            callWrap.addArgument(SizeX64::dword, vmRegOp(OP_B(inst)));
            callWrap.addArgument(SizeX64::dword, intOp(OP_C(inst)));
            callWrap.call(qword[rNativeContext + offsetof(NativeContext, executeGETVARARGSConst)]);
        }
        break;
    case IrCmd::NEWCLOSURE:
    {
        ScopedRegX64 tmp2{regs, SizeX64::qword};
        build.mov(tmp2.reg, qword[rState + offsetof(lua_State, ci)]);
        build.mov(tmp2.reg, qword[tmp2.reg + offsetof(CallInfo, p)]);
        build.mov(tmp2.reg, qword[tmp2.reg + offsetof(Proto, p)]);
        build.mov(tmp2.reg, qword[tmp2.reg + sizeof(Proto*) * uintOp(OP_C(inst))]);

        IrCallWrapperX64 callWrap(regs, build, index);
        callWrap.addArgument(SizeX64::qword, rState);
        callWrap.addArgument(SizeX64::dword, uintOp(OP_A(inst)), OP_A(inst));
        callWrap.addArgument(SizeX64::qword, regOp(OP_B(inst)), OP_B(inst));
        callWrap.addArgument(SizeX64::qword, tmp2);

        callWrap.call(qword[rNativeContext + offsetof(NativeContext, luaF_newLclosure)]);

        inst.regX64 = regs.takeReg(rax, index);
        break;
    }
    case IrCmd::FALLBACK_DUPCLOSURE:
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmConst);

        emitFallback(regs, build, offsetof(NativeContext, executeDUPCLOSURE), uintOp(OP_A(inst)));
        break;
    case IrCmd::FALLBACK_FORGPREP:
        emitFallback(regs, build, offsetof(NativeContext, executeFORGPREP), uintOp(OP_A(inst)));
        jumpOrFallthrough(blockOp(OP_C(inst)), next);
        break;
    case IrCmd::BITAND_UINT:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegUintOp(OP_A(inst)));

        build.and_(inst.regX64, memRegUintOp(OP_B(inst)));
        break;
    case IrCmd::BITXOR_UINT:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegUintOp(OP_A(inst)));

        build.xor_(inst.regX64, memRegUintOp(OP_B(inst)));
        break;
    case IrCmd::BITOR_UINT:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegUintOp(OP_A(inst)));

        build.or_(inst.regX64, memRegUintOp(OP_B(inst)));
        break;
    case IrCmd::BITNOT_UINT:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegUintOp(OP_A(inst)));

        build.not_(inst.regX64);
        break;
    case IrCmd::BITLSHIFT_UINT:
    {
        ScopedRegX64 shiftTmp{regs};

        // Custom bit shift value can only be placed in cl
        // but we use it if the shift value is not a constant stored in b
        if (OP_B(inst).kind != IrOpKind::Constant)
            shiftTmp.take(ecx);

        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegUintOp(OP_A(inst)));

        if (OP_B(inst).kind == IrOpKind::Constant)
        {
            // if shift value is a constant, we extract the byte-sized shift amount
            int8_t shift = int8_t(unsigned(intOp(OP_B(inst))));
            build.shl(inst.regX64, shift);
        }
        else
        {
            build.mov(shiftTmp.reg, memRegUintOp(OP_B(inst)));
            build.shl(inst.regX64, byteReg(shiftTmp.reg));
        }

        break;
    }
    case IrCmd::BITRSHIFT_UINT:
    {
        ScopedRegX64 shiftTmp{regs};

        // Custom bit shift value can only be placed in cl
        // but we use it if the shift value is not a constant stored in b
        if (OP_B(inst).kind != IrOpKind::Constant)
            shiftTmp.take(ecx);

        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegUintOp(OP_A(inst)));

        if (OP_B(inst).kind == IrOpKind::Constant)
        {
            // if shift value is a constant, we extract the byte-sized shift amount
            int8_t shift = int8_t(unsigned(intOp(OP_B(inst))));
            build.shr(inst.regX64, shift);
        }
        else
        {
            build.mov(shiftTmp.reg, memRegUintOp(OP_B(inst)));
            build.shr(inst.regX64, byteReg(shiftTmp.reg));
        }

        break;
    }
    case IrCmd::BITARSHIFT_UINT:
    {
        ScopedRegX64 shiftTmp{regs};

        // Custom bit shift value can only be placed in cl
        // but we use it if the shift value is not a constant stored in b
        if (OP_B(inst).kind != IrOpKind::Constant)
            shiftTmp.take(ecx);

        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegUintOp(OP_A(inst)));

        if (OP_B(inst).kind == IrOpKind::Constant)
        {
            // if shift value is a constant, we extract the byte-sized shift amount
            int8_t shift = int8_t(unsigned(intOp(OP_B(inst))));
            build.sar(inst.regX64, shift);
        }
        else
        {
            build.mov(shiftTmp.reg, memRegUintOp(OP_B(inst)));
            build.sar(inst.regX64, byteReg(shiftTmp.reg));
        }

        break;
    }
    case IrCmd::BITLROTATE_UINT:
    {
        ScopedRegX64 shiftTmp{regs};

        // Custom bit shift value can only be placed in cl
        // but we use it if the shift value is not a constant stored in b
        if (OP_B(inst).kind != IrOpKind::Constant)
            shiftTmp.take(ecx);

        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegUintOp(OP_A(inst)));

        if (OP_B(inst).kind == IrOpKind::Constant)
        {
            // if shift value is a constant, we extract the byte-sized shift amount
            int8_t shift = int8_t(unsigned(intOp(OP_B(inst))));
            build.rol(inst.regX64, shift);
        }
        else
        {
            build.mov(shiftTmp.reg, memRegUintOp(OP_B(inst)));
            build.rol(inst.regX64, byteReg(shiftTmp.reg));
        }

        break;
    }
    case IrCmd::BITRROTATE_UINT:
    {
        ScopedRegX64 shiftTmp{regs};

        // Custom bit shift value can only be placed in cl
        // but we use it if the shift value is not a constant stored in b
        if (OP_B(inst).kind != IrOpKind::Constant)
            shiftTmp.take(ecx);

        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegUintOp(OP_A(inst)));

        if (OP_B(inst).kind == IrOpKind::Constant)
        {
            // if shift value is a constant, we extract the byte-sized shift amount
            int8_t shift = int8_t(unsigned(intOp(OP_B(inst))));
            build.ror(inst.regX64, shift);
        }
        else
        {
            build.mov(shiftTmp.reg, memRegUintOp(OP_B(inst)));
            build.ror(inst.regX64, byteReg(shiftTmp.reg));
        }

        break;
    }
    case IrCmd::BITCOUNTLZ_UINT:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst)});

        Label zero, exit;

        build.test(regOp(OP_A(inst)), regOp(OP_A(inst)));
        build.jcc(ConditionX64::Equal, zero);

        build.bsr(inst.regX64, regOp(OP_A(inst)));
        build.xor_(inst.regX64, 0x1f);
        build.jmp(exit);

        build.setLabel(zero);
        build.mov(inst.regX64, 32);

        build.setLabel(exit);
        break;
    }
    case IrCmd::BITCOUNTRZ_UINT:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst)});

        Label zero, exit;

        build.test(regOp(OP_A(inst)), regOp(OP_A(inst)));
        build.jcc(ConditionX64::Equal, zero);

        build.bsf(inst.regX64, regOp(OP_A(inst)));
        build.jmp(exit);

        build.setLabel(zero);
        build.mov(inst.regX64, 32);

        build.setLabel(exit);
        break;
    }
    case IrCmd::BYTESWAP_UINT:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegUintOp(OP_A(inst)));

        build.bswap(inst.regX64);
        break;
    }
    case IrCmd::INVOKE_LIBM:
    {
        IrCallWrapperX64 callWrap(regs, build, index);
        callWrap.addArgument(SizeX64::xmmword, memRegDoubleOp(OP_B(inst)), OP_B(inst));

        if (HAS_OP_C(inst))
        {
            bool isInt = (OP_C(inst).kind == IrOpKind::Constant) ? constOp(OP_C(inst)).kind == IrConstKind::Int
                                                                 : getCmdValueKind(function.instOp(OP_C(inst)).cmd) == IrValueKind::Int;

            if (isInt)
                callWrap.addArgument(SizeX64::dword, memRegUintOp(OP_C(inst)), OP_C(inst));
            else
                callWrap.addArgument(SizeX64::xmmword, memRegDoubleOp(OP_C(inst)), OP_C(inst));
        }

        callWrap.call(qword[rNativeContext + getNativeContextOffset(uintOp(OP_A(inst)))]);
        inst.regX64 = regs.takeReg(xmm0, index);
        break;
    }
    case IrCmd::CALL_ATOMIC_NOGC_NUM:
    {
        IrCallWrapperX64 callWrap(regs, build, index);
        ScopedRegX64 ctx{regs, SizeX64::qword};
        build.mov64(ctx.reg, int64Op(OP_D(inst)));
        callWrap.addArgument(SizeX64::qword, rState);
        callWrap.addArgument(SizeX64::qword, ctx);
        callWrap.addArgument(SizeX64::qword, addr[regOp(OP_B(inst)) + offsetof(Udata, data)], OP_B(inst));

        callWrap.call(build.i64(int64Op(OP_A(inst))));
        inst.regX64 = regs.takeReg(xmm0, index);
        break;
    }
    case IrCmd::CALL_ATOMIC_NOGC_INT:
    {
        IrCallWrapperX64 callWrap(regs, build, index);
        ScopedRegX64 ctx{regs, SizeX64::qword};
        build.mov64(ctx.reg, int64Op(OP_D(inst)));
        callWrap.addArgument(SizeX64::qword, rState);
        callWrap.addArgument(SizeX64::qword, ctx);
        callWrap.addArgument(SizeX64::qword, addr[regOp(OP_B(inst)) + offsetof(Udata, data)], OP_B(inst));

        callWrap.call(build.i64(int64Op(OP_A(inst))));
        inst.regX64 = regs.takeReg(eax, index);
        break;
    }
    case IrCmd::CALL_ATOMIC_GC:
    {
        IrCallWrapperX64 callWrap(regs, build, index);
        ScopedRegX64 callee{regs, SizeX64::qword};
        build.mov64(callee.reg, int64Op(OP_A(inst)));
        ScopedRegX64 ctx{regs, SizeX64::qword};
        build.mov64(ctx.reg, int64Op(OP_D(inst)));
        callWrap.addArgument(SizeX64::qword, rState);
        callWrap.addArgument(SizeX64::qword, callee);
        callWrap.addArgument(SizeX64::qword, ctx);
        callWrap.addArgument(SizeX64::qword, addr[regOp(OP_B(inst)) + offsetof(Udata, data)], OP_B(inst));
        callWrap.addArgument(SizeX64::dword, int32_t(vmRegOp(OP_C(inst))));
        callWrap.call(build.i64(reinterpret_cast<int64_t>(&callAtomicGc)));
        build.mov(rBase, qword[rState + offsetof(lua_State, base)]); // the callee may have reallocated the stack
        break;
    }
    case IrCmd::CALL_ATOMIC_GC_GATED:
    {
        IrCallWrapperX64 callWrap(regs, build, index);
        ScopedRegX64 callee{regs, SizeX64::qword};
        build.mov64(callee.reg, int64Op(OP_A(inst)));
        ScopedRegX64 ctx{regs, SizeX64::qword};
        build.mov64(ctx.reg, int64Op(OP_D(inst)));
        callWrap.addArgument(SizeX64::qword, rState);
        callWrap.addArgument(SizeX64::qword, callee);
        callWrap.addArgument(SizeX64::qword, ctx);
        callWrap.addArgument(SizeX64::qword, addr[regOp(OP_B(inst)) + offsetof(Udata, data)], OP_B(inst));
        callWrap.addArgument(SizeX64::dword, int32_t(vmRegOp(OP_C(inst))));
        callWrap.call(build.i64(reinterpret_cast<int64_t>(&callAtomicGcGated)));
        build.mov(rBase, qword[rState + offsetof(lua_State, base)]); // the callee may have reallocated the stack
        inst.regX64 = regs.takeReg(eax, index);
        break;
    }
    case IrCmd::CALL_ATOMIC_NOGC_VEC:
    {
        CODEGEN_ASSERT(LUA_VECTOR_DOUBLE == 0);
        IrCallWrapperX64 callWrap(regs, build, index);
        ScopedRegX64 ctx{regs, SizeX64::qword};
        build.mov64(ctx.reg, int64Op(OP_D(inst)));
        callWrap.addArgument(SizeX64::qword, rState);
        callWrap.addArgument(SizeX64::qword, ctx);
        callWrap.addArgument(SizeX64::qword, addr[regOp(OP_B(inst)) + offsetof(Udata, data)], OP_B(inst));

        ScopedRegX64 outPtr{regs, SizeX64::qword};
        build.lea(outPtr.reg, luauRegAddress(vmRegOp(OP_C(inst))));
        callWrap.addArgument(SizeX64::qword, outPtr);

        callWrap.call(build.i64(int64Op(OP_A(inst))));
        break;
    }
    case IrCmd::CALL_ATOMIC_NOGC_BOXED:
    {
        IrCallWrapperX64 callWrap(regs, build, index);
        ScopedRegX64 ctx{regs, SizeX64::qword};
        build.mov64(ctx.reg, int64Op(OP_D(inst)));
        callWrap.addArgument(SizeX64::qword, rState);
        callWrap.addArgument(SizeX64::qword, ctx);
        callWrap.addArgument(SizeX64::qword, addr[regOp(OP_B(inst)) + offsetof(Udata, data)], OP_B(inst));
        callWrap.addArgument(SizeX64::qword, addr[regOp(OP_C(inst)) + offsetof(Udata, data)], OP_C(inst));
        callWrap.call(build.i64(int64Op(OP_A(inst))));
        break;
    }
    case IrCmd::GET_TYPE:
    {
        inst.regX64 = regs.allocReg(SizeX64::qword, index);

        build.mov(inst.regX64, qword[rState + offsetof(lua_State, global)]);

        if (OP_A(inst).kind == IrOpKind::Inst)
        {
            ScopedRegX64 tmp1{regs, SizeX64::dword};
            ScopedRegX64 tmp2{regs, SizeX64::dword};
            emitDecodeTagX64(build, tmp1.reg, regOp(OP_A(inst)), tmp2.reg);
            build.mov(inst.regX64, qword[inst.regX64 + qwordReg(tmp1.reg) * sizeof(TString*) + offsetof(global_State, ttname)]);
        }
        else if (OP_A(inst).kind == IrOpKind::Constant)
            build.mov(inst.regX64, qword[inst.regX64 + tagOp(OP_A(inst)) * sizeof(TString*) + offsetof(global_State, ttname)]);
        else
            CODEGEN_ASSERT(!"Unsupported instruction form");
        break;
    }
    case IrCmd::GET_TYPEOF:
    {
        IrCallWrapperX64 callWrap(regs, build);
        callWrap.addArgument(SizeX64::qword, rState);
        callWrap.addArgument(SizeX64::qword, luauRegAddress(vmRegOp(OP_A(inst))));
        callWrap.call(qword[rNativeContext + offsetof(NativeContext, luaT_objtypenamestr)]);

        inst.regX64 = regs.takeReg(rax, index);
        break;
    }

    case IrCmd::FINDUPVAL:
    {
        IrCallWrapperX64 callWrap(regs, build);
        callWrap.addArgument(SizeX64::qword, rState);
        callWrap.addArgument(SizeX64::qword, luauRegAddress(vmRegOp(OP_A(inst))));
        callWrap.call(qword[rNativeContext + offsetof(NativeContext, luaF_findupval)]);

        inst.regX64 = regs.takeReg(rax, index);
        break;
    }

    case IrCmd::BUFFER_READI8:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst), OP_B(inst)});

        build.movsx(inst.regX64, byte[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)))]);
        break;

    case IrCmd::BUFFER_READU8:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst), OP_B(inst)});

        build.movzx(inst.regX64, byte[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)))]);
        break;

    case IrCmd::BUFFER_WRITEI8:
    {
        OperandX64 value = OP_C(inst).kind == IrOpKind::Inst ? byteReg(regOp(OP_C(inst))) : OperandX64(int8_t(intOp(OP_C(inst))));

        build.mov(byte[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_D(inst)))], value);
        break;
    }

    case IrCmd::BUFFER_READI16:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst), OP_B(inst)});

        build.movsx(inst.regX64, word[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)))]);
        break;

    case IrCmd::BUFFER_READU16:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst), OP_B(inst)});

        build.movzx(inst.regX64, word[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)))]);
        break;

    case IrCmd::BUFFER_WRITEI16:
    {
        OperandX64 value = OP_C(inst).kind == IrOpKind::Inst ? wordReg(regOp(OP_C(inst))) : OperandX64(int16_t(intOp(OP_C(inst))));

        build.mov(word[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_D(inst)))], value);
        break;
    }

    case IrCmd::BUFFER_READI32:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::dword, index, {OP_A(inst), OP_B(inst)});

        build.mov(inst.regX64, dword[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)))]);
        break;

    case IrCmd::BUFFER_WRITEI32:
    {
        OperandX64 value = OP_C(inst).kind == IrOpKind::Inst ? regOp(OP_C(inst)) : OperandX64(intOp(OP_C(inst)));

        build.mov(dword[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_D(inst)))], value);
        break;
    }

    case IrCmd::BUFFER_READF32:
        inst.regX64 = regs.allocReg(SizeX64::xmmword, index);

        build.vmovss(inst.regX64, dword[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)))]);
        break;

    case IrCmd::BUFFER_WRITEF32:
        storeFloat(dword[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_D(inst)))], OP_C(inst));
        break;

    case IrCmd::BUFFER_READVECTOR:
    {
        int count = intOp(OP_D(inst));
        CODEGEN_ASSERT(count == 2 || count == 3 || (LUA_VECTOR_SIZE == 4 && count == 4));
        inst.regX64 = regs.allocReg(SizeX64::xmmword, index);

        if (count == 4)
        {
            build.vmovups(inst.regX64, xmmword[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)))]);
        }
        else
        {
            // vmovsd loads x,y into the low 64 bits and zeroes the upper lanes, so a 2-component read is already [x, y, 0, 0]
            build.vmovsd(inst.regX64, qword[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)))]);

            if (count == 3)
                build.vpinsrd(inst.regX64, inst.regX64, dword[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_C(inst))) + 8], 2);
        }
        break;
    }

    case IrCmd::BUFFER_WRITEVECTOR:
    {
        int count = intOp(OP_E(inst));
        CODEGEN_ASSERT(count == 2 || count == 3 || (LUA_VECTOR_SIZE == 4 && count == 4));
        RegisterX64 value = regOp(OP_C(inst));

        if (count == 4)
        {
            build.vmovups(xmmword[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_D(inst)))], value);
        }
        else
        {
            build.vmovsd(qword[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_D(inst)))], value); // x, y

            if (count == 3)
            {
                ScopedRegX64 tmp{regs, SizeX64::xmmword};
                build.vpshufps(tmp.reg, value, value, 0b10); // move lane 2 (z) into lane 0
                build.vmovss(dword[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_D(inst))) + 8], tmp.reg);
            }
        }
        break;
    }

    case IrCmd::BUFFER_READF64:
        inst.regX64 = regs.allocReg(SizeX64::xmmword, index);

        build.vmovsd(inst.regX64, qword[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)))]);
        break;

    case IrCmd::BUFFER_WRITEF64:
        if (OP_C(inst).kind == IrOpKind::Constant)
        {
            ScopedRegX64 tmp{regs, SizeX64::xmmword};
            build.vmovsd(tmp.reg, build.f64(doubleOp(OP_C(inst))));

            build.vmovsd(qword[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_D(inst)))], tmp.reg);
        }
        else if (OP_C(inst).kind == IrOpKind::Inst)
        {
            build.vmovsd(qword[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_D(inst)))], regOp(OP_C(inst)));
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        break;
    case IrCmd::BUFFER_READI64:
        inst.regX64 = regs.allocReg(SizeX64::qword, index);

        build.mov(inst.regX64, qword[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)))]);
        break;

    case IrCmd::BUFFER_WRITEI64:
        if (OP_C(inst).kind == IrOpKind::Constant)
        {
            ScopedRegX64 tmp{regs, SizeX64::qword};
            build.mov(tmp.reg, build.i64(int64Op(OP_C(inst))));

            build.mov(qword[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_D(inst)))], tmp.reg);
        }
        else if (OP_C(inst).kind == IrOpKind::Inst)
        {
            build.mov(qword[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_D(inst)))], regOp(OP_C(inst)));
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        break;
    case IrCmd::BUFFER_READF32X4:
        inst.regX64 = regs.allocReg(SizeX64::xmmword, index);

        build.vmovups(inst.regX64, xmmword[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_C(inst)))]);
        break;
    case IrCmd::BUFFER_WRITEF32X4:

        build.vmovups(xmmword[bufferAddrOp(OP_A(inst), OP_B(inst), tagOp(OP_D(inst)))], regOp(OP_C(inst)));
        break;

    case IrCmd::CHECK_DIV_INT64:
    {
        ScopedRegX64 tmpA{regs, SizeX64::qword};
        ScopedRegX64 tmpB{regs, SizeX64::qword};
        build.mov(tmpA.reg, memRegInt64Op(OP_A(inst)));
        build.mov(tmpB.reg, memRegInt64Op(OP_B(inst)));

        // guard against division by zero
        build.test(tmpB.reg, tmpB.reg);
        jumpOrAbortOnUndef(ConditionX64::Equal, OP_C(inst), index, next);

        // guard against dividend == INT64_MIN && divisor == -1 (signed overflow)
        {
            Label skip;
            ScopedRegX64 tmpMin{regs, SizeX64::qword};

            build.cmp(tmpB.reg, -1);
            build.jcc(ConditionX64::NotEqual, skip);

            build.mov64(tmpMin.reg, INT64_MIN);
            build.cmp(tmpA.reg, tmpMin.reg);
            jumpOrAbortOnUndef(ConditionX64::Equal, OP_C(inst), index, next);

            build.setLabel(skip);
        }
        break;
    }
    case IrCmd::CHECK_CMP_INT64:
    {
        IrCondition cond = conditionOp(OP_C(inst));

        if ((cond == IrCondition::Equal || cond == IrCondition::NotEqual) && OP_B(inst).kind == IrOpKind::Constant && int64Op(OP_B(inst)) == 0)
        {
            build.test(regOp(OP_A(inst)), regOp(OP_A(inst)));
            jumpOrAbortOnUndef(cond == IrCondition::Equal ? ConditionX64::NotZero : ConditionX64::Zero, OP_D(inst), index, next);
        }
        else if (OP_A(inst).kind == IrOpKind::Constant)
        {
            ScopedRegX64 tmp{regs, SizeX64::qword};
            build.mov(tmp.reg, memRegInt64Op(OP_A(inst)));
            build.cmp(tmp.reg, memRegInt64Op(OP_B(inst)));
            jumpOrAbortOnUndef(getConditionInt(getNegatedCondition(cond)), OP_D(inst), index, next);
        }
        else
        {
            build.cmp(regOp(OP_A(inst)), memRegInt64Op(OP_B(inst)));
            jumpOrAbortOnUndef(getConditionInt(getNegatedCondition(cond)), OP_D(inst), index, next);
        }
        break;
    }

    case IrCmd::CMP_INT64:
    {
        // cannot reuse operand registers as a target because we have to modify it before the comparison
        inst.regX64 = regs.allocReg(SizeX64::dword, index);

        // We are going to operate on byte register, those do not clear high bits on write
        build.xor_(inst.regX64, inst.regX64);

        IrCondition cond = conditionOp(OP_C(inst));

        if (OP_A(inst).kind == IrOpKind::Constant)
        {
            build.cmp(regOp(OP_B(inst)), memRegInt64Op(OP_A(inst)));
            build.setcc(getInverseCondition(getConditionInt(cond)), byteReg(inst.regX64));
        }
        else if (OP_A(inst).kind == IrOpKind::Inst)
        {
            build.cmp(regOp(OP_A(inst)), memRegInt64Op(OP_B(inst)));
            build.setcc(getConditionInt(cond), byteReg(inst.regX64));
        }
        else
        {
            CODEGEN_ASSERT(!"Unsupported instruction form");
        }
        break;
    }
    case IrCmd::INT64_TO_NUM:
        inst.regX64 = regs.allocReg(SizeX64::xmmword, index);

        build.vcvtsi2sd(inst.regX64, inst.regX64, regOp(OP_A(inst)));
        break;
    case IrCmd::NUM_TO_INT64:
        inst.regX64 = regs.allocReg(SizeX64::qword, index);

        build.vcvttsd2si(inst.regX64, memRegDoubleOp(OP_A(inst)));
        break;
    case IrCmd::BITAND_INT64:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegInt64Op(OP_A(inst)));

        build.and_(inst.regX64, memRegInt64Op(OP_B(inst)));
        break;
    case IrCmd::BITXOR_INT64:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegInt64Op(OP_A(inst)));

        build.xor_(inst.regX64, memRegInt64Op(OP_B(inst)));
        break;
    case IrCmd::BITOR_INT64:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegInt64Op(OP_A(inst)));

        build.or_(inst.regX64, memRegInt64Op(OP_B(inst)));
        break;
    case IrCmd::BITNOT_INT64:
        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegInt64Op(OP_A(inst)));

        build.not_(inst.regX64);
        break;
    case IrCmd::BITLSHIFT_INT64:
    {
        ScopedRegX64 shiftTmp{regs};

        if (OP_B(inst).kind != IrOpKind::Constant)
            shiftTmp.take(rcx);

        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegInt64Op(OP_A(inst)));

        if (OP_B(inst).kind == IrOpKind::Constant)
        {
            int64_t shift = int64Op(OP_B(inst));

            if (shift < 0)
            {
                // Negative left shift = right shift by -amount
                if (shift < -63)
                    build.xor_(inst.regX64, inst.regX64);
                else
                    build.shr(inst.regX64, int8_t(-shift));
            }
            else if (shift > 63)
            {
                build.xor_(inst.regX64, inst.regX64);
            }
            else
            {
                build.shl(inst.regX64, int8_t(shift));
            }
        }
        else
        {
            ScopedRegX64 tmp{regs, SizeX64::qword};

            Label negative, outOfRange, done;

            build.mov(shiftTmp.reg, memRegInt64Op(OP_B(inst)));

            // Check |amount| > 63: (amount + 63) unsigned > 126
            build.lea(tmp.reg, addr[shiftTmp.reg + 63]);
            build.cmp(tmp.reg, 126);
            build.jcc(ConditionX64::Above, outOfRange);

            // Check sign of amount
            build.test(shiftTmp.reg, shiftTmp.reg);
            build.jcc(ConditionX64::Less, negative);

            // Left shift
            build.shl(inst.regX64, byteReg(shiftTmp.reg));
            build.jmp(done);

            // Right shift by -amount
            build.setLabel(negative);
            build.neg(shiftTmp.reg);
            build.shr(inst.regX64, byteReg(shiftTmp.reg));
            build.jmp(done);

            build.setLabel(outOfRange);
            build.xor_(inst.regX64, inst.regX64);

            build.setLabel(done);
        }

        break;
    }
    case IrCmd::BITRSHIFT_INT64:
    {
        ScopedRegX64 shiftTmp{regs};

        if (OP_B(inst).kind != IrOpKind::Constant)
            shiftTmp.take(rcx);

        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegInt64Op(OP_A(inst)));

        if (OP_B(inst).kind == IrOpKind::Constant)
        {
            int64_t shift = int64Op(OP_B(inst));

            if (shift < 0)
            {
                // Negative right shift = left shift by -amount
                if (shift < -63)
                    build.xor_(inst.regX64, inst.regX64);
                else
                    build.shl(inst.regX64, int8_t(-shift));
            }
            else if (shift > 63)
            {
                build.xor_(inst.regX64, inst.regX64);
            }
            else
            {
                build.shr(inst.regX64, int8_t(shift));
            }
        }
        else
        {
            ScopedRegX64 tmp{regs, SizeX64::qword};

            Label negative, outOfRange, done;

            build.mov(shiftTmp.reg, memRegInt64Op(OP_B(inst)));

            // Check |amount| > 63: (amount + 63) unsigned > 126
            build.lea(tmp.reg, addr[shiftTmp.reg + 63]);
            build.cmp(tmp.reg, 126);
            build.jcc(ConditionX64::Above, outOfRange);

            // Check sign of amount
            build.test(shiftTmp.reg, shiftTmp.reg);
            build.jcc(ConditionX64::Less, negative);

            // Unsigned right shift
            build.shr(inst.regX64, byteReg(shiftTmp.reg));
            build.jmp(done);

            // Left shift by -amount
            build.setLabel(negative);
            build.neg(shiftTmp.reg);
            build.shl(inst.regX64, byteReg(shiftTmp.reg));
            build.jmp(done);

            build.setLabel(outOfRange);
            build.xor_(inst.regX64, inst.regX64);

            build.setLabel(done);
        }

        break;
    }
    case IrCmd::BITARSHIFT_INT64:
    {
        ScopedRegX64 shiftTmp{regs};

        if (OP_B(inst).kind != IrOpKind::Constant)
            shiftTmp.take(rcx);

        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegInt64Op(OP_A(inst)));

        if (OP_B(inst).kind == IrOpKind::Constant)
        {
            int64_t shift = int64Op(OP_B(inst));

            if (shift < -63)
            {
                // Left shift by > 63 = 0
                build.xor_(inst.regX64, inst.regX64);
            }
            else if (shift < 0)
            {
                // Negative arshift = left shift by -amount
                build.shl(inst.regX64, int8_t(-shift));
            }
            else if (shift > 63)
            {
                // Arithmetic right shift by > 63 = sign-fill
                build.sar(inst.regX64, int8_t(63));
            }
            else
            {
                build.sar(inst.regX64, int8_t(shift));
            }
        }
        else
        {
            ScopedRegX64 tmp{regs, SizeX64::qword};

            Label negative, outOfRangePositive, outOfRangeNegative, done;

            build.mov(shiftTmp.reg, memRegInt64Op(OP_B(inst)));

            // amount > 63: sign-fill
            build.cmp(shiftTmp.reg, 63);
            build.jcc(ConditionX64::Greater, outOfRangePositive);

            // Check amount < -63: (amount + 63) < 0
            build.lea(tmp.reg, addr[shiftTmp.reg + 63]);
            build.test(tmp.reg, tmp.reg);
            build.jcc(ConditionX64::Less, outOfRangeNegative);

            // Check sign of amount
            build.test(shiftTmp.reg, shiftTmp.reg);
            build.jcc(ConditionX64::Less, negative);

            // Arithmetic right shift
            build.sar(inst.regX64, byteReg(shiftTmp.reg));
            build.jmp(done);

            // Left shift by -amount
            build.setLabel(negative);
            build.neg(shiftTmp.reg);
            build.shl(inst.regX64, byteReg(shiftTmp.reg));
            build.jmp(done);

            // amount > 63: sign-fill (n < 0 ? -1 : 0)
            build.setLabel(outOfRangePositive);
            build.sar(inst.regX64, int8_t(63));
            build.jmp(done);

            // amount < -63: result is 0
            build.setLabel(outOfRangeNegative);
            build.xor_(inst.regX64, inst.regX64);

            build.setLabel(done);
        }

        break;
    }
    case IrCmd::BITLROTATE_INT64:
    {
        ScopedRegX64 shiftTmp{regs};

        if (OP_B(inst).kind != IrOpKind::Constant)
            shiftTmp.take(rcx);

        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegInt64Op(OP_A(inst)));

        if (OP_B(inst).kind == IrOpKind::Constant)
        {
            int8_t shift = int8_t(unsigned(int64Op(OP_B(inst))));
            build.rol(inst.regX64, shift);
        }
        else
        {
            build.mov(shiftTmp.reg, memRegInt64Op(OP_B(inst)));
            build.rol(inst.regX64, byteReg(shiftTmp.reg));
        }

        break;
    }
    case IrCmd::BITRROTATE_INT64:
    {
        ScopedRegX64 shiftTmp{regs};

        if (OP_B(inst).kind != IrOpKind::Constant)
            shiftTmp.take(rcx);

        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegInt64Op(OP_A(inst)));

        if (OP_B(inst).kind == IrOpKind::Constant)
        {
            int8_t shift = int8_t(unsigned(int64Op(OP_B(inst))));
            build.ror(inst.regX64, shift);
        }
        else
        {
            build.mov(shiftTmp.reg, memRegInt64Op(OP_B(inst)));
            build.ror(inst.regX64, byteReg(shiftTmp.reg));
        }

        break;
    }
    case IrCmd::BITCOUNTLZ_INT64:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});

        Label zero, exit;

        build.test(regOp(OP_A(inst)), regOp(OP_A(inst)));
        build.jcc(ConditionX64::Equal, zero);

        build.bsr(inst.regX64, regOp(OP_A(inst)));
        build.xor_(inst.regX64, 0x3f);
        build.jmp(exit);

        build.setLabel(zero);
        build.mov(inst.regX64, 64);

        build.setLabel(exit);
        break;
    }
    case IrCmd::BITCOUNTRZ_INT64:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});

        Label zero, exit;

        build.test(regOp(OP_A(inst)), regOp(OP_A(inst)));
        build.jcc(ConditionX64::Equal, zero);

        build.bsf(inst.regX64, regOp(OP_A(inst)));
        build.jmp(exit);

        build.setLabel(zero);
        build.mov(inst.regX64, 64);

        build.setLabel(exit);
        break;
    }
    case IrCmd::BYTESWAP_INT64:
    {
        inst.regX64 = regs.allocRegOrReuse(SizeX64::qword, index, {OP_A(inst)});

        if (OP_A(inst).kind != IrOpKind::Inst || inst.regX64 != regOp(OP_A(inst)))
            build.mov(inst.regX64, memRegInt64Op(OP_A(inst)));

        build.bswap(inst.regX64);
        break;
    }
    case IrCmd::JUMP_CMP_PROTOID:
    {
        LUAU_ASSERT(OP_A(inst).kind == IrOpKind::Inst);
        // Caller (JUMP_EQ_LCLOSURE) guarantees OP_A is a Lua closure (!isC).
        {
            ScopedRegX64 tmp{regs, SizeX64::qword};
            build.mov(tmp.reg, qword[regOp(OP_A(inst)) + offsetof(Closure, l.p)]);
            build.cmp(dword[tmp.reg + offsetof(Proto, funid)], uintOp(OP_B(inst)));
            build.jcc(ConditionX64::NotEqual, labelOp(OP_D(inst)));
        }
        jumpOrFallthrough(blockOp(OP_C(inst)), next);
        break;
    }
    case IrCmd::JUMP_IF_DENSE_VEC:
    {
#if LUA_VECTOR_DOUBLE == 1
        build.test(byte[regOp(OP_A(inst)) + offsetof(LuaTable, marked)], MARK_VEC_DENSE_ARRAY);
        if (isFallthroughBlock(blockOp(OP_C(inst)), next))
        {
            build.jcc(ConditionX64::NotZero, labelOp(OP_B(inst)));
            jumpOrFallthrough(blockOp(OP_C(inst)), next);
        }
        else
        {
            build.jcc(ConditionX64::Zero, labelOp(OP_C(inst)));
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
        Label& fail = labelOp(OP_D(inst));
        int ra = vmRegOp(OP_C(inst));
        bool hasConstIdx = OP_B(inst).kind == IrOpKind::Constant;
        int constIdx = hasConstIdx ? intOp(OP_B(inst)) : 0;

        if (hasConstIdx && constIdx < 0)
        {
            build.jmp(fail);
            break;
        }

        RegisterX64 table = regOp(OP_A(inst));
        RegisterX64 idxReg = hasConstIdx ? noreg : regOp(OP_B(inst));
        ScopedRegX64 tmp1{regs, SizeX64::qword};
        ScopedRegX64 tmp2{regs, SizeX64::qword};
        ScopedRegX64 xtmp{regs, SizeX64::xmmword};

        build.test(byte[table + offsetof(LuaTable, marked)], MARK_VEC_DENSE_ARRAY);
        build.jcc(ConditionX64::Zero, fail);

        build.mov(tmp1.reg, qword[table + offsetof(LuaTable, array)]);
        if (hasConstIdx)
            build.cmp(dword[tmp1.reg + offsetof(DenseVecArrayHeader, capacity)], constIdx);
        else
            build.cmp(dword[tmp1.reg + offsetof(DenseVecArrayHeader, capacity)], dwordReg(idxReg));
        build.jcc(ConditionX64::BelowEqual, fail);

        if (hasConstIdx)
        {
            size_t disp = sizeof(DenseVecArrayHeader) + size_t(constIdx) * sizeof(DoubleVectorLanes);
            if (disp <= size_t(INT32_MAX))
            {
                build.add(tmp1.reg, int32_t(disp));
            }
            else
            {
                build.mov64(tmp2.reg, int64_t(disp));
                build.add(tmp1.reg, tmp2.reg);
            }
        }
        else
        {
            build.mov(dwordReg(tmp2.reg), dwordReg(idxReg));
            build.shl(tmp2.reg, 5);
            build.lea(tmp1.reg, addr[tmp1.reg + tmp2.reg + int32_t(sizeof(DenseVecArrayHeader))]);
        }

        build.mov64(tmp2.reg, int64_t(DENSE_DOUBLE_HOLE_BITS));
        build.cmp(qword[tmp1.reg], tmp2.reg);
        build.jcc(ConditionX64::Equal, fail);

        Label needAlloc, doCopy;
        build.cmp(luauRegTag(ra), encodeTagImm(LUA_TVECTOR));
        build.jcc(ConditionX64::NotEqual, needAlloc);

        build.mov(tmp2.reg, luauRegValue(ra));
        build.jmp(doCopy);

        build.setLabel(needAlloc);
        build.mov(tmp2.reg, qword[rState + offsetof(lua_State, stacklanes)]);
        build.test(tmp2.reg, tmp2.reg);

        ColdVecStub stub;
        stub.kind = ColdVecStubKind::EnsureStackLanes;
        stub.outReg = tmp2.reg;
        stub.pcpos = currBcPos;
        snapshotColdRegs(stub.liveGprMask, stub.liveXmmMask, tmp2.reg);
        stub.liveXmmMask &= uint16_t(~(1u << xtmp.reg.index));
        build.jcc(ConditionX64::Zero, stub.self);
        stub.resume = build.setLabel();
        coldVecStubs.push_back(stub);

        if (ra != 0)
            build.lea(tmp2.reg, addr[rBase + int32_t(ra * sizeof(TValue))]);
        else
            build.mov(tmp2.reg, rBase);
        build.sub(tmp2.reg, qword[rState + offsetof(lua_State, stack)]);
        build.shl(tmp2.reg, 1);
        build.add(tmp2.reg, qword[rState + offsetof(lua_State, stacklanes)]);
        build.mov(luauRegValue(ra), tmp2.reg);
        build.mov(luauRegTag(ra), encodeTagImm(LUA_TVECTOR));

        build.setLabel(doCopy);
        build.vmovupd(xtmp.reg, xmmword[tmp1.reg + 0]);
        build.vmovupd(xmmword[tmp2.reg + 0], xtmp.reg);
        build.vmovupd(xtmp.reg, xmmword[tmp1.reg + 16]);
        build.vmovupd(xmmword[tmp2.reg + 16], xtmp.reg);
#else
        CODEGEN_ASSERT(!"GET_DENSE_VEC is only used when LUA_VECTOR_DOUBLE == 1");
#endif
        break;
    }
    case IrCmd::SET_DENSE_VEC:
    {
#if LUA_VECTOR_DOUBLE == 1
        Label& fail = labelOp(OP_D(inst));
        int ra = vmRegOp(OP_C(inst));
        bool hasConstIdx = OP_B(inst).kind == IrOpKind::Constant;
        int constIdx = hasConstIdx ? intOp(OP_B(inst)) : 0;

        if (hasConstIdx && constIdx < 0)
        {
            build.jmp(fail);
            break;
        }

        RegisterX64 table = regOp(OP_A(inst));
        RegisterX64 idxReg = hasConstIdx ? noreg : regOp(OP_B(inst));
        ScopedRegX64 tmp1{regs, SizeX64::qword};
        ScopedRegX64 tmp2{regs, SizeX64::qword};
        ScopedRegX64 xtmp{regs, SizeX64::xmmword};

        build.test(byte[table + offsetof(LuaTable, marked)], MARK_VEC_DENSE_ARRAY);
        build.jcc(ConditionX64::Zero, fail);

        build.cmp(byte[table + offsetof(LuaTable, readonly)], 0);
        build.jcc(ConditionX64::NotZero, fail);

        build.cmp(qword[table + offsetof(LuaTable, metatable)], 0);
        build.jcc(ConditionX64::NotZero, fail);

        build.cmp(luauRegTag(ra), encodeTagImm(LUA_TVECTOR));
        build.jcc(ConditionX64::NotEqual, fail);

        build.mov(tmp1.reg, luauRegValue(ra));
        build.mov64(tmp2.reg, int64_t(DENSE_DOUBLE_HOLE_BITS));
        build.cmp(qword[tmp1.reg], tmp2.reg);
        build.jcc(ConditionX64::Equal, fail);

        build.mov(tmp1.reg, qword[table + offsetof(LuaTable, array)]);
        if (hasConstIdx)
            build.cmp(dword[tmp1.reg + offsetof(DenseVecArrayHeader, capacity)], constIdx);
        else
            build.cmp(dword[tmp1.reg + offsetof(DenseVecArrayHeader, capacity)], dwordReg(idxReg));
        build.jcc(ConditionX64::BelowEqual, fail);

        if (hasConstIdx)
        {
            size_t disp = sizeof(DenseVecArrayHeader) + size_t(constIdx) * sizeof(DoubleVectorLanes);
            if (disp <= size_t(INT32_MAX))
            {
                build.add(tmp1.reg, int32_t(disp));
            }
            else
            {
                build.mov64(tmp2.reg, int64_t(disp));
                build.add(tmp1.reg, tmp2.reg);
            }
        }
        else
        {
            build.mov(dwordReg(tmp2.reg), dwordReg(idxReg));
            build.shl(tmp2.reg, 5);
            build.lea(tmp1.reg, addr[tmp1.reg + tmp2.reg + int32_t(sizeof(DenseVecArrayHeader))]);
        }

        build.mov(tmp2.reg, luauRegValue(ra));
        build.vmovupd(xtmp.reg, xmmword[tmp2.reg + 0]);
        build.vmovupd(xmmword[tmp1.reg + 0], xtmp.reg);
        build.vmovupd(xtmp.reg, xmmword[tmp2.reg + 16]);
        build.vmovupd(xmmword[tmp1.reg + 16], xtmp.reg);
#else
        CODEGEN_ASSERT(!"SET_DENSE_VEC is only used when LUA_VECTOR_DOUBLE == 1");
#endif
        break;
    }
    case IrCmd::FALLBACK_NEWCLASS:
        LUAU_ASSERT(FFlag::DebugLuauUserDefinedClassesRuntime);
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmReg || OP_C(inst).kind == IrOpKind::Undef);

        emitFallback(regs, build, offsetof(NativeContext, executeNEWCLASS), uintOp(OP_A(inst)));
        break;
    case IrCmd::FALLBACK_NEWCLASSMEMBER:
        LUAU_ASSERT(FFlag::DebugLuauUserDefinedClassesRuntime);
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmReg);

        emitFallback(regs, build, offsetof(NativeContext, executeNEWCLASSMEMBER), uintOp(OP_A(inst)));
        break;
    case IrCmd::FALLBACK_GETPRIVATEFIELD:
        LUAU_ASSERT(FFlag::DebugLuauUserDefinedClassesRuntime);
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_D(inst).kind == IrOpKind::Constant);

        emitFallback(regs, build, offsetof(NativeContext, executeGETPRIVATEFIELD), uintOp(OP_A(inst)));
        break;
    case IrCmd::FALLBACK_SETPRIVATEFIELD:
        LUAU_ASSERT(FFlag::DebugLuauUserDefinedClassesRuntime);
        CODEGEN_ASSERT(OP_B(inst).kind == IrOpKind::VmReg);
        CODEGEN_ASSERT(OP_C(inst).kind == IrOpKind::VmReg);

        emitFallback(regs, build, offsetof(NativeContext, executeSETPRIVATEFIELD), uintOp(OP_A(inst)));
        break;

    // Pseudo instructions
    case IrCmd::NOP:
    case IrCmd::SUBSTITUTE:
    case IrCmd::MARK_USED:
    case IrCmd::MARK_DEAD:
        CODEGEN_ASSERT(!"Pseudo instructions should not be lowered");
        break;
    }

    valueTracker.afterInstLowering(inst, index);

    regs.currInstIdx = kInvalidInstIdx;

    regs.freeLastUseRegs(inst, index);

    // Free register if there is no user of the result
    if (inst.lastUse == 0 && hasResult(inst.cmd))
    {
        regs.freeReg(inst.regX64);
        inst.regX64 = noreg;
    }
}

void IrLoweringX64::startBlock(const IrBlock& curr)
{
#if LUA_VECTOR_DOUBLE == 1
    currBlockStart = curr.start;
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

void IrLoweringX64::finishBlock(const IrBlock& curr, const IrBlock& next)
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

void IrLoweringX64::finishFunction()
{
    if (logger && logger->options.includeAssembly)
        logger->formatAppend("; interrupt handlers\n");

    for (InterruptHandler& handler : interruptHandlers)
    {
        build.setLabel(handler.self);
        build.mov(eax, handler.pcpos + 1);
        build.lea(rbx, handler.next);
        build.jmp(helpers.interrupt);
    }

    if (logger && logger->options.includeAssembly)
        logger->formatAppend("; exit handlers\n");

    for (ExitHandler& handler : exitHandlers)
    {
        if (handler.pcpos == kVmExitEntryGuardPc)
        {
            build.setLabel(handler.self);

            allocAndIncrementCounterAt(CodeGenCounter::VmExitTaken, ~0u);

            build.jmp(helpers.exitContinueVmClearNativeFlag);
        }
        else
        {
            build.setLabel(handler.self);

            allocAndIncrementCounterAt(CodeGenCounter::VmExitTaken, handler.pcpos);

            build.mov(edx, handler.pcpos * sizeof(Instruction));
            build.jmp(helpers.updatePcAndContinueInVm);
        }
    }

#if LUA_VECTOR_DOUBLE == 1
    emitColdVecStubs();
#endif

    // An undefined instruction is placed after the function to be used as an aborting jump offset
    function.endLocation = build.getLabelOffset(build.setLabel());
    build.ud2();

    if (stats)
    {
        if (regs.maxUsedSlot > kSpillSlots)
            stats->regAllocErrors++;

        if (regs.maxUsedSlot > stats->maxSpillSlotsUsed)
            stats->maxSpillSlotsUsed = regs.maxUsedSlot;
    }
}

#if LUA_VECTOR_DOUBLE == 1
void IrLoweringX64::snapshotColdRegs(uint16_t& liveGprMask, uint16_t& liveXmmMask, RegisterX64 excludeGpr1, RegisterX64 excludeGpr2) const
{
    uint16_t volGpr = getVolatileGprMaskX64(build.abi);
    uint16_t volXmm = getVolatileXmmMaskX64(build.abi);

    liveGprMask = 0;
    for (uint8_t i = 0; i < 16; ++i)
    {
        if (!regs.freeGprMap[i] && (volGpr & (1u << i)))
            liveGprMask |= uint16_t(1u << i);
    }

    if (excludeGpr1 != noreg)
        liveGprMask &= uint16_t(~(1u << excludeGpr1.index));
    if (excludeGpr2 != noreg)
        liveGprMask &= uint16_t(~(1u << excludeGpr2.index));

    liveXmmMask = 0;
    for (uint8_t i = 0; i < regs.usableXmmRegCount; ++i)
    {
        if (!regs.freeXmmMap[i] && (volXmm & (1u << i)))
            liveXmmMask |= uint16_t(1u << i);
    }
}

void IrLoweringX64::emitCompareDoubleVecTagAndJump(ColdVecStub& stub, IrOp valOp, RegisterX64 srcVal, uint32_t index, RegisterX64 excludeGpr)
{
    if (cachedTagSrcInst == valOp.index && cachedTagInst != kInvalidInstIdx)
    {
        IrInst& tagInst = function.instructions[cachedTagInst];
        if (tagInst.lastUse >= index && !tagInst.spilled && !tagInst.needsReload && tagInst.regX64 != noreg)
        {
            build.cmp(tagInst.regX64, encodeTagImm(LUA_TVECTOR));
            snapshotColdRegs(stub.liveGprMask, stub.liveXmmMask, excludeGpr);
            build.jcc(ConditionX64::Equal, stub.self);
            return;
        }
    }

    if (valOp.kind == IrOpKind::Inst && currBlockStart != kInvalidInstIdx)
    {
        uint32_t srcIdx = valOp.index;
        if (srcIdx >= currBlockStart && srcIdx < index)
        {
            IrInst& srcInst = function.instructions[srcIdx];
            if (srcInst.cmd == IrCmd::LOAD_TVALUE)
            {
                bool safe = true;
                for (uint32_t k = srcIdx + 1; k < index; ++k)
                {
                    if (canInterfereWithMemoryTag(function.instructions[k].cmd))
                    {
                        safe = false;
                        break;
                    }
                }
                if (safe)
                {
                    IrOp srcOp = OP_A(srcInst);
                    int srcOff = HAS_OP_B(srcInst) ? intOp(OP_B(srcInst)) : 0;
                    if (srcOp.kind == IrOpKind::VmReg && srcOff == 0)
                    {
                        build.cmp(luauRegTag(vmRegOp(srcOp)), encodeTagImm(LUA_TVECTOR));
                        snapshotColdRegs(stub.liveGprMask, stub.liveXmmMask, excludeGpr);
                        build.jcc(ConditionX64::Equal, stub.self);
                        return;
                    }
                    if (srcOp.kind == IrOpKind::VmConst && srcOff == 0)
                    {
                        build.cmp(luauConstantTag(vmConstOp(srcOp)), encodeTagImm(LUA_TVECTOR));
                        snapshotColdRegs(stub.liveGprMask, stub.liveXmmMask, excludeGpr);
                        build.jcc(ConditionX64::Equal, stub.self);
                        return;
                    }
                    if (srcOp.kind == IrOpKind::Inst)
                    {
                        const IrInst& ptrInst = function.instructions[srcOp.index];
                        if (ptrInst.lastUse >= index && !ptrInst.spilled && !ptrInst.needsReload && ptrInst.regX64 != noreg)
                        {
                            build.cmp(dword[ptrInst.regX64 + srcOff + offsetof(TValue, tt)], encodeTagImm(LUA_TVECTOR));
                            snapshotColdRegs(stub.liveGprMask, stub.liveXmmMask, excludeGpr);
                            build.jcc(ConditionX64::Equal, stub.self);
                            return;
                        }
                    }
                }
            }
        }
    }

    if (excludeGpr != noreg)
    {
        build.vpextrd(dwordReg(excludeGpr), srcVal, 3);
        build.cmp(dwordReg(excludeGpr), encodeTagImm(LUA_TVECTOR));
        snapshotColdRegs(stub.liveGprMask, stub.liveXmmMask, excludeGpr);
        build.jcc(ConditionX64::Equal, stub.self);
    }
    else
    {
        ScopedRegX64 tagTmp{regs, SizeX64::dword};
        build.vpextrd(tagTmp.reg, srcVal, 3);
        build.cmp(tagTmp.reg, encodeTagImm(LUA_TVECTOR));
        snapshotColdRegs(stub.liveGprMask, stub.liveXmmMask, tagTmp.reg);
        build.jcc(ConditionX64::Equal, stub.self);
    }
}

void IrLoweringX64::emitColdVecStubs()
{
    if (coldVecStubs.empty())
        return;

    if (logger && logger->options.includeAssembly)
        logger->formatAppend("; owner-local double vector cold stubs\n");

    uint16_t volGpr = getVolatileGprMaskX64(build.abi);
    RegisterX64 arg0 = IrCallWrapperX64::suggestArgumentRegister<0>(SizeX64::qword, build);
    RegisterX64 arg1 = IrCallWrapperX64::suggestArgumentRegister<1>(SizeX64::qword, build);

    for (ColdVecStub& stub : coldVecStubs)
    {
        build.setLabel(stub.self);

        switch (stub.kind)
        {
        case ColdVecStubKind::EnsureStackLanes:
        {
            emitSaveColdRegsX64(build, stub.liveGprMask, stub.liveXmmMask);
            emitSetSavedPcX64(build, arg0, arg1, stub.pcpos);
            build.mov(arg0, rState);
            build.call(qword[rNativeContext + offsetof(NativeContext, ensureStackLanes)]);
            if (stub.outReg != rax)
                build.mov(stub.outReg, rax);
            emitRestoreColdRegsX64(build, stub.liveGprMask, stub.liveXmmMask);
            build.jmp(stub.resume);
            break;
        }
        case ColdVecStubKind::GetTableArrLanes:
        {
            uint16_t inputGpr = (volGpr & (1u << stub.ownerReg.index)) ? uint16_t(1u << stub.ownerReg.index) : 0;
            uint16_t saveGpr = stub.liveGprMask | inputGpr;
            emitSaveColdRegsX64(build, saveGpr, stub.liveXmmMask);
            emitSetSavedPcX64(build, arg0, arg1, stub.pcpos);
            build.mov(arg0, rState);
            loadColdGprX64(build, arg1, stub.ownerReg, saveGpr);
            build.call(qword[rNativeContext + offsetof(NativeContext, getTableArrLanes)]);
            if (stub.outReg != rax)
                build.mov(stub.outReg, rax);
            emitRestoreColdRegsX64(build, stub.liveGprMask, stub.liveXmmMask);
            build.jmp(stub.resume);
            break;
        }
        case ColdVecStubKind::CopyVec2Stack:
        {
            uint16_t fastGpr = stub.liveGprMask & kFastScratchGprX64;
            emitSaveColdRegsX64(build, fastGpr, 0);
            emitSetSavedPcX64(build, rax, r11, stub.pcpos);

            Label afterHelper;
            Label& retTarget = fastGpr == 0 ? stub.resume : afterHelper;

            build.lea(rax, luauRegAddress(stub.dstDisp));
            build.vmovq(r10, stub.srcValReg);
            build.lea(r11, retTarget);
            build.jmp(helpers.copyVec2Stack);

            if (fastGpr != 0)
            {
                build.setLabel(afterHelper);
                emitRestoreColdRegsX64(build, fastGpr, 0);
                build.jmp(stub.resume);
            }
            break;
        }
        case ColdVecStubKind::CopyVec2Heap:
        {
            uint16_t inputGpr = 0;
            if (stub.ownerReg != noreg && (volGpr & (1u << stub.ownerReg.index)))
                inputGpr |= uint16_t(1u << stub.ownerReg.index);
            if (stub.dstBaseReg != noreg && (volGpr & (1u << stub.dstBaseReg.index)))
                inputGpr |= uint16_t(1u << stub.dstBaseReg.index);
            if (stub.arrLanesReg != noreg && (volGpr & (1u << stub.arrLanesReg.index)))
                inputGpr |= uint16_t(1u << stub.arrLanesReg.index);

            uint16_t fastSaveGpr = (stub.liveGprMask | inputGpr) & kFastScratchGprX64;
            uint16_t fastRestoreGpr = stub.liveGprMask & kFastScratchGprX64;
            emitSaveColdRegsX64(build, fastSaveGpr, 0);
            emitSetSavedPcX64(build, rax, r11, stub.pcpos);

            Label afterHelper;
            Label& retTarget = fastRestoreGpr == 0 ? stub.resume : afterHelper;
            build.lea(rax, retTarget);
            build.mov(qword[sColdSaveArea + kColdRetAddrOffsetX64], rax);

            if (stub.arrLanesReg != noreg)
            {
                loadColdGprX64(build, rax, stub.arrLanesReg, fastSaveGpr);
                build.mov(qword[sTemporarySlot + 0], rax);
            }

            loadColdGprX64(build, rax, stub.dstBaseReg, fastSaveGpr);
            if (stub.dstDisp != 0)
                build.add(rax, stub.dstDisp);
            loadColdGprX64(build, r11, stub.ownerReg, fastSaveGpr);
            build.vmovq(r10, stub.srcValReg);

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

            build.jmp(*helperTarget);

            if (fastRestoreGpr != 0)
            {
                build.setLabel(afterHelper);
                emitRestoreColdRegsX64(build, fastRestoreGpr, 0);
                build.jmp(stub.resume);
            }
            break;
        }
        case ColdVecStubKind::CopyVec2Upval:
        {
            uint16_t inputGpr = (volGpr & (1u << stub.ownerReg.index)) ? uint16_t(1u << stub.ownerReg.index) : 0;
            uint16_t fastSaveGpr = (stub.liveGprMask | inputGpr) & kFastScratchGprX64;
            uint16_t fastRestoreGpr = stub.liveGprMask & kFastScratchGprX64;
            emitSaveColdRegsX64(build, fastSaveGpr, 0);
            emitSetSavedPcX64(build, rax, r11, stub.pcpos);

            Label afterHelper;
            Label& retTarget = fastRestoreGpr == 0 ? stub.resume : afterHelper;
            loadColdGprX64(build, rax, stub.ownerReg, fastSaveGpr);
            build.vmovq(r10, stub.srcValReg);
            build.lea(r11, retTarget);
            build.jmp(helpers.copyVec2Upval);

            if (fastRestoreGpr != 0)
            {
                build.setLabel(afterHelper);
                emitRestoreColdRegsX64(build, fastRestoreGpr, 0);
                build.jmp(stub.resume);
            }
            break;
        }
        }
    }
}
#endif

bool IrLoweringX64::hasError() const
{
    // If register allocator had to use more stack slots than we have available, this function can't run natively
    if (regs.maxUsedSlot > kSpillSlots)
        return true;

    if (regs.error)
        return true;

    return false;
}

bool IrLoweringX64::isFallthroughBlock(const IrBlock& target, const IrBlock& next)
{
    return target.start == next.start;
}

Label& IrLoweringX64::getTargetLabel(IrOp op, uint32_t index, Label& fresh)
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

void IrLoweringX64::finalizeTargetLabel(IrOp op, uint32_t index, Label& fresh)
{
    if (op.kind == IrOpKind::Block && function.blockOp(op).kind == IrBlockKind::ExitSync)
    {
        // If branches were emitted via jumpOrAbortOnUndefNoFinalize, verify no allocations happened since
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

void IrLoweringX64::jumpOrFallthrough(IrBlock& target, const IrBlock& next)
{
    if (!isFallthroughBlock(target, next))
        build.jmp(target.label);
}

void IrLoweringX64::jumpOrAbortOnUndefNoFinalize(ConditionX64 cond, IrOp target, uint32_t index, const IrBlock& next, Label& fresh)
{
    // Validate that each branch to an exit sync block inside a single instruction will never see different register allocation state
    if (target.kind == IrOpKind::Block && function.blockOp(target).kind == IrBlockKind::ExitSync)
    {
        uint32_t token = regs.getAllocToken();

        if (exitSyncInstIdx != index)
        {
            exitSyncInstIdx = index;
            exitSyncAllocToken = token;
        }
        else
        {
            CODEGEN_ASSERT(exitSyncAllocToken == token);
        }
    }

    Label& label = getTargetLabel(target, index, fresh);

    if (target.kind == IrOpKind::Undef)
    {
        if (cond == ConditionX64::Count)
        {
            build.ud2(); // Unconditional jump to abort is just an abort
        }
        else
        {
            build.jcc(getNegatedCondition(cond), label);
            build.ud2();
            build.setLabel(label);
        }
    }
    else if (cond == ConditionX64::Count)
    {
        // Unconditional jump can be skipped if it's a fallthrough
        if (target.kind == IrOpKind::VmExit || !isFallthroughBlock(blockOp(target), next))
            build.jmp(label);
    }
    else
    {
        build.jcc(cond, label);
    }
}

void IrLoweringX64::jumpOrAbortOnUndef(ConditionX64 cond, IrOp target, uint32_t index, const IrBlock& next)
{
    Label fresh;
    jumpOrAbortOnUndefNoFinalize(cond, target, index, next, fresh);
    finalizeTargetLabel(target, index, fresh);
}

void IrLoweringX64::jumpOrAbortOnUndef(IrOp target, uint32_t index, const IrBlock& next)
{
    jumpOrAbortOnUndef(ConditionX64::Count, target, index, next);
}

void IrLoweringX64::storeFloat(OperandX64 dst, IrOp src)
{
    if (src.kind == IrOpKind::Constant)
    {
        ScopedRegX64 tmp{regs, SizeX64::xmmword};
        build.vmovss(tmp.reg, build.f32(float(doubleOp(src))));
        build.vmovss(dst, tmp.reg);
    }
    else if (src.kind == IrOpKind::Inst)
    {
        CODEGEN_ASSERT(getCmdValueKind(function.instOp(src).cmd) == IrValueKind::Float);
        build.vmovss(dst, regOp(src));
    }
    else
    {
        CODEGEN_ASSERT(!"Unsupported instruction form");
    }
}

#if LUA_VECTOR_DOUBLE == 0
void IrLoweringX64::packFloat4(RegisterX64 dst, IrOp x, IrOp y, IrOp z, IrOp w)
{
    auto getConstBits = [&](IrOp op, uint32_t& bits) -> bool
    {
        if (op.kind != IrOpKind::Constant)
            return false;
        float value = float(doubleOp(op));
        memcpy(&bits, &value, sizeof(bits));
        return true;
    };

    uint32_t bx = 0, by = 0, bz = 0, bw = 0;
    if (getConstBits(x, bx) && getConstBits(y, by) && getConstBits(z, bz) && getConstBits(w, bw))
    {
        if (bx == 0 && by == 0 && bz == 0 && bw == 0)
            build.vxorps(dst, dst, dst);
        else
            build.vmovaps(dst, build.u32x4(bx, by, bz, bw));
        return;
    }

    auto isPositiveZeroConst = [&](IrOp op) -> bool
    {
        uint32_t bits = 0;
        return getConstBits(op, bits) && bits == 0;
    };
    auto insertComponent = [&](IrOp op, uint8_t lane)
    {
        if (isPositiveZeroConst(op))
            return;
        build.vinsertps(dst, dst, memRegFloatOp(op), uint8_t(lane << 4));
    };

    // Never read dst as a source of the first instruction so loops cannot inherit a false dependency.
    if (x.kind == IrOpKind::Inst && z.kind == IrOpKind::Inst)
    {
        // Parallel 2-level SIMD tree (2-cycle depth vs 4 serial vinsertps):
        //   dst = [x, y, ?, ?], hi = [z, w, ?, ?], dst = [x, y, z, w].
        ScopedRegX64 hi{regs, SizeX64::xmmword};
        RegisterX64 regX = regOp(x);
        if (isPositiveZeroConst(y))
            build.vinsertps(dst, regX, regX, 0x0e);
        else
            build.vinsertps(dst, regX, memRegFloatOp(y), 0x10);
        RegisterX64 regZ = regOp(z);
        if (isPositiveZeroConst(w))
            build.vinsertps(hi.reg, regZ, regZ, 0x0e);
        else
            build.vinsertps(hi.reg, regZ, memRegFloatOp(w), 0x10);
        build.vpshufps(dst, dst, hi.reg, 0x44);
    }
    else if (x.kind == IrOpKind::Inst)
    {
        RegisterX64 regX = regOp(x);
        if (isPositiveZeroConst(y))
            build.vinsertps(dst, regX, regX, 0x0e);
        else
            build.vinsertps(dst, regX, memRegFloatOp(y), 0x1c);
        insertComponent(z, 2);
        insertComponent(w, 3);
    }
    else
    {
        build.vxorps(dst, dst, dst);
        insertComponent(x, 0);
        insertComponent(y, 1);
        insertComponent(z, 2);
        insertComponent(w, 3);
    }
}
#endif

void IrLoweringX64::storeDoubleAsFloat(OperandX64 dst, IrOp src)
{
    ScopedRegX64 tmp{regs, SizeX64::xmmword};

    if (src.kind == IrOpKind::Constant)
    {
        build.vmovss(tmp.reg, build.f32(float(doubleOp(src))));
    }
    else if (src.kind == IrOpKind::Inst)
    {
        build.vcvtsd2ss(tmp.reg, regOp(src), regOp(src));
    }
    else
    {
        CODEGEN_ASSERT(!"Unsupported instruction form");
    }
    build.vmovss(dst, tmp.reg);
}

void IrLoweringX64::checkSafeEnv(IrOp target, uint32_t index, const IrBlock& next)
{
    ScopedRegX64 tmp{regs, SizeX64::qword};

    build.mov(tmp.reg, sClosure);
    build.mov(tmp.reg, qword[tmp.reg + offsetof(Closure, env)]);
    build.cmp(byte[tmp.reg + offsetof(LuaTable, safeenv)], 0);

    jumpOrAbortOnUndef(ConditionX64::Equal, target, index, next);
}

void IrLoweringX64::allocAndIncrementCounterAt(CodeGenCounter kind, uint32_t pcpos)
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

void IrLoweringX64::incrementCounterAt(size_t offset)
{
    ScopedRegX64 tmp{regs, SizeX64::qword};

    // Get counter slot
    build.mov(tmp.reg, qword[rState + offsetof(lua_State, ci)]);
    build.mov(tmp.reg, qword[tmp.reg + offsetof(CallInfo, p)]);
    build.mov(tmp.reg, qword[tmp.reg + offsetof(Proto, execdata)]);

    // Increment
    build.inc(qword[tmp.reg + uint32_t(function.proto->sizecode + uint32_t(offset)) * 4]);
}

OperandX64 IrLoweringX64::memRegDoubleOp(IrOp op)
{
    switch (op.kind)
    {
    case IrOpKind::Inst:
        return regOp(op);
    case IrOpKind::Constant:
        return build.f64(doubleOp(op));
    case IrOpKind::VmReg:
        return luauRegValue(vmRegOp(op));
    case IrOpKind::VmConst:
        return luauConstantValue(vmConstOp(op));
    default:
        CODEGEN_ASSERT(!"Unsupported operand kind");
    }

    return noreg;
}

OperandX64 IrLoweringX64::memRegFloatOp(IrOp op)
{
    switch (op.kind)
    {
    case IrOpKind::Inst:
        CODEGEN_ASSERT(getCmdValueKind(function.instructions[op.index].cmd) == IrValueKind::Float);
        return regOp(op);
    case IrOpKind::Constant:
        return build.f32(float(doubleOp(op)));
    default:
        CODEGEN_ASSERT(!"Unsupported operand kind");
    }

    return noreg;
}

OperandX64 IrLoweringX64::memRegUintOp(IrOp op)
{
    switch (op.kind)
    {
    case IrOpKind::Inst:
        return regOp(op);
    case IrOpKind::Constant:
        return OperandX64(unsigned(intOp(op)));
    case IrOpKind::VmReg:
        return luauRegValueInt(vmRegOp(op));
    default:
        CODEGEN_ASSERT(!"Unsupported operand kind");
    }

    return noreg;
}

OperandX64 IrLoweringX64::memRegIntOp(IrOp op)
{
    switch (op.kind)
    {
    case IrOpKind::Inst:
        return regOp(op);
    case IrOpKind::Constant:
        return OperandX64(intOp(op));
    case IrOpKind::VmReg:
        return luauRegValueInt(vmRegOp(op));
    default:
        CODEGEN_ASSERT(!"Unsupported operand kind");
    }

    return noreg;
}

OperandX64 IrLoweringX64::memRegInt64Op(IrOp op)
{
    switch (op.kind)
    {
    case IrOpKind::Inst:
        return regOp(op);
    case IrOpKind::Constant:
        return build.i64(int64Op(op));
    default:
        CODEGEN_ASSERT(!"Unsupported operand kind");
    }

    return noreg;
}

OperandX64 IrLoweringX64::memRegTagOp(IrOp op)
{
    switch (op.kind)
    {
    case IrOpKind::Inst:
        return regOp(op);
    case IrOpKind::VmReg:
        return luauRegTag(vmRegOp(op));
    case IrOpKind::VmConst:
        return luauConstantTag(vmConstOp(op));
    default:
        CODEGEN_ASSERT(!"Unsupported operand kind");
    }

    return noreg;
}

RegisterX64 IrLoweringX64::regOp(IrOp op)
{
    IrInst& inst = function.instOp(op);

    if (inst.spilled || inst.needsReload)
        regs.restore(inst, false);

    CODEGEN_ASSERT(inst.regX64 != noreg);
    return inst.regX64;
}

OperandX64 IrLoweringX64::bufferAddrOp(IrOp bufferOp, IrOp indexOp, uint8_t tag)
{
    CODEGEN_ASSERT(tag == LUA_TUSERDATA || tag == LUA_TBUFFER || tag == LUA_TVECTOR);
    int dataOffset = tag == LUA_TBUFFER ? offsetof(Buffer, data) : tag == LUA_TVECTOR ? 0 : offsetof(Udata, data);

    if (indexOp.kind == IrOpKind::Inst)
    {
        CODEGEN_ASSERT(!producesDirtyHighRegisterBits(function.instOp(indexOp).cmd)); // Ensure that high register bits are cleared

        return regOp(bufferOp) + qwordReg(regOp(indexOp)) + dataOffset;
    }
    else if (indexOp.kind == IrOpKind::Constant)
    {
        return regOp(bufferOp) + intOp(indexOp) + dataOffset;
    }

    CODEGEN_ASSERT(!"Unsupported instruction form");
    return noreg;
}

IrConst IrLoweringX64::constOp(IrOp op) const
{
    return function.constOp(op);
}

uint8_t IrLoweringX64::tagOp(IrOp op) const
{
    return function.tagOp(op);
}

int IrLoweringX64::intOp(IrOp op) const
{
    return function.intOp(op);
}

int64_t IrLoweringX64::int64Op(IrOp op) const
{
    return function.int64Op(op);
}

unsigned IrLoweringX64::uintOp(IrOp op) const
{
    return function.uintOp(op);
}

unsigned IrLoweringX64::importOp(IrOp op) const
{
    return function.importOp(op);
}

double IrLoweringX64::doubleOp(IrOp op) const
{
    return function.doubleOp(op);
}

IrBlock& IrLoweringX64::blockOp(IrOp op) const
{
    return function.blockOp(op);
}

Label& IrLoweringX64::labelOp(IrOp op) const
{
    return blockOp(op).label;
}

ConditionX64 IrLoweringX64::emitTestConstTag(OperandX64 src, uint8_t ctag)
{
#if LUA_VECTOR_DOUBLE == 0
    if (ctag == LUA_TVECTOR)
    {
        emitTestVectorTagX64(build, src);
        return ConditionX64::Below;
    }
#endif
    if (ctag == LUA_TBOOLEAN)
    {
        ScopedRegX64 tmp{regs, SizeX64::dword};
        emitTestBoolTagX64(build, tmp.reg, src);
        return ConditionX64::Equal;
    }
    if (ctag == LUA_TFUNCTION)
    {
        ScopedRegX64 tmp{regs, SizeX64::dword};
        emitTestFuncTagX64(build, tmp.reg, src);
        return ConditionX64::Equal;
    }
    build.cmp(src, encodeTagImm(ctag));
    return ConditionX64::Equal;
}

void IrLoweringX64::emitCondBranch(ConditionX64 cond, IrOp trueOp, IrOp falseOp, const IrBlock& next)
{
    if (isFallthroughBlock(blockOp(falseOp), next))
    {
        build.jcc(cond, labelOp(trueOp));
        jumpOrFallthrough(blockOp(falseOp), next);
    }
    else
    {
        build.jcc(negateTagCondX64(cond), labelOp(falseOp));
        jumpOrFallthrough(blockOp(trueOp), next);
    }
}

#if LUA_VECTOR_DOUBLE == 0
OperandX64 IrLoweringX64::vectorClampMaskOp()
{
    if (vectorClampMask.base == noreg)
        vectorClampMask = build.u32x4(0xffffffffu, 0xffffffffu, 0xffffffffu, LUA_NANTAG_MAX_INLINE_W);

    return vectorClampMask;
}
#endif

} // namespace X64
} // namespace CodeGen
} // namespace Luau
