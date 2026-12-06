// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#include "CodeGenLower.h"

#include "Luau/IrData.h"
#include "Luau/IrUtils.h"

#include "lobject.h"

#include <vector>

namespace Luau
{
namespace CodeGen
{

#if LUA_NANTAG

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

// Mandatory pre-lowering security verifier (always enforced in Debug and Release):
// Under 16-byte NaN-tagging, every SSA value stored as a 16-byte TValue (STORE_TVALUE,
// SET_UPVALUE) or inspected as a tagged TValue (SELECT_IF_TRUTHY) must come from a closed
// whitelist of TValue-safe producers, and every constant-tag store must write an in-range
// tag, so no optimization bug can forge a tag or GCO pointer.
bool verifyTValueSafety(IrFunction& function, const std::vector<uint32_t>& sortedBlocks)
{
    const size_t numInsts = function.instructions.size();
    std::vector<uint8_t> safeTValue(numInsts, 0);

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
            if (isPseudo(inst.cmd))
                continue;

            switch (inst.cmd)
            {
            case IrCmd::LOAD_TVALUE:
            case IrCmd::GET_UPVALUE:
                safeTValue[index] = 1;
                break;
#if LUA_NANTAG_INLINE_VEC
            case IrCmd::TAG_VECTOR:
            case IrCmd::ABS_VEC:
                safeTValue[index] = 1;
                break;
            case IrCmd::BUFFER_READVECTOR:
                if (OP_D(inst).kind == IrOpKind::Constant && function.intOp(OP_D(inst)) < 4)
                    safeTValue[index] = 1;
                break;
#endif
            case IrCmd::SELECT_IF_TRUTHY:
                if (!isSafeOp(OP_A(inst)) || !isSafeOp(OP_B(inst)) || !isSafeOp(OP_C(inst)))
                    return false;
                safeTValue[index] = 1;
                break;
            case IrCmd::STORE_TVALUE:
            case IrCmd::SET_UPVALUE:
                if (!isSafeOp(OP_B(inst)))
                    return false;
                break;
            case IrCmd::STORE_TAG:
            case IrCmd::STORE_SPLIT_TVALUE:
            {
                if (OP_B(inst).kind != IrOpKind::Constant || function.constOp(OP_B(inst)).kind != IrConstKind::Tag)
                    return false;
                uint8_t tag = function.constOp(OP_B(inst)).valueTag;
                if (inst.cmd == IrCmd::STORE_TAG && tag == LUA_TBOOLEAN)
                    return false;
                if (inst.cmd == IrCmd::STORE_SPLIT_TVALUE && LUA_NANTAG_INLINE_VEC && tag == LUA_TVECTOR)
                    return false;
                if (tag >= LUA_T_COUNT && !(tag == LUA_TUPVAL && OP_A(inst).kind == IrOpKind::Inst))
                    return false;
                break;
            }
            case IrCmd::STORE_VECTOR:
#if LUA_NANTAG_INLINE_VEC
                if (HAS_OP_E(inst) && (OP_E(inst).kind != IrOpKind::Constant || function.constOp(OP_E(inst)).kind != IrConstKind::Tag ||
                                       function.constOp(OP_E(inst)).valueTag != LUA_TVECTOR))
                    return false;
                break;
#else
                // Inline float STORE_VECTOR is invalid when LUA_TVECTOR is a heap GC LuauVector*
                return false;
#endif
            default:
                break;
            }
        }
    }

    return true;
}

#endif

} // namespace CodeGen
} // namespace Luau
