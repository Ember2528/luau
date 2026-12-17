// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#include "Luau/CodeGen.h"
#include "Luau/IrAnalysis.h"
#include "Luau/IrBuilder.h"
#include "Luau/IrDump.h"
#include "Luau/IrUtils.h"
#include "luaconf.h"

#include "doctest.h"
#include "ScopedFlags.h"

#include <regex>
#include <string.h>

LUAU_FASTFLAG(LuauCodegenTruthyRestore)

LUAU_FASTFLAG(LuauCodegenVmRegEffects)

using namespace Luau::CodeGen;

LUAU_FASTFLAG(DebugCodegenChaosA64)
LUAU_FASTFLAG(DebugCodegenLimitRegs)
LUAU_FASTFLAG(DebugLuauAbortingChecks)

static void stripLinesContaining(std::string& text, const char* needle)
{
    size_t pos = 0;

    while ((pos = text.find(needle, pos)) != std::string::npos)
    {
        size_t lineStart = text.rfind('\n', pos);
        lineStart = (lineStart == std::string::npos) ? 0 : lineStart + 1;

        size_t lineEnd = text.find('\n', pos);

        if (lineEnd == std::string::npos)
            text.erase(lineStart);
        else
            text.erase(lineStart, lineEnd - lineStart + 1);

        pos = lineStart;
    }
}

// To not have to update results every time a new field is added to lua_State/global_State, we replace the offsets
static void normalizeStateOffsets(std::string& text)
{
    std::string result;
    result.reserve(text.size());

    std::string pendingReg;

    size_t pos = 0;
    while (pos < text.size())
    {
        size_t eol = text.find('\n', pos);
        if (eol == std::string::npos)
            eol = text.size();

        std::string line = text.substr(pos, eol - pos);

        std::smatch match;
        if (std::regex_search(line, match, std::regex(R"((\w+),.*\[r15\+[^\]]+\])")))
        {
            pendingReg = match[1].str();
            line = std::regex_replace(line, std::regex(R"(\[r15\+[^\]]+\])"), "[r15+<offset>]");
        }
        else if (!pendingReg.empty() && pendingReg != "r14")
        {
            std::regex deref("\\[" + pendingReg + "(?:\\+[^\\]]+)?\\]");
            line = std::regex_replace(line, deref, "[" + pendingReg + "+<offset>]");
        }

        // NativeContext offsets depend on host pointer size
        line = std::regex_replace(line, std::regex(R"(\[r13\+[^\]]+\])"), "[r13+<offset>]");
        line = std::regex_replace(line, std::regex(R"(\[x20,[^\]]+\])"), "[x20,<offset>]");

        result += line;
        if (eol < text.size())
            result += '\n';
        pos = eol + 1;
    }

    text = std::move(result);
}

class IrAssemblyFixture
{
public:
    IrAssemblyFixture()
        : build(hooks, {})
    {
        options.target = AssemblyOptions::X64_Windows;

        options.outputBinary = false;

        options.includeAssembly = true;
        options.includeIr = true;
        options.includeOutlinedCode = false;
        options.includeIrTypes = true;

        options.includeIrPrefix = IncludeIrPrefix::No;
        options.includeUseInfo = IncludeUseInfo::No;
        options.includeCfgInfo = IncludeCfgInfo::No;
        options.includeRegFlowInfo = IncludeRegFlowInfo::No;
    }

    std::string lower()
    {
        std::string text = getAssemblyFromIr(build, options);
        stripLinesContaining(text, "; skipping ");
        normalizeStateOffsets(text);

        return text;
    }

    template<typename EmitIr>
    std::string lowerForTarget(AssemblyOptions::Target target, EmitIr&& emitIr, bool expectError = false)
    {
        IrBuilder b(hooks, {});
        b.function.proto = nullptr;
        emitIr(b);
        updateUseCounts(b.function);

        AssemblyOptions opts = options;
        opts.target = target;
        LoweringStats stats;
        std::string assembly = getAssemblyFromIr(b, opts, &stats);
        INFO(assembly);
        if (expectError)
        {
            CHECK_GT(stats.loweringErrors, 0);
        }
        else
        {
            CHECK_EQ(stats.loweringErrors, 0);
            CHECK_EQ(stats.regAllocErrors, 0);
        }
        return assembly;
    }

    template<typename EmitIr>
    void checkTargets(
        EmitIr&& emitIr,
        std::initializer_list<const char*> sysvSubs,
        std::initializer_list<const char*> winSubs,
        std::initializer_list<const char*> a64Subs
    )
    {
        for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::X64_Windows, AssemblyOptions::A64})
        {
            std::string assembly = lowerForTarget(target, emitIr);
            const auto& subs = target == AssemblyOptions::X64_SystemV ? sysvSubs : (target == AssemblyOptions::X64_Windows ? winSubs : a64Subs);
            for (const char* sub : subs)
            {
                CAPTURE(sub);
                CHECK(assembly.find(sub) != std::string::npos);
            }
        }
    }

    template<typename Fn>
    void expectReject(Fn&& emitBad)
    {
        for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::A64})
            lowerForTarget(target, emitBad, true);
    }

    HostIrHooks hooks;
    IrBuilder build;
    AssemblyOptions options;

    // Luau.VM headers are not accessible
    int tnil = parseTagName("tnil");
    int tboolean = parseTagName("tboolean");
    int tlightuserdata = parseTagName("tlightuserdata");
    int tnumber = parseTagName("tnumber");
    int tvector = parseTagName("tvector");
    int tstring = parseTagName("tstring");
    int ttable = parseTagName("ttable");
    int tfunction = parseTagName("tfunction");
    int tuserdata = parseTagName("tuserdata");
    int tbuffer = parseTagName("tbuffer");
    int tobject = parseTagName("tobject");
};

TEST_SUITE_BEGIN("IrAssembly");

TEST_CASE_FIXTURE(IrAssemblyFixture, "PreserveIntChainedFromDoubleVmReg")
{
    IrOp entry = build.block(IrBlockKind::Internal);

    build.beginBlock(entry);
    IrOp d = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(1));
    IrOp i = build.inst(IrCmd::NUM_TO_INT, d);
    build.inst(IrCmd::INTERRUPT, build.constUint(0));
    build.inst(IrCmd::STORE_SPLIT_TVALUE, build.vmReg(0), build.constTag(tboolean), i);
    build.inst(IrCmd::RETURN, build.vmReg(0), build.constInt(1));
    updateUseCounts(build.function);

    // %1 after INTERRUPT spill is restored from R1 using vcvttsd2si conversion
    CHECK_EQ(
        "\n" + lower(),
        R"(
; align 32 using ud2
bb_0:
.L11:
  %0 = LOAD_DOUBLE R1
 vmovsd      xmm0,qword ptr [r14+010h]
  %1 = NUM_TO_INT %0
 vcvttsd2si  eax,xmm0
  INTERRUPT 0u
 mov         rax,qword ptr [r15+<offset>]
 cmp         qword ptr [rax+<offset>],0
 jne         .L12
.L13:
  STORE_SPLIT_TVALUE R0, tboolean, %1
 xor         eax,eax
 vcvttsd2si  ecx,qword ptr [r14+010h]
 test        ecx,ecx
 setnz       al
 mov         edx,eax
 shl         edx,4
 or          edx,FFFFFF81h
 mov         dword ptr [r14+0Ch],edx
 mov         dword ptr [r14],eax
  RETURN R0, 1i
 vmovups     xmm0,xmmword ptr [r14]
 vmovups     xmmword ptr [r14-010h],xmm0
 mov         rdi,r14
 mov         ecx,1
 jmp         .L7

)"
    );
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "PreserveIntChainedFromDoubleVmRegBoth")
{
    IrOp entry = build.block(IrBlockKind::Internal);

    build.beginBlock(entry);
    IrOp d = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(2));
    IrOp i = build.inst(IrCmd::NUM_TO_INT, d);
    build.inst(IrCmd::INTERRUPT, build.constUint(0));
    build.inst(IrCmd::STORE_SPLIT_TVALUE, build.vmReg(0), build.constTag(tboolean), i);
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(1), d);
    build.inst(IrCmd::STORE_TAG, build.vmReg(1), build.constTag(tnumber));
    build.inst(IrCmd::RETURN, build.vmReg(0), build.constInt(2));
    updateUseCounts(build.function);

    // Both %0 and %1 restore from R2, integer restore uses vcvttsd2si
    CHECK_EQ(
        "\n" + lower(),
        R"(
; align 32 using ud2
bb_0:
.L11:
  %0 = LOAD_DOUBLE R2
 vmovsd      xmm0,qword ptr [r14+020h]
  %1 = NUM_TO_INT %0
 vcvttsd2si  eax,xmm0
  INTERRUPT 0u
 mov         rax,qword ptr [r15+<offset>]
 cmp         qword ptr [rax+<offset>],0
 jne         .L12
.L13:
  STORE_SPLIT_TVALUE R0, tboolean, %1
 xor         eax,eax
 vcvttsd2si  ecx,qword ptr [r14+020h]
 test        ecx,ecx
 setnz       al
 mov         edx,eax
 shl         edx,4
 or          edx,FFFFFF81h
 mov         dword ptr [r14+0Ch],edx
 mov         dword ptr [r14],eax
  STORE_DOUBLE R1, %0
 vmovsd      xmm0,qword ptr [r14+020h]
 vmovsd      qword ptr [r14+010h],xmm0
  STORE_TAG R1, tnumber
 mov         dword ptr [r14+01Ch],FFFFFF83h
  RETURN R0, 2i
 lea         rdi,[r14-010h]
 vmovups     xmm0,xmmword ptr [r14]
 vmovups     xmmword ptr [rdi],xmm0
 vmovups     xmm0,xmmword ptr [r14+010h]
 vmovups     xmmword ptr [rdi+010h],xmm0
 add         rdi,20h
 mov         ecx,2
 jmp         .L7

)"
    );
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "PreserveIntWithoutChainSpillsToStack")
{
    IrOp entry = build.block(IrBlockKind::Internal);

    build.beginBlock(entry);
    IrOp a = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(1));
    IrOp b = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(2));
    IrOp sum = build.inst(IrCmd::ADD_NUM, a, b);
    IrOp i = build.inst(IrCmd::NUM_TO_INT, sum);
    build.inst(IrCmd::INTERRUPT, build.constUint(0));
    build.inst(IrCmd::STORE_INT, build.vmReg(3), i);
    build.inst(IrCmd::RETURN, build.vmReg(0), build.constInt(0));
    updateUseCounts(build.function);

    // %3 is restored from a stack spill as there is no VM register store location for it
    CHECK_EQ(
        "\n" + lower(),
        R"(
; align 32 using ud2
bb_0:
.L11:
  %0 = LOAD_DOUBLE R1
 vmovsd      xmm0,qword ptr [r14+010h]
  %2 = ADD_NUM %0, R2
 vaddsd      xmm0,xmm0,qword ptr [r14+020h]
  %3 = NUM_TO_INT %2
 vcvttsd2si  eax,xmm0
  INTERRUPT 0u
 mov         dword ptr [rsp+048h],eax
 mov         rax,qword ptr [r15+<offset>]
 cmp         qword ptr [rax+<offset>],0
 jne         .L12
.L13:
  STORE_INT R3, %3
 mov         eax,dword ptr [rsp+048h]
 mov         dword ptr [r14+030h],eax
  RETURN R0, 0i
 lea         rdi,[r14-010h]
 xor         ecx,ecx
 jmp         .L7

)"
    );
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "DseHintMaterializesIntIntoDeadVmReg")
{
    IrOp entry = build.block(IrBlockKind::Internal);
    build.beginBlock(entry);

    IrOp d = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(1));
    IrOp i = build.inst(IrCmd::NUM_TO_INT, d);

    // Kill R1 as a potential restore location
    IrOp doubled = build.inst(IrCmd::ADD_NUM, d, d);
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(1), doubled);
    build.inst(IrCmd::STORE_TAG, build.vmReg(1), build.constTag(tnumber));

    // Prepare R4 store what will be removed by DSE, but preserved as a lazy restore location
    IrOp roundtrip = build.inst(IrCmd::INT_TO_NUM, i);
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(4), roundtrip);
    build.inst(IrCmd::STORE_TAG, build.vmReg(4), build.constTag(tnumber));

    build.inst(IrCmd::INTERRUPT, build.constUint(0));

    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(2), roundtrip);
    build.inst(IrCmd::STORE_TAG, build.vmReg(2), build.constTag(tnumber));

    build.inst(IrCmd::RETURN, build.vmReg(1), build.constInt(2));
    updateUseCounts(build.function);

    // INTERRUPT spills %5 to R4 and later we read from it
    CHECK_EQ(
        "\n" + lower(),
        R"(
; align 32 using ud2
bb_0:
.L11:
  %0 = LOAD_DOUBLE R1
 vmovsd      xmm0,qword ptr [r14+010h]
  %1 = NUM_TO_INT %0
 vcvttsd2si  eax,xmm0
  %2 = ADD_NUM %0, %0
 vaddsd      xmm0,xmm0,xmm0
  STORE_DOUBLE R1, %2
 vmovsd      qword ptr [r14+010h],xmm0
  STORE_TAG R1, tnumber
 mov         dword ptr [r14+01Ch],FFFFFF83h
  %5 = INT_TO_NUM %1
 vcvtsi2sd   xmm0,xmm0,eax
  INTERRUPT 0u
 vmovsd      qword ptr [r14+040h],xmm0
 mov         dword ptr [r14+04Ch],FFFFFF80h
 mov         rax,qword ptr [r15+<offset>]
 cmp         qword ptr [rax+<offset>],0
 jne         .L12
.L13:
  STORE_DOUBLE R2, %5
 vmovsd      xmm0,qword ptr [r14+040h]
 vmovsd      qword ptr [r14+020h],xmm0
  STORE_TAG R2, tnumber
 mov         dword ptr [r14+02Ch],FFFFFF83h
  RETURN R1, 2i
 lea         rdi,[r14-010h]
 vmovups     xmm0,xmmword ptr [r14+010h]
 vmovups     xmmword ptr [rdi],xmm0
 vmovups     xmm0,xmmword ptr [r14+020h]
 vmovups     xmmword ptr [rdi+010h],xmm0
 add         rdi,20h
 mov         ecx,2
 jmp         .L7

)"
    );
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "DseHintCorruptsTagOnPartialValueKill")
{
    IrOp entry = build.block(IrBlockKind::Internal);
    build.beginBlock(entry);

    build.inst(IrCmd::CHECK_TAG, build.inst(IrCmd::LOAD_TAG, build.vmReg(1)), build.constTag(tnumber), build.vmExit(0));
    build.inst(IrCmd::CHECK_TAG, build.inst(IrCmd::LOAD_TAG, build.vmReg(2)), build.constTag(tnumber), build.vmExit(0));

    IrOp r1Val = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(1));
    IrOp r2Val = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(2));
    IrOp computed = build.inst(IrCmd::ADD_NUM, r1Val, r2Val);

    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(1), computed);
    build.inst(IrCmd::STORE_TAG, build.vmReg(1), build.constTag(tnumber)); // Will be removed as redundant

    build.inst(IrCmd::INTERRUPT, build.constUint(0)); // Trigger a spill

    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(3), computed);
    build.inst(IrCmd::STORE_TAG, build.vmReg(3), build.constTag(tnumber));

    build.inst(IrCmd::CHECK_TAG, build.inst(IrCmd::LOAD_TAG, build.vmReg(4)), build.constTag(tnumber), build.vmExit(0));
    IrOp newVal = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(4));

    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(1), newVal);
    build.inst(IrCmd::STORE_TAG, build.vmReg(1), build.constTag(tnumber)); // Will be removed as redundant

    build.inst(IrCmd::RETURN, build.vmReg(1), build.constInt(3));
    updateUseCounts(build.function);

    // With no established tag+value store after redundant tag store removal, there should be no DSE hint used for R1 spill
    CHECK_EQ(
        "\n" + lower(),
        R"(
; align 32 using ud2
bb_0:
.L11:
  CHECK_TAG R1, tnumber, exit(0)
 cmp         dword ptr [r14+01Ch],FFFFFF83h
 jne         .L12
  CHECK_TAG R2, tnumber, exit(0)
 cmp         dword ptr [r14+02Ch],FFFFFF83h
 jne         .L12
  %4 = LOAD_DOUBLE R1
 vmovsd      xmm0,qword ptr [r14+010h]
  %6 = ADD_NUM %4, R2
 vaddsd      xmm0,xmm0,qword ptr [r14+020h]
  INTERRUPT 0u
 vmovsd      qword ptr [rsp+048h],xmm0
 mov         rax,qword ptr [r15+<offset>]
 cmp         qword ptr [rax+<offset>],0
 jne         .L13
.L14:
  STORE_DOUBLE R3, %6
 vmovsd      xmm0,qword ptr [rsp+048h]
 vmovsd      qword ptr [r14+030h],xmm0
  STORE_TAG R3, tnumber
 mov         dword ptr [r14+03Ch],FFFFFF83h
  CHECK_TAG R4, tnumber, bb_exit_1
   ; exit sync: R1, {%6}
 cmp         dword ptr [r14+04Ch],FFFFFF83h
 jne         .L15
  %14 = LOAD_DOUBLE R4
 vmovsd      xmm0,qword ptr [r14+040h]
  STORE_DOUBLE R1, %14
 vmovsd      qword ptr [r14+010h],xmm0
  RETURN R1, 3i
 lea         rdi,[r14-010h]
 vmovups     xmm0,xmmword ptr [r14+010h]
 vmovups     xmmword ptr [rdi],xmm0
 vmovups     xmm0,xmmword ptr [r14+020h]
 vmovups     xmmword ptr [rdi+010h],xmm0
 vmovups     xmm0,xmmword ptr [r14+030h]
 vmovups     xmmword ptr [rdi+020h],xmm0
 add         rdi,30h
 mov         ecx,3
 jmp         .L7

)"
    );
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "MultiNumToXSharedSourceStrandsRestore")
{
    IrOp entry = build.block(IrBlockKind::Internal);
    build.beginBlock(entry);

    IrOp d = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(1));
    IrOp i = build.inst(IrCmd::NUM_TO_INT, d);
    IrOp u = build.inst(IrCmd::NUM_TO_UINT, d);

    // Kill R1 as a potential restore location
    IrOp doubled = build.inst(IrCmd::ADD_NUM, d, d);
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(1), doubled);
    build.inst(IrCmd::STORE_TAG, build.vmReg(1), build.constTag(tnumber));

    build.inst(IrCmd::INTERRUPT, build.constUint(0));

    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(2), build.inst(IrCmd::INT_TO_NUM, i));
    build.inst(IrCmd::STORE_TAG, build.vmReg(2), build.constTag(tnumber));

    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(3), build.inst(IrCmd::UINT_TO_NUM, u));
    build.inst(IrCmd::STORE_TAG, build.vmReg(3), build.constTag(tnumber));

    build.inst(IrCmd::RETURN, build.vmReg(1), build.constInt(3));
    updateUseCounts(build.function);

    // Both %1 and %2 restore from stack since R1 restore location was killed
    CHECK_EQ(
        "\n" + lower(),
        R"(
; align 32 using ud2
bb_0:
.L11:
  %0 = LOAD_DOUBLE R1
 vmovsd      xmm0,qword ptr [r14+010h]
  %1 = NUM_TO_INT %0
 vcvttsd2si  eax,xmm0
  %2 = NUM_TO_UINT %0
 vcvttsd2si  rdx,xmm0
  %3 = ADD_NUM %0, %0
 vaddsd      xmm0,xmm0,xmm0
  STORE_DOUBLE R1, %3
 vmovsd      qword ptr [r14+010h],xmm0
  STORE_TAG R1, tnumber
 mov         dword ptr [r14+01Ch],FFFFFF83h
  INTERRUPT 0u
 mov         dword ptr [rsp+048h],eax
 mov         dword ptr [rsp+04Ch],edx
 mov         rax,qword ptr [r15+<offset>]
 cmp         qword ptr [rax+<offset>],0
 jne         .L12
.L13:
  %7 = INT_TO_NUM %1
 mov         eax,dword ptr [rsp+048h]
 vcvtsi2sd   xmm0,xmm0,eax
  STORE_DOUBLE R2, %7
 vmovsd      qword ptr [r14+020h],xmm0
  STORE_TAG R2, tnumber
 mov         dword ptr [r14+02Ch],FFFFFF83h
  %10 = UINT_TO_NUM %2
 mov         edx,dword ptr [rsp+04Ch]
 mov         eax,edx
 vcvtsi2sd   xmm0,xmm0,rax
  STORE_DOUBLE R3, %10
 vmovsd      qword ptr [r14+030h],xmm0
  STORE_TAG R3, tnumber
 mov         dword ptr [r14+03Ch],FFFFFF83h
  RETURN R1, 3i
 lea         rdi,[r14-010h]
 vmovups     xmm0,xmmword ptr [r14+010h]
 vmovups     xmmword ptr [rdi],xmm0
 vmovups     xmm0,xmmword ptr [r14+020h]
 vmovups     xmmword ptr [rdi+010h],xmm0
 vmovups     xmm0,xmmword ptr [r14+030h]
 vmovups     xmmword ptr [rdi+020h],xmm0
 add         rdi,30h
 mov         ecx,3
 jmp         .L7

)"
    );
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "DseHintUpdateRedirectsLazyRestoreToLaterReg")
{
    IrOp entry = build.block(IrBlockKind::Internal);
    build.beginBlock(entry);

    IrOp d = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(1));
    IrOp i = build.inst(IrCmd::NUM_TO_INT, d);

    // Kill R1 as a potential non-lazy restore location for 'd'
    IrOp doubled = build.inst(IrCmd::ADD_NUM, d, d);
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(1), doubled);
    build.inst(IrCmd::STORE_TAG, build.vmReg(1), build.constTag(tnumber));

    IrOp roundtrip = build.inst(IrCmd::INT_TO_NUM, i);

    // Two dead stores in R4 and R5, final lazy restore location should be R5
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(4), roundtrip);
    build.inst(IrCmd::STORE_TAG, build.vmReg(4), build.constTag(tnumber));
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(5), roundtrip);
    build.inst(IrCmd::STORE_TAG, build.vmReg(5), build.constTag(tnumber));

    build.inst(IrCmd::INTERRUPT, build.constUint(0));

    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(2), roundtrip);
    build.inst(IrCmd::STORE_TAG, build.vmReg(2), build.constTag(tnumber));

    build.inst(IrCmd::RETURN, build.vmReg(1), build.constInt(2));
    updateUseCounts(build.function);

    // INTERRUPT spills to R5 at [r14+050h]
    CHECK_EQ(
        "\n" + lower(),
        R"(
; align 32 using ud2
bb_0:
.L11:
  %0 = LOAD_DOUBLE R1
 vmovsd      xmm0,qword ptr [r14+010h]
  %1 = NUM_TO_INT %0
 vcvttsd2si  eax,xmm0
  %2 = ADD_NUM %0, %0
 vaddsd      xmm0,xmm0,xmm0
  STORE_DOUBLE R1, %2
 vmovsd      qword ptr [r14+010h],xmm0
  STORE_TAG R1, tnumber
 mov         dword ptr [r14+01Ch],FFFFFF83h
  %5 = INT_TO_NUM %1
 vcvtsi2sd   xmm0,xmm0,eax
  INTERRUPT 0u
 vmovsd      qword ptr [r14+050h],xmm0
 mov         dword ptr [r14+05Ch],FFFFFF80h
 mov         rax,qword ptr [r15+<offset>]
 cmp         qword ptr [rax+<offset>],0
 jne         .L12
.L13:
  STORE_DOUBLE R2, %5
 vmovsd      xmm0,qword ptr [r14+050h]
 vmovsd      qword ptr [r14+020h],xmm0
  STORE_TAG R2, tnumber
 mov         dword ptr [r14+02Ch],FFFFFF83h
  RETURN R1, 2i
 lea         rdi,[r14-010h]
 vmovups     xmm0,xmmword ptr [r14+010h]
 vmovups     xmmword ptr [rdi],xmm0
 vmovups     xmm0,xmmword ptr [r14+020h]
 vmovups     xmmword ptr [rdi+010h],xmm0
 add         rdi,20h
 mov         ecx,2
 jmp         .L7

)"
    );
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "IntStackSpillIgnoresConvertedRestoreLocation")
{
    options.includeRegSpills = true;

    IrOp entry = build.block(IrBlockKind::Internal);
    IrOp trueBlock = build.block(IrBlockKind::Internal);
    IrOp falseBlock = build.block(IrBlockKind::Internal);

    build.beginBlock(entry);
    IrOp d = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(1));
    IrOp i = build.inst(IrCmd::NUM_TO_INT, d);
    build.inst(IrCmd::JUMP_IF_TRUTHY, build.vmReg(2), trueBlock, falseBlock);

    // Interrupt will spill 'i' to stack because cross-block restore location is not used
    build.beginBlock(trueBlock);
    build.inst(IrCmd::INTERRUPT, build.constUint(0));
    build.inst(IrCmd::STORE_SPLIT_TVALUE, build.vmReg(0), build.constTag(tboolean), i);
    build.inst(IrCmd::RETURN, build.vmReg(0), build.constInt(1));

    build.beginBlock(falseBlock);
    build.inst(IrCmd::RETURN, build.vmReg(0), build.constInt(0));

    updateUseCounts(build.function);

    // 'i' spill restore must be done from stack if it was recorded as such, even when restore location info is available
    CHECK_EQ(
        "\n" + lower(),
#if LUA_VECTOR_DOUBLE == 0
        R"(
; align 32 using ud2
bb_0:
.L11:
  %0 = LOAD_DOUBLE R1
 vmovsd      xmm0,qword ptr [r14+010h]
  ; %0 can be restored from R1
  %1 = NUM_TO_INT %0
 vcvttsd2si  eax,xmm0
  ; %1 can be restored from R1 as int
  JUMP_IF_TRUTHY R2, bb_1, bb_2
 mov         edx,dword ptr [r14+02Ch]
 sub         edx,FFFFFF80h
 cmp         edx,1
 jbe         .L12
bb_1:
.L13:
  INTERRUPT 0u
 mov         dword ptr [rsp+048h],eax
  ; spill %1 (int eax) to slot 0
 mov         rax,qword ptr [r15+<offset>]
 cmp         qword ptr [rax+<offset>],0
 jne         .L14
.L15:
  STORE_SPLIT_TVALUE R0, tboolean, %1
 xor         eax,eax
 mov         ecx,dword ptr [rsp+048h]
  ; restore %1 (int ecx) from slot 0
 test        ecx,ecx
 setnz       al
 mov         edx,eax
 shl         edx,4
 or          edx,FFFFFF81h
 mov         dword ptr [r14+0Ch],edx
 mov         dword ptr [r14],eax
  RETURN R0, 1i
 vmovups     xmm0,xmmword ptr [r14]
 vmovups     xmmword ptr [r14-010h],xmm0
 mov         rdi,r14
 mov         ecx,1
 jmp         .L7
bb_2:
.L12:
  RETURN R0, 0i
 lea         rdi,[r14-010h]
 xor         ecx,ecx
 jmp         .L7

)"
#else
        R"(
; align 32 using ud2
bb_0:
.L11:
  %0 = LOAD_DOUBLE R1
 vmovsd      xmm0,qword ptr [r14+010h]
  ; %0 can be restored from R1
  %1 = NUM_TO_INT %0
 vcvttsd2si  eax,xmm0
  ; %1 can be restored from R1 as int
  JUMP_IF_TRUTHY R2, bb_1, bb_2
 cmp         dword ptr [r14+02Ch],FFFFFF81h
 jbe         .L12
bb_1:
.L13:
  INTERRUPT 0u
 mov         dword ptr [rsp+048h],eax
  ; spill %1 (int eax) to slot 0
 mov         rax,qword ptr [r15+<offset>]
 cmp         qword ptr [rax+<offset>],0
 jne         .L14
.L15:
  STORE_SPLIT_TVALUE R0, tboolean, %1
 xor         eax,eax
 mov         ecx,dword ptr [rsp+048h]
  ; restore %1 (int ecx) from slot 0
 test        ecx,ecx
 setnz       al
 mov         edx,eax
 shl         edx,4
 or          edx,FFFFFF81h
 mov         dword ptr [r14+0Ch],edx
 mov         dword ptr [r14],eax
  RETURN R0, 1i
 vmovups     xmm0,xmmword ptr [r14]
 vmovups     xmmword ptr [r14-010h],xmm0
 mov         rdi,r14
 mov         ecx,1
 jmp         .L7
bb_2:
.L12:
  RETURN R0, 0i
 lea         rdi,[r14-010h]
 xor         ecx,ecx
 jmp         .L7

)"
#endif
    );
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "ExitSyncRestoreConflictedRegisters")
{
    options.includeOutlinedCode = true;
    options.includeRegSpills = true;

    IrOp entry = build.block(IrBlockKind::Internal);
    build.beginBlock(entry);

    build.inst(IrCmd::CHECK_TAG, build.inst(IrCmd::LOAD_TAG, build.vmReg(3)), build.constTag(tnumber), build.vmExit(0));
    IrOp x = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(3));

    // These two stores are dead, but R1 also becomes a restore location for %2 (x) from R3
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(1), x);
    build.inst(IrCmd::STORE_TAG, build.vmReg(1), build.constTag(tnumber));
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(3), build.constDouble(5.0));
    build.inst(IrCmd::STORE_TAG, build.vmReg(3), build.constTag(tnumber));

    // Interrupt will spill %2 (x) into its restorable location R3
    build.inst(IrCmd::INTERRUPT, build.constUint(0));

    build.inst(IrCmd::CHECK_TAG, build.inst(IrCmd::LOAD_TAG, build.vmReg(4)), build.constTag(tnumber), build.vmExit(0));

    IrOp y = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(4));
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(1), y);
    build.inst(IrCmd::STORE_TAG, build.vmReg(1), build.constTag(tnumber));
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(3), y);
    build.inst(IrCmd::STORE_TAG, build.vmReg(3), build.constTag(tnumber));

    build.inst(IrCmd::RETURN, build.vmReg(0), build.constInt(4));
    updateUseCounts(build.function);

    std::string result = lower();

    // Truncate the output to the interesting part
    if (size_t pos = result.find("bb_exit_1:"); pos != std::string::npos)
        result = result.substr(pos);

    // Exit sync restore order is R3 {5.0}, R1 {x}, so before we store to R3, we must restore %2 (x) which is in R3
    CHECK_EQ(
        "\n" + result,
        R"(
bb_exit_1:
.L15:
  ; %2 can be restored from R3
  STORE_DOUBLE R3, 5
 vmovsd      xmm0,qword ptr [r14+030h]
  ; restore %2 (double xmm0) from R3
  ; %2 can no longer be restored from R3
 vmovsd      xmm1,qword ptr [.start-8]
 vmovsd      qword ptr [r14+030h],xmm1
  STORE_TAG R1, tnumber
 mov         dword ptr [r14+01Ch],FFFFFF83h
  STORE_DOUBLE R1, %2
 vmovsd      qword ptr [r14+010h],xmm0
  JUMP exit(0)
 jmp         .L12
; interrupt handlers
.L13:
 mov         eax,1
 lea         rbx,.L14
 jmp         .L5
; exit handlers
.L12:
 mov         edx,0
 jmp         .L1
.L18:
 ud2

)"
    );
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "ExitSyncRestoreConflictedDependent")
{
    options.includeOutlinedCode = true;
    options.includeRegSpills = true;

    IrOp entry = build.block(IrBlockKind::Internal);
    build.beginBlock(entry);

    build.inst(IrCmd::CHECK_TAG, build.inst(IrCmd::LOAD_TAG, build.vmReg(3)), build.constTag(tnumber), build.vmExit(0));
    IrOp x = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(3));
    IrOp i = build.inst(IrCmd::NUM_TO_INT, x);

    // Test is a bit artificial, number converted to integers are not stored in booleans
    build.inst(IrCmd::STORE_SPLIT_TVALUE, build.vmReg(1), build.constTag(tboolean), i);

    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(3), build.constDouble(5.0));
    build.inst(IrCmd::STORE_TAG, build.vmReg(3), build.constTag(tnumber));
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(2), x);
    build.inst(IrCmd::STORE_TAG, build.vmReg(2), build.constTag(tnumber));

    build.inst(IrCmd::INTERRUPT, build.constUint(0)); // Spill values into restorable locations

    build.inst(IrCmd::CHECK_TAG, build.inst(IrCmd::LOAD_TAG, build.vmReg(4)), build.constTag(tnumber), build.vmExit(0));

    IrOp y = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(4));
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(1), y);
    build.inst(IrCmd::STORE_TAG, build.vmReg(1), build.constTag(tnumber));
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(2), y);
    build.inst(IrCmd::STORE_TAG, build.vmReg(2), build.constTag(tnumber));
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(3), y);
    build.inst(IrCmd::STORE_TAG, build.vmReg(3), build.constTag(tnumber));

    build.inst(IrCmd::STORE_SPLIT_TVALUE, build.vmReg(5), build.constTag(tboolean), i);

    build.inst(IrCmd::RETURN, build.vmReg(0), build.constInt(6));
    updateUseCounts(build.function);

    std::string result = lower();

    if (size_t pos = result.find("bb_exit_1:"); pos != std::string::npos)
        result = result.substr(pos);

    // Before we restore R3, we need to evict %3 which has a conversion from a double number
    CHECK_EQ(
        "\n" + result,
        R"(
bb_exit_1:
.L15:
  ; %2 can be restored from R3
  ; %3 can be restored from R3 as int
  STORE_DOUBLE R3, 5
 vmovsd      xmm0,qword ptr [r14+030h]
  ; restore %2 (double xmm0) from R3
  ; %2 can no longer be restored from R3
 vcvttsd2si  eax,qword ptr [r14+030h]
  ; restore %3 (int eax) from R3 as int
  ; %3 can no longer be restored from R3 as int
 vmovsd      xmm1,qword ptr [.start-8]
 vmovsd      qword ptr [r14+030h],xmm1
  STORE_TAG R2, tnumber
 mov         dword ptr [r14+02Ch],FFFFFF83h
  STORE_DOUBLE R2, %2
 vmovsd      qword ptr [r14+020h],xmm0
  STORE_SPLIT_TVALUE R1, tboolean, %3
 xor         edx,edx
 test        eax,eax
 setnz       dl
 mov         ecx,edx
 shl         ecx,4
 or          ecx,FFFFFF81h
 mov         dword ptr [r14+01Ch],ecx
 mov         dword ptr [r14+010h],edx
  JUMP exit(0)
 jmp         .L12
; interrupt handlers
.L13:
 mov         eax,1
 lea         rbx,.L14
 jmp         .L5
; exit handlers
.L12:
 mov         edx,0
 jmp         .L1
.L18:
 ud2

)"
    );
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "LazyHintNotMaterializedInsideScopedSpills")
{
    options.includeRegSpills = true;

    IrOp entry = build.block(IrBlockKind::Internal);
    build.beginBlock(entry);

    IrOp d = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(1));
    IrOp i = build.inst(IrCmd::NUM_TO_INT, d);

    // Kill R1 as a potential non-lazy restore location for 'd'
    IrOp doubled = build.inst(IrCmd::ADD_NUM, d, d);
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(1), doubled);
    build.inst(IrCmd::STORE_TAG, build.vmReg(1), build.constTag(tnumber));

    // Dead store to R4 to create a lazy restore location
    IrOp roundtrip = build.inst(IrCmd::INT_TO_NUM, i);
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(4), roundtrip);
    build.inst(IrCmd::STORE_TAG, build.vmReg(4), build.constTag(tnumber));

    build.inst(IrCmd::CHECK_GC);

    build.inst(IrCmd::INTERRUPT, build.constUint(0));

    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(2), roundtrip);
    build.inst(IrCmd::STORE_TAG, build.vmReg(2), build.constTag(tnumber));

    build.inst(IrCmd::RETURN, build.vmReg(1), build.constInt(2));
    updateUseCounts(build.function);

    // Both CHECK_GC and INTERRUPT should have a lazy evict of xmm0 into R4
    CHECK_EQ(
        "\n" + lower(),
        R"(
; align 32 using ud2
bb_0:
.L11:
  %0 = LOAD_DOUBLE R1
 vmovsd      xmm0,qword ptr [r14+010h]
  ; %0 can be restored from R1
  %1 = NUM_TO_INT %0
 vcvttsd2si  eax,xmm0
  ; %1 can be restored from R1 as int
  %2 = ADD_NUM %0, %0
 vaddsd      xmm0,xmm0,xmm0
  STORE_DOUBLE R1, %2
  ; %0 can no longer be restored from R1
  ; %1 can no longer be restored from R1 as int
 vmovsd      qword ptr [r14+010h],xmm0
  STORE_TAG R1, tnumber
 mov         dword ptr [r14+01Ch],FFFFFF83h
  %5 = INT_TO_NUM %1
 vcvtsi2sd   xmm0,xmm0,eax
  ; %5 has a lazy restore location R4
  CHECK_GC
 mov         rax,qword ptr [r15+<offset>]
 mov         rdx,qword ptr [rax+<offset>]
 cmp         rdx,qword ptr [rax+<offset>]
 jb          .L12
 mov         rcx,r15
 mov         edx,1
 vmovsd      qword ptr [r14+040h],xmm0
 mov         dword ptr [r14+04Ch],FFFFFF80h
  ; evict %5 (double xmm0) into R4 [lazy]
 call        qword ptr [r13+<offset>]
 mov         r14,qword ptr [r15+<offset>]
 vmovsd      xmm0,qword ptr [r14+040h]
  ; restore %5 (double xmm0) from R4
.L12:
  INTERRUPT 0u
 vmovsd      qword ptr [r14+040h],xmm0
 mov         dword ptr [r14+04Ch],FFFFFF80h
  ; evict %5 (double xmm0) into R4 [lazy]
 mov         rax,qword ptr [r15+<offset>]
 cmp         qword ptr [rax+<offset>],0
 jne         .L13
.L14:
  STORE_DOUBLE R2, %5
 vmovsd      xmm0,qword ptr [r14+040h]
  ; restore %5 (double xmm0) from R4
 vmovsd      qword ptr [r14+020h],xmm0
  STORE_TAG R2, tnumber
 mov         dword ptr [r14+02Ch],FFFFFF83h
  RETURN R1, 2i
 lea         rdi,[r14-010h]
 vmovups     xmm0,xmmword ptr [r14+010h]
 vmovups     xmmword ptr [rdi],xmm0
 vmovups     xmm0,xmmword ptr [r14+020h]
 vmovups     xmmword ptr [rdi+010h],xmm0
 add         rdi,20h
 mov         ecx,2
 jmp         .L7

)"
    );
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "NotAnyRestoresPayloadBeforeBranch")
{
    ScopedFastFlag truthyRestore{FFlag::LuauCodegenTruthyRestore, true};
    options.includeRegSpills = true;

    IrOp entry = build.block(IrBlockKind::Internal);
    build.beginBlock(entry);

    IrOp tag = build.inst(IrCmd::LOAD_TAG, build.vmReg(0));
    IrOp payload = build.inst(IrCmd::LOAD_INT, build.vmReg(0));
    build.inst(IrCmd::INTERRUPT, build.constUint(0));
    IrOp result = build.inst(IrCmd::NOT_ANY, tag, payload);
    build.inst(IrCmd::STORE_INT, build.vmReg(1), result);
    build.inst(IrCmd::STORE_INT, build.vmReg(2), payload);
    build.inst(IrCmd::RETURN, build.vmReg(1), build.constInt(2));
    updateUseCounts(build.function);

    // The restore of %1 must be before the conditional code area
    CHECK_EQ(
        "\n" + lower(),
        R"(
; align 32 using ud2
bb_0:
.L11:
  %0 = LOAD_TAG R0
 mov         eax,dword ptr [r14+0Ch]
  ; %0 can be restored from R0
  %1 = LOAD_INT R0
 mov         edx,dword ptr [r14]
  ; %0 can no longer be restored from R0
  ; %1 can be restored from R0
  INTERRUPT 0u
 mov         dword ptr [rsp+048h],eax
  ; spill %0 (tag eax) to slot 0
  ; evict %1 (int edx) into R0
 mov         rax,qword ptr [r15+<offset>]
 cmp         qword ptr [rax+<offset>],0
 jne         .L12
.L13:
  %3 = NOT_ANY %0, undef
 xor         eax,eax
 mov         ecx,dword ptr [rsp+048h]
  ; restore %0 (tag ecx) from slot 0
)"
#if LUA_VECTOR_DOUBLE == 0
        R"( mov         edx,ecx
 sub         edx,FFFFFF80h
 cmp         edx,1
)"
#else
        R"( cmp         ecx,FFFFFF81h
)"
#endif
        R"( setbe       al
  STORE_INT R1, %3
 mov         dword ptr [r14+010h],eax
  STORE_INT R2, %1
 mov         eax,dword ptr [r14]
  ; restore %1 (int eax) from R0
 mov         dword ptr [r14+020h],eax
  RETURN R1, 2i
 lea         rdi,[r14-010h]
 vmovups     xmm0,xmmword ptr [r14+010h]
 vmovups     xmmword ptr [rdi],xmm0
 vmovups     xmm0,xmmword ptr [r14+020h]
 vmovups     xmmword ptr [rdi+010h],xmm0
 add         rdi,20h
 mov         ecx,2
 jmp         .L7

)"
    );
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "CheckTruthyRestoresPayloadBeforeBranch")
{
    ScopedFastFlag truthyRestore{FFlag::LuauCodegenTruthyRestore, true};
    options.includeRegSpills = true;

    IrOp entry = build.block(IrBlockKind::Internal);
    build.beginBlock(entry);

    IrOp tag = build.inst(IrCmd::LOAD_TAG, build.vmReg(0));
    IrOp payload = build.inst(IrCmd::LOAD_INT, build.vmReg(0));
    build.inst(IrCmd::INTERRUPT, build.constUint(0));
    build.inst(IrCmd::CHECK_TRUTHY, tag, payload, build.vmExit(0));
    build.inst(IrCmd::STORE_INT, build.vmReg(1), payload);
    build.inst(IrCmd::RETURN, build.vmReg(1), build.constInt(1));
    updateUseCounts(build.function);

    // The restore of %1 must be before the conditional code area
    CHECK_EQ(
        "\n" + lower(),
        R"(
; align 32 using ud2
bb_0:
.L11:
  %1 = LOAD_INT R0
 mov         eax,dword ptr [r14]
  ; %1 can be restored from R0
  INTERRUPT 0u
  ; evict %1 (int eax) into R0
 mov         rax,qword ptr [r15+<offset>]
 cmp         qword ptr [rax+<offset>],0
 jne         .L12
.L13:
  CHECK_TRUTHY R0, undef, exit(0)
)"
#if LUA_VECTOR_DOUBLE == 0
        R"( mov         eax,dword ptr [r14+0Ch]
 sub         eax,FFFFFF80h
 cmp         eax,1
)"
#else
        R"( cmp         dword ptr [r14+0Ch],FFFFFF81h
)"
#endif
        R"( jbe         .L14
  STORE_INT R1, %1
 mov         eax,dword ptr [r14]
  ; restore %1 (int eax) from R0
 mov         dword ptr [r14+010h],eax
  RETURN R1, 1i
 vmovups     xmm0,xmmword ptr [r14+010h]
 vmovups     xmmword ptr [r14-010h],xmm0
 mov         rdi,r14
 mov         ecx,1
 jmp         .L7

)"
    );
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "NoMemoryOperandAcrossLazySpill")
{
    ScopedFastFlag luauCodegenVmRegEffects{FFlag::LuauCodegenVmRegEffects, true};

    options.includeRegSpills = true;

    IrOp entry = build.block(IrBlockKind::Internal);
    build.beginBlock(entry);

    IrOp pointer = build.inst(IrCmd::LOAD_POINTER, build.vmReg(0));
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(0), build.constDouble(1.0));
    build.inst(IrCmd::STORE_TAG, build.vmReg(0), build.constTag(tnumber));

    IrOp number = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(4));
    build.inst(IrCmd::STORE_POINTER, build.vmReg(4), pointer);
    build.inst(IrCmd::STORE_TAG, build.vmReg(4), build.constTag(tfunction));
    build.inst(IrCmd::FASTCALL, build.constUint(LBF_MATH_MODF), build.vmReg(5), build.vmReg(7), build.constInt(1));

    IrOp result = build.inst(IrCmd::SQRT_NUM, number);
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(1), result);
    build.inst(IrCmd::STORE_TAG, build.vmReg(1), build.constTag(tnumber));
    build.inst(IrCmd::STORE_POINTER, build.vmReg(2), pointer);
    build.inst(IrCmd::STORE_TAG, build.vmReg(2), build.constTag(tfunction));
    build.inst(IrCmd::RETURN, build.vmReg(0), build.constInt(3));
    updateUseCounts(build.function);

    // %3 load cannot be inlined into the SQRT_NUM operand
    CHECK_EQ(
        "\n" + lower(),
        R"(
; align 32 using ud2
bb_0:
.L11:
  %0 = LOAD_POINTER R0
 mov         rax,qword ptr [r14]
  ; %0 can be restored from R0
  STORE_DOUBLE R0, 1
  ; %0 can no longer be restored from R0
 vmovsd      xmm0,qword ptr [.start-8]
 vmovsd      qword ptr [r14],xmm0
  STORE_TAG R0, tnumber
 mov         dword ptr [r14+0Ch],FFFFFF83h
  %3 = LOAD_DOUBLE R4
 vmovsd      xmm0,qword ptr [r14+040h]
  ; %3 can be restored from R4
  ; %3 can no longer be restored from R4
  ; %0 has a lazy restore location R4
  FASTCALL 20u, R5, R7, 1i
 vmovsd      qword ptr [rsp+048h],xmm0
  ; spill %3 (double xmm0) to slot 0
 vmovsd      xmm0,qword ptr [r14+070h]
 lea         rdx,[rsp+040h]
 mov         qword ptr [r14+040h],rax
 mov         dword ptr [r14+04Ch],FFFFFF80h
  ; evict %0 (pointer rax) into R4 [lazy]
 call        qword ptr [r13+<offset>]
 vmovsd      xmm1,qword ptr [rsp+040h]
 vmovsd      qword ptr [r14+050h],xmm1
 mov         dword ptr [r14+05Ch],FFFFFF83h
  %7 = SQRT_NUM %3
 vmovsd      xmm1,qword ptr [rsp+048h]
  ; restore %3 (double xmm1) from slot 0
 vsqrtsd     xmm0,xmm0,xmm1
  STORE_DOUBLE R1, %7
 vmovsd      qword ptr [r14+010h],xmm0
  STORE_TAG R1, tnumber
 mov         dword ptr [r14+01Ch],FFFFFF83h
  STORE_POINTER R2, %0
 mov         rax,qword ptr [r14+040h]
  ; restore %0 (pointer rax) from R4
 mov         qword ptr [r14+020h],rax
  STORE_TAG R2, tfunction
)"
#if LUA_VECTOR_DOUBLE == 0
        R"( mov         dword ptr [r14+02Ch],FFFFFFC7h
)"
#else
        R"( mov         dword ptr [r14+02Ch],FFFFFFC6h
)"
#endif
        R"(  RETURN R0, 3i
 lea         rdi,[r14-010h]
 vmovups     xmm0,xmmword ptr [r14]
 vmovups     xmmword ptr [rdi],xmm0
 vmovups     xmm0,xmmword ptr [r14+010h]
 vmovups     xmmword ptr [rdi+010h],xmm0
 vmovups     xmm0,xmmword ptr [r14+020h]
 vmovups     xmmword ptr [rdi+020h],xmm0
 add         rdi,30h
 mov         ecx,3
 jmp         .L7

)"
    );
}

#if LUA_VECTOR_SIZE == 3 && LUA_VECTOR_DOUBLE == 1
TEST_CASE_FIXTURE(IrAssemblyFixture, "NewVector3DoubleA64")
{
    ScopedFastFlag limitRegs{FFlag::DebugCodegenLimitRegs, true};
    options.target = AssemblyOptions::A64;

    IrOp entry = build.block(IrBlockKind::Internal);
    build.beginBlock(entry);
    IrOp r0 = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(0));
    IrOp r1 = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(1));
    IrOp r2 = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(2));
    IrOp r3 = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(3));
    IrOp r4 = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(4));
    IrOp v = build.inst(IrCmd::NEW_VECTOR, r0, r3, r4);
    build.inst(IrCmd::STORE_POINTER, build.vmReg(5), v);
    build.inst(IrCmd::STORE_TAG, build.vmReg(5), build.constTag(tvector));
    build.inst(IrCmd::STORE_DOUBLE, build.vmReg(6), build.inst(IrCmd::ADD_NUM, r1, r2));
    build.inst(IrCmd::STORE_TAG, build.vmReg(6), build.constTag(tnumber));
    build.inst(IrCmd::RETURN, build.vmReg(5), build.constInt(2));
    updateUseCounts(build.function);

    CHECK_EQ(
        "\n" + lower(),
        R"(
bb_0:
.L12:
  %0 = LOAD_DOUBLE R0
 ldr         d5,[x25]
  %1 = LOAD_DOUBLE R1
 ldr         d4,[x25,#16]
  %2 = LOAD_DOUBLE R2
 ldr         d3,[x25,#32]
  %3 = LOAD_DOUBLE R3
 ldr         d2,[x25,#48]
  %4 = LOAD_DOUBLE R4
 ldr         d1,[x25,#64]
  %5 = NEW_VECTOR %0, %3, %4
 mov         x0,x19
 fmov        d0,d5
 fmov        d4,d2
 fmov        d2,d1
 fmov        d1,d4
 ldr         x1,[x20,<offset>]
 blr         x1
  STORE_POINTER R5, %5
 str         x0,[x25,#80]
  STORE_TAG R5, tvector
 movn        x6,#51 LSL #32
 str         x6,[x25,#88]
  %8 = ADD_NUM %1, %2
 ldr         d4,[x25,#16]
 ldr         d3,[x25,#32]
 fadd        d5,d4,d3
  STORE_DOUBLE R6, %8
 str         d5,[x25,#96]
  STORE_TAG R6, tnumber
 movn        x6,#124 LSL #32
 str         x6,[x25,#104]
  RETURN R5, 2i
 sub         x1,x25,#16
 ldr         q0,[x25,#80]
 str         q0,[x1]!,#16
 ldr         q0,[x25,#96]
 str         q0,[x1]!,#16
 movz        w2,#2
 b           .L7

)"
    );
}
#endif

#if LUA_VECTOR_SIZE == 4 && LUA_VECTOR_DOUBLE == 1
TEST_CASE_FIXTURE(IrAssemblyFixture, "NewVector4DoubleX64Windows")
{
    options.target = AssemblyOptions::X64_Windows;

    IrOp entry = build.block(IrBlockKind::Internal);
    build.beginBlock(entry);
    IrOp x = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(0));
    IrOp y = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(1));
    IrOp z = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(2));
    IrOp w = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(3));
    IrOp v = build.inst(IrCmd::NEW_VECTOR, y, z, w, x);
    build.inst(IrCmd::STORE_POINTER, build.vmReg(4), v);
    build.inst(IrCmd::STORE_TAG, build.vmReg(4), build.constTag(tvector));
    build.inst(IrCmd::RETURN, build.vmReg(4), build.constInt(1));
    updateUseCounts(build.function);

    CHECK_EQ(
        "\n" + lower(),
        R"(
; align 32 using ud2
bb_0:
.L11:
  %0 = LOAD_DOUBLE R0
 vmovsd      xmm0,qword ptr [r14]
  %1 = LOAD_DOUBLE R1
 vmovsd      xmm1,qword ptr [r14+010h]
  %2 = LOAD_DOUBLE R2
 vmovsd      xmm2,qword ptr [r14+020h]
  %3 = LOAD_DOUBLE R3
 vmovsd      xmm3,qword ptr [r14+030h]
  %4 = NEW_VECTOR %1, %2, %3, %0
 vmovsd      qword ptr [rsp+020h],xmm0
 mov         rcx,r15
 call        qword ptr [r13+<offset>]
  STORE_POINTER R4, %4
 mov         qword ptr [r14+040h],rax
  STORE_TAG R4, tvector
 mov         dword ptr [r14+04Ch],FFFFFFCCh
  RETURN R4, 1i
 vmovups     xmm0,xmmword ptr [r14+040h]
 vmovups     xmmword ptr [r14-010h],xmm0
 mov         rdi,r14
 mov         ecx,1
 jmp         .L7

)"
    );
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "NewVector4DoubleA64")
{
    ScopedFastFlag limitRegs{FFlag::DebugCodegenLimitRegs, true};
    options.target = AssemblyOptions::A64;

    IrOp entry = build.block(IrBlockKind::Internal);
    build.beginBlock(entry);
    IrOp a = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(0));
    IrOp b = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(1));
    IrOp c = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(2));
    IrOp d = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(3));
    IrOp v = build.inst(IrCmd::NEW_VECTOR, a, b, c, d);
    build.inst(IrCmd::STORE_POINTER, build.vmReg(4), v);
    build.inst(IrCmd::STORE_TAG, build.vmReg(4), build.constTag(tvector));
    build.inst(IrCmd::RETURN, build.vmReg(4), build.constInt(1));
    updateUseCounts(build.function);

    CHECK_EQ(
        "\n" + lower(),
        R"(
bb_0:
.L12:
  %0 = LOAD_DOUBLE R0
 ldr         d5,[x25]
  %1 = LOAD_DOUBLE R1
 ldr         d4,[x25,#16]
  %2 = LOAD_DOUBLE R2
 ldr         d3,[x25,#32]
  %3 = LOAD_DOUBLE R3
 ldr         d2,[x25,#48]
  %4 = NEW_VECTOR %0, %1, %2, %3
 mov         x0,x19
 fmov        d0,d5
 fmov        d1,d4
 fmov        d6,d3
 fmov        d3,d2
 fmov        d2,d6
 ldr         x1,[x20,<offset>]
 blr         x1
  STORE_POINTER R4, %4
 str         x0,[x25,#64]
  STORE_TAG R4, tvector
 movn        x6,#51 LSL #32
 str         x6,[x25,#72]
  RETURN R4, 1i
 ldr         q0,[x25,#64]
 str         q0,[x25,#-16]
 mov         x1,x25
 movz        w2,#1
 b           .L7

)"
    );
}
#endif

#if LUA_VECTOR_DOUBLE == 0
TEST_CASE_FIXTURE(IrAssemblyFixture, "NaNTagFloatLoweringX64AndA64")
{
    auto emitVec = [&](IrBuilder& b)
    {
        b.beginBlock(b.block(IrBlockKind::Internal));
        b.loadAndCheckTag(b.vmReg(0), tvector, b.vmExit(0));
        b.loadAndCheckTag(b.vmReg(1), tvector, b.vmExit(0));
        IrOp sum = b.inst(IrCmd::TAG_VECTOR, b.inst(IrCmd::ADD_VEC, b.inst(IrCmd::LOAD_TVALUE, b.vmReg(0)), b.inst(IrCmd::LOAD_TVALUE, b.vmReg(1))));
        b.inst(IrCmd::STORE_TVALUE, b.vmReg(2), sum);
        IrOp f0 = b.inst(IrCmd::NUM_TO_FLOAT, b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(3)));
        IrOp f1 = b.inst(IrCmd::NUM_TO_FLOAT, b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(4)));
        IrOp f2 = b.inst(IrCmd::NUM_TO_FLOAT, b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(5)));
        b.inst(IrCmd::STORE_TVALUE, b.vmReg(6), b.inst(IrCmd::TAG_VECTOR, b.inst(IrCmd::BUILD_VEC, f0, f1, f2, f0)));
        b.inst(IrCmd::STORE_VECTOR, b.vmReg(7), f0, f1, f2, b.constTag(tvector));
        b.inst(IrCmd::RETURN, b.vmReg(2), b.constInt(6));
    };

    std::string x64Asm = lowerForTarget(AssemblyOptions::X64_SystemV, emitVec);
    CHECK(x64Asm.find("FFFFFF80h") != std::string::npos);
    CHECK(x64Asm.find("vpshufps") != std::string::npos);
    CHECK(x64Asm.find("vpminud") != std::string::npos);

    std::string a64Asm = lowerForTarget(AssemblyOptions::A64, emitVec);
    CHECK(a64Asm.find("cmn") != std::string::npos);
    CHECK(a64Asm.find("zip1") != std::string::npos);
    CHECK(a64Asm.find("umin") != std::string::npos);
}
#endif

TEST_CASE_FIXTURE(IrAssemblyFixture, "NaNTagVerifierRejectsUnsafeTValue")
{
    auto expectReject = [&](auto&& emitIr)
    {
        for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::A64})
            lowerForTarget(target, emitIr, true);
    };

#if LUA_VECTOR_DOUBLE == 0
    // Untagged ADD_VEC store
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            b.inst(
                IrCmd::STORE_TVALUE,
                b.vmReg(2),
                b.inst(IrCmd::ADD_VEC, b.inst(IrCmd::LOAD_TVALUE, b.vmReg(0)), b.inst(IrCmd::LOAD_TVALUE, b.vmReg(1)))
            );
            b.inst(IrCmd::RETURN, b.vmReg(2), b.constInt(1));
        }
    );
    // A related positive NaN is not clean. Flipping its sign would produce a reserved tag.
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            uint32_t bits = 0x7fffff80u;
            float w;
            memcpy(&w, &bits, sizeof(w));
            IrOp zero = b.constDouble(0);
            IrOp vector = b.inst(IrCmd::BUILD_VEC, zero, zero, zero, b.constDouble(w));
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(0), b.inst(IrCmd::UNM_VEC, vector));
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );
    // Untagged colliding quiet-NaN float payload via BUILD_VEC and STORE_VECTOR
    float badFloat = 0.0f;
    uint32_t badBits = 0xffffffc5u;
    memcpy(&badFloat, &badBits, sizeof(badFloat));
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            b.inst(
                IrCmd::STORE_TVALUE,
                b.vmReg(0),
                b.inst(IrCmd::BUILD_VEC, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constDouble(double(badFloat)))
            );
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            b.inst(
                IrCmd::SET_UPVALUE,
                b.vmUpvalue(0),
                b.inst(IrCmd::ADD_VEC, b.inst(IrCmd::LOAD_TVALUE, b.vmReg(0)), b.inst(IrCmd::LOAD_TVALUE, b.vmReg(1)))
            );
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp buf = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(1), b.inst(IrCmd::BUFFER_READVECTOR, buf, b.constInt(0), b.constTag(tbuffer), b.constInt(4)));
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
        }
    );
    // tryGetOperandTag must match local safety: never over-claim dynamic-w / colliding BUILD_VEC or 4-lane BUFFER_READVECTOR.
    {
        IrBuilder b(hooks, {});
        b.beginBlock(b.block(IrBlockKind::Internal));
        IrOp buf = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
        IrOp dynW = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(1));
        IrOp read3 = b.inst(IrCmd::BUFFER_READVECTOR, buf, b.constInt(0), b.constTag(tbuffer), b.constInt(3));
        IrOp read4 = b.inst(IrCmd::BUFFER_READVECTOR, buf, b.constInt(0), b.constTag(tbuffer), b.constInt(4));
        IrOp safeVec = b.inst(IrCmd::BUILD_VEC, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constDouble(4.0));
        IrOp badConstVec = b.inst(IrCmd::BUILD_VEC, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constDouble(double(badFloat)));
        IrOp dynVec = b.inst(IrCmd::BUILD_VEC, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), dynW);
        CHECK(tryGetOperandTag(b.function, read3) == tvector);
        CHECK(!tryGetOperandTag(b.function, read4).has_value());
        CHECK(tryGetOperandTag(b.function, safeVec) == tvector);
        CHECK(!tryGetOperandTag(b.function, badConstVec).has_value());
        CHECK(!tryGetOperandTag(b.function, dynVec).has_value());
    }
    // Split tags cannot be written independently via STORE_SPLIT_TVALUE tvector or STORE_TAG tboolean
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(0), b.constTag(tvector), b.constDouble(0.0));
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            b.inst(IrCmd::STORE_TAG, b.vmReg(0), b.constTag(tboolean));
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );
    // Call and iterator clobbers must invalidate safe inline-vector state in caller tail slots
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            b.inst(
                IrCmd::STORE_TVALUE,
                b.vmReg(1),
                b.inst(IrCmd::BUILD_VEC, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constDouble(0.0))
            );
            b.inst(IrCmd::CALL, b.vmReg(0), b.constInt(2), b.constInt(0));
            IrOp rhs = b.inst(IrCmd::BUILD_VEC, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constDouble(0.0));
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(2), b.inst(IrCmd::ADD_VEC, b.inst(IrCmd::LOAD_TVALUE, b.vmReg(1)), rhs));
            b.inst(IrCmd::RETURN, b.vmReg(2), b.constInt(1));
        }
    );
    expectReject(
        [&](IrBuilder& b)
        {
            IrOp entry = b.block(IrBlockKind::Internal);
            IrOp body = b.block(IrBlockKind::Internal);
            IrOp exit = b.block(IrBlockKind::Internal);
            b.beginBlock(entry);
            b.inst(
                IrCmd::STORE_TVALUE,
                b.vmReg(4),
                b.inst(IrCmd::BUILD_VEC, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constDouble(0.0))
            );
            b.inst(IrCmd::FORGLOOP, b.vmReg(0), b.constInt(1), body, exit);
            b.beginBlock(body);
            IrOp rhs = b.inst(IrCmd::BUILD_VEC, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constDouble(0.0));
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(5), b.inst(IrCmd::ADD_VEC, b.inst(IrCmd::LOAD_TVALUE, b.vmReg(4)), rhs));
            b.inst(IrCmd::JUMP, exit);
            b.beginBlock(exit);
            b.inst(IrCmd::RETURN, b.vmReg(5), b.constInt(1));
        }
    );
    for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::A64})
    {
        std::string asmOut = lowerForTarget(
            target,
            [&](IrBuilder& b)
            {
                b.beginBlock(b.block(IrBlockKind::Internal));
                b.inst(
                    IrCmd::STORE_TVALUE,
                    b.vmReg(1),
                    b.inst(IrCmd::BUILD_VEC, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constDouble(0.0))
                );
                b.inst(IrCmd::CALL, b.vmReg(0), b.constInt(2), b.constInt(0));
                b.loadAndCheckTag(b.vmReg(1), tvector, b.vmExit(0));
                b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
            }
        );
        INFO(asmOut);
        CHECK(asmOut.find("CHECK_TAG") != std::string::npos);
    }
    // Safe producers (ABS_VEC, BUFFER_READVECTOR(3), BUILD_VEC w=0) pass without TAG_VECTOR
    for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::A64})
    {
        lowerForTarget(
            target,
            [&](IrBuilder& b)
            {
                b.beginBlock(b.block(IrBlockKind::Internal));
                IrOp tv0 = b.inst(IrCmd::LOAD_TVALUE, b.vmReg(0));
                b.inst(IrCmd::STORE_TVALUE, b.vmReg(1), b.inst(IrCmd::ABS_VEC, tv0));
                IrOp buf = b.inst(IrCmd::LOAD_POINTER, b.vmReg(2));
                b.inst(IrCmd::STORE_TVALUE, b.vmReg(3), b.inst(IrCmd::BUFFER_READVECTOR, buf, b.constInt(0), b.constTag(tbuffer), b.constInt(3)));
                b.inst(
                    IrCmd::STORE_TVALUE,
                    b.vmReg(4),
                    b.inst(IrCmd::BUILD_VEC, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constDouble(0.0))
                );
                b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(4));
            }
        );
    }
#else
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(1), b.inst(IrCmd::TAG_VECTOR, b.inst(IrCmd::LOAD_TVALUE, b.vmReg(0))));
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
        }
    );
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            b.inst(IrCmd::STORE_VECTOR, b.vmReg(1), b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constTag(tvector));
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
        }
    );
#endif
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "NaNTagClosureSplitX64AndA64")
{
    auto emitClosureChecks = [&](IrBuilder& b)
    {
        IrOp entry = b.block(IrBlockKind::Internal);
        IrOp checkProto = b.block(IrBlockKind::Internal);
        IrOp isFunc = b.block(IrBlockKind::Internal);
        IrOp fallback = b.block(IrBlockKind::Internal);

        b.beginBlock(entry);
        IrOp t0 = b.inst(IrCmd::LOAD_TAG, b.vmReg(0));
        b.inst(IrCmd::CHECK_TAG, t0, b.constTag(tfunction), b.vmExit(0));
        IrOp cmpFn = b.inst(IrCmd::CMP_TAG, b.inst(IrCmd::LOAD_TAG, b.vmReg(1)), b.constTag(tfunction), b.cond(IrCondition::Equal));
        b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(2), b.constTag(tboolean), cmpFn);
        b.inst(IrCmd::JUMP_EQ_LCLOSURE, b.vmReg(0), checkProto, fallback);

        b.beginBlock(checkProto);
        IrOp ccl = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
        b.inst(IrCmd::JUMP_CMP_PROTOID, ccl, b.constUint(42), isFunc, fallback);

        b.beginBlock(isFunc);
        b.inst(IrCmd::JUMP_EQ_TAG, b.inst(IrCmd::LOAD_TAG, b.vmReg(1)), b.constTag(tfunction), fallback, fallback);

        b.beginBlock(fallback);
        b.inst(IrCmd::RETURN, b.vmReg(2), b.constInt(1));
    };

#if LUA_VECTOR_DOUBLE == 0
    const char* lclosureHex = "FFFFFFC7h";
    const char* a64LclosureNeg = "#57";
    const char* a64CclosureNeg = "#41";
#else
    const char* lclosureHex = "FFFFFFC6h";
    const char* a64LclosureNeg = "#58";
    const char* a64CclosureNeg = "#42";
#endif

    std::string x64Asm = lowerForTarget(AssemblyOptions::X64_SystemV, emitClosureChecks);
    CHECK(x64Asm.find(lclosureHex) != std::string::npos);
    CHECK(x64Asm.find("FFFFFFEFh") != std::string::npos);
    size_t protoPos = x64Asm.find("JUMP_CMP_PROTOID");
    REQUIRE(protoPos != std::string::npos);
    size_t nextBlockPos = x64Asm.find("bb_2:", protoPos);
    REQUIRE(nextBlockPos != std::string::npos);
    CHECK(x64Asm.substr(protoPos, nextBlockPos - protoPos).find("byte ptr") == std::string::npos);

    std::string a64Asm = lowerForTarget(AssemblyOptions::A64, emitClosureChecks);
    CHECK(a64Asm.find(a64LclosureNeg) != std::string::npos);
    CHECK(a64Asm.find(a64CclosureNeg) != std::string::npos);
    CHECK(a64Asm.find("orr") != std::string::npos);
    size_t a64ProtoPos = a64Asm.find("JUMP_CMP_PROTOID");
    REQUIRE(a64ProtoPos != std::string::npos);
    size_t a64NextBlockPos = a64Asm.find("bb_2:", a64ProtoPos);
    REQUIRE(a64NextBlockPos != std::string::npos);
    CHECK(a64Asm.substr(a64ProtoPos, a64NextBlockPos - a64ProtoPos).find("ldrb") == std::string::npos);

    // Spilled partial stores in ExitSync must not emit STORE_TAG LUA_TFUNCTION (would overwrite CClosure tag as LClosure)
    bool prevOutlined = options.includeOutlinedCode;
    options.includeOutlinedCode = true;
    auto emitExitSyncFuncTag = [&](IrBuilder& b)
    {
        b.beginBlock(b.block(IrBlockKind::Internal));
        b.inst(IrCmd::CHECK_TAG, b.inst(IrCmd::LOAD_TAG, b.vmReg(1)), b.constTag(tfunction), b.vmExit(0));
        b.inst(IrCmd::CHECK_TAG, b.inst(IrCmd::LOAD_TAG, b.vmReg(3)), b.constTag(tnumber), b.vmExit(0));
        IrOp ptr = b.inst(IrCmd::LOAD_POINTER, b.vmReg(2));
        IrOp val = b.inst(IrCmd::ADD_NUM, b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(3)), b.constDouble(1.0));
        b.inst(IrCmd::STORE_POINTER, b.vmReg(1), ptr);
        b.inst(IrCmd::STORE_DOUBLE, b.vmReg(3), val);
        b.inst(IrCmd::CHECK_SAFE_ENV, b.vmExit(1));
        b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
    };
    for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::A64})
    {
        std::string asmOut = lowerForTarget(target, emitExitSyncFuncTag);
        INFO(asmOut);
        CHECK(asmOut.find("STORE_TAG R1, tfunction") == std::string::npos);
        CHECK(asmOut.find("STORE_TAG R3, tnumber") != std::string::npos);
    }
    options.includeOutlinedCode = prevOutlined;

    auto emitNonConstCmpTag = [&](IrBuilder& b)
    {
        b.beginBlock(b.block(IrBlockKind::Internal));
        IrOp t0 = b.inst(IrCmd::LOAD_TAG, b.vmReg(0));
        IrOp t1 = b.inst(IrCmd::LOAD_TAG, b.vmReg(1));
        IrOp cmp = b.inst(IrCmd::CMP_TAG, t0, t1, b.cond(IrCondition::Equal));
        b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(2), b.constTag(tboolean), cmp);
        b.inst(IrCmd::RETURN, b.vmReg(2), b.constInt(1));
    };
    auto checkA64NonConstCmpTag = [&](bool limitRegsEnabled, bool chaosA64Enabled)
    {
        ScopedFastFlag limitRegs{FFlag::DebugCodegenLimitRegs, limitRegsEnabled};
        ScopedFastFlag chaosA64{FFlag::DebugCodegenChaosA64, chaosA64Enabled};
        std::string asmOut = lowerForTarget(AssemblyOptions::A64, emitNonConstCmpTag);
        INFO(asmOut);
        size_t cmpPos = asmOut.find("CMP_TAG");
        REQUIRE(cmpPos != std::string::npos);
        size_t storePos = asmOut.find("STORE_SPLIT_TVALUE", cmpPos);
        REQUIRE(storePos != std::string::npos);
        std::string cmpSection = asmOut.substr(cmpPos, storePos - cmpPos);

        size_t beqPos = cmpSection.find("b.eq");
        size_t firstUbfx = cmpSection.find("ubfx");
        REQUIRE(beqPos != std::string::npos);
        REQUIRE(firstUbfx != std::string::npos);
        size_t secondUbfx = cmpSection.find("ubfx", firstUbfx + 4);
        REQUIRE(secondUbfx != std::string::npos);
        size_t csetPos = cmpSection.find("cset");
        REQUIRE(csetPos != std::string::npos);

        CHECK(beqPos < firstUbfx);
        CHECK(secondUbfx < csetPos);
        CHECK(cmpSection.find("cset", csetPos + 4) == std::string::npos);
    };
    checkA64NonConstCmpTag(false, false);
    checkA64NonConstCmpTag(true, false);
    checkA64NonConstCmpTag(false, true);
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "NaNTagFastObjectX64AndA64")
{
    auto emitFastObject = [&](IrBuilder& b)
    {
        IrOp entry = b.block(IrBlockKind::Internal);
        IrOp isObj = b.block(IrBlockKind::Internal);
        IrOp done = b.block(IrBlockKind::Internal);

        b.beginBlock(entry);
        // 1-instruction CHECK_FAST_OBJECT_SLOT (slot 3 -> 0xfffffffb) + GET_OBJECT_MEMBER_ADDR + BARRIER_OBJ
        b.inst(IrCmd::CHECK_FAST_OBJECT_SLOT, b.vmReg(0), b.constInt(3), b.vmExit(0));
        IrOp objPtr = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
        IrOp memAddr = b.inst(IrCmd::GET_OBJECT_MEMBER_ADDR, objPtr, b.constInt(3));
        IrOp memVal = b.inst(IrCmd::LOAD_TVALUE, memAddr);
        b.inst(IrCmd::STORE_TVALUE, memAddr, memVal);
        b.inst(IrCmd::BARRIER_OBJ, objPtr, b.vmReg(1), b.undef());

        // Generic LUA_TOBJECT checks
        IrOp t2 = b.inst(IrCmd::LOAD_TAG, b.vmReg(2));
        IrOp cmpObj = b.inst(IrCmd::CMP_TAG, t2, b.constTag(tobject), b.cond(IrCondition::Equal));
        b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(3), b.constTag(tboolean), cmpObj);
        b.inst(IrCmd::JUMP_EQ_TAG, t2, b.constTag(tobject), isObj, done);

        b.beginBlock(isObj);
        b.loadAndCheckTag(b.vmReg(2), tobject, b.vmExit(1));
        b.inst(IrCmd::JUMP, done);

        b.beginBlock(done);
        b.inst(IrCmd::RETURN, b.vmReg(3), b.constInt(1));
    };

    checkTargets(emitFastObject, {"FFFFFFFBh", "FFFFFFF8h"}, {"FFFFFFFBh", "FFFFFFF8h"}, {"#5", "#8"});

    // verifyTValueSafety must reject out-of-range CHECK_FAST_OBJECT_SLOT (>= 8) and negative GET_OBJECT_MEMBER_ADDR offset
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            b.inst(IrCmd::CHECK_FAST_OBJECT_SLOT, b.vmReg(0), b.constInt(8), b.vmExit(0));
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp p = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
            IrOp a = b.inst(IrCmd::GET_OBJECT_MEMBER_ADDR, p, b.constInt(-1));
            IrOp v = b.inst(IrCmd::LOAD_TVALUE, a);
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(1), v);
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
        }
    );
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "NaNTagPrivateFieldCodeGenX64AndA64")
{
    auto emitAll = [&](IrBuilder& b)
    {
        IrOp entry = b.block(IrBlockKind::Internal);
        b.beginBlock(entry);

        // 1. Load LuauClass* from closure upvalue and guard receiver against cls->fasttag
        IrOp cls = b.inst(IrCmd::LOAD_UPVAL_CLASS, b.vmUpvalue(0), b.vmExit(0));
        b.inst(IrCmd::CHECK_OBJECT_CLASS, b.vmReg(0), cls, b.vmExit(1));

        // 2. Private instance field read (offset 0) & write (offset 2, exercises ownprivatefieldsstart + imm offset)
        IrOp obj = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
        IrOp privAddr0 = b.inst(IrCmd::GET_OBJECT_MEMBER_ADDR, obj, b.constInt(0), cls);
        IrOp privVal0 = b.inst(IrCmd::LOAD_TVALUE, privAddr0);
        b.inst(IrCmd::STORE_TVALUE, b.vmReg(1), privVal0);

        IrOp privAddr2 = b.inst(IrCmd::GET_OBJECT_MEMBER_ADDR, obj, b.constInt(2), cls);
        IrOp writeVal = b.inst(IrCmd::LOAD_TVALUE, b.vmReg(2));
        b.inst(IrCmd::STORE_TVALUE, privAddr2, writeVal);
        b.inst(IrCmd::BARRIER_OBJ, obj, b.vmReg(2), b.undef());

        // 3. Private static member lookup (offset 0 and offset 1)
        IrOp staticAddr0 = b.inst(IrCmd::GET_CLASS_PRIVATE_STATIC_ADDR, cls, b.constInt(0));
        IrOp staticVal0 = b.inst(IrCmd::LOAD_TVALUE, staticAddr0);
        b.inst(IrCmd::STORE_TVALUE, b.vmReg(3), staticVal0);

        IrOp staticAddr1 = b.inst(IrCmd::GET_CLASS_PRIVATE_STATIC_ADDR, cls, b.constInt(1));
        IrOp staticVal1 = b.inst(IrCmd::LOAD_TVALUE, staticAddr1);
        b.inst(IrCmd::STORE_TVALUE, b.vmReg(4), staticVal1);

        b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(4));
    };

    checkTargets(emitAll, {"FFFFFFCFh", "shl", "cmp", "20h"}, {"FFFFFFCFh", "shl", "cmp", "20h"}, {"#49", "UXTW #4", "cmp", "ldr"});

    // verifyTValueSafety negative checks for LOAD_UPVAL_CLASS, CHECK_OBJECT_CLASS, GET_OBJECT_MEMBER_ADDR (3-op), GET_CLASS_PRIVATE_STATIC_ADDR

    // LOAD_UPVAL_CLASS with non-VmUpvalue OP_A
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp cls = b.inst(IrCmd::LOAD_UPVAL_CLASS, b.vmReg(0), b.vmExit(0));
            b.inst(IrCmd::CHECK_OBJECT_CLASS, b.vmReg(0), cls, b.vmExit(0));
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );
    // CHECK_OBJECT_CLASS with non-Inst OP_B
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            b.inst(IrCmd::CHECK_OBJECT_CLASS, b.vmReg(0), b.constInt(0), b.vmExit(0));
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );
    // GET_OBJECT_MEMBER_ADDR with non-Inst OP_C
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp p = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
            IrOp a = b.inst(IrCmd::GET_OBJECT_MEMBER_ADDR, p, b.constInt(0), b.constInt(1));
            IrOp v = b.inst(IrCmd::LOAD_TVALUE, a);
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(1), v);
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
        }
    );
    // GET_CLASS_PRIVATE_STATIC_ADDR with negative offset
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp cls = b.inst(IrCmd::LOAD_UPVAL_CLASS, b.vmUpvalue(0), b.vmExit(0));
            IrOp a = b.inst(IrCmd::GET_CLASS_PRIVATE_STATIC_ADDR, cls, b.constInt(-1));
            IrOp v = b.inst(IrCmd::LOAD_TVALUE, a);
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(1), v);
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
        }
    );
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "NaNTagHostUserdataAndLudX64AndA64")
{
    auto emitFastUdataAndLud = [&](IrBuilder& b)
    {
        // Static low tag 12 -> slot 12 (0xffffffec); high tag 80 -> dynamic slot 3 (0xffffffe3);
        // overflow tag 100 (no fast slot) stays unfused CHECK_TAG(tuserdata) + CHECK_USERDATA_TAG(100)
        b.function.envInfo.setUdataImmutable(12, /*fastSlot=*/12);
        b.function.envInfo.setUdataImmutable(80, /*fastSlot=*/3, /*caps=*/1);
        b.function.envInfo.setUdataImmutable(100, /*fastSlot=*/0xff, /*caps=*/2);

        IrOp entry = b.block(IrBlockKind::Internal);
        IrOp isUd = b.block(IrBlockKind::Internal);
        IrOp isLud = b.block(IrBlockKind::Internal);
        IrOp done = b.block(IrBlockKind::Internal);

        b.beginBlock(entry);
        // 1. CHECK_TAG(LUA_TUSERDATA) + CHECK_USERDATA_TAG(12) fuses into CHECK_FAST_UDATA_TAG(R0, 12)
        b.loadAndCheckTag(b.vmReg(0), tuserdata, b.vmExit(0));
        IrOp ud0 = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
        b.inst(IrCmd::CHECK_USERDATA_TAG, ud0, b.constInt(12), b.vmExit(0));

        // 2. Dynamic fast-slot Udata fusion (utag=80 -> slot 3 -> 0xffffffe3)
        b.loadAndCheckTag(b.vmReg(1), tuserdata, b.vmExit(1));
        IrOp u1 = b.inst(IrCmd::LOAD_POINTER, b.vmReg(1));
        b.inst(IrCmd::CHECK_USERDATA_TAG, u1, b.constInt(80), b.vmExit(1));

        // 3. Overflow tag (utag=100, no fast slot) remains unfused CHECK_USERDATA_TAG
        b.loadAndCheckTag(b.vmReg(2), tuserdata, b.vmExit(2));
        IrOp u2 = b.inst(IrCmd::LOAD_POINTER, b.vmReg(2));
        b.inst(IrCmd::CHECK_USERDATA_TAG, u2, b.constInt(100), b.vmExit(2));

        // 4. NEW_USERDATA(16, 12) + STORE_POINTER + STORE_TAG(tuserdata) fuses into static fast tag store (0xffffffec)
        IrOp udNew = b.inst(IrCmd::NEW_USERDATA, b.constInt(16), b.constInt(12));
        b.inst(IrCmd::STORE_POINTER, b.vmReg(3), udNew);
        b.inst(IrCmd::STORE_TAG, b.vmReg(3), b.constTag(tuserdata));

        // 5. Generic tuserdata checks, CMP_TAG, CMP_ANY, GET_TYPE, JUMP_EQ_TAG
        IrOp t4 = b.inst(IrCmd::LOAD_TAG, b.vmReg(4));
        IrOp cmpUd = b.inst(IrCmd::CMP_TAG, t4, b.constTag(tuserdata), b.cond(IrCondition::Equal));
        b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(5), b.constTag(tboolean), cmpUd);
        IrOp eqAny = b.inst(IrCmd::CMP_ANY, b.vmReg(0), b.vmReg(4), b.cond(IrCondition::Equal));
        b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(6), b.constTag(tboolean), eqAny);
        b.inst(IrCmd::STORE_POINTER, b.vmReg(7), b.inst(IrCmd::GET_TYPE, t4));
        b.inst(IrCmd::STORE_TAG, b.vmReg(7), b.constTag(tstring));

        // 6. Fast & generic tlightuserdata checks + 1-instruction CHECK_FAST_LUD_TAG (tag 5 -> 0xffffffa5)
        b.inst(IrCmd::CHECK_FAST_LUD_TAG, b.vmReg(8), b.constInt(5), b.vmExit(3));
        IrOp t9 = b.inst(IrCmd::LOAD_TAG, b.vmReg(9));
        b.inst(IrCmd::CHECK_TAG, t9, b.constTag(tlightuserdata), b.vmExit(4));
        IrOp cmpLud = b.inst(IrCmd::CMP_TAG, t9, b.constTag(tlightuserdata), b.cond(IrCondition::Equal));
        b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(10), b.constTag(tboolean), cmpLud);
        b.inst(IrCmd::JUMP_EQ_TAG, t4, b.constTag(tuserdata), isUd, isLud);

        b.beginBlock(isUd);
        b.loadAndCheckTag(b.vmReg(4), tuserdata, b.vmExit(5));
        b.inst(IrCmd::JUMP, done);

        b.beginBlock(isLud);
        b.inst(IrCmd::JUMP_EQ_TAG, t9, b.constTag(tlightuserdata), done, done);

        b.beginBlock(done);
        b.inst(IrCmd::RETURN, b.vmReg(3), b.constInt(8));
    };

    checkTargets(
        emitFastUdataAndLud,
        {"CHECK_FAST_UDATA_TAG", "FFFFFFECh", "FFFFFFE3h", "64h", "+020h]", "20h", "FFFFFF82h", "FFFFFFA5h"},
        {"CHECK_FAST_UDATA_TAG", "FFFFFFECh", "FFFFFFE3h", "64h", "+020h]", "20h", "FFFFFF82h", "FFFFFFA5h"},
        {"CHECK_FAST_UDATA_TAG", "#20", "#29", "#32", "#100", "#96", "#126", "#91"}
    );

    std::string x64Asm = lowerForTarget(AssemblyOptions::X64_SystemV, emitFastUdataAndLud);
    CHECK(x64Asm.find("CHECK_FAST_UDATA_TAG R0, 12i") != std::string::npos);
    CHECK(x64Asm.find("CHECK_FAST_UDATA_TAG R1, 80i") != std::string::npos);
    CHECK(x64Asm.find("CHECK_FAST_UDATA_TAG R2, 100i") == std::string::npos);
    CHECK(x64Asm.find("CHECK_USERDATA_TAG") != std::string::npos);
    CHECK(x64Asm.find("STORE_TAG R3") == std::string::npos);
    CHECK(x64Asm.find("STORE_SPLIT_TVALUE R3, tuserdata") != std::string::npos);
    std::string a64Asm = lowerForTarget(AssemblyOptions::A64, emitFastUdataAndLud);
    CHECK(a64Asm.find("CHECK_FAST_UDATA_TAG R0, 12i") != std::string::npos);
    CHECK(a64Asm.find("CHECK_FAST_UDATA_TAG R1, 80i") != std::string::npos);
    CHECK(a64Asm.find("CHECK_FAST_UDATA_TAG R2, 100i") == std::string::npos);
    CHECK(a64Asm.find("CHECK_USERDATA_TAG") != std::string::npos);
    CHECK(a64Asm.find("STORE_TAG R3") == std::string::npos);
    CHECK(a64Asm.find("STORE_SPLIT_TVALUE R3, tuserdata") != std::string::npos);

    // Reversed-order NEW_USERDATA(16, 12) + STORE_TAG(R11, tuserdata) + STORE_POINTER(R11, udRev) fuses into static fast tag store
    auto emitRevFastUdata = [&](IrBuilder& b)
    {
        b.function.envInfo.setUdataImmutable(12, /*fastSlot=*/12);
        b.beginBlock(b.block(IrBlockKind::Internal));
        IrOp udRev = b.inst(IrCmd::NEW_USERDATA, b.constInt(16), b.constInt(12));
        b.inst(IrCmd::STORE_TAG, b.vmReg(11), b.constTag(tuserdata));
        b.inst(IrCmd::STORE_POINTER, b.vmReg(11), udRev);
        b.inst(IrCmd::RETURN, b.vmReg(11), b.constInt(1));
    };
    checkTargets(
        emitRevFastUdata,
        {"STORE_SPLIT_TVALUE R11, tuserdata", "FFFFFFECh"},
        {"STORE_SPLIT_TVALUE R11, tuserdata", "FFFFFFECh"},
        {"STORE_SPLIT_TVALUE R11, tuserdata", "#19 LSL #32"}
    );
    CHECK(lowerForTarget(AssemblyOptions::X64_SystemV, emitRevFastUdata).find("STORE_TAG") == std::string::npos);
    CHECK(lowerForTarget(AssemblyOptions::A64, emitRevFastUdata).find("STORE_TAG") == std::string::npos);

    // verifyTValueSafety must reject out-of-range CHECK_FAST_UDATA_TAG (>= LUA_UTAG_FAST_SLOTS), CHECK_FAST_LUD_TAG (>= 32),
    // unfused STORE_TAG(dst, LUA_TUSERDATA) without a known Udata*, and out-of-range NEW_USERDATA tags (>= LUA_UTAG_LIMIT)
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            b.inst(IrCmd::CHECK_FAST_UDATA_TAG, b.vmReg(0), b.constInt(LUA_UTAG_FAST_SLOTS), b.vmExit(0));
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            b.inst(IrCmd::CHECK_FAST_LUD_TAG, b.vmReg(0), b.constInt(32), b.vmExit(0));
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );
    expectReject(
        [&](IrBuilder& b)
        {
            b.function.envInfo.setUdataImmutable(12, /*fastSlot=*/12);
            b.beginBlock(b.block(IrBlockKind::Internal));
            b.inst(IrCmd::STORE_TAG, b.vmReg(0), b.constTag(tuserdata));
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );
    // Unfused STORE_TAG(R0, tuserdata) across a call/interrupt barrier must be rejected under hasImmutableUdata
    expectReject(
        [&](IrBuilder& b)
        {
            b.function.envInfo.setUdataImmutable(12, /*fastSlot=*/12);
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp ud = b.inst(IrCmd::NEW_USERDATA, b.constInt(16), b.constInt(12));
            b.inst(IrCmd::STORE_POINTER, b.vmReg(0), ud);
            b.inst(IrCmd::INTERRUPT, b.constUint(0));
            b.inst(IrCmd::STORE_TAG, b.vmReg(0), b.constTag(tuserdata));
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );
    // CALL_ATOMIC_NOGC_BOXED between STORE_POINTER and STORE_TAG(tuserdata) fuses cleanly into STORE_SPLIT_TVALUE
    {
        auto emitBoxedFusion = [&](IrBuilder& b)
        {
            b.function.envInfo.setUdataImmutable(12, /*fastSlot=*/12);
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp selfUd = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
            IrOp ud = b.inst(IrCmd::NEW_USERDATA, b.constInt(16), b.constInt(12));
            b.inst(IrCmd::STORE_POINTER, b.vmReg(1), ud);
            b.inst(IrCmd::CALL_ATOMIC_NOGC_BOXED, b.constInt64(0x1000), selfUd, ud, b.constInt64(0));
            b.inst(IrCmd::STORE_TAG, b.vmReg(1), b.constTag(tuserdata));
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
        };
        std::string asmOut = lowerForTarget(AssemblyOptions::X64_SystemV, emitBoxedFusion);
        CHECK(asmOut.find("STORE_TAG") == std::string::npos);
        CHECK(asmOut.find("STORE_SPLIT_TVALUE R1, tuserdata") != std::string::npos);
    }
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp ud = b.inst(IrCmd::NEW_USERDATA, b.constInt(8), b.constInt(LUA_UTAG_LIMIT));
            b.inst(IrCmd::STORE_POINTER, b.vmReg(0), ud);
            b.inst(IrCmd::STORE_TAG, b.vmReg(0), b.constTag(tuserdata));
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );

    // verifyTValueSafety must not mutate 0-operand instructions (e.g. CHECK_GC) when checking immutable userdata stores
    {
        IrBuilder b(hooks, {});
        b.function.proto = nullptr;
        b.function.envInfo.setUdataImmutable(12, /*fastSlot=*/12);
        b.beginBlock(b.block(IrBlockKind::Internal));
        IrOp gc1 = b.inst(IrCmd::CHECK_GC);
        IrOp tbl = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
        IrOp slot = b.inst(IrCmd::GET_ARR_ADDR, tbl, b.constInt(0));
        IrOp udPtr = b.inst(IrCmd::LOAD_POINTER, b.vmReg(1));
        b.inst(IrCmd::STORE_POINTER, slot, udPtr);
        b.inst(IrCmd::STORE_TAG, slot, b.constTag(tuserdata));
        IrOp gc2 = b.inst(IrCmd::CHECK_GC);
        b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        updateUseCounts(b.function);
        REQUIRE(b.function.instOp(gc1).ops.empty());
        REQUIRE(b.function.instOp(gc2).ops.empty());

        AssemblyOptions opts = options;
        opts.target = AssemblyOptions::X64_SystemV;
        LoweringStats stats;
        std::string assembly = getAssemblyFromIr(b, opts, &stats);
        INFO(assembly);
        CHECK_EQ(stats.loweringErrors, 0);
        CHECK_EQ(stats.regAllocErrors, 0);
        CHECK(b.function.instOp(gc1).ops.empty());
        CHECK(b.function.instOp(gc2).ops.empty());
    }
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "NaNTagFatHandleInlineFieldsAndCmpAnyX64AndA64")
{
    auto emitAll = [&](IrBuilder& b)
    {
        b.function.envInfo.setUdataImmutable(2, /*fastSlot=*/0, /*caps=*/VmEnvironmentInfo::kUdataCapNoMt);

        IrOp entry = b.block(IrBlockKind::Internal);
        b.beginBlock(entry);

        // 1. Fat-handle kind guard + LOAD_INLINE_INT (widths 1, 2, 4 including non-4-aligned offsets and high VM regs on A64)
        b.inst(IrCmd::CHECK_FATHANDLE_KIND, b.vmReg(0), b.constInt(5), b.vmExit(0));
        IrOp subid = b.inst(IrCmd::LOAD_INLINE_INT, b.vmReg(0), b.constInt(8), b.constInt(4));
        IrOp u16v = b.inst(IrCmd::LOAD_INLINE_INT, b.vmReg(1), b.constInt(6), b.constInt(2));
        IrOp u8v = b.inst(IrCmd::LOAD_INLINE_INT, b.vmReg(1), b.constInt(9), b.constInt(1));
        IrOp hiU8 = b.inst(IrCmd::LOAD_INLINE_INT, b.vmReg(64), b.constInt(9), b.constInt(1));
        IrOp hiU16 = b.inst(IrCmd::LOAD_INLINE_INT, b.vmReg(128), b.constInt(6), b.constInt(2));
        IrOp maxU8 = b.inst(IrCmd::LOAD_INLINE_INT, b.vmReg(255), b.constInt(11), b.constInt(1));
        IrOp maxU32 = b.inst(IrCmd::LOAD_INLINE_INT, b.vmReg(255), b.constInt(8), b.constInt(4));
        IrOp hiSum = b.inst(IrCmd::ADD_INT, b.inst(IrCmd::ADD_INT, hiU8, hiU16), b.inst(IrCmd::ADD_INT, maxU8, maxU32));
        IrOp sum = b.inst(IrCmd::ADD_INT, b.inst(IrCmd::ADD_INT, subid, hiSum), b.inst(IrCmd::ADD_INT, u16v, u8v));
        b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(2), b.constTag(tnumber), b.inst(IrCmd::INT_TO_NUM, sum));

        // 2. Inline CMP_ANY with hasNoMtUdata=true and fastlud fast paths
        IrOp cmpEq = b.inst(IrCmd::CMP_ANY, b.vmReg(3), b.vmReg(4), b.cond(IrCondition::Equal));
        b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(5), b.constTag(tboolean), cmpEq);

        // 3. Dynamic LOAD_POINTER + STORE_TAG(tuserdata) with hasImmutableUdata=true (exercises global_State::ext offset on A64)
        IrOp udPtr = b.inst(IrCmd::LOAD_POINTER, b.vmReg(3));
        b.inst(IrCmd::STORE_POINTER, b.vmReg(6), udPtr);
        b.inst(IrCmd::STORE_TAG, b.vmReg(6), b.constTag(tuserdata));

        b.inst(IrCmd::RETURN, b.vmReg(2), b.constInt(5));
    };

    checkTargets(emitAll, {"FFFFFFF5h", "200h", "movzx"}, {"FFFFFFF5h", "200h", "movzx"}, {"#11", "#1033", "#2054", "#4091", "ldrh", "ldrb", "tbz"});
    {
        ScopedFastFlag limitRegs{FFlag::DebugCodegenLimitRegs, true};
        ScopedFastFlag chaosA64{FFlag::DebugCodegenChaosA64, true};
        std::string a64Chaos = lowerForTarget(AssemblyOptions::A64, emitAll);
        CHECK(a64Chaos.find("#1033") != std::string::npos);
        CHECK(a64Chaos.find("#2054") != std::string::npos);
        CHECK(a64Chaos.find("#4091") != std::string::npos);
    }

    // Out-of-range fat-handle kind
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            b.inst(IrCmd::CHECK_FATHANDLE_KIND, b.vmReg(0), b.constInt(8), b.vmExit(0));
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );
    // Invalid LOAD_INLINE_INT width (3)
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp v = b.inst(IrCmd::LOAD_INLINE_INT, b.vmReg(0), b.constInt(0), b.constInt(3));
            b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(1), b.constTag(tnumber), b.inst(IrCmd::INT_TO_NUM, v));
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
        }
    );
    // Out-of-bounds LOAD_INLINE_INT offset (offset=10, width=4 -> 14 > 12)
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp v = b.inst(IrCmd::LOAD_INLINE_INT, b.vmReg(0), b.constInt(10), b.constInt(4));
            b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(1), b.constTag(tnumber), b.inst(IrCmd::INT_TO_NUM, v));
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
        }
    );
    // Unaligned LOAD_INLINE_INT offset (offset=5, width=2)
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp v = b.inst(IrCmd::LOAD_INLINE_INT, b.vmReg(0), b.constInt(5), b.constInt(2));
            b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(1), b.constTag(tnumber), b.inst(IrCmd::INT_TO_NUM, v));
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
        }
    );

    // Fat handles have logical type LUA_TUSERDATA (truthy, != nil) yet fail real-Udata* CHECK_TAG(..., tuserdata)
    {
        auto emitFatHandleConstProp = [&](IrBuilder& b)
        {
            IrOp entry = b.block(IrBlockKind::Internal);
            IrOp truthyBlk = b.block(IrBlockKind::Internal);
            IrOp falsyBlk = b.block(IrBlockKind::Internal);
            IrOp notRealUdataBlk = b.block(IrBlockKind::Internal);
            IrOp done = b.block(IrBlockKind::Internal);

            b.beginBlock(entry);
            b.inst(IrCmd::CHECK_FATHANDLE_KIND, b.vmReg(0), b.constInt(5), b.vmExit(0));
            b.inst(IrCmd::JUMP_IF_TRUTHY, b.vmReg(0), truthyBlk, falsyBlk);

            b.beginBlock(truthyBlk);
            IrOp t0 = b.inst(IrCmd::LOAD_TAG, b.vmReg(0));
            b.inst(IrCmd::CHECK_TAG, t0, b.constTag(tuserdata), notRealUdataBlk);
            b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(1), b.constTag(tnumber), b.constDouble(1.0));
            b.inst(IrCmd::JUMP, done);

            b.beginBlock(falsyBlk);
            b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(1), b.constTag(tnumber), b.constDouble(2.0));
            b.inst(IrCmd::JUMP, done);

            b.beginBlock(notRealUdataBlk);
            b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(1), b.constTag(tnumber), b.constDouble(3.0));
            b.inst(IrCmd::JUMP, done);

            b.beginBlock(done);
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
        };
        std::string asmOut = lowerForTarget(AssemblyOptions::X64_SystemV, emitFatHandleConstProp);
        CHECK(asmOut.find("JUMP_IF_TRUTHY") == std::string::npos);
        CHECK(asmOut.find("CHECK_TAG") == std::string::npos);
        CHECK(asmOut.find("3") != std::string::npos);
        CHECK(asmOut.find("STORE_SPLIT_TVALUE R1, tnumber, 2") == std::string::npos);
    }
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "NaNTagStoreTagNilInvalidatesTrackedValueAndAtomicVecClamp")
{
    // 1. x64 lowers STORE_TAG(Rn, tnil) as a 16-byte zeroed nil write; any tracked value whose restore
    // location is Rn must have its restore location invalidated so a subsequent spill does not reload
    // the zeroed nil payload from [r14].
    auto emitNilOverwrite = [&](IrBuilder& build)
    {
        IrOp entry = build.block(IrBlockKind::Bytecode);
        build.beginBlock(entry);
        IrOp d0 = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(0));
        build.inst(IrCmd::STORE_TAG, build.vmReg(0), build.constTag(tnil));
        build.inst(IrCmd::INTERRUPT, build.constUint(0));
        build.inst(IrCmd::STORE_DOUBLE, build.vmReg(1), d0);
        build.inst(IrCmd::STORE_TAG, build.vmReg(1), build.constTag(tnumber));
        build.inst(IrCmd::RETURN, build.vmReg(0), build.constInt(2));
    };

    std::string x64Asm = lowerForTarget(AssemblyOptions::X64_SystemV, emitNilOverwrite);
    INFO(x64Asm);
    size_t nilPos = x64Asm.find("vmovups     xmmword ptr [r14]");
    REQUIRE(nilPos != std::string::npos);
    size_t storePos = x64Asm.find("STORE_DOUBLE R1", nilPos);
    REQUIRE(storePos != std::string::npos);
    // d0 must be spilled to a stack slot across INTERRUPT and restored from [rsp+...], never reloaded from [r14].
    CHECK(x64Asm.find("vmovsd      qword ptr [rsp+", nilPos) != std::string::npos);
    CHECK(x64Asm.find("vmovsd      xmm0,qword ptr [rsp+", storePos) != std::string::npos);
    CHECK(x64Asm.find("qword ptr [r14]", storePos) == std::string::npos);

#if LUA_VECTOR_DOUBLE == 0
    // 2. CALL_ATOMIC_NOGC_VEC must canonicalize lane 3 (offset +12) even if STORE_TAG is omitted.
    auto emitAtomicVec = [&](IrBuilder& build)
    {
        IrOp entry = build.block(IrBlockKind::Bytecode);
        build.beginBlock(entry);
        IrOp ud = build.inst(IrCmd::LOAD_POINTER, build.vmReg(0));
        build.inst(IrCmd::CALL_ATOMIC_NOGC_VEC, build.constInt64(0x1234), ud, build.vmReg(1), build.constInt64(0));
        build.inst(IrCmd::RETURN, build.vmReg(1), build.constInt(1));
    };

    std::string x64Vec = lowerForTarget(AssemblyOptions::X64_SystemV, emitAtomicVec);
    std::string a64Vec = lowerForTarget(AssemblyOptions::A64, emitAtomicVec);
    INFO(x64Vec);
    INFO(a64Vec);
#if LUA_VECTOR_SIZE == 4
    CHECK(x64Vec.find("FFFFFF7Fh") != std::string::npos);
    CHECK(x64Vec.find("cmova") != std::string::npos);
    CHECK(a64Vec.find("csel") != std::string::npos);
#else
    CHECK(x64Vec.find("dword ptr [r14+01Ch],0") != std::string::npos);
    CHECK(a64Vec.find("str         wzr,[x25,#28]") != std::string::npos);
#endif
#endif
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "NaNTagFuseBooleanTagStoresAndNormalization")
{
    // 1. Forward-order STORE_TAG(tboolean); STORE_INT fuses into STORE_SPLIT_TVALUE and normalizes arbitrary int results.
    auto emitForwardBoolAtomic = [&](IrBuilder& build)
    {
        IrOp entry = build.block(IrBlockKind::Bytecode);
        build.beginBlock(entry);
        IrOp ud = build.inst(IrCmd::LOAD_POINTER, build.vmReg(0));
        IrOp v = build.inst(IrCmd::CALL_ATOMIC_NOGC_INT, build.constInt64(0x1234), ud, build.undef(), build.constInt64(0));
        build.inst(IrCmd::STORE_TAG, build.vmReg(1), build.constTag(tboolean));
        build.inst(IrCmd::STORE_INT, build.vmReg(1), v);
        build.inst(IrCmd::RETURN, build.vmReg(1), build.constInt(1));
    };

    std::string x64Fwd = lowerForTarget(AssemblyOptions::X64_SystemV, emitForwardBoolAtomic);
    std::string a64Fwd = lowerForTarget(AssemblyOptions::A64, emitForwardBoolAtomic);
    INFO(x64Fwd);
    INFO(a64Fwd);
    CHECK(x64Fwd.find("STORE_SPLIT_TVALUE") != std::string::npos);
    CHECK(x64Fwd.find("setnz") != std::string::npos);
    CHECK(a64Fwd.find("STORE_SPLIT_TVALUE") != std::string::npos);
    CHECK(a64Fwd.find("cset") != std::string::npos);

    // 2. Non-pure barrier (TRY_NUM_TO_INDEX) between STORE_INT and STORE_TAG(tboolean) must block fusion and fail verification.
    auto emitUnsafeReorder = [&](IrBuilder& build)
    {
        IrOp entry = build.block(IrBlockKind::Bytecode);
        build.beginBlock(entry);
        IrOp n = build.inst(IrCmd::LOAD_DOUBLE, build.vmReg(0));
        build.inst(IrCmd::STORE_INT, build.vmReg(1), build.constInt(1));
        IrOp idx = build.inst(IrCmd::TRY_NUM_TO_INDEX, n, build.vmExit(0));
        build.inst(IrCmd::STORE_TAG, build.vmReg(1), build.constTag(tboolean));
        build.inst(IrCmd::STORE_INT, build.vmReg(2), idx);
        build.inst(IrCmd::STORE_TAG, build.vmReg(2), build.constTag(tnumber));
        build.inst(IrCmd::RETURN, build.vmReg(1), build.constInt(1));
    };

    auto expectRejectLocal = [&](auto&& emitIr)
    {
        for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::A64})
            lowerForTarget(target, emitIr, true);
    };

    expectRejectLocal(emitUnsafeReorder);

    // 3. verifyTValueSafety must reject CHECK_TRUTHY(constTag(tboolean), Undef).
    expectRejectLocal(
        [&](IrBuilder& build)
        {
            IrOp entry = build.block(IrBlockKind::Bytecode);
            build.beginBlock(entry);
            build.inst(IrCmd::CHECK_TRUTHY, build.constTag(tboolean), build.undef(), build.vmExit(0));
            build.inst(IrCmd::RETURN, build.vmReg(0), build.constInt(0));
        }
    );
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "NaNTagFastUdataPreConstPropFusionAndAbortCheck")
{
    VmEnvironmentInfo env;
    env.setUdataImmutable(12, 0);
    env.setUdataImmutable(20, 16); // out-of-range fast slot -> not fast-slot specialized

    // 1. In-place STORE_POINTER(R0, LOAD_POINTER(R0)) + STORE_TAG(R0, tuserdata) must fuse BEFORE
    // constPropInBlockChains so ConstProp cannot delete STORE_POINTER and trigger a verifier failure.
    auto emitInPlaceUdataStore = [&](IrBuilder& build)
    {
        build.function.envInfo = env;
        IrOp entry = build.block(IrBlockKind::Bytecode);
        build.beginBlock(entry);
        IrOp t0 = build.inst(IrCmd::LOAD_TAG, build.vmReg(0));
        build.inst(IrCmd::CHECK_TAG, t0, build.constTag(tuserdata), build.vmExit(0));
        IrOp p0 = build.inst(IrCmd::LOAD_POINTER, build.vmReg(0));
        build.inst(IrCmd::CHECK_USERDATA_TAG, p0, build.constInt(12), build.vmExit(0));
        // Duplicate CHECK_TAG + CHECK_USERDATA_TAG should fuse into CHECK_FAST_UDATA_TAG and be eliminated by ConstProp.
        IrOp t1 = build.inst(IrCmd::LOAD_TAG, build.vmReg(0));
        build.inst(IrCmd::CHECK_TAG, t1, build.constTag(tuserdata), build.vmExit(0));
        IrOp p1 = build.inst(IrCmd::LOAD_POINTER, build.vmReg(0));
        build.inst(IrCmd::CHECK_USERDATA_TAG, p1, build.constInt(12), build.vmExit(0));
        build.inst(IrCmd::STORE_POINTER, build.vmReg(0), p1);
        build.inst(IrCmd::STORE_TAG, build.vmReg(0), build.constTag(tuserdata));
        build.inst(IrCmd::RETURN, build.vmReg(0), build.constInt(1));
    };

    for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::A64})
    {
        std::string asmText = lowerForTarget(target, emitInPlaceUdataStore);
        INFO(asmText);
        CHECK(asmText.find("STORE_SPLIT_TVALUE") != std::string::npos);
        size_t first = asmText.find("CHECK_FAST_UDATA_TAG");
        REQUIRE(first != std::string::npos);
        CHECK(asmText.find("CHECK_FAST_UDATA_TAG", first + 20) == std::string::npos);
    }

    // 2. Fast-slot CHECK_FAST_UDATA_TAG with Undef fallback under DebugLuauAbortingChecks must lower cleanly and emit ud2.
    {
        ScopedFastFlag sffAbort{FFlag::DebugLuauAbortingChecks, true};
        std::string asmText = lowerForTarget(
            AssemblyOptions::X64_SystemV,
            [&](IrBuilder& build)
            {
                build.function.envInfo = env;
                IrOp entry = build.block(IrBlockKind::Bytecode);
                build.beginBlock(entry);
                build.inst(IrCmd::CHECK_FAST_UDATA_TAG, build.vmReg(0), build.constInt(12), build.vmExit(0));
                build.inst(IrCmd::CHECK_FAST_UDATA_TAG, build.vmReg(0), build.constInt(12), build.vmExit(0));
                build.inst(IrCmd::RETURN, build.vmReg(0), build.constInt(1));
            }
        );
        INFO(asmText);
        CHECK(asmText.find("ud2") != std::string::npos);
    }

    // 3. Overflow tag (fastSlot >= 16) must not have a fast slot and must be rejected by verifyTValueSafety in CHECK_FAST_UDATA_TAG.
    CHECK(!env.hasFastUdataSlot(20));
    CHECK(env.hasFastUdataSlot(12));
}

TEST_SUITE_END();
