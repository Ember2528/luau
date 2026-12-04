// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#include "Luau/CodeGen.h"
#include "Luau/IrAnalysis.h"
#include "Luau/IrBuilder.h"
#include "Luau/IrDump.h"
#include "luaconf.h"

#include "doctest.h"
#include "ScopedFlags.h"

#include <regex>

using namespace Luau::CodeGen;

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
            std::regex deref("\\[" + pendingReg + "\\+[^\\]]+\\]");
            line = std::regex_replace(line, deref, "[" + pendingReg + "+<offset>]");
        }

        // NativeContext offsets depend on host pointer size
        line = std::regex_replace(line, std::regex(R"(\[r13\+[^\]]+\])"), "[r13+<offset>]");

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
                CHECK(assembly.find(sub) != std::string::npos);
        }
    }

    template<typename EmitIr>
    void checkTargets(EmitIr&& emitIr, std::initializer_list<const char*> x64Subs, std::initializer_list<const char*> a64Subs)
    {
        for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::A64})
        {
            std::string assembly = lowerForTarget(target, emitIr);
            for (const char* sub : (target == AssemblyOptions::X64_SystemV ? x64Subs : a64Subs))
                CHECK(assembly.find(sub) != std::string::npos);
        }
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
 vcvttsd2si  edx,qword ptr [r14+010h]
 mov         eax,edx
 shl         eax,4
 or          eax,FFFFFF81h
 mov         dword ptr [r14+0Ch],eax
 mov         dword ptr [r14],edx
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
 vcvttsd2si  edx,qword ptr [r14+020h]
 mov         eax,edx
 shl         eax,4
 or          eax,FFFFFF81h
 mov         dword ptr [r14+0Ch],eax
 mov         dword ptr [r14],edx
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
 mov         edx,dword ptr [rsp+048h]
  ; restore %1 (int edx) from slot 0
 mov         eax,edx
 shl         eax,4
 or          eax,FFFFFF81h
 mov         dword ptr [r14+0Ch],eax
 mov         dword ptr [r14],edx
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
 mov         edx,dword ptr [rsp+048h]
  ; restore %1 (int edx) from slot 0
 mov         eax,edx
 shl         eax,4
 or          eax,FFFFFF81h
 mov         dword ptr [r14+0Ch],eax
 mov         dword ptr [r14],edx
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
 mov         edx,eax
 shl         edx,4
 or          edx,FFFFFF81h
 mov         dword ptr [r14+01Ch],edx
 mov         dword ptr [r14+010h],eax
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

#if LUA_VECTOR_DOUBLE == 0
TEST_CASE_FIXTURE(IrAssemblyFixture, "NaNTagFloatLoweringX64AndA64")
{
    // Vector ops, branchless TAG_VECTOR canonicalization (vpminud / umin), DOT_VEC, BUILD_VEC, and 3-lane STORE_VECTOR
    checkTargets(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            b.loadAndCheckTag(b.vmReg(0), tvector, b.vmExit(0));
            b.loadAndCheckTag(b.vmReg(1), tvector, b.vmExit(0));
            IrOp sum =
                b.inst(IrCmd::TAG_VECTOR, b.inst(IrCmd::ADD_VEC, b.inst(IrCmd::LOAD_TVALUE, b.vmReg(0)), b.inst(IrCmd::LOAD_TVALUE, b.vmReg(1))));
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(2), sum);
            IrOp d = b.inst(IrCmd::FLOAT_TO_NUM, b.inst(IrCmd::DOT_VEC, sum, b.inst(IrCmd::LOAD_TVALUE, b.vmReg(1)), b.constInt(LUA_VECTOR_SIZE)));
            b.inst(IrCmd::STORE_DOUBLE, b.vmReg(3), d);
            b.inst(IrCmd::STORE_TAG, b.vmReg(3), b.constTag(tnumber));
            IrOp f0 = b.inst(IrCmd::NUM_TO_FLOAT, b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(4)));
            IrOp f1 = b.inst(IrCmd::NUM_TO_FLOAT, b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(5)));
            IrOp f2 = b.inst(IrCmd::NUM_TO_FLOAT, b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(6)));
            IrOp built = b.inst(IrCmd::TAG_VECTOR, b.inst(IrCmd::BUILD_VEC, f0, f1, f2, f0));
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(7), built);
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(8), b.inst(IrCmd::TAG_VECTOR, b.inst(IrCmd::ADD_VEC, built, sum)));
            b.inst(IrCmd::STORE_VECTOR, b.vmReg(9), f0, f1, f2, b.constTag(tvector));
            b.inst(IrCmd::RETURN, b.vmReg(2), b.constInt(8));
        },
        {"FFFFFF83h", "vpshufps", "vpminud"},
        {"cmn", "zip1", "ldr", "[pc,", "umin"}
    );

    // Dynamic tag ops (LOAD_TAG, CMP_ANY, GET_TYPE, SELECT_IF_TRUTHY, JUMP_EQ_TAG, CMP_TAG)
    checkTargets(
        [&](IrBuilder& b)
        {
            IrOp entry = b.block(IrBlockKind::Internal), isVec = b.block(IrBlockKind::Internal), notVec = b.block(IrBlockKind::Internal);
            b.beginBlock(entry);
            IrOp t0 = b.inst(IrCmd::LOAD_TAG, b.vmReg(0));
            b.inst(
                IrCmd::STORE_SPLIT_TVALUE,
                b.vmReg(2),
                b.constTag(tboolean),
                b.inst(IrCmd::CMP_ANY, b.vmReg(0), b.vmReg(1), b.cond(IrCondition::Equal))
            );
            b.inst(IrCmd::STORE_POINTER, b.vmReg(3), b.inst(IrCmd::GET_TYPE, t0));
            b.inst(IrCmd::STORE_TAG, b.vmReg(3), b.constTag(tstring));
            IrOp tv0 = b.inst(IrCmd::LOAD_TVALUE, b.vmReg(0));
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(4), b.inst(IrCmd::SELECT_IF_TRUTHY, tv0, tv0, b.inst(IrCmd::LOAD_TVALUE, b.vmReg(1))));
            b.inst(IrCmd::JUMP_EQ_TAG, t0, b.constTag(tvector), isVec, notVec);
            b.beginBlock(isVec);
            b.inst(IrCmd::RETURN, b.vmReg(2), b.constInt(3));
            b.beginBlock(notVec);
            b.inst(
                IrCmd::STORE_SPLIT_TVALUE,
                b.vmReg(5),
                b.constTag(tboolean),
                b.inst(IrCmd::CMP_TAG, b.inst(IrCmd::LOAD_TAG, b.vmReg(1)), b.constTag(tvector), b.cond(IrCondition::Equal))
            );
            b.inst(IrCmd::RETURN, b.vmReg(2), b.constInt(4));
        },
        {"FFFFFF80h", "FFFFFFC5h"},
        {"lsr"}
    );
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "NaNTagFloatVerifierRejectsUnsafeTValue")
{
    auto expectReject = [&](auto&& emitIr)
    {
        for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::A64})
            lowerForTarget(target, emitIr, true);
    };

    // STORE_TVALUE of untagged ADD_VEC
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp sum = b.inst(IrCmd::ADD_VEC, b.inst(IrCmd::LOAD_TVALUE, b.vmReg(0)), b.inst(IrCmd::LOAD_TVALUE, b.vmReg(1)));
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(2), sum);
            b.inst(IrCmd::RETURN, b.vmReg(2), b.constInt(1));
        }
    );

    // STORE_TVALUE of untagged 4-arg BUILD_VEC with dynamic w
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp f = b.inst(IrCmd::NUM_TO_FLOAT, b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(0)));
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(1), b.inst(IrCmd::BUILD_VEC, f, f, f, f));
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
        }
    );

    // STORE_TVALUE of untagged BUILD_VEC with colliding constant NaN w (0xffffff80 = LUA_TNIL, 0xffffffc5 = LUA_TSTRING)
    for (uint32_t badBits : {0xffffff80u, 0xffffffc5u})
    {
        float badFloat;
        memcpy(&badFloat, &badBits, sizeof(badFloat));
        expectReject(
            [&](IrBuilder& b)
            {
                b.beginBlock(b.block(IrBlockKind::Internal));
                IrOp vec = b.inst(IrCmd::BUILD_VEC, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constDouble(double(badFloat)));
                b.inst(IrCmd::STORE_TVALUE, b.vmReg(0), vec);
                b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
            }
        );
    }

    // STORE_TVALUE of untagged BUFFER_READVECTOR with count == 4
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp buf = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
            IrOp vec = b.inst(IrCmd::BUFFER_READVECTOR, buf, b.constInt(0), b.constTag(tbuffer), b.constInt(4));
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(1), vec);
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
        }
    );

    // SET_UPVALUE of untagged ADD_VEC
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp sum = b.inst(IrCmd::ADD_VEC, b.inst(IrCmd::LOAD_TVALUE, b.vmReg(0)), b.inst(IrCmd::LOAD_TVALUE, b.vmReg(1)));
            b.inst(IrCmd::SET_UPVALUE, b.vmUpvalue(0), sum);
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );

    // SELECT_IF_TRUTHY taking untagged vector operand
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp tv0 = b.inst(IrCmd::LOAD_TVALUE, b.vmReg(0));
            IrOp sum = b.inst(IrCmd::ADD_VEC, tv0, b.inst(IrCmd::LOAD_TVALUE, b.vmReg(1)));
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(2), b.inst(IrCmd::SELECT_IF_TRUTHY, sum, sum, tv0));
            b.inst(IrCmd::RETURN, b.vmReg(2), b.constInt(1));
        }
    );

    // STORE_SPLIT_TVALUE with inline LUA_TVECTOR tag
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(0), b.constTag(tvector), b.constDouble(0.0));
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );

    // Standalone STORE_TAG with split LUA_TBOOLEAN tag (must use STORE_SPLIT_TVALUE)
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            b.inst(IrCmd::STORE_TAG, b.vmReg(0), b.constTag(tboolean));
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );

    // DIV_VEC of constant 0/0 produces NaN in w and must not bypass TAG_VECTOR
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp z1 = b.inst(IrCmd::BUILD_VEC, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constDouble(0.0));
            IrOp z2 = b.inst(IrCmd::BUILD_VEC, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constDouble(0.0));
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(0), b.inst(IrCmd::DIV_VEC, z1, z2));
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );

    // UNM_VEC(ABS_VEC(unknown)) can flip a positive NaN back into a colliding negative qNaN
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp a = b.inst(IrCmd::ABS_VEC, b.inst(IrCmd::LOAD_TVALUE, b.vmReg(0)));
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(1), b.inst(IrCmd::UNM_VEC, a));
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
        }
    );

    // NonNanW * 0.0 and NonNanW * subnormal (1e-40, FTZ/DAZ) can yield Inf * 0 = NaN and must be rejected
    for (double factor : {0.0, 1e-40})
    {
        expectReject(
            [&](IrBuilder& b)
            {
                b.beginBlock(b.block(IrBlockKind::Internal));
                IrOp base = b.inst(IrCmd::BUILD_VEC, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constDouble(4.0));
                IrOp big = b.inst(IrCmd::ADD_VEC, base, b.inst(IrCmd::FLOAT_TO_VEC, b.constDouble(1e38)));
                IrOp nonNan = b.inst(IrCmd::MUL_VEC, big, b.inst(IrCmd::FLOAT_TO_VEC, b.constDouble(10.0)));
                b.inst(IrCmd::STORE_TVALUE, b.vmReg(0), b.inst(IrCmd::MUL_VEC, nonNan, b.inst(IrCmd::FLOAT_TO_VEC, b.constDouble(factor))));
                b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
            }
        );
    }

    // Guard-edge CFG soundness: a finite-vector store AFTER a mid-block guard must NOT propagate to the guard's
    // failure path (reject without TAG_VECTOR; retain TAG_VECTOR with it), while a store BEFORE the guard elides it.
    auto emitGuardEdge = [&](IrBuilder& b, bool storeBeforeGuard, bool tagOnFallback)
    {
        IrOp entry = b.block(IrBlockKind::Internal);
        IrOp cont = b.block(IrBlockKind::Internal);
        IrOp fallback = b.fallbackBlock(0);
        b.beginBlock(entry);
        if (storeBeforeGuard)
        {
            IrOp fin = b.inst(IrCmd::BUILD_VEC, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constDouble(4.0));
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(0), fin);
            b.inst(IrCmd::CHECK_TAG, b.inst(IrCmd::LOAD_TAG, b.vmReg(1)), b.constTag(tnumber), fallback);
        }
        else
        {
            b.inst(IrCmd::CHECK_TAG, b.inst(IrCmd::LOAD_TAG, b.vmReg(0)), b.constTag(tvector), b.vmExit(0));
            b.inst(IrCmd::CHECK_TAG, b.inst(IrCmd::LOAD_TAG, b.vmReg(1)), b.constTag(tnumber), fallback);
            IrOp fin = b.inst(IrCmd::BUILD_VEC, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constDouble(4.0));
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(0), fin);
        }
        b.inst(IrCmd::JUMP, cont);

        b.beginBlock(fallback);
        IrOp v = b.inst(IrCmd::LOAD_TVALUE, b.vmReg(0));
        IrOp u = b.inst(IrCmd::UNM_VEC, b.inst(IrCmd::ABS_VEC, v));
        b.inst(IrCmd::STORE_TVALUE, b.vmReg(0), tagOnFallback ? b.inst(IrCmd::TAG_VECTOR, u) : u);
        b.inst(IrCmd::JUMP, cont);

        b.beginBlock(cont);
        b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
    };

    expectReject(
        [&](IrBuilder& b)
        {
            emitGuardEdge(b, /* storeBeforeGuard= */ false, /* tagOnFallback= */ false);
        }
    );

    for (bool storeBeforeGuard : {false, true})
    {
        for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::A64})
        {
            IrBuilder b(hooks, {});
            b.function.proto = nullptr;
            emitGuardEdge(b, storeBeforeGuard, /* tagOnFallback= */ true);
            updateUseCounts(b.function);

            AssemblyOptions opts = options;
            opts.target = target;
            opts.includeOutlinedCode = true;
            LoweringStats stats;
            std::string res = getAssemblyFromIr(b, opts, &stats);
            INFO(res);
            CHECK_EQ(stats.loweringErrors, 0);
            CHECK_EQ(stats.regAllocErrors, 0);
            CHECK((res.find("TAG_VECTOR") != std::string::npos) == !storeBeforeGuard);
            CHECK((res.find(target == AssemblyOptions::A64 ? "umin" : "vpminud") != std::string::npos) == !storeBeforeGuard);
        }
    }

    // Whitelisted safe producers (ABS_VEC, BUFFER_READVECTOR(3), BUILD_VEC w=0, constant-w ADD_VEC, SELECT_IF_TRUTHY)
    checkTargets(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp tv0 = b.inst(IrCmd::LOAD_TVALUE, b.vmReg(0));
            IrOp a = b.inst(IrCmd::ABS_VEC, tv0);
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(1), a);
            IrOp buf = b.inst(IrCmd::LOAD_POINTER, b.vmReg(2));
            IrOp r3 = b.inst(IrCmd::BUFFER_READVECTOR, buf, b.constInt(0), b.constTag(tbuffer), b.constInt(3));
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(3), r3);
            IrOp b3 = b.inst(IrCmd::BUILD_VEC, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constDouble(0.0));
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(4), b3);
            IrOp sumConstW = b.inst(IrCmd::ADD_VEC, b3, r3);
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(5), b.inst(IrCmd::SELECT_IF_TRUTHY, a, sumConstW, b3));
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(5));
        },
        {},
        {}
    );
}
#endif

#if LUA_VECTOR_DOUBLE == 1
LUAU_FASTFLAG(DebugCodegenLimitRegs)
LUAU_FASTFLAG(DebugCodegenChaosA64)

TEST_CASE_FIXTURE(IrAssemblyFixture, "VectorDoubleLowering")
{
    // 3-lane constant/zero-idiom (+0.0 -> vxorpd/movi, -0.0 preserved), repeated constant reuse on A64, and repeated regs
    checkTargets(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp x = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(0));
            IrOp v0 = b.inst(IrCmd::NEW_VECTOR, x, b.constDouble(0.0), b.constDouble(-0.0));
            b.inst(IrCmd::STORE_POINTER, b.vmReg(1), v0);
            b.inst(IrCmd::STORE_TAG, b.vmReg(1), b.constTag(tvector));
            IrOp vSame = b.inst(IrCmd::NEW_VECTOR, b.constDouble(0.1), b.constDouble(0.1), b.constDouble(0.1));
            b.inst(IrCmd::STORE_POINTER, b.vmReg(2), vSame);
            b.inst(IrCmd::STORE_TAG, b.vmReg(2), b.constTag(tvector));
            IrOp vRep = b.inst(IrCmd::NEW_VECTOR, x, x, x);
            b.inst(IrCmd::STORE_POINTER, b.vmReg(3), vRep);
            b.inst(IrCmd::STORE_TAG, b.vmReg(3), b.constTag(tvector));
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(3));
        },
        {"vxorpd      xmm1,xmm1,xmm1", "vmovsd      xmm2,"},
        {"vxorpd      xmm2,xmm2,xmm2", "vmovsd      xmm3,"},
        {"movi        d1,", "movz        x1,", "fmov        d1,d0", "fmov        d2,d0", "blr"}
    );

#if LUA_VECTOR_SIZE == 4
    // Rotated 4-component NEW_VECTOR (parallel moves and Windows 5th-arg stack spill)
    checkTargets(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp x = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(0));
            IrOp y = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(1));
            IrOp z = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(2));
            IrOp w = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(3));
            IrOp vec = b.inst(IrCmd::NEW_VECTOR, y, z, w, x);
            b.inst(IrCmd::STORE_POINTER, b.vmReg(4), vec);
            b.inst(IrCmd::STORE_TAG, b.vmReg(4), b.constTag(tvector));
            b.inst(IrCmd::RETURN, b.vmReg(4), b.constInt(1));
        },
        {"xmm3"},
        {"[rsp+020h]"},
        {"d3", "blr"}
    );

    // Constant/omitted 4th operand (+0.0 zero-idiom and -0.0 preservation)
    checkTargets(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp x = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(0));
            IrOp y = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(1));
            IrOp v1 = b.inst(IrCmd::NEW_VECTOR, x, y, b.constDouble(3.5), b.constDouble(4.25));
            b.inst(IrCmd::STORE_POINTER, b.vmReg(2), v1);
            b.inst(IrCmd::STORE_TAG, b.vmReg(2), b.constTag(tvector));
            IrOp v2 = b.inst(IrCmd::NEW_VECTOR, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0));
            b.inst(IrCmd::STORE_POINTER, b.vmReg(3), v2);
            b.inst(IrCmd::STORE_TAG, b.vmReg(3), b.constTag(tvector));
            IrOp v3 = b.inst(IrCmd::NEW_VECTOR, x, y, b.constDouble(0.0), b.constDouble(-0.0));
            b.inst(IrCmd::STORE_POINTER, b.vmReg(4), v3);
            b.inst(IrCmd::STORE_TAG, b.vmReg(4), b.constTag(tvector));
            b.inst(IrCmd::RETURN, b.vmReg(2), b.constInt(3));
        },
        {"vxorpd      xmm3,xmm3,xmm3", "vxorpd      xmm2,xmm2,xmm2", "vmovsd      xmm3,"},
        {"vmovsd", "mov         qword ptr [rsp+020h],0", "vxorpd      xmm3,xmm3,xmm3"},
        {"movi        d3,", "movz        x1,"}
    );

    // Non-fmov constants, repeated constant reuse on A64, and repeated register operands across 4 lanes
    checkTargets(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp x = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(0));
            IrOp vConst = b.inst(IrCmd::NEW_VECTOR, b.constDouble(0.1), b.constDouble(0.2), b.constDouble(0.3), b.constDouble(0.4));
            b.inst(IrCmd::STORE_POINTER, b.vmReg(1), vConst);
            b.inst(IrCmd::STORE_TAG, b.vmReg(1), b.constTag(tvector));
            IrOp vSame = b.inst(IrCmd::NEW_VECTOR, b.constDouble(0.1), b.constDouble(0.1), b.constDouble(0.1), b.constDouble(0.1));
            b.inst(IrCmd::STORE_POINTER, b.vmReg(2), vSame);
            b.inst(IrCmd::STORE_TAG, b.vmReg(2), b.constTag(tvector));
            IrOp vRep = b.inst(IrCmd::NEW_VECTOR, x, x, x, x);
            b.inst(IrCmd::STORE_POINTER, b.vmReg(3), vRep);
            b.inst(IrCmd::STORE_TAG, b.vmReg(3), b.constTag(tvector));
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(3));
        },
        {"xmm3"},
        {"[rsp+020h]"},
        {"ldr         d3,", "fmov        d1,d0", "fmov        d2,d0", "fmov        d3,d0", "blr"}
    );

    // Windows x64 5th-arg stack spill under XMM register pressure (mem and reg sources)
    {
        ScopedFastFlag limitRegs{FFlag::DebugCodegenLimitRegs, true};
        std::string assembly = lowerForTarget(
            AssemblyOptions::X64_Windows,
            [&](IrBuilder& b)
            {
                b.beginBlock(b.block(IrBlockKind::Internal));
                IrOp a = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(0));
                IrOp c = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(1));
                IrOp e = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(2));
                IrOp f = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(3));
                IrOp g = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(4));
                IrOp h = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(5));
                IrOp v1 = b.inst(IrCmd::NEW_VECTOR, a, c, e, b.constDouble(4.25));
                b.inst(IrCmd::STORE_POINTER, b.vmReg(6), v1);
                b.inst(IrCmd::STORE_TAG, b.vmReg(6), b.constTag(tvector));
                IrOp v2 = b.inst(IrCmd::NEW_VECTOR, f, g, h, a);
                b.inst(IrCmd::STORE_POINTER, b.vmReg(7), v2);
                b.inst(IrCmd::STORE_TAG, b.vmReg(7), b.constTag(tvector));
                b.inst(IrCmd::RETURN, b.vmReg(6), b.constInt(2));
            }
        );
        CHECK(assembly.find("[rsp+020h]") != std::string::npos);
    }
#endif

    // A64 register-cycle breaking under register pressure (scratch must stay outside d0..d3)
    for (bool chaos : {false, true})
    {
        ScopedFastFlag limitRegs{FFlag::DebugCodegenLimitRegs, true};
        ScopedFastFlag chaosA64{FFlag::DebugCodegenChaosA64, chaos};

        std::string assembly = lowerForTarget(
            AssemblyOptions::A64,
            [&](IrBuilder& b)
            {
                b.beginBlock(b.block(IrBlockKind::Internal));
                IrOp a = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(0));
                IrOp c = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(1));
                IrOp e = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(2));
#if LUA_VECTOR_SIZE == 4
                IrOp f = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(3));
                IrOp vec = b.inst(IrCmd::NEW_VECTOR, c, a, e, f);
#else
                IrOp vec = b.inst(IrCmd::NEW_VECTOR, c, a, e);
#endif
                b.inst(IrCmd::STORE_POINTER, b.vmReg(4), vec);
                b.inst(IrCmd::STORE_TAG, b.vmReg(4), b.constTag(tvector));
                b.inst(IrCmd::RETURN, b.vmReg(4), b.constInt(1));
            }
        );

        size_t blrPos = assembly.find("blr");
        REQUIRE(blrPos != std::string::npos);
        std::string beforeBlr = assembly.substr(0, blrPos);
        int matchedDsts = 0;
        for (const char* dstPat : {"fmov        d0,", "fmov        d1,", "fmov        d2,", "fmov        d3,"})
        {
            size_t first = beforeBlr.find(dstPat);
            if (first != std::string::npos)
            {
                matchedDsts++;
                CHECK(beforeBlr.find(dstPat, first + 1) == std::string::npos);
            }
        }
        CHECK(matchedDsts >= 2);
    }

    // Collectable double-vector tag checks, GET_TYPE, STORE_SPLIT_TVALUE, GC barriers, truthiness, and CMP_TAG/CMP_ANY
    checkTargets(
        [&](IrBuilder& b)
        {
            IrOp bb0 = b.block(IrBlockKind::Internal), bb1 = b.block(IrBlockKind::Internal);
            IrOp bb2 = b.block(IrBlockKind::Internal), bb3 = b.block(IrBlockKind::Internal);
            IrOp bb4 = b.block(IrBlockKind::Internal);
            b.beginBlock(bb0);
            IrOp tag0 = b.inst(IrCmd::LOAD_TAG, b.vmReg(0));
            b.inst(IrCmd::CHECK_TAG, tag0, b.constTag(tvector), b.vmExit(0));
#if LUA_VECTOR_SIZE == 4
            IrOp vec = b.inst(IrCmd::NEW_VECTOR, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constDouble(4.0));
#else
            IrOp vec = b.inst(IrCmd::NEW_VECTOR, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0));
#endif
            b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(3), b.constTag(tvector), vec);
            IrOp tbl = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
            IrOp arrSlot = b.inst(IrCmd::GET_ARR_ADDR, tbl, b.constInt(0));
            b.inst(IrCmd::STORE_SPLIT_TVALUE, arrSlot, b.constTag(tvector), vec, b.constInt(0));
            b.inst(IrCmd::BARRIER_TABLE_FORWARD, tbl, b.vmReg(3), b.constTag(tvector));
            b.inst(IrCmd::BARRIER_TABLE_FORWARD, tbl, b.vmReg(1), b.undef());

            IrOp tag1 = b.inst(IrCmd::LOAD_TAG, b.vmReg(1));
            b.inst(IrCmd::STORE_POINTER, b.vmReg(2), b.inst(IrCmd::GET_TYPE, tag1));
            b.inst(IrCmd::STORE_TAG, b.vmReg(2), b.constTag(tstring));
            IrOp val1 = b.inst(IrCmd::LOAD_INT, b.vmReg(1));
            IrOp notVal = b.inst(IrCmd::NOT_ANY, tag1, val1);
            IrOp cmpTag = b.inst(IrCmd::CMP_TAG, tag1, b.constTag(tvector), b.cond(IrCondition::Equal));
            IrOp cmpAny = b.inst(IrCmd::CMP_ANY, b.vmReg(1), b.vmReg(3), b.cond(IrCondition::Equal));
            b.inst(IrCmd::STORE_INT, b.vmReg(4), b.inst(IrCmd::ADD_INT, b.inst(IrCmd::ADD_INT, notVal, cmpTag), cmpAny));
            b.inst(IrCmd::CHECK_TRUTHY, b.inst(IrCmd::LOAD_TAG, b.vmReg(8)), b.inst(IrCmd::LOAD_INT, b.vmReg(8)), b.vmExit(0));

            IrOp sel = b.inst(
                IrCmd::SELECT_IF_TRUTHY,
                b.inst(IrCmd::LOAD_TVALUE, b.vmReg(6)),
                b.inst(IrCmd::LOAD_TVALUE, b.vmReg(1)),
                b.inst(IrCmd::LOAD_TVALUE, b.vmReg(3))
            );
            b.inst(IrCmd::STORE_TVALUE, b.vmReg(5), sel);
            b.inst(IrCmd::JUMP_EQ_TAG, tag0, tag1, bb1, bb2);

            b.beginBlock(bb1);
            b.inst(IrCmd::JUMP_IF_TRUTHY, b.vmReg(6), bb2, bb3);

            b.beginBlock(bb2);
            b.inst(IrCmd::JUMP_IF_FALSY, b.vmReg(7), bb3, bb4);

            b.beginBlock(bb3);
            b.inst(IrCmd::RETURN, b.vmReg(2), b.constInt(4));

            b.beginBlock(bb4);
            b.inst(IrCmd::RETURN, b.vmReg(5), b.constInt(1));
        },
        {"cmp", "and", "jb", "ja"},
        {"cmp", "and", "jb", "ja"},
        {"cmn", "ubfx", "b.cc", "b.hi", "cset"}
    );

    // verifyTValueSafety must reject inline float vector ops in double NaNTag builds
    for (bool testTagVector : {false, true})
    {
        for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::X64_Windows, AssemblyOptions::A64})
        {
            lowerForTarget(
                target,
                [&](IrBuilder& b)
                {
                    b.beginBlock(b.block(IrBlockKind::Internal));
                    if (testTagVector)
                        b.inst(IrCmd::STORE_TVALUE, b.vmReg(1), b.inst(IrCmd::TAG_VECTOR, b.inst(IrCmd::LOAD_TVALUE, b.vmReg(0))));
                    else
                        b.inst(IrCmd::STORE_VECTOR, b.vmReg(1), b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constTag(tvector));
                    b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
                },
                true
            );
        }
    }
}
#endif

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
    // JUMP_CMP_PROTOID must not load Closure::isC (byte ptr [...+3]) after JUMP_EQ_LCLOSURE
    size_t protoPos = x64Asm.find("JUMP_CMP_PROTOID");
    REQUIRE(protoPos != std::string::npos);
    size_t nextBlockPos = x64Asm.find("bb_2:", protoPos);
    REQUIRE(nextBlockPos != std::string::npos);
    std::string x64ProtoSlice = x64Asm.substr(protoPos, nextBlockPos - protoPos);
    CHECK(x64ProtoSlice.find("byte ptr") == std::string::npos);

    std::string a64Asm = lowerForTarget(AssemblyOptions::A64, emitClosureChecks);
    CHECK(a64Asm.find(a64LclosureNeg) != std::string::npos);
    CHECK(a64Asm.find(a64CclosureNeg) != std::string::npos);
    CHECK(a64Asm.find("orr") != std::string::npos);
    size_t a64ProtoPos = a64Asm.find("JUMP_CMP_PROTOID");
    REQUIRE(a64ProtoPos != std::string::npos);
    size_t a64NextBlockPos = a64Asm.find("bb_2:", a64ProtoPos);
    REQUIRE(a64NextBlockPos != std::string::npos);
    std::string a64ProtoSlice = a64Asm.substr(a64ProtoPos, a64NextBlockPos - a64ProtoPos);
    CHECK(a64ProtoSlice.find("ldrb") == std::string::npos);
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "NaNTagFastUdataX64AndA64")
{
    auto emitFastUdata = [&](IrBuilder& b)
    {
        b.function.envInfo.udataImmutableMask = (1u << 12);

        IrOp entry = b.block(IrBlockKind::Internal);
        IrOp isUd = b.block(IrBlockKind::Internal);
        IrOp done = b.block(IrBlockKind::Internal);

        b.beginBlock(entry);
        // CHECK_TAG(LUA_TUSERDATA) + CHECK_USERDATA_TAG(12) must fuse into CHECK_FAST_UDATA_TAG(R0, 12)
        b.loadAndCheckTag(b.vmReg(0), tuserdata, b.vmExit(0));
        IrOp ud0 = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
        b.inst(IrCmd::CHECK_USERDATA_TAG, ud0, b.constInt(12), b.vmExit(0));

        // NEW_USERDATA(16, 12) + STORE_POINTER + STORE_TAG(tuserdata) must fuse into static fast tag store (0xffffffec)
        IrOp udNew = b.inst(IrCmd::NEW_USERDATA, b.constInt(16), b.constInt(12));
        b.inst(IrCmd::STORE_POINTER, b.vmReg(1), udNew);
        b.inst(IrCmd::STORE_TAG, b.vmReg(1), b.constTag(tuserdata));

        // Also cover generic userdata tag checks, CMP_TAG, GET_TYPE, and cross-tag CMP_ANY
        IrOp t2 = b.inst(IrCmd::LOAD_TAG, b.vmReg(2));
        IrOp cmpUd = b.inst(IrCmd::CMP_TAG, t2, b.constTag(tuserdata), b.cond(IrCondition::Equal));
        b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(3), b.constTag(tboolean), cmpUd);
        IrOp eqAny = b.inst(IrCmd::CMP_ANY, b.vmReg(0), b.vmReg(2), b.cond(IrCondition::Equal));
        b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(4), b.constTag(tboolean), eqAny);
        b.inst(IrCmd::STORE_POINTER, b.vmReg(5), b.inst(IrCmd::GET_TYPE, t2));
        b.inst(IrCmd::STORE_TAG, b.vmReg(5), b.constTag(tstring));
        b.inst(IrCmd::JUMP_EQ_TAG, t2, b.constTag(tuserdata), isUd, done);

        b.beginBlock(isUd);
        b.loadAndCheckTag(b.vmReg(2), tuserdata, b.vmExit(1));
        b.inst(IrCmd::JUMP, done);

        b.beginBlock(done);
        b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(5));
    };

    std::string x64Asm = lowerForTarget(AssemblyOptions::X64_SystemV, emitFastUdata);
    CHECK(x64Asm.find("CHECK_FAST_UDATA_TAG") != std::string::npos);
    CHECK(x64Asm.find("CHECK_USERDATA_TAG") == std::string::npos);
    CHECK(x64Asm.find("FFFFFFECh") != std::string::npos);
    CHECK(x64Asm.find("FFFFFFE0h") != std::string::npos);

    std::string winAsm = lowerForTarget(AssemblyOptions::X64_Windows, emitFastUdata);
    CHECK(winAsm.find("CHECK_FAST_UDATA_TAG") != std::string::npos);
    CHECK(winAsm.find("FFFFFFECh") != std::string::npos);

    std::string a64Asm = lowerForTarget(AssemblyOptions::A64, emitFastUdata);
    CHECK(a64Asm.find("CHECK_FAST_UDATA_TAG") != std::string::npos);
    CHECK(a64Asm.find("CHECK_USERDATA_TAG") == std::string::npos);
    CHECK(a64Asm.find("#20") != std::string::npos); // 0u - 0xffffffec = 20
    CHECK(a64Asm.find("#32") != std::string::npos); // 0u - 0xffffffe0 = 32

    // verifyTValueSafety must reject out-of-range fast userdata tags (>= 32)
    for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::A64})
    {
        lowerForTarget(
            target,
            [&](IrBuilder& b)
            {
                b.beginBlock(b.block(IrBlockKind::Internal));
                b.inst(IrCmd::CHECK_FAST_UDATA_TAG, b.vmReg(0), b.constInt(LUA_UTAG_FAST_LIMIT), b.vmExit(0));
                b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
            },
            true
        );
    }
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "NaNTagFastLudX64AndA64")
{
    auto emitFastLud = [&](IrBuilder& b)
    {
        IrOp entry = b.block(IrBlockKind::Internal);
        IrOp isLud = b.block(IrBlockKind::Internal);
        IrOp done = b.block(IrBlockKind::Internal);

        b.beginBlock(entry);
        IrOp t0 = b.inst(IrCmd::LOAD_TAG, b.vmReg(0));
        b.inst(IrCmd::CHECK_TAG, t0, b.constTag(tlightuserdata), b.vmExit(0));
        IrOp t1 = b.inst(IrCmd::LOAD_TAG, b.vmReg(1));
        IrOp cmpLud = b.inst(IrCmd::CMP_TAG, t1, b.constTag(tlightuserdata), b.cond(IrCondition::Equal));
        b.inst(IrCmd::STORE_SPLIT_TVALUE, b.vmReg(2), b.constTag(tboolean), cmpLud);
        b.inst(IrCmd::STORE_POINTER, b.vmReg(3), b.inst(IrCmd::GET_TYPE, t1));
        b.inst(IrCmd::STORE_TAG, b.vmReg(3), b.constTag(tstring));
        b.inst(IrCmd::JUMP_EQ_TAG, t1, b.constTag(tlightuserdata), isLud, done);

        b.beginBlock(isLud);
        b.inst(IrCmd::JUMP, done);

        b.beginBlock(done);
        b.inst(IrCmd::RETURN, b.vmReg(2), b.constInt(2));
    };

    checkTargets(emitFastLud, {"+060h]", "20h", "FFFFFF82h"}, {"+060h]", "20h", "FFFFFF82h"}, {"#96", "#32", "#126"});
}

TEST_SUITE_END();
