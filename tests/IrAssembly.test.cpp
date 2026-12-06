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

#if LUA_VECTOR_DOUBLE == 1
// Shared owner-local double copyVec2* helpers emit 17 label IDs after baseline ModuleHelpers.
static void normalizeDoubleVecHelperLabels(std::string& text)
{
    std::string result;
    result.reserve(text.size());

    size_t pos = 0;
    while (pos < text.size())
    {
        size_t match = text.find(".L", pos);
        if (match == std::string::npos)
        {
            result.append(text, pos, text.size() - pos);
            break;
        }

        result.append(text, pos, match - pos);
        size_t numStart = match + 2;
        size_t numEnd = numStart;
        while (numEnd < text.size() && text[numEnd] >= '0' && text[numEnd] <= '9')
            ++numEnd;

        if (numEnd > numStart && (match == 0 || text[match - 1] == '\n' || text[match - 1] == ' ' || text[match - 1] == ','))
        {
            int labelId = std::stoi(text.substr(numStart, numEnd - numStart));
            if (labelId >= 28)
                labelId -= 17;
            result += ".L" + std::to_string(labelId);
        }
        else
        {
            result.append(text, match, numEnd - match);
        }

        pos = numEnd;
    }

    text = std::move(result);
}
#endif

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
#if LUA_VECTOR_DOUBLE == 1
        normalizeDoubleVecHelperLabels(text);
#endif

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
    int tobject = parseTagName("tobject");

    template<typename Fn>
    void expectReject(Fn&& emitBad)
    {
        for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::A64})
            lowerForTarget(target, emitBad, true);
    }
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
)"
#if LUA_VECTOR_DOUBLE == 1
        R"(.L22:
 ud2

)"
#else
        R"(.L18:
 ud2

)"
#endif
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
)"
#if LUA_VECTOR_DOUBLE == 1
        R"(.L22:
 ud2

)"
#else
        R"(.L18:
 ud2

)"
#endif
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
    options.includeOutlinedCode = true;

    // Owner-local STORE_DOUBLE_VEC: +0.0 immediate zero store (mov qword 0 / str xzr), -0.0 preserved, repeated non-zero constant dedup,
    // repeated register operands, and EnsureStackLanes cold stub without stack pointer adjustment
    checkTargets(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp x = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(0));
            b.inst(IrCmd::STORE_DOUBLE_VEC, b.vmReg(1), x, b.constDouble(0.0), b.constDouble(-0.0), b.constDouble(0.0));
            b.inst(IrCmd::STORE_DOUBLE_VEC, b.vmReg(2), b.constDouble(0.1), b.constDouble(0.1), b.constDouble(0.1), b.constDouble(0.1));
            b.inst(IrCmd::STORE_DOUBLE_VEC, b.vmReg(3), x, x, x, x);
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(3));
        },
        {"mov         qword ptr [", ",0", "vmovsd", "; owner-local double vector cold stubs", "call"},
        {"mov         qword ptr [", ",0", "vmovsd", "; owner-local double vector cold stubs", "call"},
        {"str         xzr,", "cbz", "; owner-local double vector cold stubs", "blr"}
    );

    // 4-component rotated register operands under DebugCodegenLimitRegs and ChaosA64
    for (bool chaos : {false, true})
    {
        ScopedFastFlag limitRegs{FFlag::DebugCodegenLimitRegs, true};
        ScopedFastFlag chaosA64{FFlag::DebugCodegenChaosA64, chaos};

        for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::X64_Windows, AssemblyOptions::A64})
        {
            std::string assembly = lowerForTarget(
                target,
                [&](IrBuilder& b)
                {
                    b.beginBlock(b.block(IrBlockKind::Internal));
                    IrOp a = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(0));
                    IrOp c = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(1));
                    IrOp e = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(2));
                    IrOp f = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(3));
                    b.inst(IrCmd::STORE_DOUBLE_VEC, b.vmReg(4), c, a, e, f);
                    b.inst(IrCmd::RETURN, b.vmReg(4), b.constInt(1));
                }
            );
            CHECK(assembly.find("; owner-local double vector cold stubs") != std::string::npos);
        }
    }

    // Owner-local double-vector tag checks, GET_TABLE_ARR_LANES, polymorphic & heap STORE_TVALUE, SET_UPVALUE, GET_TYPE, truthiness, and
    // CMP_TAG/CMP_ANY
    checkTargets(
        [&](IrBuilder& b)
        {
            IrOp bb0 = b.block(IrBlockKind::Internal), bb1 = b.block(IrBlockKind::Internal);
            IrOp bb2 = b.block(IrBlockKind::Internal), bb3 = b.block(IrBlockKind::Internal);
            IrOp bb4 = b.block(IrBlockKind::Internal);
            b.beginBlock(bb0);
            IrOp tag0 = b.inst(IrCmd::LOAD_TAG, b.vmReg(0));
            b.inst(IrCmd::CHECK_TAG, tag0, b.constTag(tvector), b.vmExit(0));
            b.inst(IrCmd::STORE_DOUBLE_VEC, b.vmReg(3), b.constDouble(1.0), b.constDouble(2.0), b.constDouble(3.0), b.constDouble(4.0));
            IrOp tbl = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
            IrOp arrLanes = b.inst(IrCmd::GET_TABLE_ARR_LANES, tbl);
            IrOp arrSlot = b.inst(IrCmd::GET_ARR_ADDR, tbl, b.constInt(0));
            IrOp vecTv = b.inst(IrCmd::LOAD_TVALUE, b.vmReg(3));
            b.inst(IrCmd::STORE_TVALUE, arrSlot, vecTv, b.constInt(0), tbl, b.constInt(int(StoreOwnerKind::TableArr)), arrLanes);
            b.inst(IrCmd::SET_UPVALUE, b.vmUpvalue(0), vecTv, b.undef());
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

    const char* lclosureHex = "FFFFFFC7h";
    const char* a64LclosureNeg = "#57";
    const char* a64CclosureNeg = "#41";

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
#if LUA_VECTOR_DOUBLE == 1
        b.inst(IrCmd::STORE_TVALUE, memAddr, memVal, b.constInt(0), objPtr, b.constInt(int(StoreOwnerKind::Object)));
#else
        b.inst(IrCmd::STORE_TVALUE, memAddr, memVal);
#endif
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
#if LUA_VECTOR_DOUBLE == 1
        b.inst(IrCmd::STORE_TVALUE, privAddr2, writeVal, b.constInt(0), obj, b.constInt(int(StoreOwnerKind::Object)));
#else
        b.inst(IrCmd::STORE_TVALUE, privAddr2, writeVal);
#endif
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
        // high tag 100 -> UDATA_EXTRA (0xffffffd8 float / 0xffffffd7 double) + extra byte check (100 = 0x64)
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

        // 3. UDATA_EXTRA fusion (utag=100 -> byte[extra] == 100)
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
    CHECK(x64Asm.find("CHECK_USERDATA_TAG") == std::string::npos);
    std::string a64Asm = lowerForTarget(AssemblyOptions::A64, emitFastUdataAndLud);
    CHECK(a64Asm.find("CHECK_USERDATA_TAG") == std::string::npos);

    // verifyTValueSafety must reject out-of-range CHECK_FAST_UDATA_TAG (>= LUA_UTAG_FAST_SLOTS) and CHECK_FAST_LUD_TAG (>= 32)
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
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "NaNTagFatHandleInlineFieldsAndCmpAnyX64AndA64")
{
    auto emitAll = [&](IrBuilder& b)
    {
        b.function.envInfo.setUdataImmutable(2, /*fastSlot=*/0, /*caps=*/VmEnvironmentInfo::kUdataCapNoMt);

        IrOp entry = b.block(IrBlockKind::Internal);
        b.beginBlock(entry);

        // 1. Fat-handle kind guard + LOAD_INLINE_INT (widths 1, 2, 4 including non-4-aligned offsets)
        b.inst(IrCmd::CHECK_FATHANDLE_KIND, b.vmReg(0), b.constInt(5), b.vmExit(0));
        IrOp subid = b.inst(IrCmd::LOAD_INLINE_INT, b.vmReg(0), b.constInt(8), b.constInt(4));
        IrOp u16v = b.inst(IrCmd::LOAD_INLINE_INT, b.vmReg(1), b.constInt(6), b.constInt(2));
        IrOp u8v = b.inst(IrCmd::LOAD_INLINE_INT, b.vmReg(1), b.constInt(9), b.constInt(1));
        IrOp sum = b.inst(IrCmd::ADD_INT, subid, b.inst(IrCmd::ADD_INT, u16v, u8v));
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

    checkTargets(emitAll, {"FFFFFFF5h", "200h", "movzx"}, {"FFFFFFF5h", "200h", "movzx"}, {"#11", "ldrh", "ldrb", "tbz"});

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
}

#if LUA_VECTOR_DOUBLE == 1
TEST_CASE_FIXTURE(IrAssemblyFixture, "OwnerLocalDoublesColdStubsAndVerifier")
{
    options.includeOutlinedCode = true;

    // 1. Consecutive STORE_DOUBLE_VEC to same register annotates 2nd store with DoubleVecHint::Vector
    // (only 1 cold stub call is emitted across both stores, and zero rsp/sp adjustment inside stubs)
    for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::X64_Windows, AssemblyOptions::A64})
    {
        std::string assembly = lowerForTarget(
            target,
            [&](IrBuilder& b)
            {
                b.beginBlock(b.block(IrBlockKind::Internal));
                IrOp x = b.inst(IrCmd::LOAD_DOUBLE, b.vmReg(0));
                b.inst(IrCmd::STORE_DOUBLE_VEC, b.vmReg(1), x, b.constDouble(1.0), b.constDouble(2.0), b.constDouble(0.0));
                b.inst(IrCmd::STORE_DOUBLE_VEC, b.vmReg(1), x, b.constDouble(3.0), b.constDouble(4.0), b.constDouble(5.0));
                b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
            }
        );
        size_t stubsPos = assembly.find("; owner-local double vector cold stubs");
        REQUIRE(stubsPos != std::string::npos);
        std::string stubs = assembly.substr(stubsPos);
        const char* callToken = target == AssemblyOptions::A64 ? "blr" : "call";
        size_t firstCall = stubs.find(callToken);
        REQUIRE(firstCall != std::string::npos);
        // Second STORE_DOUBLE_VEC overwrites in-place with no EnsureStackLanes stub
        CHECK(stubs.find(callToken, firstCall + 1) == std::string::npos);
        // Cold stubs must never modify rsp/sp (fixed unwind frame invariant)
        CHECK(stubs.find("sub         rsp") == std::string::npos);
        CHECK(stubs.find("sub         sp") == std::string::npos);
    }

    // 2. All CopyVec2* owner kinds (Stack, TableArr MRU, TableNode, TableGeneric, Closure, Object, Upval) + GET_TABLE_ARR_LANES
    // under normal and LimitRegs/ChaosA64 pressure across SystemV, Windows, and A64
    for (bool limit : {false, true})
    {
        ScopedFastFlag limitRegs{FFlag::DebugCodegenLimitRegs, limit};
        ScopedFastFlag chaosA64{FFlag::DebugCodegenChaosA64, limit};

        checkTargets(
            [&](IrBuilder& b)
            {
                b.beginBlock(b.block(IrBlockKind::Internal));
                IrOp tbl = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
                IrOp cl = b.inst(IrCmd::LOAD_POINTER, b.vmReg(1));
                IrOp obj = b.inst(IrCmd::LOAD_POINTER, b.vmReg(2));
                IrOp val = b.inst(IrCmd::LOAD_TVALUE, b.vmReg(3));

                // Stack polymorphic store
                b.inst(IrCmd::STORE_TVALUE, b.vmReg(4), val);
                // TableArr store without pre-hoisted lanes (MRU inline + cold fallback)
                IrOp arrAddr = b.inst(IrCmd::GET_ARR_ADDR, tbl, b.constInt(0));
                b.inst(IrCmd::STORE_TVALUE, arrAddr, val, b.constInt(0), tbl, b.constInt(int(StoreOwnerKind::TableArr)));
                // TableArr store with pre-hoisted GET_TABLE_ARR_LANES
                IrOp lanes = b.inst(IrCmd::GET_TABLE_ARR_LANES, tbl);
                b.inst(IrCmd::STORE_TVALUE, arrAddr, val, b.constInt(16), tbl, b.constInt(int(StoreOwnerKind::TableArr)), lanes);
                // TableNode store
                IrOp nodeAddr = b.inst(IrCmd::GET_SLOT_NODE_ADDR, tbl, b.constUint(0), b.vmConst(0));
                b.inst(IrCmd::STORE_TVALUE, nodeAddr, val, b.constInt(0), tbl, b.constInt(int(StoreOwnerKind::TableNode)));
                // TableGeneric store
                IrOp idx = b.inst(IrCmd::LOAD_INT, b.vmReg(5));
                IrOp setNumAddr = b.inst(IrCmd::TABLE_SETNUM, tbl, idx);
                b.inst(IrCmd::STORE_TVALUE, setNumAddr, val, b.constInt(0), tbl, b.constInt(int(StoreOwnerKind::TableGeneric)));
                // Closure store
                IrOp upAddr = b.inst(IrCmd::GET_CLOSURE_UPVAL_ADDR, cl, b.vmUpvalue(0));
                b.inst(IrCmd::STORE_TVALUE, upAddr, val, b.constInt(0), cl, b.constInt(int(StoreOwnerKind::Closure)));
                // Object store
                IrOp memAddr = b.inst(IrCmd::GET_OBJECT_MEMBER_ADDR, obj, b.constInt(0));
                b.inst(IrCmd::STORE_TVALUE, memAddr, val, b.constInt(0), obj, b.constInt(int(StoreOwnerKind::Object)));
                // SET_UPVALUE
                b.inst(IrCmd::SET_UPVALUE, b.vmUpvalue(0), val, b.undef());

                b.inst(IrCmd::RETURN, b.vmReg(4), b.constInt(1));
            },
            {"; owner-local double vector cold stubs", "vpextrd", "FFFFFF84h", "call"},
            {"; owner-local double vector cold stubs", "vpextrd", "FFFFFF84h", "call"},
            {"; owner-local double vector cold stubs", "umov", "#124", "blr"}
        );
    }

    // Verify shared module-level copyVec2* helpers across SysV, Windows, and A64:
    // fixed-frame unwind safety (no rsp/sp shift), shared helper bodies, compact callsite stubs, and A64 64-bit tag loads.
    for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::X64_Windows, AssemblyOptions::A64})
    {
        std::string assembly = lowerForTarget(
            target,
            [&](IrBuilder& b)
            {
                b.beginBlock(b.block(IrBlockKind::Internal));
                IrOp tbl = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
                IrOp val = b.inst(IrCmd::LOAD_TVALUE, b.vmReg(1));
                b.inst(IrCmd::STORE_TVALUE, b.vmReg(2), val);
                IrOp arrAddr = b.inst(IrCmd::GET_ARR_ADDR, tbl, b.constInt(0));
                b.inst(IrCmd::STORE_TVALUE, arrAddr, val, b.constInt(0), tbl, b.constInt(int(StoreOwnerKind::TableArr)));
                b.inst(IrCmd::SET_UPVALUE, b.vmUpvalue(0), val, b.undef());
                b.inst(IrCmd::RETURN, b.vmReg(2), b.constInt(1));
            }
        );

        CHECK(assembly.find("; copyVec2Stack") != std::string::npos);
        CHECK(assembly.find("; copyVec2TableArr") != std::string::npos);
        CHECK(assembly.find("; copyVec2TableArrWithLanes") != std::string::npos);
        CHECK(assembly.find("; copyVec2TableNode") != std::string::npos);
        CHECK(assembly.find("; copyVec2TableGeneric") != std::string::npos);
        CHECK(assembly.find("; copyVec2Closure") != std::string::npos);
        CHECK(assembly.find("; copyVec2Object") != std::string::npos);
        CHECK(assembly.find("; copyVec2Upval") != std::string::npos);
        CHECK(assembly.find("sub         rsp") == std::string::npos);
        CHECK(assembly.find("sub         sp") == std::string::npos);

        size_t stubsPos = assembly.find("; owner-local double vector cold stubs");
        REQUIRE(stubsPos != std::string::npos);
        std::string stubs = assembly.substr(stubsPos);
        if (target == AssemblyOptions::A64)
        {
            CHECK(stubs.find("blr") == std::string::npos);
            CHECK(stubs.find("bl ") != std::string::npos);
            size_t stackPos = assembly.find("; copyVec2Stack");
            size_t slowPos = assembly.find("; copyVec2HeapSlow");
            REQUIRE(stackPos != std::string::npos);
            REQUIRE(slowPos != std::string::npos);
            std::string helperFast = assembly.substr(stackPos, slowPos - stackPos);
            CHECK(helperFast.find("lsr") != std::string::npos);
            CHECK(helperFast.find("ldr         w") == std::string::npos);
        }
        else
        {
            CHECK(stubs.find("call") == std::string::npos);
            CHECK(stubs.find("jmp") != std::string::npos);
        }
    }

    // 3. Negative verifyTValueSafety checks for owner-local double invariants
    auto expectReject = [&](auto&& emitBad)
    {
        for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::X64_Windows, AssemblyOptions::A64})
            lowerForTarget(target, emitBad, true);
    };

    // Heap STORE_TVALUE missing (owner, StoreOwnerKind)
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp tbl = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
            IrOp arrAddr = b.inst(IrCmd::GET_ARR_ADDR, tbl, b.constInt(0));
            IrOp val = b.inst(IrCmd::LOAD_TVALUE, b.vmReg(1));
            b.inst(IrCmd::STORE_TVALUE, arrAddr, val, b.constInt(0));
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );

    // Heap STORE_TVALUE with invalid StoreOwnerKind
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp tbl = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
            IrOp arrAddr = b.inst(IrCmd::GET_ARR_ADDR, tbl, b.constInt(0));
            IrOp val = b.inst(IrCmd::LOAD_TVALUE, b.vmReg(1));
            b.inst(IrCmd::STORE_TVALUE, arrAddr, val, b.constInt(0), tbl, b.constInt(99));
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );

    // Heap STORE_TVALUE with OP_F not pointing to GET_TABLE_ARR_LANES
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp tbl = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
            IrOp arrAddr = b.inst(IrCmd::GET_ARR_ADDR, tbl, b.constInt(0));
            IrOp val = b.inst(IrCmd::LOAD_TVALUE, b.vmReg(1));
            b.inst(IrCmd::STORE_TVALUE, arrAddr, val, b.constInt(0), tbl, b.constInt(int(StoreOwnerKind::TableArr)), tbl);
            b.inst(IrCmd::RETURN, b.vmReg(0), b.constInt(1));
        }
    );

    // STORE_DOUBLE_VEC with non-Double operand
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp iv = b.inst(IrCmd::LOAD_INT, b.vmReg(0));
            b.inst(IrCmd::STORE_DOUBLE_VEC, b.vmReg(1), iv, b.constDouble(0.0), b.constDouble(0.0), b.constDouble(0.0));
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
        }
    );

    // GET_TABLE_ARR_LANES with non-Pointer operand
    expectReject(
        [&](IrBuilder& b)
        {
            b.beginBlock(b.block(IrBlockKind::Internal));
            IrOp iv = b.inst(IrCmd::LOAD_INT, b.vmReg(0));
            IrOp lanes = b.inst(IrCmd::GET_TABLE_ARR_LANES, iv);
            b.inst(IrCmd::STORE_POINTER, b.vmReg(1), lanes);
            b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
        }
    );
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "OwnerLocalDoublesTagReuseAndBarrierInst")
{
    auto countSubstr = [](const std::string& haystack, const std::string& needle)
    {
        size_t count = 0;
        size_t pos = 0;
        while ((pos = haystack.find(needle, pos)) != std::string::npos)
        {
            ++count;
            pos += needle.size();
        }
        return count;
    };

    // 1. Live cached LOAD_TAG register is reused by STORE_TVALUE tag guard (no duplicate vpextrd / umov)
    auto emitCachedTag = [&](IrBuilder& b)
    {
        b.beginBlock(b.block(IrBlockKind::Internal));
        IrOp v = b.inst(IrCmd::LOAD_TVALUE, b.vmReg(0));
        IrOp tag = b.inst(IrCmd::LOAD_TAG, v);
        b.inst(IrCmd::STORE_TVALUE, b.vmReg(1), v);
        b.inst(IrCmd::CHECK_TAG, tag, b.constTag(tnumber), b.vmExit(0));
        b.inst(IrCmd::RETURN, b.vmReg(1), b.constInt(1));
    };

    for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::X64_Windows, AssemblyOptions::A64})
    {
        for (bool limit : {false, true})
        {
            ScopedFastFlag limitRegs{FFlag::DebugCodegenLimitRegs, limit};
            ScopedFastFlag chaosA64{FFlag::DebugCodegenChaosA64, limit};
            std::string asmOut = lowerForTarget(target, emitCachedTag);
            INFO(asmOut);
            if (!limit)
            {
                if (target == AssemblyOptions::A64)
                    CHECK_EQ(countSubstr(asmOut, "umov"), 1u);
                else
                    CHECK_EQ(countSubstr(asmOut, "vpextrd"), 1u);
            }
        }
    }

    // 2. X64 memory-direct tag compare skips vpextrd for uncached LOAD_TVALUE from stack/const/live-ptr,
    //    and BARRIER_TABLE_FORWARD + BARRIER_OBJ support Inst (IrValueKind::Tvalue) OP_B on x64 & A64
    auto emitMemTagAndBarrier = [&](IrBuilder& b)
    {
        b.beginBlock(b.block(IrBlockKind::Internal));
        IrOp tbl = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
        IrOp v = b.inst(IrCmd::LOAD_TVALUE, b.vmReg(1));
        b.inst(IrCmd::STORE_TVALUE, b.vmReg(2), v);
        b.inst(IrCmd::BARRIER_TABLE_FORWARD, tbl, v, b.undef());
        b.inst(IrCmd::BARRIER_OBJ, tbl, v, b.undef());
        b.inst(IrCmd::RETURN, b.vmReg(2), b.constInt(1));
    };

    for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::X64_Windows, AssemblyOptions::A64})
    {
        for (bool limit : {false, true})
        {
            ScopedFastFlag limitRegs{FFlag::DebugCodegenLimitRegs, limit};
            ScopedFastFlag chaosA64{FFlag::DebugCodegenChaosA64, limit};
            std::string asmOut = lowerForTarget(target, emitMemTagAndBarrier);
            INFO(asmOut);
            CHECK((asmOut.find("call") != std::string::npos || asmOut.find("blr") != std::string::npos));

            // Verify STORE_TVALUE R2, v itself did not emit vpextrd when v came from R1: only the 2 barriers emit vpextrd on x64
            if (!limit && target != AssemblyOptions::A64)
                CHECK_EQ(countSubstr(asmOut, "vpextrd"), 2u);
        }
    }
}

TEST_CASE_FIXTURE(IrAssemblyFixture, "DenseDoubleVectorLoweringAndLimitRegs")
{
    auto emitDenseOps = [&](IrBuilder& b)
    {
        IrOp entry = b.block(IrBlockKind::Internal);
        IrOp fb = b.fallbackBlock(0);
        IrOp next = b.block(IrBlockKind::Internal);
        IrOp exitBlk = b.block(IrBlockKind::Internal);

        b.beginBlock(entry);
        IrOp tbl = b.inst(IrCmd::LOAD_POINTER, b.vmReg(0));
        IrOp idx = b.inst(IrCmd::LOAD_INT, b.vmReg(1));
        b.inst(IrCmd::GET_DENSE_VEC, tbl, idx, b.vmReg(2), fb);
        b.inst(IrCmd::SET_DENSE_VEC, tbl, b.constInt(3), b.vmReg(2), fb);
        b.inst(IrCmd::GET_DENSE_VEC, tbl, b.constInt(200), b.vmReg(3), fb);
        b.inst(IrCmd::GET_DENSE_VEC, tbl, b.constInt(100000000), b.vmReg(4), fb);
        b.inst(IrCmd::SET_DENSE_VEC, tbl, idx, b.vmReg(3), fb);
        b.inst(IrCmd::JUMP_IF_DENSE_VEC, tbl, next, exitBlk);

        b.beginBlock(next);
        b.inst(IrCmd::RETURN, b.vmReg(3), b.constInt(1));

        b.beginBlock(exitBlk);
        b.inst(IrCmd::RETURN, b.vmReg(2), b.constInt(1));

        b.beginBlock(fb);
        b.inst(IrCmd::SET_SAVEDPC, b.constUint(1));
        b.inst(IrCmd::GET_TABLE, b.vmReg(2), b.vmReg(0), b.vmReg(1));
        b.inst(IrCmd::JUMP, exitBlk);
    };

    for (AssemblyOptions::Target target : {AssemblyOptions::X64_SystemV, AssemblyOptions::X64_Windows, AssemblyOptions::A64})
    {
        for (bool limit : {false, true})
        {
            ScopedFastFlag limitRegs{FFlag::DebugCodegenLimitRegs, limit};
            ScopedFastFlag chaosA64{FFlag::DebugCodegenChaosA64, limit};
            std::string asmOut = lowerForTarget(target, emitDenseOps);
            INFO(asmOut);
            CHECK(!asmOut.empty());
            if (target == AssemblyOptions::A64)
            {
                CHECK((asmOut.find("tbz") != std::string::npos || asmOut.find("tbnz") != std::string::npos));
                CHECK(asmOut.find("movz") != std::string::npos);
                CHECK(asmOut.find("movk") != std::string::npos);
            }
            else
            {
                CHECK(asmOut.find("vzeroupper") == std::string::npos);
                CHECK(asmOut.find("ymm") == std::string::npos);
                CHECK(asmOut.find("vmovupd") != std::string::npos);
                CHECK(asmOut.find("FFF8000000000001h") != std::string::npos);
            }
        }
    }
}
#endif

TEST_SUITE_END();
