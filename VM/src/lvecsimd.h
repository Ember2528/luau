// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#pragma once

#include "lgc.h"
#include "lnumutils.h"
#include "lobject.h"
#include "lvector.h"

#if LUA_VECTOR_DOUBLE == 0 && (defined(__SSE2__) || (defined(_MSC_VER) && (defined(_M_X64) || _M_IX86_FP >= 2)))
#include <emmintrin.h>
#if defined(__SSE4_1__) || defined(__AVX__)
#include <smmintrin.h>
#endif
#define LUAU_VEC_SIMD_SSE2 1
#else
#define LUAU_VEC_SIMD_SSE2 0
#endif

#if LUA_VECTOR_DOUBLE == 0 && (defined(__aarch64__) || defined(_M_ARM64))
#include <arm_neon.h>
#define LUAU_VEC_SIMD_NEON 1
#else
#define LUAU_VEC_SIMD_NEON 0
#endif

#if LUAU_VEC_SIMD_SSE2
static LUAU_FORCEINLINE __m128 luai_vecpackxy(const TValue* x, const TValue* y)
{
    return _mm_cvtpd_ps(_mm_set_pd(nvalue(y), nvalue(x)));
}

static LUAU_FORCEINLINE void luai_vecstore(TValue* ra, __m128 v)
{
#if defined(__SSE4_1__) || defined(__AVX__)
    const __m128i clamp = _mm_setr_epi32(-1, -1, -1, int(LUA_NANTAG_MAX_INLINE_W));
    _mm_storeu_ps(reinterpret_cast<float*>(ra), _mm_castsi128_ps(_mm_min_epu32(_mm_castps_si128(v), clamp)));
#else
    uint32_t wbits = uint32_t(_mm_cvtsi128_si32(_mm_shuffle_epi32(_mm_castps_si128(v), 0xff)));
    if (LUAU_UNLIKELY(wbits >= LUA_NANTAG_BASE))
    {
        __m128i vi = _mm_castps_si128(v);
        v = _mm_castsi128_ps(_mm_or_si128(_mm_and_si128(vi, _mm_setr_epi32(-1, -1, -1, 0)), _mm_setr_epi32(0, 0, 0, int(LUA_NANTAG_MAX_INLINE_W))));
    }
    _mm_storeu_ps(reinterpret_cast<float*>(ra), v);
#endif
}

static LUAU_FORCEINLINE __m128 luai_vecfloor(__m128 x)
{
#if defined(__SSE4_1__) || defined(__AVX__)
    return _mm_floor_ps(x);
#else
    const __m128 signmask = _mm_set1_ps(-0.0f);
    const __m128 absx = _mm_andnot_ps(signmask, x);
    const __m128 inrange = _mm_cmplt_ps(absx, _mm_set1_ps(8388608.0f));
    const __m128 trunc = _mm_cvtepi32_ps(_mm_cvttps_epi32(x));
    const __m128 adjust = _mm_and_ps(_mm_cmpgt_ps(trunc, x), _mm_set1_ps(1.0f));
    const __m128 floored = _mm_or_ps(_mm_sub_ps(trunc, adjust), _mm_and_ps(x, signmask));
    return _mm_or_ps(_mm_and_ps(inrange, floored), _mm_andnot_ps(inrange, x));
#endif
}

static LUAU_FORCEINLINE void luai_vecadd(lua_State*, TValue* ra, const float* vb, const float* vc)
{
    luai_vecstore(ra, _mm_add_ps(_mm_loadu_ps(vb), _mm_loadu_ps(vc)));
}

static LUAU_FORCEINLINE void luai_vecsub(lua_State*, TValue* ra, const float* vb, const float* vc)
{
    luai_vecstore(ra, _mm_sub_ps(_mm_loadu_ps(vb), _mm_loadu_ps(vc)));
}

static LUAU_FORCEINLINE void luai_vecmul(lua_State*, TValue* ra, const float* vb, const float* vc)
{
    luai_vecstore(ra, _mm_mul_ps(_mm_loadu_ps(vb), _mm_loadu_ps(vc)));
}

static LUAU_FORCEINLINE void luai_vecdiv(lua_State*, TValue* ra, const float* vb, const float* vc)
{
    luai_vecstore(ra, _mm_div_ps(_mm_loadu_ps(vb), _mm_loadu_ps(vc)));
}

static LUAU_FORCEINLINE void luai_vecidiv(lua_State*, TValue* ra, const float* vb, const float* vc)
{
    luai_vecstore(ra, luai_vecfloor(_mm_div_ps(_mm_loadu_ps(vb), _mm_loadu_ps(vc))));
}

static LUAU_FORCEINLINE void luai_vecneg(lua_State*, TValue* ra, const float* vb)
{
    luai_vecstore(ra, _mm_xor_ps(_mm_loadu_ps(vb), _mm_set1_ps(-0.0f)));
}

static LUAU_FORCEINLINE void luai_vecmuls(lua_State*, TValue* ra, const float* vb, float s)
{
    luai_vecstore(ra, _mm_mul_ps(_mm_loadu_ps(vb), _mm_set1_ps(s)));
}

static LUAU_FORCEINLINE void luai_vecdivs(lua_State*, TValue* ra, const float* vb, float s)
{
    luai_vecstore(ra, _mm_div_ps(_mm_loadu_ps(vb), _mm_set1_ps(s)));
}

static LUAU_FORCEINLINE void luai_vecidivs(lua_State*, TValue* ra, const float* vb, float s)
{
    luai_vecstore(ra, luai_vecfloor(_mm_div_ps(_mm_loadu_ps(vb), _mm_set1_ps(s))));
}

static LUAU_FORCEINLINE void luai_vecsmul(lua_State*, TValue* ra, float s, const float* vc)
{
    luai_vecstore(ra, _mm_mul_ps(_mm_set1_ps(s), _mm_loadu_ps(vc)));
}

static LUAU_FORCEINLINE void luai_vecsdiv(lua_State*, TValue* ra, float s, const float* vc)
{
    luai_vecstore(ra, _mm_div_ps(_mm_set1_ps(s), _mm_loadu_ps(vc)));
}

static LUAU_FORCEINLINE void luai_vecsidiv(lua_State*, TValue* ra, float s, const float* vc)
{
    luai_vecstore(ra, luai_vecfloor(_mm_div_ps(_mm_set1_ps(s), _mm_loadu_ps(vc))));
}
#elif LUAU_VEC_SIMD_NEON
static LUAU_FORCEINLINE float32x2_t luai_vecpackxy(const TValue* x, const TValue* y)
{
    return vcvt_f32_f64(vcombine_f64(vdup_n_f64(nvalue(x)), vdup_n_f64(nvalue(y))));
}

static LUAU_FORCEINLINE void luai_vecstore(TValue* ra, float32x4_t v)
{
    const uint32x4_t clamp = {0xffffffffu, 0xffffffffu, 0xffffffffu, LUA_NANTAG_MAX_INLINE_W};
    vst1q_f32(reinterpret_cast<float*>(ra), vreinterpretq_f32_u32(vminq_u32(vreinterpretq_u32_f32(v), clamp)));
}

static LUAU_FORCEINLINE void luai_vecadd(lua_State*, TValue* ra, const float* vb, const float* vc)
{
    luai_vecstore(ra, vaddq_f32(vld1q_f32(vb), vld1q_f32(vc)));
}

static LUAU_FORCEINLINE void luai_vecsub(lua_State*, TValue* ra, const float* vb, const float* vc)
{
    luai_vecstore(ra, vsubq_f32(vld1q_f32(vb), vld1q_f32(vc)));
}

static LUAU_FORCEINLINE void luai_vecmul(lua_State*, TValue* ra, const float* vb, const float* vc)
{
    luai_vecstore(ra, vmulq_f32(vld1q_f32(vb), vld1q_f32(vc)));
}

static LUAU_FORCEINLINE void luai_vecdiv(lua_State*, TValue* ra, const float* vb, const float* vc)
{
    luai_vecstore(ra, vdivq_f32(vld1q_f32(vb), vld1q_f32(vc)));
}

static LUAU_FORCEINLINE void luai_vecidiv(lua_State*, TValue* ra, const float* vb, const float* vc)
{
    luai_vecstore(ra, vrndmq_f32(vdivq_f32(vld1q_f32(vb), vld1q_f32(vc))));
}

static LUAU_FORCEINLINE void luai_vecneg(lua_State*, TValue* ra, const float* vb)
{
    luai_vecstore(ra, vnegq_f32(vld1q_f32(vb)));
}

static LUAU_FORCEINLINE void luai_vecmuls(lua_State*, TValue* ra, const float* vb, float s)
{
    luai_vecstore(ra, vmulq_f32(vld1q_f32(vb), vdupq_n_f32(s)));
}

static LUAU_FORCEINLINE void luai_vecdivs(lua_State*, TValue* ra, const float* vb, float s)
{
    luai_vecstore(ra, vdivq_f32(vld1q_f32(vb), vdupq_n_f32(s)));
}

static LUAU_FORCEINLINE void luai_vecidivs(lua_State*, TValue* ra, const float* vb, float s)
{
    luai_vecstore(ra, vrndmq_f32(vdivq_f32(vld1q_f32(vb), vdupq_n_f32(s))));
}

static LUAU_FORCEINLINE void luai_vecsmul(lua_State*, TValue* ra, float s, const float* vc)
{
    luai_vecstore(ra, vmulq_f32(vdupq_n_f32(s), vld1q_f32(vc)));
}

static LUAU_FORCEINLINE void luai_vecsdiv(lua_State*, TValue* ra, float s, const float* vc)
{
    luai_vecstore(ra, vdivq_f32(vdupq_n_f32(s), vld1q_f32(vc)));
}

static LUAU_FORCEINLINE void luai_vecsidiv(lua_State*, TValue* ra, float s, const float* vc)
{
    luai_vecstore(ra, vrndmq_f32(vdivq_f32(vdupq_n_f32(s), vld1q_f32(vc))));
}
#else
static LUAU_FORCEINLINE void luai_vecadd(lua_State* L, TValue* ra, const LUA_VECTOR_TYPE* vb, const LUA_VECTOR_TYPE* vc)
{
    setvvalue(L, ra, vb[0] + vc[0], vb[1] + vc[1], vb[2] + vc[2], vb[3] + vc[3]);
}

static LUAU_FORCEINLINE void luai_vecsub(lua_State* L, TValue* ra, const LUA_VECTOR_TYPE* vb, const LUA_VECTOR_TYPE* vc)
{
    setvvalue(L, ra, vb[0] - vc[0], vb[1] - vc[1], vb[2] - vc[2], vb[3] - vc[3]);
}

static LUAU_FORCEINLINE void luai_vecmul(lua_State* L, TValue* ra, const LUA_VECTOR_TYPE* vb, const LUA_VECTOR_TYPE* vc)
{
    setvvalue(L, ra, vb[0] * vc[0], vb[1] * vc[1], vb[2] * vc[2], vb[3] * vc[3]);
}

static LUAU_FORCEINLINE void luai_vecdiv(lua_State* L, TValue* ra, const LUA_VECTOR_TYPE* vb, const LUA_VECTOR_TYPE* vc)
{
    setvvalue(L, ra, vb[0] / vc[0], vb[1] / vc[1], vb[2] / vc[2], vb[3] / vc[3]);
}

static LUAU_FORCEINLINE LUA_VECTOR_TYPE luai_vecidivlane(LUA_VECTOR_TYPE a, LUA_VECTOR_TYPE b)
{
#if LUA_VECTOR_DOUBLE == 0
    return floorf(a / b);
#else
    return LUA_VECTOR_TYPE(luai_numidiv(a, b));
#endif
}

static LUAU_FORCEINLINE void luai_vecidiv(lua_State* L, TValue* ra, const LUA_VECTOR_TYPE* vb, const LUA_VECTOR_TYPE* vc)
{
    setvvalue(L, ra, luai_vecidivlane(vb[0], vc[0]), luai_vecidivlane(vb[1], vc[1]), luai_vecidivlane(vb[2], vc[2]), luai_vecidivlane(vb[3], vc[3]));
}

static LUAU_FORCEINLINE void luai_vecneg(lua_State* L, TValue* ra, const LUA_VECTOR_TYPE* vb)
{
    setvvalue(L, ra, -vb[0], -vb[1], -vb[2], -vb[3]);
}

static LUAU_FORCEINLINE void luai_vecmuls(lua_State* L, TValue* ra, const LUA_VECTOR_TYPE* vb, LUA_VECTOR_TYPE s)
{
    setvvalue(L, ra, vb[0] * s, vb[1] * s, vb[2] * s, vb[3] * s);
}

static LUAU_FORCEINLINE void luai_vecdivs(lua_State* L, TValue* ra, const LUA_VECTOR_TYPE* vb, LUA_VECTOR_TYPE s)
{
    setvvalue(L, ra, vb[0] / s, vb[1] / s, vb[2] / s, vb[3] / s);
}

static LUAU_FORCEINLINE void luai_vecidivs(lua_State* L, TValue* ra, const LUA_VECTOR_TYPE* vb, LUA_VECTOR_TYPE s)
{
    setvvalue(L, ra, luai_vecidivlane(vb[0], s), luai_vecidivlane(vb[1], s), luai_vecidivlane(vb[2], s), luai_vecidivlane(vb[3], s));
}

static LUAU_FORCEINLINE void luai_vecsmul(lua_State* L, TValue* ra, LUA_VECTOR_TYPE s, const LUA_VECTOR_TYPE* vc)
{
    setvvalue(L, ra, s * vc[0], s * vc[1], s * vc[2], s * vc[3]);
}

static LUAU_FORCEINLINE void luai_vecsdiv(lua_State* L, TValue* ra, LUA_VECTOR_TYPE s, const LUA_VECTOR_TYPE* vc)
{
    setvvalue(L, ra, s / vc[0], s / vc[1], s / vc[2], s / vc[3]);
}

static LUAU_FORCEINLINE void luai_vecsidiv(lua_State* L, TValue* ra, LUA_VECTOR_TYPE s, const LUA_VECTOR_TYPE* vc)
{
    setvvalue(L, ra, luai_vecidivlane(s, vc[0]), luai_vecidivlane(s, vc[1]), luai_vecidivlane(s, vc[2]), luai_vecidivlane(s, vc[3]));
}
#endif
