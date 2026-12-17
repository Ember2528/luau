// This file is part of the Luau programming language and is licensed under MIT License; see LICENSE.txt for details
#pragma once

#include "lgc.h"
#include "lnumutils.h"
#include "lobject.h"
#include "lmem.h"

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
#if defined(_MSC_VER)
#include <arm64_neon.h>
#else
#include <arm_neon.h>
#endif
#define LUAU_VEC_SIMD_NEON 1
#else
#define LUAU_VEC_SIMD_NEON 0
#endif

#if LUA_VECTOR_DOUBLE == 1
#if defined(__AVX__)
#include <immintrin.h>
#define LUAU_VEC_DSIMD_AVX 1
#define LUAU_VEC_DSIMD_SSE2 1
#define LUAU_VEC_DSIMD_NEON 0
#elif defined(__SSE2__) || (defined(_MSC_VER) && (defined(_M_X64) || _M_IX86_FP >= 2))
#include <emmintrin.h>
#if defined(__SSE4_1__)
#include <smmintrin.h>
#endif
#define LUAU_VEC_DSIMD_AVX 0
#define LUAU_VEC_DSIMD_SSE2 1
#define LUAU_VEC_DSIMD_NEON 0
#elif defined(__aarch64__) || defined(_M_ARM64)
#if defined(_MSC_VER)
#include <arm64_neon.h>
#else
#include <arm_neon.h>
#endif
#define LUAU_VEC_DSIMD_AVX 0
#define LUAU_VEC_DSIMD_SSE2 0
#define LUAU_VEC_DSIMD_NEON 1
#else
#define LUAU_VEC_DSIMD_AVX 0
#define LUAU_VEC_DSIMD_SSE2 0
#define LUAU_VEC_DSIMD_NEON 0
#endif
#else
#define LUAU_VEC_DSIMD_AVX 0
#define LUAU_VEC_DSIMD_SSE2 0
#define LUAU_VEC_DSIMD_NEON 0
#endif

#if LUAU_VEC_SIMD_SSE2 || (LUAU_VEC_DSIMD_SSE2 && !(LUAU_VEC_DSIMD_AVX && LUA_VECTOR_SIZE == 4))
static LUAU_FORCEINLINE __m128d luai_vecfloor_pd(__m128d x)
{
#if defined(__SSE4_1__) || defined(__AVX__)
    return _mm_floor_pd(x);
#else
    double tmp[2];
    _mm_storeu_pd(tmp, x);
    return _mm_set_pd(floor(tmp[1]), floor(tmp[0]));
#endif
}
#endif

#if LUA_VECTOR_DOUBLE == 1
static LUAU_FORCEINLINE double* luai_vecprepdest(lua_State* L, TValue* ra)
{
    if (LUAU_LIKELY(ttisvector(ra)))
    {
        LUAU_ASSERT(L->stacklanes != nullptr && ra >= L->stack && ra < L->stack + L->stacksize && ra->value.vptr == L->stacklanes[ra - L->stack].v);
        return ra->value.vptr;
    }
    return luaV_preparestackvec(L, ra);
}
#endif

#if LUAU_VEC_SIMD_SSE2
static LUAU_FORCEINLINE __m128 luai_vecpackxy(const TValue* x, const TValue* y)
{
    return _mm_cvtpd_ps(_mm_set_pd(nvalue(y), nvalue(x)));
}

static LUAU_FORCEINLINE void luai_vecstore(TValue* ra, __m128 v)
{
#if LUA_VECTOR_SIZE == 3
    // Keep 3-wide float lane 3 (+12) strictly +0.0f so div/idiv/neg never pollute ra->tt.bits.
    const __m128 mask = _mm_castsi128_ps(_mm_setr_epi32(-1, -1, -1, 0));
    _mm_storeu_ps(reinterpret_cast<float*>(ra), _mm_and_ps(v, mask));
#elif defined(__SSE4_1__) || defined(__AVX__)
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

static LUAU_FORCEINLINE __m128 luai_v4idiv(__m128 a, __m128 b)
{
    __m128d lo = luai_vecfloor_pd(_mm_div_pd(_mm_cvtps_pd(a), _mm_cvtps_pd(b)));
    __m128d hi = luai_vecfloor_pd(_mm_div_pd(_mm_cvtps_pd(_mm_movehl_ps(a, a)), _mm_cvtps_pd(_mm_movehl_ps(b, b))));
    return _mm_movelh_ps(_mm_cvtpd_ps(lo), _mm_cvtpd_ps(hi));
}

#define luai_v4load(p) _mm_loadu_ps(p)
#define luai_v4splat(s) _mm_set1_ps(s)
#define luai_v4store(L, ra, v) ((void)(L), luai_vecstore((ra), (v)))
#define luai_v4add(a, b) _mm_add_ps((a), (b))
#define luai_v4sub(a, b) _mm_sub_ps((a), (b))
#define luai_v4mul(a, b) _mm_mul_ps((a), (b))
#define luai_v4div(a, b) _mm_div_ps((a), (b))
#define luai_v4neg(a) _mm_xor_ps((a), _mm_set1_ps(-0.0f))
#elif LUAU_VEC_SIMD_NEON
static LUAU_FORCEINLINE float32x2_t luai_vecpackxy(const TValue* x, const TValue* y)
{
    return vcvt_f32_f64(vcombine_f64(vdup_n_f64(nvalue(x)), vdup_n_f64(nvalue(y))));
}

static LUAU_FORCEINLINE void luai_vecstore(TValue* ra, float32x4_t v)
{
#if LUA_VECTOR_SIZE == 3
    static const uint32_t maskData[4] = {0xffffffffu, 0xffffffffu, 0xffffffffu, 0u};
    const uint32x4_t mask = vld1q_u32(maskData);
    vst1q_f32(reinterpret_cast<float*>(ra), vreinterpretq_f32_u32(vandq_u32(vreinterpretq_u32_f32(v), mask)));
#else
    static const uint32_t clampData[4] = {0xffffffffu, 0xffffffffu, 0xffffffffu, LUA_NANTAG_MAX_INLINE_W};
    const uint32x4_t clamp = vld1q_u32(clampData);
    vst1q_f32(reinterpret_cast<float*>(ra), vreinterpretq_f32_u32(vminq_u32(vreinterpretq_u32_f32(v), clamp)));
#endif
}

static LUAU_FORCEINLINE float32x4_t luai_v4idiv(float32x4_t a, float32x4_t b)
{
    float64x2_t lo = vrndmq_f64(vdivq_f64(vcvt_f64_f32(vget_low_f32(a)), vcvt_f64_f32(vget_low_f32(b))));
    float64x2_t hi = vrndmq_f64(vdivq_f64(vcvt_high_f64_f32(a), vcvt_high_f64_f32(b)));
    return vcombine_f32(vcvt_f32_f64(lo), vcvt_f32_f64(hi));
}

#define luai_v4load(p) vld1q_f32(p)
#define luai_v4splat(s) vdupq_n_f32(s)
#define luai_v4store(L, ra, v) ((void)(L), luai_vecstore((ra), (v)))
#define luai_v4add(a, b) vaddq_f32((a), (b))
#define luai_v4sub(a, b) vsubq_f32((a), (b))
#define luai_v4mul(a, b) vmulq_f32((a), (b))
#define luai_v4div(a, b) vdivq_f32((a), (b))
#define luai_v4neg(a) vnegq_f32(a)
#elif LUAU_VEC_DSIMD_AVX && LUA_VECTOR_SIZE == 4
static LUAU_FORCEINLINE void luai_v4store(lua_State* L, TValue* ra, __m256d v)
{
    _mm256_storeu_pd(luai_vecprepdest(L, ra), v);
}

static LUAU_FORCEINLINE __m256d luai_v4idiv(__m256d a, __m256d b)
{
    return _mm256_floor_pd(_mm256_div_pd(a, b));
}

#define luai_v4load(p) _mm256_loadu_pd(p)
#define luai_v4splat(s) _mm256_set1_pd(s)
#define luai_v4add(a, b) _mm256_add_pd((a), (b))
#define luai_v4sub(a, b) _mm256_sub_pd((a), (b))
#define luai_v4mul(a, b) _mm256_mul_pd((a), (b))
#define luai_v4div(a, b) _mm256_div_pd((a), (b))
#define luai_v4neg(a) _mm256_xor_pd((a), _mm256_set1_pd(-0.0))
#elif LUAU_VEC_DSIMD_SSE2
struct luai_v4
{
    __m128d lo;
#if LUA_VECTOR_SIZE == 4
    __m128d hi;
#else
    double z;
#endif
};

static LUAU_FORCEINLINE luai_v4 luai_v4load(const double* p)
{
#if LUA_VECTOR_SIZE == 4
    luai_v4 r = {_mm_loadu_pd(p), _mm_loadu_pd(p + 2)};
#else
    luai_v4 r = {_mm_loadu_pd(p), p[2]};
#endif
    return r;
}

static LUAU_FORCEINLINE luai_v4 luai_v4splat(double s)
{
#if LUA_VECTOR_SIZE == 4
    __m128d sv = _mm_set1_pd(s);
    luai_v4 r = {sv, sv};
#else
    luai_v4 r = {_mm_set1_pd(s), s};
#endif
    return r;
}

static LUAU_FORCEINLINE void luai_v4store(lua_State* L, TValue* ra, luai_v4 v)
{
    double* dst = luai_vecprepdest(L, ra);
    _mm_storeu_pd(dst, v.lo);
#if LUA_VECTOR_SIZE == 4
    _mm_storeu_pd(dst + 2, v.hi);
#else
    dst[2] = v.z;
    dst[3] = 0.0;
#endif
}

static LUAU_FORCEINLINE luai_v4 luai_v4add(luai_v4 a, luai_v4 b)
{
#if LUA_VECTOR_SIZE == 4
    luai_v4 r = {_mm_add_pd(a.lo, b.lo), _mm_add_pd(a.hi, b.hi)};
#else
    luai_v4 r = {_mm_add_pd(a.lo, b.lo), a.z + b.z};
#endif
    return r;
}

static LUAU_FORCEINLINE luai_v4 luai_v4sub(luai_v4 a, luai_v4 b)
{
#if LUA_VECTOR_SIZE == 4
    luai_v4 r = {_mm_sub_pd(a.lo, b.lo), _mm_sub_pd(a.hi, b.hi)};
#else
    luai_v4 r = {_mm_sub_pd(a.lo, b.lo), a.z - b.z};
#endif
    return r;
}

static LUAU_FORCEINLINE luai_v4 luai_v4mul(luai_v4 a, luai_v4 b)
{
#if LUA_VECTOR_SIZE == 4
    luai_v4 r = {_mm_mul_pd(a.lo, b.lo), _mm_mul_pd(a.hi, b.hi)};
#else
    luai_v4 r = {_mm_mul_pd(a.lo, b.lo), a.z * b.z};
#endif
    return r;
}

static LUAU_FORCEINLINE luai_v4 luai_v4div(luai_v4 a, luai_v4 b)
{
#if LUA_VECTOR_SIZE == 4
    luai_v4 r = {_mm_div_pd(a.lo, b.lo), _mm_div_pd(a.hi, b.hi)};
#else
    luai_v4 r = {_mm_div_pd(a.lo, b.lo), a.z / b.z};
#endif
    return r;
}

static LUAU_FORCEINLINE luai_v4 luai_v4idiv(luai_v4 a, luai_v4 b)
{
#if LUA_VECTOR_SIZE == 4
    luai_v4 r = {luai_vecfloor_pd(_mm_div_pd(a.lo, b.lo)), luai_vecfloor_pd(_mm_div_pd(a.hi, b.hi))};
#else
    luai_v4 r = {luai_vecfloor_pd(_mm_div_pd(a.lo, b.lo)), luai_numidiv(a.z, b.z)};
#endif
    return r;
}

static LUAU_FORCEINLINE luai_v4 luai_v4neg(luai_v4 a)
{
    __m128d sign = _mm_set1_pd(-0.0);
#if LUA_VECTOR_SIZE == 4
    luai_v4 r = {_mm_xor_pd(a.lo, sign), _mm_xor_pd(a.hi, sign)};
#else
    luai_v4 r = {_mm_xor_pd(a.lo, sign), -a.z};
#endif
    return r;
}
#elif LUAU_VEC_DSIMD_NEON
struct luai_v4
{
    float64x2_t lo;
#if LUA_VECTOR_SIZE == 4
    float64x2_t hi;
#else
    double z;
#endif
};

static LUAU_FORCEINLINE luai_v4 luai_v4load(const double* p)
{
#if LUA_VECTOR_SIZE == 4
    luai_v4 r = {vld1q_f64(p), vld1q_f64(p + 2)};
#else
    luai_v4 r = {vld1q_f64(p), p[2]};
#endif
    return r;
}

static LUAU_FORCEINLINE luai_v4 luai_v4splat(double s)
{
#if LUA_VECTOR_SIZE == 4
    float64x2_t sv = vdupq_n_f64(s);
    luai_v4 r = {sv, sv};
#else
    luai_v4 r = {vdupq_n_f64(s), s};
#endif
    return r;
}

static LUAU_FORCEINLINE void luai_v4store(lua_State* L, TValue* ra, luai_v4 v)
{
    double* dst = luai_vecprepdest(L, ra);
    vst1q_f64(dst, v.lo);
#if LUA_VECTOR_SIZE == 4
    vst1q_f64(dst + 2, v.hi);
#else
    dst[2] = v.z;
    dst[3] = 0.0;
#endif
}

static LUAU_FORCEINLINE luai_v4 luai_v4add(luai_v4 a, luai_v4 b)
{
#if LUA_VECTOR_SIZE == 4
    luai_v4 r = {vaddq_f64(a.lo, b.lo), vaddq_f64(a.hi, b.hi)};
#else
    luai_v4 r = {vaddq_f64(a.lo, b.lo), a.z + b.z};
#endif
    return r;
}

static LUAU_FORCEINLINE luai_v4 luai_v4sub(luai_v4 a, luai_v4 b)
{
#if LUA_VECTOR_SIZE == 4
    luai_v4 r = {vsubq_f64(a.lo, b.lo), vsubq_f64(a.hi, b.hi)};
#else
    luai_v4 r = {vsubq_f64(a.lo, b.lo), a.z - b.z};
#endif
    return r;
}

static LUAU_FORCEINLINE luai_v4 luai_v4mul(luai_v4 a, luai_v4 b)
{
#if LUA_VECTOR_SIZE == 4
    luai_v4 r = {vmulq_f64(a.lo, b.lo), vmulq_f64(a.hi, b.hi)};
#else
    luai_v4 r = {vmulq_f64(a.lo, b.lo), a.z * b.z};
#endif
    return r;
}

static LUAU_FORCEINLINE luai_v4 luai_v4div(luai_v4 a, luai_v4 b)
{
#if LUA_VECTOR_SIZE == 4
    luai_v4 r = {vdivq_f64(a.lo, b.lo), vdivq_f64(a.hi, b.hi)};
#else
    luai_v4 r = {vdivq_f64(a.lo, b.lo), a.z / b.z};
#endif
    return r;
}

static LUAU_FORCEINLINE luai_v4 luai_v4idiv(luai_v4 a, luai_v4 b)
{
#if LUA_VECTOR_SIZE == 4
    luai_v4 r = {vrndmq_f64(vdivq_f64(a.lo, b.lo)), vrndmq_f64(vdivq_f64(a.hi, b.hi))};
#else
    luai_v4 r = {vrndmq_f64(vdivq_f64(a.lo, b.lo)), luai_numidiv(a.z, b.z)};
#endif
    return r;
}

static LUAU_FORCEINLINE luai_v4 luai_v4neg(luai_v4 a)
{
#if LUA_VECTOR_SIZE == 4
    luai_v4 r = {vnegq_f64(a.lo), vnegq_f64(a.hi)};
#else
    luai_v4 r = {vnegq_f64(a.lo), -a.z};
#endif
    return r;
}
#else
struct luai_v4
{
    LUA_VECTOR_TYPE v[4];
};

static LUAU_FORCEINLINE luai_v4 luai_v4load(const LUA_VECTOR_TYPE* p)
{
    luai_v4 r = {{p[0], p[1], p[2], condvector4(p[3], LUA_VECTOR_TYPE(0))}};
    return r;
}
static LUAU_FORCEINLINE luai_v4 luai_v4splat(LUA_VECTOR_TYPE s)
{
    luai_v4 r = {{s, s, s, condvector4(s, LUA_VECTOR_TYPE(0))}};
    return r;
}
static LUAU_FORCEINLINE void luai_v4store(lua_State* L, TValue* ra, luai_v4 r)
{
#if LUA_VECTOR_DOUBLE == 1
    double* dst = luai_vecprepdest(L, ra);
    dst[0] = r.v[0];
    dst[1] = r.v[1];
    dst[2] = r.v[2];
    dst[3] = condvector4(r.v[3], 0.0);
#else
    setvvalue(L, ra, r.v[0], r.v[1], r.v[2], r.v[3]);
#endif
}
static LUAU_FORCEINLINE luai_v4 luai_v4add(luai_v4 a, luai_v4 b)
{
    luai_v4 r = {{a.v[0] + b.v[0], a.v[1] + b.v[1], a.v[2] + b.v[2], condvector4(a.v[3] + b.v[3], LUA_VECTOR_TYPE(0))}};
    return r;
}
static LUAU_FORCEINLINE luai_v4 luai_v4sub(luai_v4 a, luai_v4 b)
{
    luai_v4 r = {{a.v[0] - b.v[0], a.v[1] - b.v[1], a.v[2] - b.v[2], condvector4(a.v[3] - b.v[3], LUA_VECTOR_TYPE(0))}};
    return r;
}
static LUAU_FORCEINLINE luai_v4 luai_v4mul(luai_v4 a, luai_v4 b)
{
    luai_v4 r = {{a.v[0] * b.v[0], a.v[1] * b.v[1], a.v[2] * b.v[2], condvector4(a.v[3] * b.v[3], LUA_VECTOR_TYPE(0))}};
    return r;
}
static LUAU_FORCEINLINE luai_v4 luai_v4div(luai_v4 a, luai_v4 b)
{
    luai_v4 r = {{a.v[0] / b.v[0], a.v[1] / b.v[1], a.v[2] / b.v[2], condvector4(a.v[3] / b.v[3], LUA_VECTOR_TYPE(0))}};
    return r;
}
static LUAU_FORCEINLINE luai_v4 luai_v4idiv(luai_v4 a, luai_v4 b)
{
    luai_v4 r = {{
        LUA_VECTOR_TYPE(luai_numidiv(a.v[0], b.v[0])),
        LUA_VECTOR_TYPE(luai_numidiv(a.v[1], b.v[1])),
        LUA_VECTOR_TYPE(luai_numidiv(a.v[2], b.v[2])),
        condvector4(LUA_VECTOR_TYPE(luai_numidiv(a.v[3], b.v[3])), LUA_VECTOR_TYPE(0)),
    }};
    return r;
}
static LUAU_FORCEINLINE luai_v4 luai_v4neg(luai_v4 a)
{
    luai_v4 r = {{-a.v[0], -a.v[1], -a.v[2], condvector4(-a.v[3], LUA_VECTOR_TYPE(0))}};
    return r;
}
#endif

static LUAU_FORCEINLINE void luai_vecadd(lua_State* L, TValue* ra, const LUA_VECTOR_TYPE* vb, const LUA_VECTOR_TYPE* vc)
{
    luai_v4store(L, ra, luai_v4add(luai_v4load(vb), luai_v4load(vc)));
}
static LUAU_FORCEINLINE void luai_vecsub(lua_State* L, TValue* ra, const LUA_VECTOR_TYPE* vb, const LUA_VECTOR_TYPE* vc)
{
    luai_v4store(L, ra, luai_v4sub(luai_v4load(vb), luai_v4load(vc)));
}
static LUAU_FORCEINLINE void luai_vecmul(lua_State* L, TValue* ra, const LUA_VECTOR_TYPE* vb, const LUA_VECTOR_TYPE* vc)
{
    luai_v4store(L, ra, luai_v4mul(luai_v4load(vb), luai_v4load(vc)));
}
static LUAU_FORCEINLINE void luai_vecdiv(lua_State* L, TValue* ra, const LUA_VECTOR_TYPE* vb, const LUA_VECTOR_TYPE* vc)
{
    luai_v4store(L, ra, luai_v4div(luai_v4load(vb), luai_v4load(vc)));
}
static LUAU_FORCEINLINE void luai_vecidiv(lua_State* L, TValue* ra, const LUA_VECTOR_TYPE* vb, const LUA_VECTOR_TYPE* vc)
{
    luai_v4store(L, ra, luai_v4idiv(luai_v4load(vb), luai_v4load(vc)));
}
static LUAU_FORCEINLINE void luai_vecneg(lua_State* L, TValue* ra, const LUA_VECTOR_TYPE* vb)
{
    luai_v4store(L, ra, luai_v4neg(luai_v4load(vb)));
}
static LUAU_FORCEINLINE void luai_vecmuls(lua_State* L, TValue* ra, const LUA_VECTOR_TYPE* vb, LUA_VECTOR_TYPE s)
{
    luai_v4store(L, ra, luai_v4mul(luai_v4load(vb), luai_v4splat(s)));
}
static LUAU_FORCEINLINE void luai_vecdivs(lua_State* L, TValue* ra, const LUA_VECTOR_TYPE* vb, LUA_VECTOR_TYPE s)
{
    luai_v4store(L, ra, luai_v4div(luai_v4load(vb), luai_v4splat(s)));
}
static LUAU_FORCEINLINE void luai_vecidivs(lua_State* L, TValue* ra, const LUA_VECTOR_TYPE* vb, LUA_VECTOR_TYPE s)
{
    luai_v4store(L, ra, luai_v4idiv(luai_v4load(vb), luai_v4splat(s)));
}
static LUAU_FORCEINLINE void luai_vecsmul(lua_State* L, TValue* ra, LUA_VECTOR_TYPE s, const LUA_VECTOR_TYPE* vc)
{
    luai_v4store(L, ra, luai_v4mul(luai_v4splat(s), luai_v4load(vc)));
}
static LUAU_FORCEINLINE void luai_vecsdiv(lua_State* L, TValue* ra, LUA_VECTOR_TYPE s, const LUA_VECTOR_TYPE* vc)
{
    luai_v4store(L, ra, luai_v4div(luai_v4splat(s), luai_v4load(vc)));
}
static LUAU_FORCEINLINE void luai_vecsidiv(lua_State* L, TValue* ra, LUA_VECTOR_TYPE s, const LUA_VECTOR_TYPE* vc)
{
    luai_v4store(L, ra, luai_v4idiv(luai_v4splat(s), luai_v4load(vc)));
}

#if LUAU_VEC_SIMD_SSE2 || LUAU_VEC_SIMD_NEON
#undef luai_v4load
#undef luai_v4splat
#undef luai_v4store
#undef luai_v4add
#undef luai_v4sub
#undef luai_v4mul
#undef luai_v4div
#undef luai_v4neg
#elif LUAU_VEC_DSIMD_AVX && LUA_VECTOR_SIZE == 4
#undef luai_v4load
#undef luai_v4splat
#undef luai_v4add
#undef luai_v4sub
#undef luai_v4mul
#undef luai_v4div
#undef luai_v4neg
#endif
