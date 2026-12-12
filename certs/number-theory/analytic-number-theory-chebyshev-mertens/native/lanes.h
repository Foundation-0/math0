#ifndef LANES_H
#define LANES_H

#include <immintrin.h>
#include <stdint.h>

/* Both widths use 32-bit lanes. Comparisons return zero or all bits set. */
#if defined(__AVX512F__)
enum { WIDTH = 16 };
typedef __m512i vec;
#define splat _mm512_set1_epi32
#define load _mm512_loadu_si512
#define add _mm512_add_epi32
#define sub _mm512_sub_epi32
#define mul _mm512_mullo_epi32
#define bit_and _mm512_and_si512
#define bit_or _mm512_or_si512
#define permute _mm512_permutexvar_epi32
#define high_half(x) _mm512_srli_epi32((x), 16)

static inline vec indices(void)
{
    return _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7,
                             8, 9, 10, 11, 12, 13, 14, 15);
}

static inline vec eq(vec a, vec b)
{
    return _mm512_maskz_mov_epi32(_mm512_cmpeq_epi32_mask(a, b), splat(-1));
}

static inline vec gt(vec a, vec b)
{
    return _mm512_maskz_mov_epi32(_mm512_cmpgt_epi32_mask(a, b), splat(-1));
}

static inline int any(vec a)
{
    return _mm512_test_epi32_mask(a, a) != 0;
}

static inline vec gather(const int32_t *base, vec index)
{
    return _mm512_i32gather_epi32(index, base, 4);
}

static inline void store(int32_t *p, vec a, int remaining)
{
    if (remaining >= WIDTH)
        _mm512_storeu_si512(p, a);
    else
        _mm512_mask_storeu_epi32(p, (__mmask16)((1u << remaining) - 1u), a);
}

static inline vec multiply_high(vec x, vec reciprocal)
{
    vec even = _mm512_mul_epu32(x, reciprocal);
    vec odd = _mm512_mul_epu32(_mm512_srli_epi64(x, 32), reciprocal);
    return _mm512_mask_blend_epi32(0xaaaa, _mm512_srli_epi64(even, 32), odd);
}

#else
enum { WIDTH = 8 };
typedef __m256i vec;
#define splat _mm256_set1_epi32
#define add _mm256_add_epi32
#define sub _mm256_sub_epi32
#define mul _mm256_mullo_epi32
#define bit_and _mm256_and_si256
#define bit_or _mm256_or_si256
#define eq _mm256_cmpeq_epi32
#define gt _mm256_cmpgt_epi32
#define high_half(x) _mm256_srli_epi32((x), 16)

static inline vec indices(void)
{
    return _mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7);
}

static inline vec load(const int32_t *p)
{
    return _mm256_loadu_si256((const vec *)(const void *)p);
}

static inline vec permute(vec index, vec x)
{
    return _mm256_permutevar8x32_epi32(x, index);
}

static inline int any(vec a)
{
    return !_mm256_testz_si256(a, a);
}

static inline vec gather(const int32_t *base, vec index)
{
    return _mm256_i32gather_epi32(base, index, 4);
}

static inline void store(int32_t *p, vec a, int remaining)
{
    if (remaining >= WIDTH)
        _mm256_storeu_si256((vec *)(void *)p, a);
    else
        _mm256_maskstore_epi32(p, gt(splat(remaining), indices()), a);
}

static inline vec multiply_high(vec x, vec reciprocal)
{
    vec even = _mm256_mul_epu32(x, reciprocal);
    vec odd = _mm256_mul_epu32(_mm256_srli_epi64(x, 32), reciprocal);
    return _mm256_blend_epi32(_mm256_srli_epi64(even, 32), odd, 0xaa);
}
#endif

#endif
