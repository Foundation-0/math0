#ifndef CHIP_FIRING_PACK_H
#define CHIP_FIRING_PACK_H

#include <stdint.h>

/* Comparisons produce a number (0 or 1) in each signed 32-bit lane. */
#if defined(__AVX512F__)
#define ENGINE avx512f
#include <immintrin.h>
enum { WIDTH = 16 };
typedef __m512i Pack;
typedef __mmask16 Mask;
static inline Mask mask(int n) { return (Mask)((1u << n) - 1u); }
static inline Pack active(Mask m) { return _mm512_maskz_set1_epi32(m, 1); }
static inline Pack fill(int x) { return _mm512_set1_epi32(x); }
static inline Pack read_pack(const int32_t *p, Mask m) { return _mm512_maskz_loadu_epi32(m, p); }
static inline void write_pack(int32_t *p, Mask m, Pack x) { _mm512_mask_storeu_epi32(p, m, x); }
static inline Pack add(Pack a, Pack b) { return _mm512_add_epi32(a, b); }
static inline Pack sub(Pack a, Pack b) { return _mm512_sub_epi32(a, b); }
static inline Pack mul(Pack a, Pack b) { return _mm512_mullo_epi32(a, b); }
static inline Pack both(Pack a, Pack b) { return _mm512_and_si512(a, b); }
static inline Pack either(Pack a, Pack b) { return _mm512_or_si512(a, b); }
static inline Pack less(Pack a, Pack b)
{
    return _mm512_maskz_set1_epi32(_mm512_cmplt_epi32_mask(a, b), 1);
}
static inline int any(Pack x) { return _mm512_test_epi32_mask(x, x) != 0; }

#elif defined(__AVX2__)
#define ENGINE avx2
#include <immintrin.h>
enum { WIDTH = 8 };
typedef __m256i Pack;
typedef __m256i Mask;
static inline Pack fill(int x) { return _mm256_set1_epi32(x); }
static inline Pack active(Mask m) { return _mm256_and_si256(m, fill(1)); }
static inline Mask mask(int n)
{
    return _mm256_cmpgt_epi32(fill(n), _mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7));
}
static inline Pack read_pack(const int32_t *p, Mask m) { return _mm256_maskload_epi32(p, m); }
static inline void write_pack(int32_t *p, Mask m, Pack x) { _mm256_maskstore_epi32(p, m, x); }
static inline Pack add(Pack a, Pack b) { return _mm256_add_epi32(a, b); }
static inline Pack sub(Pack a, Pack b) { return _mm256_sub_epi32(a, b); }
static inline Pack mul(Pack a, Pack b) { return _mm256_mullo_epi32(a, b); }
static inline Pack both(Pack a, Pack b) { return _mm256_and_si256(a, b); }
static inline Pack either(Pack a, Pack b) { return _mm256_or_si256(a, b); }
static inline Pack less(Pack a, Pack b) { return both(_mm256_cmpgt_epi32(b, a), fill(1)); }
static inline int any(Pack x) { return !_mm256_testz_si256(x, x); }

#else
#define ENGINE scalar
enum { WIDTH = 1 };
typedef int32_t Pack;
typedef int Mask;
static inline Mask mask(int n) { return n; }
static inline Pack active(Mask m) { return m; }
static inline Pack fill(int x) { return x; }
static inline Pack read_pack(const int32_t *p, Mask m) { (void)m; return *p; }
static inline void write_pack(int32_t *p, Mask m, Pack x) { (void)m; *p = x; }
static inline Pack add(Pack a, Pack b) { return a + b; }
static inline Pack sub(Pack a, Pack b) { return a - b; }
static inline Pack mul(Pack a, Pack b) { return a * b; }
static inline Pack both(Pack a, Pack b) { return a & b; }
static inline Pack either(Pack a, Pack b) { return a | b; }
static inline Pack less(Pack a, Pack b) { return a < b; }
static inline int any(Pack x) { return x != 0; }
#endif

#endif
