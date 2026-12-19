#include "kernels.h"

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>

#define FN(name) avx2_##name
#define ISA __attribute__((target("avx2")))
#define V __m256i
#define LANES 4
#define LOAD(p) _mm256_loadu_si256((const __m256i *)(p))
#define STORE(p,v) _mm256_storeu_si256((__m256i *)(p), (v))
#define SPLAT(x) _mm256_set1_epi64x((long long)(x))
#define ADD _mm256_add_epi64
#define OR _mm256_or_si256
#define AND _mm256_and_si256
#define ANDNOT _mm256_andnot_si256
#define XOR _mm256_xor_si256
#define EQ _mm256_cmpeq_epi64
#define GT _mm256_cmpgt_epi64
#include "vector.inc"

#define FN(name) avx512_##name
#define ISA __attribute__((target("avx512f")))
#define V __m512i
#define LANES 8
#define LOAD(p) _mm512_loadu_si512(p)
#define STORE(p,v) _mm512_storeu_si512((p), (v))
#define SPLAT(x) _mm512_set1_epi64((long long)(x))
#define ADD _mm512_add_epi64
#define OR _mm512_or_si512
#define AND _mm512_and_si512
#define ANDNOT _mm512_andnot_si512
#define XOR _mm512_xor_si512
#define EQ(a,b) _mm512_maskz_set1_epi64(_mm512_cmpeq_epi64_mask((a),(b)), -1)
#define GT(a,b) _mm512_maskz_set1_epi64(_mm512_cmpgt_epi64_mask((a),(b)), -1)
#include "vector.inc"

/* Distributivity uses compact operation tables and 64-bit result masks.
   AVX2 shuffles within 16-byte chunks. Bits 4 and 5 select the chunk. */
#define A2 __attribute__((target("avx2")))
#define A5 __attribute__((target("avx512f")))

static A2 inline __m256i lookup(const uint8_t *table, __m256i i)
{
    __m256i a = _mm256_broadcastsi128_si256(_mm_loadu_si128((const __m128i *)table));
    __m256i b = _mm256_broadcastsi128_si256(_mm_loadu_si128((const __m128i *)(table + 16)));
    __m256i c = _mm256_broadcastsi128_si256(_mm_loadu_si128((const __m128i *)(table + 32)));
    __m256i d = _mm256_broadcastsi128_si256(_mm_loadu_si128((const __m128i *)(table + 48)));
    __m256i hi = _mm256_slli_epi16(i, 3);
    __m256i ab = _mm256_blendv_epi8(_mm256_shuffle_epi8(a, i), _mm256_shuffle_epi8(b, i), hi);
    __m256i cd = _mm256_blendv_epi8(_mm256_shuffle_epi8(c, i), _mm256_shuffle_epi8(d, i), hi);
    return _mm256_blendv_epi8(ab, cd, _mm256_slli_epi16(i, 2));
}

static A2 void avx2_distributive(const Batch *b, uint64_t *out)
{
    const size_t n = b->n;
    for (size_t x = 0; x < n; ++x) {
        const uint8_t *mx = b->meet + x * 64;
        for (size_t y = 0; y < n; ++y) {
            const uint8_t *jy = b->join + y * 64;
            const uint8_t *jxy = b->join + mx[y] * 64;
            uint64_t bad = 0;
            for (size_t z = 0; z < n; z += 32) {
                __m256i lhs = lookup(mx, _mm256_loadu_si256((const __m256i *)(jy + z)));
                __m256i rhs = lookup(jxy, _mm256_loadu_si256((const __m256i *)(mx + z)));
                uint32_t same = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(lhs, rhs));
                bad |= (uint64_t)(~same) << z;
            }
            out[x * n + y] = bad & (UINT64_MAX >> (64 - n));
        }
    }
}

/* AVX-512F alone suffices for 16 parallel lookups using 32-bit lanes. */
static A5 inline __m512i expand(const uint8_t *p)
{
    return _mm512_cvtepu8_epi32(_mm_loadu_si128((const __m128i *)p));
}

static A5 inline __m512i permute(const uint8_t *table, __m512i i)
{
    __m512i lo = _mm512_permutex2var_epi32(expand(table), i, expand(table + 16));
    __m512i hi = _mm512_permutex2var_epi32(expand(table + 32), i, expand(table + 48));
    return _mm512_mask_blend_epi32(_mm512_test_epi32_mask(i, _mm512_set1_epi32(32)), lo, hi);
}

static A5 void avx512_distributive(const Batch *b, uint64_t *out)
{
    const size_t n = b->n;
    for (size_t x = 0; x < n; ++x) {
        const uint8_t *mx = b->meet + x * 64;
        for (size_t y = 0; y < n; ++y) {
            const uint8_t *jy = b->join + y * 64;
            const uint8_t *jxy = b->join + mx[y] * 64;
            uint64_t bad = 0;
            for (size_t z = 0; z < n; z += 16) {
                __m512i lhs = permute(mx, expand(jy + z));
                __m512i rhs = permute(jxy, expand(mx + z));
                bad |= (uint64_t)_mm512_cmpneq_epi32_mask(lhs, rhs) << z;
            }
            out[x * n + y] = bad & (UINT64_MAX >> (64 - n));
        }
    }
}

static const Engine avx2 = {
    "avx2", {avx2_closure, avx2_conflicts, avx2_conflicts, avx2_partition,
             avx2_distributive, avx2_ideals, avx2_lym}
};
static const Engine avx512 = {
    "avx512f", {avx512_closure, avx512_conflicts, avx512_conflicts, avx512_partition,
                avx512_distributive, avx512_ideals, avx512_lym}
};
#endif

size_t engines(const Engine **selected)
{
    size_t count = 0;
    selected[count++] = &scalar;
#if defined(__x86_64__) || defined(__i386__)
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        selected[count++] = &avx2;
    if (__builtin_cpu_supports("avx512f"))
        selected[count++] = &avx512;
#endif
    return count;
}
