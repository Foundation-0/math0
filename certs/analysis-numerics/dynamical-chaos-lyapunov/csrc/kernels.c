#include "kernels.h"

#if (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
#define HAVE_X86_TARGETS 1
#define AVX2 __attribute__((target("avx2")))
#define AVX512F __attribute__((target("avx512f")))
#else
#define HAVE_X86_TARGETS 0
#endif

int chaos_select(int isa)
{
    if (isa == CHAOS_SCALAR)
        return CHAOS_SCALAR;
#if HAVE_X86_TARGETS
    if ((isa == CHAOS_AUTO || isa == CHAOS_AVX512F) && __builtin_cpu_supports("avx512f"))
        return CHAOS_AVX512F;
    if ((isa == CHAOS_AUTO || isa == CHAOS_AVX2) && __builtin_cpu_supports("avx2"))
        return CHAOS_AVX2;
#endif
    if (isa == CHAOS_AUTO)
        return CHAOS_SCALAR;
    if (isa == CHAOS_AVX2 || isa == CHAOS_AVX512F)
        return CHAOS_UNSUPPORTED;
    return CHAOS_INVALID;
}

/* Keep a scalar baseline even when loop vectorization is on by default. */
#if defined(__clang__)
#define SCALAR_FN
#define SCALAR_LOOP _Pragma("clang loop vectorize(disable) interleave(disable)")
#elif defined(__GNUC__)
#define SCALAR_FN __attribute__((optimize("no-tree-vectorize")))
#define SCALAR_LOOP
#else
#define SCALAR_FN
#define SCALAR_LOOP
#endif

/* Compare before adding. For a,b < q, at most one reduction is needed.
   The sum and the correction can wrap together modulo 2^32. */
static inline uint32_t add_mod(uint32_t a, uint32_t b, uint32_t q)
{
    uint32_t mask = 0u - (uint32_t)(a >= q - b);
    return a + b - (q & mask);
}

static SCALAR_FN void cat_scalar(uint32_t q, size_t n,
                                 uint32_t *restrict x, uint32_t *restrict y)
{
    SCALAR_LOOP
    for (size_t i = 0; i < n; ++i) {
        y[i] = add_mod(x[i], y[i], q);
        x[i] = add_mod(x[i], y[i], q);
    }
}

static SCALAR_FN void shift_scalar(int map, uint32_t q, size_t n, uint32_t *p, uint8_t *s)
{
    SCALAR_LOOP
    for (size_t i = 0; i < n; ++i) {
        uint32_t a = p[i], b = q - a;
        s[i] = (uint8_t)(a >= b);
        if (map == CHAOS_TENT)
            p[i] = 2u * (a < b ? a : b);
        else
            p[i] = 2u * a - (a >= b ? q : 0);
    }
}

#if HAVE_X86_TARGETS
static AVX2 inline __m256i ge256(__m256i a, __m256i b)
{
    return _mm256_cmpeq_epi32(_mm256_min_epu32(a, b), b);
}

static AVX2 inline __m256i add256(__m256i a, __m256i b, __m256i q)
{
    __m256i adjust = _mm256_and_si256(q, ge256(a, _mm256_sub_epi32(q, b)));
    return _mm256_sub_epi32(_mm256_add_epi32(a, b), adjust);
}

static AVX2 void cat_avx2(uint32_t q, size_t n, uint32_t *x, uint32_t *y)
{
    __m256i m = _mm256_set1_epi32((int)q);
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
        __m256i a = _mm256_loadu_si256((const __m256i *)(x + i));
        __m256i b = _mm256_loadu_si256((const __m256i *)(y + i));
        b = add256(a, b, m);
        a = add256(a, b, m);
        _mm256_storeu_si256((__m256i *)(x + i), a);
        _mm256_storeu_si256((__m256i *)(y + i), b);
    }
    cat_scalar(q, n - i, x + i, y + i);
}

static AVX2 void shift_avx2(int map, uint32_t q, size_t n, uint32_t *p, uint8_t *s)
{
    __m256i m = _mm256_set1_epi32((int)q);
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
        __m256i a = _mm256_loadu_si256((const __m256i *)(p + i));
        __m256i b = _mm256_sub_epi32(m, a);
        __m256i right = ge256(a, b);
        __m256i bits = _mm256_srli_epi32(right, 31);
        __m128i half = _mm_packus_epi32(_mm256_castsi256_si128(bits),
                                        _mm256_extracti128_si256(bits, 1));
        _mm_storel_epi64((__m128i *)(s + i), _mm_packus_epi16(half, half));
        __m256i next = map == CHAOS_TENT
            ? _mm256_slli_epi32(_mm256_min_epu32(a, b), 1)
            : _mm256_sub_epi32(_mm256_add_epi32(a, a), _mm256_and_si256(m, right));
        _mm256_storeu_si256((__m256i *)(p + i), next);
    }
    shift_scalar(map, q, n - i, p + i, s + i);
}

static AVX512F inline __m512i add512(__m512i a, __m512i b, __m512i q)
{
    __mmask16 reduce = _mm512_cmp_epu32_mask(a, _mm512_sub_epi32(q, b), _MM_CMPINT_GE);
    __m512i sum = _mm512_add_epi32(a, b);
    return _mm512_mask_sub_epi32(sum, reduce, sum, q);
}

static AVX512F void cat_avx512f(uint32_t q, size_t n, uint32_t *x, uint32_t *y)
{
    __m512i m = _mm512_set1_epi32((int)q);
    size_t i = 0;
    for (; i + 16 <= n; i += 16) {
        __m512i a = _mm512_loadu_si512(x + i);
        __m512i b = _mm512_loadu_si512(y + i);
        b = add512(a, b, m);
        a = add512(a, b, m);
        _mm512_storeu_si512(x + i, a);
        _mm512_storeu_si512(y + i, b);
    }
    cat_scalar(q, n - i, x + i, y + i);
}

static AVX512F void shift_avx512f(int map, uint32_t q, size_t n, uint32_t *p, uint8_t *s)
{
    __m512i m = _mm512_set1_epi32((int)q);
    size_t i = 0;
    for (; i + 16 <= n; i += 16) {
        __m512i a = _mm512_loadu_si512(p + i);
        __m512i b = _mm512_sub_epi32(m, a);
        __mmask16 right = _mm512_cmp_epu32_mask(a, b, _MM_CMPINT_GE);
        __m128i bits = _mm512_cvtepi32_epi8(_mm512_maskz_set1_epi32(right, 1));
        _mm_storeu_si128((__m128i *)(s + i), bits);
        __m512i doubled = _mm512_add_epi32(a, a);
        __m512i next = map == CHAOS_TENT
            ? _mm512_slli_epi32(_mm512_min_epu32(a, b), 1)
            : _mm512_mask_sub_epi32(doubled, right, doubled, m);
        _mm512_storeu_si512(p + i, next);
    }
    shift_scalar(map, q, n - i, p + i, s + i);
}
#endif

static int overlap(const void *a, size_t na, const void *b, size_t nb)
{
    uintptr_t x = (uintptr_t)a, y = (uintptr_t)b;
    return x <= y ? y - x < na : x - y < nb;
}

int chaos_cat(int isa, uint32_t q, size_t count, size_t steps, uint32_t *x, uint32_t *y)
{
    int path = chaos_select(isa);
    if (path < 0)
        return path;
    if (!x || !y || !q || !count || count > SIZE_MAX / sizeof(*x) ||
        overlap(x, count * sizeof(*x), y, count * sizeof(*y)))
        return CHAOS_INVALID;
    for (size_t i = 0; i < count; ++i)
        if (x[i] >= q || y[i] >= q)
            return CHAOS_INVALID;

    void (*step)(uint32_t, size_t, uint32_t *, uint32_t *) = cat_scalar;
#if HAVE_X86_TARGETS
    if (path == CHAOS_AVX2)
        step = cat_avx2;
    if (path == CHAOS_AVX512F)
        step = cat_avx512f;
#endif
    for (size_t t = 0; t < steps; ++t)
        step(q, count, x, y);
    return CHAOS_OK;
}

int chaos_shift(int isa, int map, uint32_t q, size_t count, size_t steps,
                uint32_t *p, uint8_t *symbols)
{
    int path = chaos_select(isa);
    if (path < 0)
        return path;
    if ((map != CHAOS_TENT && map != CHAOS_DOUBLING) || !p || !q || !count ||
        count > SIZE_MAX / sizeof(*p) || steps > SIZE_MAX / count ||
        (steps && (!symbols || overlap(p, count * sizeof(*p), symbols, steps * count))))
        return CHAOS_INVALID;
    for (size_t i = 0; i < count; ++i)
        if (p[i] > q || (p[i] == q && map == CHAOS_DOUBLING))
            return CHAOS_INVALID;

    void (*step)(int, uint32_t, size_t, uint32_t *, uint8_t *) = shift_scalar;
#if HAVE_X86_TARGETS
    if (path == CHAOS_AVX2)
        step = shift_avx2;
    if (path == CHAOS_AVX512F)
        step = shift_avx512f;
#endif
    for (size_t t = 0; t < steps; ++t)
        step(map, q, count, p, symbols + t * count);
    return CHAOS_OK;
}
