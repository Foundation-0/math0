#include "kernels.h"

static int top(uint64_t nonzero)
{
    return 63 - __builtin_clzll(nonzero);
}

static void add(uint64_t *dst, const uint64_t *src, int n)
{
    for (int i = 0; i < n; ++i)
        dst[i] ^= src[i];
}

static int low(const uint64_t *col, int n)
{
    while (n > 0) {
        --n;
        if (col[n])
            return 64 * n + top(col[n]);
    }
    return -1;
}

/* d2[abc] = [bc] - [ac] + [ab]. Each sum lies in [-3, 3]. */
static void compose(int64_t *out, const int64_t *bc, const int64_t *ac,
                    const int64_t *ab, int n)
{
    for (int i = 0; i < n; ++i)
        out[i] = bc[i] - ac[i] + ab[i];
}

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>

__attribute__((target("avx2")))
static void add256(uint64_t *dst, const uint64_t *src, int n)
{
    int i = 0;
    for (; i + 4 <= n; i += 4) {
        __m256i a = _mm256_loadu_si256((const __m256i_u *)(dst + i));
        __m256i b = _mm256_loadu_si256((const __m256i_u *)(src + i));
        _mm256_storeu_si256((__m256i_u *)(dst + i), _mm256_xor_si256(a, b));
    }
    add(dst + i, src + i, n - i);
}

__attribute__((target("avx2")))
static int low256(const uint64_t *col, int n)
{
    while (n >= 4) {
        n -= 4;
        __m256i a = _mm256_loadu_si256((const __m256i_u *)(col + n));
        __m256i eq = _mm256_cmpeq_epi64(a, _mm256_setzero_si256());
        unsigned mask = 15u ^ (unsigned)_mm256_movemask_pd(_mm256_castsi256_pd(eq));
        if (mask) {
            int i = n + top(mask);
            return 64 * i + top(col[i]);
        }
    }
    return low(col, n);
}

__attribute__((target("avx2")))
static void compose256(int64_t *out, const int64_t *bc, const int64_t *ac,
                       const int64_t *ab, int n)
{
    int i = 0;
    for (; i + 4 <= n; i += 4) {
        __m256i a = _mm256_loadu_si256((const __m256i_u *)(bc + i));
        __m256i b = _mm256_loadu_si256((const __m256i_u *)(ac + i));
        __m256i c = _mm256_loadu_si256((const __m256i_u *)(ab + i));
        _mm256_storeu_si256((__m256i_u *)(out + i),
                            _mm256_add_epi64(_mm256_sub_epi64(a, b), c));
    }
    compose(out + i, bc + i, ac + i, ab + i, n - i);
}

__attribute__((target("avx512f")))
static void add512(uint64_t *dst, const uint64_t *src, int n)
{
    int i = 0;
    for (; i + 8 <= n; i += 8) {
        __m512i a = _mm512_loadu_si512(dst + i);
        __m512i b = _mm512_loadu_si512(src + i);
        _mm512_storeu_si512(dst + i, _mm512_xor_si512(a, b));
    }
    add(dst + i, src + i, n - i);
}

__attribute__((target("avx512f")))
static int low512(const uint64_t *col, int n)
{
    while (n >= 8) {
        n -= 8;
        __m512i a = _mm512_loadu_si512(col + n);
        unsigned mask = _mm512_cmpneq_epi64_mask(a, _mm512_setzero_si512());
        if (mask) {
            int i = n + top(mask);
            return 64 * i + top(col[i]);
        }
    }
    return low(col, n);
}

__attribute__((target("avx512f")))
static void compose512(int64_t *out, const int64_t *bc, const int64_t *ac,
                       const int64_t *ab, int n)
{
    int i = 0;
    for (; i + 8 <= n; i += 8) {
        __m512i a = _mm512_loadu_si512(bc + i);
        __m512i b = _mm512_loadu_si512(ac + i);
        __m512i c = _mm512_loadu_si512(ab + i);
        _mm512_storeu_si512(out + i, _mm512_add_epi64(_mm512_sub_epi64(a, b), c));
    }
    compose(out + i, bc + i, ac + i, ab + i, n - i);
}
#endif

int select_engines(const struct engine *out[MAX_ENGINES])
{
    static const struct engine scalar = {"scalar", add, low, compose};
    out[0] = &scalar;
    int count = 1;
#if defined(__x86_64__) || defined(__i386__)
    static const struct engine avx2 = {"AVX2", add256, low256, compose256};
    static const struct engine avx512f = {"AVX-512F", add512, low512, compose512};
    /* The CPU feature checks include operating-system vector-state support. */
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        out[count++] = &avx2;
    if (__builtin_cpu_supports("avx512f"))
        out[count++] = &avx512f;
#endif
    return count;
}
