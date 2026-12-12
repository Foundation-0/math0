#include "kernels.h"

static Counts classify(const Solid *s, const Points *p, size_t n, Masks *out)
{
    Counts total = {0, 0};
    for (size_t i = 0; i < n; i++) {
        if (i % 8 == 0)
            out[i/8] = (Masks){0, 0};
        int strict = 1, closed = 1;
        for (int64_t j = 0; j < s->nplanes; j++) {
            const int64_t *f = s->planes[j];
            int64_t dot = f[0]*p->x[i] + f[1]*p->y[i] + f[2]*p->z[i];
            int64_t rhs = s->t * f[3];
            if (dot > rhs) {
                closed = strict = 0;
                break;
            }
            if (dot == rhs)
                strict = 0;
        }
        total.closed += closed;
        total.interior += strict;
        out[i/8].closed |= closed << (i % 8);
        out[i/8].interior |= strict << (i % 8);
    }
    return total;
}

static void pick(const Areas *a, size_t n, int64_t *out)
{
    for (size_t i = 0; i < n; i++)
        out[i] = a->area2[i] - (2*a->interior[i] + a->boundary[i] - 2);
}

static void ehrhart(const Terms *a, size_t n, Residuals *out)
{
    for (size_t i = 0; i < n; i++) {
        int64_t t = a->t[i], pos = 0, neg = 0, h = 0;
        for (int j = 3; j >= 0; j--) {
            pos = pos*t + a->c6[j][i];
            neg = -neg*t + a->c6[j][i];
            int64_t u = t + 3 - j;
            h += a->h[j][i] * u * (u-1) * (u-2);
        }
        out->even[i] = 6*(a->closed[i] - a->interior[i]) - (pos + neg);
        out->odd[i] = 6*(a->closed[i] + a->interior[i]) - (pos - neg);
        out->hstar[i] = 6*a->closed[i] - h;
    }
}

static const Kernels reference = {"scalar", classify, pick, ehrhart};

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>

#define AVX2 __attribute__((target("avx2,popcnt")))
#define AVX512 __attribute__((target("avx512f,popcnt")))

/*
 * mul_epi32 widens signed factors into exact 64-bit products. Input bounds
 * are checked before dispatch. A facet dot product is at most 3*2^40 in
 * magnitude. The largest polynomial factor is 67*66*65, and every product
 * is accumulated in 64 bits. No instruction needs a 64x64 multiply.
 */
AVX2 static Counts classify4(const Solid *s, const Points *p, size_t n, Masks *out)
{
    Counts total = {0, 0};
    for (size_t i = 0; i < n; i += 4) {
        __m256i x = _mm256_loadu_si256((const __m256i_u *)&p->x[i]);
        __m256i y = _mm256_loadu_si256((const __m256i_u *)&p->y[i]);
        __m256i z = _mm256_loadu_si256((const __m256i_u *)&p->z[i]);
        __m256i outside = _mm256_setzero_si256();
        __m256i touches = _mm256_setzero_si256();
        for (int64_t j = 0; j < s->nplanes; j++) {
            const int64_t *f = s->planes[j];
            __m256i ax = _mm256_mul_epi32(x, _mm256_set1_epi64x(f[0]));
            __m256i by = _mm256_mul_epi32(y, _mm256_set1_epi64x(f[1]));
            __m256i cz = _mm256_mul_epi32(z, _mm256_set1_epi64x(f[2]));
            __m256i dot = _mm256_add_epi64(_mm256_add_epi64(ax, by), cz);
            __m256i rhs = _mm256_set1_epi64x(s->t * f[3]);
            outside = _mm256_or_si256(outside, _mm256_cmpgt_epi64(dot, rhs));
            touches = _mm256_or_si256(touches, _mm256_cmpeq_epi64(dot, rhs));
        }
        unsigned active = (n-i >= 4) ? 15u : (1u << (n-i)) - 1u;
        unsigned c = active & ~_mm256_movemask_pd(_mm256_castsi256_pd(outside));
        unsigned b = c & ~_mm256_movemask_pd(_mm256_castsi256_pd(touches));
        total.closed += __builtin_popcount(c);
        total.interior += __builtin_popcount(b);
        if (i % 8 == 0)
            out[i/8] = (Masks){c, b};
        else {
            out[i/8].closed |= c << 4;
            out[i/8].interior |= b << 4;
        }
    }
    return total;
}

AVX512 static Counts classify8(const Solid *s, const Points *p, size_t n, Masks *out)
{
    Counts total = {0, 0};
    for (size_t i = 0; i < n; i += 8) {
        __m512i x = _mm512_loadu_si512(p->x + i);
        __m512i y = _mm512_loadu_si512(p->y + i);
        __m512i z = _mm512_loadu_si512(p->z + i);
        __mmask8 c = (n-i >= 8) ? 255u : (1u << (n-i)) - 1u;
        __mmask8 b = c;
        for (int64_t j = 0; j < s->nplanes; j++) {
            const int64_t *f = s->planes[j];
            __m512i ax = _mm512_mul_epi32(x, _mm512_set1_epi64(f[0]));
            __m512i by = _mm512_mul_epi32(y, _mm512_set1_epi64(f[1]));
            __m512i cz = _mm512_mul_epi32(z, _mm512_set1_epi64(f[2]));
            __m512i dot = _mm512_add_epi64(ax, _mm512_add_epi64(by, cz));
            __m512i rhs = _mm512_set1_epi64(s->t * f[3]);
            c &= _mm512_cmple_epi64_mask(dot, rhs);
            b &= _mm512_cmplt_epi64_mask(dot, rhs);
        }
        total.closed += __builtin_popcount(c);
        total.interior += __builtin_popcount(b);
        out[i/8] = (Masks){c, b};
    }
    return total;
}

/* Instantiate the same integer identities for four and eight lanes. */
#define TARGET AVX2
#define V __m256i
#define LOAD(p) _mm256_loadu_si256((const __m256i_u *)(p))
#define STORE(p,v) _mm256_storeu_si256((__m256i_u *)(p), (v))
#define SET _mm256_set1_epi64x
#define ADD _mm256_add_epi64
#define SUB _mm256_sub_epi64
#define MUL _mm256_mul_epi32
#define PICK pick4
#define EHRHART ehrhart4
#include "identities.inc"

#define TARGET AVX512
#define V __m512i
#define LOAD _mm512_loadu_si512
#define STORE _mm512_storeu_si512
#define SET _mm512_set1_epi64
#define ADD _mm512_add_epi64
#define SUB _mm512_sub_epi64
#define MUL _mm512_mul_epi32
#define PICK pick8
#define EHRHART ehrhart8
#include "identities.inc"

static const Kernels four = {"AVX2", classify4, pick4, ehrhart4};
static const Kernels eight = {"AVX-512F", classify8, pick8, ehrhart8};
#endif

size_t detect(const Kernels *available[3])
{
    size_t n = 0;
    available[n++] = &reference;
#if defined(__x86_64__) || defined(__i386__)
    __builtin_cpu_init();
    if (!__builtin_cpu_supports("popcnt"))
        return n;
    if (__builtin_cpu_supports("avx2"))
        available[n++] = &four;
    if (__builtin_cpu_supports("avx512f"))
        available[n++] = &eight;
#endif
    return n;
}
