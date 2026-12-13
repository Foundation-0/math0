#include "kernels.h"

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>
#define AVX2 __attribute__((target("avx2")))
#define AVX512F __attribute__((target("avx512f")))
#endif

static void scalar_steps(const Batch *restrict x, Result *restrict y, size_t i, size_t n)
{
    for (; i < n; ++i) {
        int64_t u = x->k[i] * x->p[i] + x->r[i];
        int64_t v = x->k[i] * x->q[i] + x->s[i];
        int64_t det = u * x->q[i] - v * x->p[i];
        y->u[i] = u;
        y->v[i] = v;
        y->det[i] = det;
        y->flags[i] = (det == x->sign[i]);
    }
}

static void scalar_neighbors(const Batch *restrict x, Result *restrict y, size_t i, size_t n)
{
    for (; i < n; ++i) {
        int64_t a = x->a[i], b = x->b[i], c = x->c[i], d = x->d[i];
        int64_t u = a + c, v = b + d;
        int64_t det = b * c - a * d;
        y->u[i] = u;
        y->v[i] = v;
        y->det[i] = det;
        y->flags[i] = (det == 1) | ((b * u > a * v) << 1) | ((v * c > u * d) << 2);
    }
}

static void scalar_step(const Batch *x, Result *y, size_t n)
{
    scalar_steps(x, y, 0, n);
}

static void scalar_farey(const Batch *x, Result *y, size_t n)
{
    scalar_neighbors(x, y, 0, n);
}

#if defined(__x86_64__) || defined(__i386__)
/* Low 64 bits of a product, for either sign. In base B = 2^32,
   (x0 + B*x1)(y0 + B*y1) = x0*y0 + B*(x1*y0 + x0*y1) mod B^2.
   Preflight ensures every mathematical result fits in int64_t. */
static AVX2 inline __m256i mul4(__m256i x, __m256i y)
{
    __m256i lo = _mm256_mul_epu32(x, y);
    __m256i xy = _mm256_mul_epu32(x, _mm256_srli_epi64(y, 32));
    __m256i yx = _mm256_mul_epu32(y, _mm256_srli_epi64(x, 32));
    return _mm256_add_epi64(lo, _mm256_slli_epi64(_mm256_add_epi64(xy, yx), 32));
}

static AVX2 inline __m256i load4(const int64_t *p)
{
    return _mm256_loadu_si256((const __m256i_u *)p);
}

static AVX2 inline void store4(int64_t *p, __m256i z)
{
    _mm256_storeu_si256((__m256i_u *)p, z);
}

static AVX2 void avx2_step(const Batch *x, Result *y, size_t n)
{
    size_t i = 0;
    for (; i + 4 <= n; i += 4) {
        __m256i k = load4(x->k + i), p = load4(x->p + i), q = load4(x->q + i);
        __m256i u = _mm256_add_epi64(mul4(k, p), load4(x->r + i));
        __m256i v = _mm256_add_epi64(mul4(k, q), load4(x->s + i));
        __m256i det = _mm256_sub_epi64(mul4(u, q), mul4(v, p));
        __m256i ok = _mm256_cmpeq_epi64(det, load4(x->sign + i));
        store4(y->u + i, u);
        store4(y->v + i, v);
        store4(y->det + i, det);
        store4(y->flags + i, _mm256_srli_epi64(ok, 63));
    }
    scalar_steps(x, y, i, n);
}

static AVX2 void avx2_farey(const Batch *x, Result *y, size_t n)
{
    size_t i = 0;
    for (; i + 4 <= n; i += 4) {
        __m256i a = load4(x->a + i), b = load4(x->b + i);
        __m256i c = load4(x->c + i), d = load4(x->d + i);
        __m256i u = _mm256_add_epi64(a, c), v = _mm256_add_epi64(b, d);
        __m256i det = _mm256_sub_epi64(mul4(b, c), mul4(a, d));
        __m256i one = _mm256_set1_epi64x(1);
        __m256i ok = _mm256_and_si256(one, _mm256_cmpeq_epi64(det, one));
        __m256i left = _mm256_cmpgt_epi64(mul4(b, u), mul4(a, v));
        __m256i right = _mm256_cmpgt_epi64(mul4(v, c), mul4(u, d));
        ok = _mm256_or_si256(ok, _mm256_and_si256(left, _mm256_set1_epi64x(LEFT_OK)));
        ok = _mm256_or_si256(ok, _mm256_and_si256(right, _mm256_set1_epi64x(RIGHT_OK)));
        store4(y->u + i, u);
        store4(y->v + i, v);
        store4(y->det + i, det);
        store4(y->flags + i, ok);
    }
    scalar_neighbors(x, y, i, n);
}

/* AVX-512F has 32x32 -> 64 products. No AVX-512DQ operations are needed. */
static AVX512F inline __m512i mul8(__m512i x, __m512i y)
{
    __m512i lo = _mm512_mul_epu32(x, y);
    __m512i xy = _mm512_mul_epu32(x, _mm512_srli_epi64(y, 32));
    __m512i yx = _mm512_mul_epu32(y, _mm512_srli_epi64(x, 32));
    return _mm512_add_epi64(lo, _mm512_slli_epi64(_mm512_add_epi64(xy, yx), 32));
}

static AVX512F void avx512_step(const Batch *x, Result *y, size_t n)
{
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
        __m512i k = _mm512_loadu_si512(x->k + i);
        __m512i p = _mm512_loadu_si512(x->p + i), q = _mm512_loadu_si512(x->q + i);
        __m512i u = _mm512_add_epi64(mul8(k, p), _mm512_loadu_si512(x->r + i));
        __m512i v = _mm512_add_epi64(mul8(k, q), _mm512_loadu_si512(x->s + i));
        __m512i det = _mm512_sub_epi64(mul8(u, q), mul8(v, p));
        __mmask8 ok = _mm512_cmpeq_epi64_mask(det, _mm512_loadu_si512(x->sign + i));
        _mm512_storeu_si512(y->u + i, u);
        _mm512_storeu_si512(y->v + i, v);
        _mm512_storeu_si512(y->det + i, det);
        _mm512_storeu_si512(y->flags + i, _mm512_maskz_set1_epi64(ok, DET_OK));
    }
    scalar_steps(x, y, i, n);
}

static AVX512F void avx512_farey(const Batch *x, Result *y, size_t n)
{
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
        __m512i a = _mm512_loadu_si512(x->a + i), b = _mm512_loadu_si512(x->b + i);
        __m512i c = _mm512_loadu_si512(x->c + i), d = _mm512_loadu_si512(x->d + i);
        __m512i u = _mm512_add_epi64(a, c), v = _mm512_add_epi64(b, d);
        __m512i det = _mm512_sub_epi64(mul8(b, c), mul8(a, d));
        __mmask8 ok = _mm512_cmpeq_epi64_mask(det, _mm512_set1_epi64(1));
        __mmask8 left = _mm512_cmpgt_epi64_mask(mul8(b, u), mul8(a, v));
        __mmask8 right = _mm512_cmpgt_epi64_mask(mul8(v, c), mul8(u, d));
        __m512i flags = _mm512_maskz_set1_epi64(ok, DET_OK);
        flags = _mm512_or_si512(flags, _mm512_maskz_set1_epi64(left, LEFT_OK));
        flags = _mm512_or_si512(flags, _mm512_maskz_set1_epi64(right, RIGHT_OK));
        _mm512_storeu_si512(y->u + i, u);
        _mm512_storeu_si512(y->v + i, v);
        _mm512_storeu_si512(y->det + i, det);
        _mm512_storeu_si512(y->flags + i, flags);
    }
    scalar_neighbors(x, y, i, n);
}
#endif

size_t detect_engines(Engine engines[MAX_ENGINES])
{
    size_t n = 0;
    engines[n++] = (Engine){"scalar", scalar_step, scalar_farey};
#if defined(__x86_64__) || defined(__i386__)
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        engines[n++] = (Engine){"avx2", avx2_step, avx2_farey};
    if (__builtin_cpu_supports("avx512f"))
        engines[n++] = (Engine){"avx512f", avx512_step, avx512_farey};
#endif
    return n;
}
