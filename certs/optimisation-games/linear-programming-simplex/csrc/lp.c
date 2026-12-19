#include "lp.h"

#include <stdbool.h>

#if defined(__GNUC__) && !defined(LP_PORTABLE) && (defined(__x86_64__) || defined(__i386__))
#define LP_X86 1
#include <immintrin.h>
#else
#define LP_X86 0
#endif

/* Checked scalar arithmetic is also the fallback for wide operands. */
static bool mul(int64_t a, int64_t b, int64_t *out)
{
#if defined(__GNUC__) && !defined(LP_PORTABLE)
    return !__builtin_mul_overflow(a, b, out);
#else
    if (a && b && (a > 0 ? (b > 0 ? a > INT64_MAX / b : b < INT64_MIN / a)
                          : (b > 0 ? a < INT64_MIN / b : a < INT64_MAX / b)))
        return false;
    *out = a * b;
    return true;
#endif
}

static bool add(int64_t a, int64_t b, int64_t *out)
{
#if defined(__GNUC__) && !defined(LP_PORTABLE)
    return !__builtin_add_overflow(a, b, out);
#else
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b))
        return false;
    *out = a + b;
    return true;
#endif
}

static bool sub(int64_t a, int64_t b, int64_t *out)
{
#if defined(__GNUC__) && !defined(LP_PORTABLE)
    return !__builtin_sub_overflow(a, b, out);
#else
    if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b))
        return false;
    *out = a - b;
    return true;
#endif
}

/* A row kernel evaluates a.x and optionally updates the dual sums q += y*a.
   The SIMD paths widen signed low halves to full 64-bit products only after
   bounding every operand. The bound covers any order of reduction. */
struct backend {
    bool (*bounded)(size_t n, const int64_t *v, int64_t limit);
    int64_t (*row)(size_t n, const int64_t *a, const int64_t *x, int64_t *q, int64_t y);
    void (*accumulate)(size_t n, const int64_t *a, int64_t y, int64_t *q);
    void (*numerators)(size_t n, const int64_t *r, const int64_t *p,
                       int64_t rk, int64_t pk, int64_t *out);
};

#if LP_X86
#define AVX2 __attribute__((target("avx2")))
#define AVX512F __attribute__((target("avx512f")))

static bool bounded_tail(size_t n, const int64_t *v, int64_t limit)
{
    for (size_t j = 0; j < n; ++j)
        if (v[j] < -limit || v[j] > limit)
            return false;
    return true;
}

static int64_t row_tail(size_t n, const int64_t *a, const int64_t *x, int64_t *q, int64_t y)
{
    int64_t sum = 0;
    for (size_t j = 0; j < n; ++j) {
        sum += a[j] * x[j];
        if (q)
            q[j] += a[j] * y;
    }
    return sum;
}

static AVX2 bool bounded4(size_t n, const int64_t *v, int64_t limit)
{
    const __m256i lo = _mm256_set1_epi64x(-limit), hi = _mm256_set1_epi64x(limit);
    size_t j = 0;
    for (; j + 4 <= n; j += 4) {
        __m256i x = _mm256_loadu_si256((const __m256i_u *)(v + j));
        __m256i outside = _mm256_or_si256(_mm256_cmpgt_epi64(x, hi), _mm256_cmpgt_epi64(lo, x));
        if (_mm256_movemask_epi8(outside))
            return false;
    }
    return bounded_tail(n - j, v + j, limit);
}

static AVX2 inline void update4(__m256i a, __m256i y, int64_t *q)
{
    __m256i qq = _mm256_loadu_si256((const __m256i_u *)q);
    qq = _mm256_add_epi64(qq, _mm256_mul_epi32(a, y));
    _mm256_storeu_si256((__m256i_u *)q, qq);
}

static AVX2 void accumulate4(size_t n, const int64_t *a, int64_t y, int64_t *q)
{
    const __m256i yy = _mm256_set1_epi64x(y);
    size_t j = 0;
    for (; j + 4 <= n; j += 4)
        update4(_mm256_loadu_si256((const __m256i_u *)(a + j)), yy, q + j);
    for (; j < n; ++j)
        q[j] += a[j] * y;
}

static AVX2 int64_t row4(size_t n, const int64_t *a, const int64_t *x, int64_t *q, int64_t y)
{
    const __m256i yy = _mm256_set1_epi64x(y);
    __m256i sum = _mm256_setzero_si256();
    size_t j = 0;
    for (; j + 4 <= n; j += 4) {
        __m256i aa = _mm256_loadu_si256((const __m256i_u *)(a + j));
        __m256i xx = _mm256_loadu_si256((const __m256i_u *)(x + j));
        sum = _mm256_add_epi64(sum, _mm256_mul_epi32(aa, xx));
        if (q)
            update4(aa, yy, q + j);
    }
    int64_t lanes[4];
    _mm256_storeu_si256((__m256i_u *)lanes, sum);
    return lanes[0] + lanes[1] + lanes[2] + lanes[3]
         + row_tail(n - j, a + j, x + j, q ? q + j : NULL, y);
}

static AVX2 void numerators4(size_t n, const int64_t *r, const int64_t *p,
                             int64_t rk, int64_t pk, int64_t *out)
{
    const __m256i rr = _mm256_set1_epi64x(rk), pp = _mm256_set1_epi64x(pk);
    size_t j = 0;
    for (; j + 4 <= n; j += 4) {
        __m256i a = _mm256_loadu_si256((const __m256i_u *)(r + j));
        __m256i b = _mm256_loadu_si256((const __m256i_u *)(p + j));
        __m256i v = _mm256_sub_epi64(_mm256_mul_epi32(a, pp), _mm256_mul_epi32(b, rr));
        _mm256_storeu_si256((__m256i_u *)(out + j), v);
    }
    for (; j < n; ++j)
        out[j] = pk * r[j] - rk * p[j];
}

static AVX512F bool bounded8(size_t n, const int64_t *v, int64_t limit)
{
    const __m512i lo = _mm512_set1_epi64(-limit), hi = _mm512_set1_epi64(limit);
    size_t j = 0;
    for (; j + 8 <= n; j += 8) {
        __m512i x = _mm512_loadu_si512(v + j);
        if (_mm512_cmpgt_epi64_mask(x, hi) | _mm512_cmpgt_epi64_mask(lo, x))
            return false;
    }
    return bounded_tail(n - j, v + j, limit);
}

static AVX512F inline void update8(__m512i a, __m512i y, int64_t *q)
{
    __m512i qq = _mm512_loadu_si512(q);
    qq = _mm512_add_epi64(qq, _mm512_mul_epi32(a, y));
    _mm512_storeu_si512(q, qq);
}

static AVX512F void accumulate8(size_t n, const int64_t *a, int64_t y, int64_t *q)
{
    const __m512i yy = _mm512_set1_epi64(y);
    size_t j = 0;
    for (; j + 8 <= n; j += 8)
        update8(_mm512_loadu_si512(a + j), yy, q + j);
    for (; j < n; ++j)
        q[j] += a[j] * y;
}

static AVX512F int64_t row8(size_t n, const int64_t *a, const int64_t *x, int64_t *q, int64_t y)
{
    const __m512i yy = _mm512_set1_epi64(y);
    __m512i sum = _mm512_setzero_si512();
    size_t j = 0;
    for (; j + 8 <= n; j += 8) {
        __m512i aa = _mm512_loadu_si512(a + j);
        __m512i xx = _mm512_loadu_si512(x + j);
        sum = _mm512_add_epi64(sum, _mm512_mul_epi32(aa, xx));
        if (q)
            update8(aa, yy, q + j);
    }
    return _mm512_reduce_add_epi64(sum)
         + row_tail(n - j, a + j, x + j, q ? q + j : NULL, y);
}

static AVX512F void numerators8(size_t n, const int64_t *r, const int64_t *p,
                                int64_t rk, int64_t pk, int64_t *out)
{
    const __m512i rr = _mm512_set1_epi64(rk), pp = _mm512_set1_epi64(pk);
    size_t j = 0;
    for (; j + 8 <= n; j += 8) {
        __m512i a = _mm512_loadu_si512(r + j);
        __m512i b = _mm512_loadu_si512(p + j);
        __m512i v = _mm512_sub_epi64(_mm512_mul_epi32(a, pp), _mm512_mul_epi32(b, rr));
        _mm512_storeu_si512(out + j, v);
    }
    for (; j < n; ++j)
        out[j] = pk * r[j] - rk * p[j];
}
#endif

static const struct backend *select_backend(int isa)
{
    static const struct backend scalar = {0};
#if LP_X86
    static const struct backend four = {bounded4, row4, accumulate4, numerators4};
    static const struct backend eight = {bounded8, row8, accumulate8, numerators8};
    if ((isa == LP_AUTO || isa == LP_AVX512F) && __builtin_cpu_supports("avx512f"))
        return &eight;
    if ((isa == LP_AUTO || isa == LP_AVX2) && __builtin_cpu_supports("avx2"))
        return &four;
#endif
    return (isa == LP_AUTO || isa == LP_SCALAR) ? &scalar : NULL;
}

int lp_supported(int isa)
{
    return select_backend(isa) != NULL;
}

/* At most n products and one scaled bound. For n <= 1 the sum of two
   (2^31-1)^2 terms fits. Each halving admits four times as many terms. */
static int64_t magnitude_limit(size_t n)
{
    int64_t bound = INT32_MAX;
    while (n > 1) {
        n >>= 2;
        bound >>= 1;
    }
    return bound;
}

static bool checked_row(size_t n, const int64_t *a, const int64_t *x,
                        int64_t *q, int64_t y, int64_t *sum)
{
    *sum = 0;
    for (size_t j = 0; j < n; ++j) {
        int64_t product;
        if (!mul(a[j], x[j], &product) || !add(*sum, product, sum))
            return false;
        if (q && (!mul(a[j], y, &product) || !add(q[j], product, q + j)))
            return false;
    }
    return true;
}

int lp_dot(int isa, size_t n, const int64_t *u, const int64_t *v, int64_t *out)
{
    if (!u || !v || !out || !n || n > SIZE_MAX / sizeof(*u))
        return LP_INVALID;
    const struct backend *ops = select_backend(isa);
    if (!ops)
        return LP_UNSUPPORTED;
    int64_t bound = magnitude_limit(n);
    if (ops->bounded && ops->bounded(n, u, bound) && ops->bounded(n, v, bound))
        *out = ops->row(n, u, v, NULL, 0);
    else if (!checked_row(n, u, v, NULL, 0, out))
        return LP_OVERFLOW;
    return LP_OK;
}

int lp_residuals(int isa, size_t m, size_t n, int64_t scale,
                 const int64_t *a, const int64_t *b, const int64_t *c,
                 const int64_t *x, const int64_t *y, int64_t *p, int64_t *q)
{
    if (!m || !n || m > SIZE_MAX / sizeof(*a) / n || scale < 1 ||
        !a || !b || !c || !x || !y || !p || !q)
        return LP_INVALID;
    const struct backend *ops = select_backend(isa);
    if (!ops)
        return LP_UNSUPPORTED;
    int64_t bound = magnitude_limit(m > n ? m : n);
    bool narrow = ops->bounded && ops->bounded(n, x, bound) && ops->bounded(m, y, bound)
                && ops->bounded(m * n, a, bound);
    for (size_t j = 0; j < n; ++j)
        q[j] = 0;
    for (size_t i = 0; i < m; ++i) {
        int64_t sum, rhs;
        if (narrow)
            sum = ops->row(n, a + i * n, x, q, y[i]);
        else if (!checked_row(n, a + i * n, x, q, y[i], &sum))
            return LP_OVERFLOW;
        if (!mul(b[i], scale, &rhs) || !sub(rhs, sum, p + i))
            return LP_OVERFLOW;
    }
    for (size_t j = 0; j < n; ++j) {
        int64_t cost;
        if (!mul(c[j], scale, &cost) || !sub(q[j], cost, q + j))
            return LP_OVERFLOW;
    }
    return LP_OK;
}

int lp_verify_optimal(int isa, size_t m, size_t n, int64_t scale,
                      const int64_t *a, const int64_t *b, const int64_t *c,
                      const int64_t *x, const int64_t *y, int64_t *p, int64_t *q)
{
    int status = lp_residuals(isa, m, n, scale, a, b, c, x, y, p, q);
    if (status != LP_OK)
        return status;
    for (size_t i = 0; i < m; ++i)
        if (y[i] < 0 || p[i] < 0)
            return LP_MISMATCH;
    for (size_t j = 0; j < n; ++j)
        if (x[j] < 0 || q[j] < 0)
            return LP_MISMATCH;
    int64_t left, right;
    status = lp_dot(isa, m, y, p, &left);
    if (status == LP_OK)
        status = lp_dot(isa, n, x, q, &right);
    if (status != LP_OK)
        return status;
    return (left == 0 && right == 0) ? LP_OK : LP_MISMATCH;
}

int lp_verify_farkas(int isa, size_t m, size_t n, int64_t scale, const int64_t *a,
                     const int64_t *b, const int64_t *y, int64_t *q)
{
    if (!m || !n || m > SIZE_MAX / sizeof(*a) / n || scale < 1 || !a || !b || !y || !q)
        return LP_INVALID;
    const struct backend *ops = select_backend(isa);
    if (!ops)
        return LP_UNSUPPORTED;
    int64_t bound = magnitude_limit(m);
    bool narrow = ops->bounded && ops->bounded(m, y, bound) && ops->bounded(m * n, a, bound);
    for (size_t j = 0; j < n; ++j)
        q[j] = 0;
    for (size_t i = 0; i < m; ++i) {
        if (narrow)
            ops->accumulate(n, a + i * n, y[i], q);
        else {
            for (size_t j = 0; j < n; ++j) {
                int64_t product;
                if (!mul(a[i * n + j], y[i], &product) || !add(q[j], product, q + j))
                    return LP_OVERFLOW;
            }
        }
    }
    int64_t value;
    int status = lp_dot(isa, m, b, y, &value);
    if (status != LP_OK)
        return status;
    for (size_t i = 0; i < m; ++i)
        if (y[i] < 0)
            return LP_MISMATCH;
    for (size_t j = 0; j < n; ++j)
        if (q[j] < 0)
            return LP_MISMATCH;
    return value < 0 ? LP_OK : LP_MISMATCH;
}

int lp_verify_unbounded(int isa, size_t m, size_t n, int64_t scale,
                        const int64_t *a, const int64_t *b, const int64_t *c,
                        const int64_t *x0, const int64_t *d, int64_t *p, int64_t *ad)
{
    if (!m || !n || m > SIZE_MAX / sizeof(*a) / n || scale < 1 ||
        !a || !b || !c || !x0 || !d || !p || !ad)
        return LP_INVALID;
    const struct backend *ops = select_backend(isa);
    if (!ops)
        return LP_UNSUPPORTED;
    int64_t bound = magnitude_limit(n);
    bool narrow = ops->bounded && ops->bounded(n, x0, bound) && ops->bounded(n, d, bound)
                && ops->bounded(m * n, a, bound);
    for (size_t i = 0; i < m; ++i) {
        const int64_t *row = a + i * n;
        int64_t sum, rhs;
        if (narrow) {
            sum = ops->row(n, row, x0, NULL, 0);
            ad[i] = ops->row(n, row, d, NULL, 0);
        } else if (!checked_row(n, row, x0, NULL, 0, &sum) ||
                   !checked_row(n, row, d, NULL, 0, ad + i))
            return LP_OVERFLOW;
        if (!mul(b[i], scale, &rhs) || !sub(rhs, sum, p + i))
            return LP_OVERFLOW;
    }
    int64_t gain;
    int status = lp_dot(isa, n, c, d, &gain);
    if (status != LP_OK)
        return status;
    for (size_t j = 0; j < n; ++j)
        if (x0[j] < 0 || d[j] < 0)
            return LP_MISMATCH;
    for (size_t i = 0; i < m; ++i)
        if (p[i] < 0 || ad[i] > 0)
            return LP_MISMATCH;
    return gain > 0 ? LP_OK : LP_MISMATCH;
}

static int pivot_core(int isa, size_t n, size_t k, int64_t prev, const int64_t *r,
                      const int64_t *p, int64_t *out, const int64_t *claim)
{
    if (k >= n || n > SIZE_MAX / sizeof(*r) || !prev || !r || !p || !p[k])
        return LP_INVALID;
    const struct backend *ops = select_backend(isa);
    if (!ops)
        return LP_UNSUPPORTED;
    bool narrow = ops->bounded && ops->bounded(n, r, INT32_MAX)
                && ops->bounded(n, p, INT32_MAX);
    /* Bound stack use for claim verification regardless of tableau width. */
    enum { BLOCK = 128 };
    int64_t tmp[BLOCK];
    for (size_t off = 0; off < n; off += BLOCK) {
        size_t count = n - off < BLOCK ? n - off : BLOCK;
        int64_t *v = claim ? tmp : out + off;
        if (narrow)
            ops->numerators(count, r + off, p + off, r[k], p[k], v);
        else {
            for (size_t j = 0; j < count; ++j) {
                int64_t u, w;
                if (!mul(p[k], r[off + j], &u) || !mul(r[k], p[off + j], &w)
                    || !sub(u, w, v + j))
                    return LP_OVERFLOW;
            }
        }
        if (prev != 1) {
            for (size_t j = 0; j < count; ++j) {
                if (prev == -1 && v[j] == INT64_MIN)
                    return LP_OVERFLOW;
                if (v[j] % prev)
                    return LP_INEXACT;
                v[j] /= prev;
            }
        }
        if (claim) {
            for (size_t j = 0; j < count; ++j)
                if (v[j] != claim[off + j])
                    return LP_MISMATCH;
        }
    }
    return LP_OK;
}

int lp_pivot(int isa, size_t n, size_t k, int64_t prev, const int64_t *row,
             const int64_t *pivot, int64_t *out)
{
    return out ? pivot_core(isa, n, k, prev, row, pivot, out, NULL) : LP_INVALID;
}

int lp_verify_pivot(int isa, size_t n, size_t k, int64_t prev, const int64_t *row,
                    const int64_t *pivot, const int64_t *claim)
{
    return claim ? pivot_core(isa, n, k, prev, row, pivot, NULL, claim) : LP_INVALID;
}
