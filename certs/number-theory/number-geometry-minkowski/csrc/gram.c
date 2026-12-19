#include "gram.h"

#if !defined(GRAM_PORTABLE) && defined(__GNUC__) && \
    (defined(__x86_64__) || defined(__i386__))
#include <immintrin.h>
#define GRAM_SIMD 1
#else
#define GRAM_SIMD 0
#endif

enum { DIM = 8, BLOCK = 64, MAX_ENTRY = 1 << 20, MAX_NORM = 4096 };

int gram_available(int mode) {
    if (mode == GRAM_AUTO || mode == GRAM_SCALAR) return 1;
#if GRAM_SIMD
    if (mode == GRAM_AVX2) return !!__builtin_cpu_supports("avx2");
    if (mode == GRAM_AVX512F) return !!__builtin_cpu_supports("avx512f");
#endif
    return 0;
}

/* The upper endpoint is exclusive, including when x == INT64_MAX. */
static int64_t isqrt64(int64_t x) {
    int64_t lo = 0, hi = INT64_C(1) << 32;
    while (hi - lo > 1) {
        int64_t m = (lo + hi) / 2;
        if (m <= x / m) lo = m;
        else hi = m;
    }
    return lo;
}

static int bad_shape(size_t n, const int64_t *g, size_t count) {
    if (!g || n < 1 || n > DIM || count > SIZE_MAX / sizeof(*g) / n) return 1;
    for (size_t i = 0; i < n; ++i)
        for (size_t j = 0; j < i; ++j)
            if (g[i*n+j] != g[j*n+i]) return 1;
    return 0;
}

struct row {
    size_t len, offset[DIM];
    int32_t weight[DIM];
};

/* Store only the nonzero row terms. Bound every partial dot product and
 * every partial quadratic sum by its absolute majorant before dispatch. */
static int prepare(size_t n, const int64_t *g, size_t count, const int64_t *z,
                   struct row *rows) {
    int64_t total = 0, largest = 1;
    for (size_t i = 0; i < n; ++i) {
        struct row *r = &rows[i];
        r->len = 0;
        int64_t sum = 0;
        for (size_t j = 0; j < n; ++j) {
            int64_t a = g[i*n+j];
            if (a == 0) continue;
            if (a < -INT32_MAX || a > INT32_MAX) return GRAM_RANGE;
            sum += a < 0 ? -a : a;
            r->offset[r->len] = j * count;
            r->weight[r->len++] = (int32_t)a;
        }
        total += sum;
        if (sum > largest) largest = sum;
    }
    if (largest > INT32_MAX) return GRAM_RANGE;
    int64_t bound = INT32_MAX / largest;
    if (total && bound > INT64_MAX / total / bound)
        bound = isqrt64(INT64_MAX / total);
    for (size_t i = 0; i < n * count; ++i)
        if (z[i] < -bound || z[i] > bound) return GRAM_RANGE;
    return GRAM_OK;
}

#if GRAM_SIMD
/* Each 64-bit lane carries a signed 32-bit coordinate in its low half.
 * Only those low halves enter the widening signed product. */
__attribute__((target("avx2")))
static size_t eval4(size_t n, const struct row *rows, size_t count,
                    const int64_t *z, int64_t *q) {
    size_t k = 0;
    for (; k + 4 <= count; k += 4) {
        __m256i sum = _mm256_setzero_si256();
        for (size_t i = 0; i < n; ++i) {
            const struct row *r = &rows[i];
            __m256i dot = _mm256_setzero_si256();
            for (size_t j = 0; j < r->len; ++j) {
                __m256i x = _mm256_loadu_si256((const __m256i *)(z + k + r->offset[j]));
                __m256i a = _mm256_set1_epi32(r->weight[j]);
                dot = _mm256_add_epi32(dot, _mm256_mullo_epi32(a, x));
            }
            __m256i y = _mm256_loadu_si256((const __m256i *)(z + k + i*count));
            sum = _mm256_add_epi64(sum, _mm256_mul_epi32(dot, y));
        }
        _mm256_storeu_si256((__m256i *)(q + k), sum);
    }
    return k;
}

__attribute__((target("avx512f")))
static size_t eval8(size_t n, const struct row *rows, size_t count,
                    const int64_t *z, int64_t *q) {
    size_t k = 0;
    for (; k + 8 <= count; k += 8) {
        __m512i sum = _mm512_setzero_si512();
        for (size_t i = 0; i < n; ++i) {
            const struct row *r = &rows[i];
            __m512i dot = _mm512_setzero_si512();
            for (size_t j = 0; j < r->len; ++j) {
                __m512i x = _mm512_loadu_si512(z + k + r->offset[j]);
                __m512i a = _mm512_set1_epi32(r->weight[j]);
                dot = _mm512_add_epi32(dot, _mm512_mullo_epi32(a, x));
            }
            __m512i y = _mm512_loadu_si512(z + k + i*count);
            sum = _mm512_add_epi64(sum, _mm512_mul_epi32(dot, y));
        }
        _mm512_storeu_si512(q + k, sum);
    }
    return k;
}
#endif

int gram_eval(int mode, size_t n, const int64_t *g, size_t count,
              const int64_t *z, int64_t *q) {
    if (bad_shape(n, g, count) || !q || !z) return GRAM_INVALID;
    if (!gram_available(mode)) return GRAM_UNSUPPORTED;
    struct row rows[DIM];
    int status = prepare(n, g, count, z, rows);
    if (status) return status;
    size_t k = 0;
#if GRAM_SIMD
    if (mode == GRAM_AUTO)
        mode = gram_available(GRAM_AVX512F) ? GRAM_AVX512F :
               gram_available(GRAM_AVX2) ? GRAM_AVX2 : GRAM_SCALAR;
    if (mode == GRAM_AVX512F) k = eval8(n, rows, count, z, q);
    if (mode == GRAM_AVX2) k = eval4(n, rows, count, z, q);
#endif
    for (; k < count; ++k) {
        int64_t sum = 0;
        for (size_t i = 0; i < n; ++i) {
            const struct row *r = &rows[i];
            int64_t dot = 0;
            for (size_t j = 0; j < r->len; ++j)
                dot += r->weight[j] * z[k + r->offset[j]];
            sum += z[k + i*count] * dot;
        }
        q[k] = sum;
    }
    return GRAM_OK;
}

struct form {
    size_t n;
    int64_t t[DIM][DIM];
};

/* Fraction-free elimination gives d[k] = t[k][k], d[-1] = 1 and
 * q(z) = sum_k (sum_{j>=k} t[k][j]*z[j])^2 / (d[k-1]*d[k]).
 * Bounded entries keep each difference of products within 2^41. */
static int factor(struct form *f, size_t n, const int64_t *g) {
    f->n = n;
    for (size_t i = 0; i < n; ++i)
        for (size_t j = 0; j < n; ++j) {
            int64_t a = g[i*n+j];
            if (a < -MAX_ENTRY || a > MAX_ENTRY) return GRAM_RANGE;
            f->t[i][j] = a;
        }
    int64_t prev = 1;
    for (size_t k = 0; k < n; ++k) {
        int64_t pivot = f->t[k][k];
        if (pivot <= 0) return GRAM_INVALID;
        for (size_t i = k+1; i < n; ++i)
            for (size_t j = k+1; j < n; ++j) {
                int64_t b = pivot*f->t[i][j] - f->t[i][k]*f->t[k][j];
                if (b % prev) return GRAM_INVALID;
                b /= prev;
                if (b < -MAX_ENTRY || b > MAX_ENTRY) return GRAM_RANGE;
                f->t[i][j] = b;
            }
        prev = pivot;
    }
    return GRAM_OK;
}

static int64_t floor_div(int64_t a, int64_t b) {
    return a / b - (a % b < 0);
}

static int compare(size_t n, const int64_t *a, const int64_t *b) {
    for (size_t i = 0; i < n; ++i)
        if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
    return 0;
}

struct search {
    struct form f;
    int64_t z[DIM], limit;
    size_t found, cap;
    int64_t *output;
    const int64_t *expected;
    unsigned mask;
    int minimal;
};

static int visit(struct search *s, int64_t q) {
    size_t n = s->f.n;
    if (s->output) {
        if (s->found == s->cap) return GRAM_FULL;
        for (size_t i = 0; i < n; ++i) s->output[s->found*n+i] = s->z[i];
        ++s->found;
        return GRAM_OK;
    }
    if (s->mask) {
        unsigned parity = 0;
        for (size_t i = 0; i < n; ++i)
            parity |= ((unsigned)s->z[i] & 1u) << i;
        if (parity != s->mask) return GRAM_OK;
    }
    if (q < s->limit) return s->minimal && q != 0 ? GRAM_MISMATCH : GRAM_OK;
    size_t lo = 0, hi = s->cap;
    while (lo < hi) {
        size_t mid = lo + (hi-lo)/2;
        int cmp = compare(n, s->z, s->expected + mid*n);
        if (cmp < 0) hi = mid;
        else if (cmp > 0) lo = mid+1;
        else {
            ++s->found;
            return GRAM_OK;
        }
    }
    return GRAM_MISMATCH;
}

/* budget is the remaining squared radius times d[k]. After choosing z[k],
 * multiply by d[k-1] and divide by d[k] to obtain the next integer budget.
 * The radicand is at most 2^52. Tail shifts are bounded by 7*2^51. */
static int descend(struct search *s, size_t k, int64_t budget) {
    const struct form *f = &s->f;
    int64_t prev = k ? f->t[k-1][k-1] : 1, pivot = f->t[k][k];
    int64_t room = budget * prev, radius = isqrt64(room), shift = 0;
    for (size_t j = k+1; j < f->n; ++j) shift += f->t[k][j] * s->z[j];
    int64_t lo = -floor_div(radius + shift, pivot);
    int64_t hi = floor_div(radius - shift, pivot);
    if (lo < -INT32_MAX || hi > INT32_MAX) return GRAM_RANGE;
    for (int64_t x = lo; x <= hi; ++x) {
        s->z[k] = x;
        int64_t dot = pivot*x + shift;
        int64_t left = room - dot*dot;
        if (left % pivot) return GRAM_INVALID;
        int64_t next = left / pivot;
        int rc = k ? descend(s, k-1, next) : visit(s, s->limit-next);
        if (rc) return rc;
    }
    return GRAM_OK;
}

static int run(struct search *s, size_t n, const int64_t *g) {
    if (s->limit < 0 || s->limit > MAX_NORM) return GRAM_RANGE;
    int rc = factor(&s->f, n, g);
    if (rc) return rc;
    return descend(s, n-1, s->limit * s->f.t[n-1][n-1]);
}

int gram_enumerate(size_t n, const int64_t *g, int64_t limit,
                   size_t cap, int64_t *rows, size_t *count) {
    if (bad_shape(n, g, cap) || !rows || !count) return GRAM_INVALID;
    struct search s = {.limit = limit, .cap = cap, .output = rows};
    int rc = run(&s, n, g);
    *count = s.found;
    return rc;
}

int gram_verify(int mode, size_t n, const int64_t *g, int64_t target,
                unsigned mask, int minimal, int relevant,
                size_t count, const int64_t *rows) {
    if (bad_shape(n, g, count) || !rows || !count || target <= 0 ||
        mask >= (1u << n) || (minimal != 0 && minimal != 1) ||
        (mask && !minimal)) return GRAM_INVALID;
    if (relevant != (mask && count == 2)) return GRAM_MISMATCH;
    if (target > MAX_NORM) return GRAM_RANGE;
    for (size_t start = 0; start < count; start += BLOCK) {
        int64_t z[DIM*BLOCK] = {0}, q[BLOCK];
        size_t m = count-start < BLOCK ? count-start : BLOCK;
        /* Exercise full SIMD lanes even for a single antipodal pair. */
        size_t width = (m + 7) / 8 * 8;
        for (size_t j = 0; j < m; ++j) {
            const int64_t *v = rows + (start+j)*n;
            if (start+j && compare(n, v-n, v) >= 0) return GRAM_MISMATCH;
            for (size_t i = 0; i < n; ++i) z[i*width+j] = v[i];
        }
        int rc = gram_eval(mode, n, g, width, z, q);
        if (rc) return rc;
        for (size_t j = 0; j < m; ++j)
            if (q[j] != target) return GRAM_MISMATCH;
    }
    struct search s = {.limit = target, .cap = count, .expected = rows,
                       .mask = mask, .minimal = minimal};
    int rc = run(&s, n, g);
    if (rc) return rc;
    /* An entire nonzero parity class is closed under negation, so a
     * complete two-element minimum set is necessarily an antipodal pair. */
    return s.found == count ? GRAM_OK : GRAM_MISMATCH;
}

int gram_babai(int mode, size_t n, const int64_t *g, size_t count,
               const int64_t *a, int64_t h, int64_t threshold,
               int64_t *z, int64_t *q, uint8_t *hit) {
    if (bad_shape(n, g, count) || !a || !z || !q || !hit || h <= 0 ||
        threshold < 0) return GRAM_INVALID;
    if (!gram_available(mode)) return GRAM_UNSUPPORTED;
    if (h > INT32_MAX) return GRAM_RANGE;
    struct form f;
    int rc = factor(&f, n, g);
    if (rc) return rc;
    for (size_t start = 0; start < count; start += BLOCK) {
        int64_t r[DIM*BLOCK];
        size_t m = count-start < BLOCK ? count-start : BLOCK;
        for (size_t k = n; k-- > 0;) {
            int64_t pivot = f.t[k][k], den = pivot*h;
            for (size_t j = 0; j < m; ++j) {
                size_t index = k*count + start + j;
                int64_t value = a[index];
                if (value < -INT32_MAX || value > INT32_MAX) return GRAM_RANGE;
                int64_t num = pivot*value;
                for (size_t i = k+1; i < n; ++i) num -= f.t[k][i] * r[i*m+j];
                /* |num| <= 8*2^51, and |h*z| <= |num|/pivot + h. */
                z[index] = floor_div(num + den/2, den);
                int64_t residual = h*z[index] - value;
                if (residual < -INT32_MAX || residual > INT32_MAX) return GRAM_RANGE;
                r[k*m+j] = residual;
            }
        }
        rc = gram_eval(mode, n, g, m, r, q+start);
        if (rc) return rc;
        for (size_t j = start; j < start+m; ++j) hit[j] = q[j] <= threshold;
    }
    return GRAM_OK;
}
