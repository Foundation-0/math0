#include "bp.h"

#include <stdlib.h>
#include <string.h>

#if !defined(BP_PORTABLE) && (defined(__x86_64__) || defined(__i386__)) && \
    (defined(__GNUC__) || defined(__clang__))
#define BP_SIMD 1
#include <immintrin.h>
#define AVX2 __attribute__((target("avx2")))
#define AVX512 __attribute__((target("avx512f")))
#else
#define BP_SIMD 0
#endif

struct bp_plan {
    enum bp_op op;
    enum bp_isa isa;
    size_t rows, cols;
    int64_t *table, *lo, *hi, *left;
};

int bp_available(enum bp_isa isa)
{
    switch (isa) {
    case BP_SCALAR:
    case BP_AUTO:
        return 1;
#if BP_SIMD
    case BP_AVX2:
        return __builtin_cpu_supports("avx2") != 0;
    case BP_AVX512F:
        return __builtin_cpu_supports("avx512f") != 0;
#endif
    default:
        return 0;
    }
}

void bp_close(struct bp_plan *p)
{
    if (p) {
        free(p->left);
        free(p->hi);
        free(p->lo);
        free(p->table);
        free(p);
    }
}

enum bp_status bp_open(struct bp_plan **plan, enum bp_op op, enum bp_isa isa,
                       size_t rows, size_t cols, const int64_t *table)
{
    if (!plan || !table || !rows || !cols ||
        (op != BP_SUM_PRODUCT && op != BP_MAX_PRODUCT && op != BP_MAX_SUM))
        return BP_INVALID;
    if (rows > SIZE_MAX / sizeof(int64_t) / cols)
        return BP_OVERFLOW;
    if (!bp_available(isa))
        return BP_UNSUPPORTED;
    if (isa == BP_AUTO)
        isa = bp_available(BP_AVX512F) ? BP_AVX512F :
              bp_available(BP_AVX2) ? BP_AVX2 : BP_SCALAR;

    struct bp_plan *p = malloc(sizeof *p);
    if (!p)
        return BP_NOMEM;
    p->op = op;
    p->isa = isa;
    p->rows = rows;
    p->cols = cols;
    p->table = malloc(rows * cols * sizeof *table);
    p->lo = malloc(rows * sizeof *p->lo);
    p->hi = malloc(rows * sizeof *p->hi);
    p->left = malloc(rows * sizeof *p->left);
    if (!p->table || !p->lo || !p->hi || !p->left) {
        bp_close(p);
        return BP_NOMEM;
    }
    memcpy(p->table, table, rows * cols * sizeof *table);
    for (size_t r = 0; r < rows; ++r) {
        const int64_t *row = p->table + r * cols;
        int64_t lo = row[0], hi = row[0];
        for (size_t c = 1; c < cols; ++c) {
            if (lo > row[c])
                lo = row[c];
            if (hi < row[c])
                hi = row[c];
        }
        if (op != BP_MAX_SUM && lo < 0) {
            bp_close(p);
            return BP_INVALID;
        }
        p->lo[r] = lo;
        p->hi[r] = hi;
    }
    *plan = p;
    return BP_OK;
}

static int add_overflows(int64_t a, int64_t b)
{
    return b > 0 ? a > INT64_MAX - b : a < INT64_MIN - b;
}

static enum bp_status prepare(struct bp_plan *p, const int64_t *local,
                              size_t count, const int64_t *const incoming[])
{
    int64_t bound = 0;
    for (size_t r = 0; r < p->rows; ++r) {
        int64_t a = local[r];
        if (p->op == BP_MAX_SUM) {
            for (size_t k = 0; k < count; ++k) {
                int64_t b = incoming[k][r];
                if (add_overflows(a, b))
                    return BP_OVERFLOW;
                a += b;
            }
            if (add_overflows(a, p->lo[r]) || add_overflows(a, p->hi[r]))
                return BP_OVERFLOW;
        } else {
            if (a < 0)
                return BP_INVALID;
            for (size_t k = 0; k < count; ++k) {
                int64_t b = incoming[k][r];
                if (b < 0)
                    return BP_INVALID;
                if (b && a > INT64_MAX / b)
                    return BP_OVERFLOW;
                a *= b;
            }
            if (a && p->hi[r] > (INT64_MAX - bound) / a)
                return BP_OVERFLOW;
            if (p->op == BP_SUM_PRODUCT)
                bound += a * p->hi[r];
        }
        p->left[r] = a;
    }
    return BP_OK;
}

/* The same scalar loop handles a vector tail of arbitrary length. */
static void scalar(const struct bp_plan *p, size_t start, int64_t *out, uint64_t *arg)
{
    for (size_t r = 0; r < p->rows; ++r) {
        const int64_t *row = p->table + r * p->cols;
        const int64_t left = p->left[r];
        for (size_t c = start; c < p->cols; ++c) {
            int64_t value = p->op == BP_MAX_SUM ? left + row[c] : left * row[c];
            if (p->op == BP_SUM_PRODUCT) {
                out[c] += value;
            } else if (value > out[c]) {
                out[c] = value;
                arg[c] = r;
            }
        }
    }
}

#if BP_SIMD
/* Reconstruct the low 64 bits from 32-bit products. The range proof
 * already excludes high bits. No 64-bit packed multiply is required. */
AVX2 static inline __m256i product4(__m256i a, __m256i b, int narrow)
{
    __m256i low = _mm256_mul_epu32(a, b);
    if (narrow)
        return low;
    __m256i mid = _mm256_add_epi64(_mm256_mul_epu32(_mm256_srli_epi64(a, 32), b),
                                   _mm256_mul_epu32(a, _mm256_srli_epi64(b, 32)));
    return _mm256_add_epi64(low, _mm256_slli_epi64(mid, 32));
}

AVX2 static void vector4(const struct bp_plan *p, int64_t *out, uint64_t *arg)
{
    const size_t end = p->cols / 4 * 4;
    for (size_t r = 0; r < p->rows; ++r) {
        const int64_t *row = p->table + r * p->cols;
        const int narrow = p->left[r] <= UINT32_MAX && p->hi[r] <= UINT32_MAX;
        const __m256i left = _mm256_set1_epi64x(p->left[r]);
        const __m256i src = _mm256_set1_epi64x((int64_t)r);
        for (size_t c = 0; c < end; c += 4) {
            __m256i b = _mm256_loadu_si256((const __m256i_u *)(row + c));
            __m256i value = p->op == BP_MAX_SUM ? _mm256_add_epi64(left, b) :
                                                  product4(left, b, narrow);
            __m256i old = _mm256_loadu_si256((const __m256i_u *)(out + c));
            if (p->op == BP_SUM_PRODUCT) {
                value = _mm256_add_epi64(value, old);
            } else {
                __m256i mask = _mm256_cmpgt_epi64(value, old);
                __m256i idx = _mm256_loadu_si256((const __m256i_u *)(arg + c));
                value = _mm256_blendv_epi8(old, value, mask);
                _mm256_storeu_si256((__m256i_u *)(arg + c), _mm256_blendv_epi8(idx, src, mask));
            }
            _mm256_storeu_si256((__m256i_u *)(out + c), value);
        }
    }
    if (end < p->cols)
        scalar(p, end, out, arg);
}

AVX512 static inline __m512i product8(__m512i a, __m512i b, int narrow)
{
    __m512i low = _mm512_mul_epu32(a, b);
    if (narrow)
        return low;
    __m512i mid = _mm512_add_epi64(_mm512_mul_epu32(_mm512_srli_epi64(a, 32), b),
                                   _mm512_mul_epu32(a, _mm512_srli_epi64(b, 32)));
    return _mm512_add_epi64(low, _mm512_slli_epi64(mid, 32));
}

AVX512 static void vector8(const struct bp_plan *p, int64_t *out, uint64_t *arg)
{
    const size_t end = p->cols / 8 * 8;
    for (size_t r = 0; r < p->rows; ++r) {
        const int64_t *row = p->table + r * p->cols;
        const int narrow = p->left[r] <= UINT32_MAX && p->hi[r] <= UINT32_MAX;
        const __m512i left = _mm512_set1_epi64(p->left[r]);
        const __m512i src = _mm512_set1_epi64((int64_t)r);
        for (size_t c = 0; c < end; c += 8) {
            __m512i b = _mm512_loadu_si512(row + c);
            __m512i value = p->op == BP_MAX_SUM ? _mm512_add_epi64(left, b) :
                                                  product8(left, b, narrow);
            __m512i old = _mm512_loadu_si512(out + c);
            if (p->op == BP_SUM_PRODUCT) {
                _mm512_storeu_si512(out + c, _mm512_add_epi64(value, old));
            } else {
                __mmask8 mask = _mm512_cmpgt_epi64_mask(value, old);
                _mm512_mask_storeu_epi64(out + c, mask, value);
                _mm512_mask_storeu_epi64(arg + c, mask, src);
            }
        }
    }
    if (end < p->cols)
        scalar(p, end, out, arg);
}
#endif

enum bp_status bp_step(struct bp_plan *p, const int64_t *local, size_t count,
                       const int64_t *const incoming[], int64_t *out, uint64_t *arg)
{
    if (!p || !local || !out || (!arg && p->op != BP_SUM_PRODUCT) ||
        (count && !incoming))
        return BP_INVALID;
    for (size_t k = 0; k < count; ++k)
        if (!incoming[k])
            return BP_INVALID;
    enum bp_status status = prepare(p, local, count, incoming);
    if (status != BP_OK)
        return status;

    for (size_t c = 0; c < p->cols; ++c) {
        out[c] = p->op == BP_MAX_SUM ? INT64_MIN : 0;
        if (p->op != BP_SUM_PRODUCT)
            arg[c] = 0;
    }
    switch (p->isa) {
#if BP_SIMD
    case BP_AVX512F:
        vector8(p, out, arg);
        break;
    case BP_AVX2:
        vector4(p, out, arg);
        break;
#endif
    default:
        scalar(p, 0, out, arg);
    }
    return BP_OK;
}
