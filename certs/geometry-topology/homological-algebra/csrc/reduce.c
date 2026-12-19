#include "reduce.h"

#include <stdlib.h>
#include <string.h>

#if (defined(__x86_64__) || defined(__i386__)) && (defined(__GNUC__) || defined(__clang__))
#define F2_SIMD 1
#include <immintrin.h>
#else
#define F2_SIMD 0
#endif

const char *f2_message(int status) {
    switch (status) {
        case F2_OK: return "ok";
        case F2_ARGUMENT: return "invalid size, buffer or clearing flag";
        case F2_MEMORY: return "allocation failed";
        case F2_ISA: return "instruction set unavailable";
        case F2_ORDER: return "boundary must be strictly upper triangular";
        case F2_GRADING: return "boundary must lower degree by one";
        case F2_SQUARE: return "boundary squared is nonzero";
        case F2_BASIS: return "basis must be graded and unit upper triangular";
        case F2_PRODUCT: return "boundary times basis differs from reduced matrix";
        case F2_LOW: return "incorrect pivot index";
        case F2_DUPLICATE: return "repeated pivot";
        default: return "unknown error";
    }
}

int f2_available(int isa) {
#if F2_SIMD
    if (isa == F2_AVX2) return !!__builtin_cpu_supports("avx2");
    if (isa == F2_AVX512F) return !!__builtin_cpu_supports("avx512f");
#endif
    return isa == F2_SCALAR;
}

typedef void (*xor_fn)(uint64_t *, const uint64_t *, size_t);

/* Keep the reference loop scalar even at high optimization levels. */
#if defined(__GNUC__) && !defined(__clang__)
__attribute__((optimize("no-tree-vectorize")))
#endif
static void xor_scalar(uint64_t *dst, const uint64_t *src, size_t words) {
#if defined(__clang__)
#pragma clang loop vectorize(disable) interleave(disable)
#endif
    for (size_t i = 0; i < words; ++i) dst[i] ^= src[i];
}

#if F2_SIMD
__attribute__((target("avx2")))
static void xor_avx2(uint64_t *dst, const uint64_t *src, size_t words) {
    size_t i = 0;
    for (; i + 4 <= words; i += 4) {
        __m256i a = _mm256_loadu_si256((const __m256i *)(dst + i));
        __m256i b = _mm256_loadu_si256((const __m256i *)(src + i));
        _mm256_storeu_si256((__m256i *)(dst + i), _mm256_xor_si256(a, b));
    }
    for (; i < words; ++i) dst[i] ^= src[i];
}

__attribute__((target("avx512f")))
static void xor_avx512f(uint64_t *dst, const uint64_t *src, size_t words) {
    size_t i = 0;
    for (; i + 8 <= words; i += 8) {
        __m512i a = _mm512_loadu_si512(dst + i);
        __m512i b = _mm512_loadu_si512(src + i);
        _mm512_storeu_si512(dst + i, _mm512_xor_si512(a, b));
    }
    for (; i < words; ++i) dst[i] ^= src[i];
}
#endif

/* No count-leading/trailing-zeros operation is called on zero. */
static int32_t last_bit(const uint64_t *x, size_t words) {
    while (words > 0) {
        uint64_t w = x[--words];
        if (w != 0) {
#if defined(__GNUC__) || defined(__clang__)
            return (int32_t)(64 * words + 63 - __builtin_clzll(w));
#else
            int offset = 0;
            while ((w >>= 1)) ++offset;
            return (int32_t)(64 * words + offset);
#endif
        }
    }
    return -1;
}

static unsigned first_bit(uint64_t word) {
#if defined(__GNUC__) || defined(__clang__)
    return (unsigned)__builtin_ctzll(word);
#else
    unsigned offset = 0;
    while (!(word & 1)) { word >>= 1; ++offset; }
    return offset;
#endif
}

/* Compute D times a column of D or V. The caller checks its support bound. */
static int multiply(size_t words, const uint32_t *degree, uint32_t target,
                    const uint64_t *d, const uint64_t *column,
                    const size_t *length, uint64_t *sum, int grade_error) {
    memset(sum, 0, words * sizeof(*sum));
    for (size_t w = 0; w < words; ++w) {
        for (uint64_t bits = column[w]; bits; bits &= bits - 1) {
            size_t i = w * 64 + first_bit(bits);
            if (degree[i] != target) return grade_error;
            if (length[i]) xor_scalar(sum, d + i * words, length[i]);
        }
    }
    return F2_OK;
}

static int validate(size_t n, size_t words, const uint32_t *degree,
                    const uint64_t *d, size_t *length, uint64_t *sum) {
    for (size_t j = 0; j < n; ++j) {
        const uint64_t *column = d + j * words;
        int32_t pivot = last_bit(column, words);
        if (pivot >= (int32_t)j) return F2_ORDER;
        length[j] = (size_t)(pivot + 64) / 64;
        if (pivot < 0) continue;
        if (degree[j] == 0) return F2_GRADING;
        int rc = multiply(words, degree, degree[j] - 1, d, column, length, sum, F2_GRADING);
        if (rc) return rc;
        if (last_bit(sum, words) >= 0) return F2_SQUARE;
    }
    return F2_OK;
}

struct cell {
    uint32_t degree;
    int32_t index;
};

static int descending_degree(const void *left, const void *right) {
    const struct cell *a = left, *b = right;
    if (a->degree != b->degree) return a->degree > b->degree ? -1 : 1;
    return a->index - b->index;
}

int f2_reduce(size_t n, const uint32_t *degree, const uint64_t *boundary,
              uint64_t *reduced, int32_t *low, int isa, int clearing) {
    if (n > F2_MAX_CELLS || (clearing != 0 && clearing != 1)) return F2_ARGUMENT;
    if (!f2_available(isa)) return F2_ISA;
    if (!n) return F2_OK;
    if (!degree || !boundary || !reduced || !low) return F2_ARGUMENT;
    xor_fn add = xor_scalar;
#if F2_SIMD
    if (isa == F2_AVX2) add = xor_avx2;
    if (isa == F2_AVX512F) add = xor_avx512f;
#endif
    size_t words = (n + 63) / 64;
    size_t *length = malloc(n * sizeof(*length));
    uint64_t *sum = malloc(words * sizeof(*sum));
    int32_t *owner = malloc(n * sizeof(*owner));
    struct cell *order = malloc(n * sizeof(*order));
    int rc = F2_MEMORY;
    if (!length || !sum || !owner || !order) goto done;
    rc = validate(n, words, degree, boundary, length, sum);
    if (rc) goto done;
    for (size_t i = 0; i < n; ++i) {
        owner[i] = -1;
        order[i] = (struct cell){degree[i], (int32_t)i};
    }
    if (clearing) qsort(order, n, sizeof(*order), descending_degree);

    for (size_t k = 0; k < n; ++k) {
        int32_t j = order[k].index;
        uint64_t *column = reduced + j * words;
        /* A pivot of a higher-dimensional column is a cycle's last
         * cell. D squared vanishes, so its own column reduces to zero. */
        if (clearing && owner[j] >= 0) {
            memset(column, 0, words * sizeof(*column));
            low[j] = -1;
            continue;
        }
        memcpy(column, boundary + j * words, words * sizeof(*column));
        int32_t i = last_bit(column, length[j]);
        while (i >= 0 && owner[i] >= 0) {
            size_t active = (size_t)i / 64 + 1;
            add(column, reduced + owner[i] * words, active);
            i = last_bit(column, active);
        }
        low[j] = i;
        if (i >= 0) owner[i] = j;
    }
done:
    free(order);
    free(owner);
    free(sum);
    free(length);
    return rc;
}

int f2_verify(size_t n, const uint32_t *degree, const uint64_t *boundary,
              const uint64_t *basis, const uint64_t *reduced, const int32_t *low) {
    if (n > F2_MAX_CELLS) return F2_ARGUMENT;
    if (!n) return F2_OK;
    if (!degree || !boundary || !basis || !reduced || !low) return F2_ARGUMENT;
    size_t words = (n + 63) / 64;
    size_t *length = malloc(n * sizeof(*length));
    uint64_t *sum = malloc(words * sizeof(*sum));
    unsigned char *seen = calloc(n, sizeof(*seen));
    int rc = F2_MEMORY;
    if (!length || !sum || !seen) goto done;
    rc = validate(n, words, degree, boundary, length, sum);
    if (rc) goto done;
    for (size_t j = 0; j < n; ++j) {
        const uint64_t *v = basis + j * words;
        if (last_bit(v, words) != (int32_t)j) { rc = F2_BASIS; break; }
        rc = multiply(words, degree, degree[j], boundary, v, length, sum, F2_BASIS);
        if (rc) break;
        if (memcmp(sum, reduced + j * words, words * sizeof(*sum)) != 0) {
            rc = F2_PRODUCT;
            break;
        }
        int32_t i = last_bit(sum, words);
        if (i != low[j]) { rc = F2_LOW; break; }
        if (i >= 0 && seen[i]) { rc = F2_DUPLICATE; break; }
        if (i >= 0) seen[i] = 1;
    }
done:
    free(seen);
    free(sum);
    free(length);
    return rc;
}

int f2_pairing(size_t n, const int32_t *low, int32_t *births, int32_t *deaths,
               size_t *count) {
    if (n > F2_MAX_CELLS || !count || (n && (!low || !births || !deaths))) {
        return F2_ARGUMENT;
    }
    size_t used = 0;
    for (int32_t j = 0; j < (int32_t)n; ++j) {
        int32_t i = low[j];
        if (i == -1) {
            births[used++] = j;
            deaths[j] = -1;
        } else {
            if (i < 0 || i >= j || low[i] != -1) return F2_LOW;
            if (deaths[i] != -1) return F2_DUPLICATE;
            deaths[i] = j;
        }
    }
    /* Compact in place. The k-th birth index is always at least k. */
    for (size_t k = 0; k < used; ++k) deaths[k] = deaths[births[k]];
    *count = used;
    return F2_OK;
}
