#include "kernels.h"

#include <stddef.h>

#if !defined(CD_SCALAR_ONLY) && (defined(__x86_64__) || defined(__i386__)) && \
    (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
#define CD_SIMD 1
#define AVX2 __attribute__((target("avx2")))
#define AVX512F __attribute__((target("avx512f")))
#else
#define CD_SIMD 0
#endif

/* Keep the scalar reference independent of loop vectorization at -O3. */
#if defined(__clang__)
#define SCALAR
#define SERIAL _Pragma("clang loop vectorize(disable) interleave(disable)")
#elif defined(__GNUC__)
#define SCALAR __attribute__((optimize("no-tree-vectorize")))
#define SERIAL
#else
#define SCALAR
#define SERIAL
#endif

int cd_available(int isa)
{
    if (isa == CD_SCALAR)
        return 1;
#if CD_SIMD
    if (isa == CD_AVX2)
        return !!__builtin_cpu_supports("avx2");
    if (isa == CD_AVX512F)
        return !!__builtin_cpu_supports("avx512f");
#endif
    return 0;
}

typedef int64_t (*dot_fn)(const int64_t *, const int64_t *, int);

static SCALAR int64_t dot_scalar(const int64_t *x, const int64_t *y, int len)
{
    int64_t sum = 0;
    SERIAL
    for (int i = 0; i < len; ++i)
        sum += x[i] * y[i];
    return sum;
}

#if CD_SIMD
/* Validation bounds each factor by 1, so a signed low-half product is exact.
 * Each lane and the final reduction accumulate in signed 64 bits. */
static AVX2 int64_t dot_avx2(const int64_t *x, const int64_t *y, int len)
{
    __m256i sum = _mm256_setzero_si256();
    int i = 0;
    for (; i + 4 <= len; i += 4) {
        __m256i a = _mm256_loadu_si256((const __m256i *)(x + i));
        __m256i b = _mm256_loadu_si256((const __m256i *)(y + i));
        sum = _mm256_add_epi64(sum, _mm256_mul_epi32(a, b));
    }
    int64_t lane[4];
    _mm256_storeu_si256((__m256i *)lane, sum);
    int64_t total = lane[0] + lane[1] + lane[2] + lane[3];
    for (; i < len; ++i)
        total += x[i] * y[i];
    return total;
}

static AVX512F int64_t dot_avx512f(const int64_t *x, const int64_t *y, int len)
{
    __m512i sum = _mm512_setzero_si512();
    int i = 0;
    for (; i + 8 <= len; i += 8) {
        __m512i a = _mm512_loadu_si512(x + i);
        __m512i b = _mm512_loadu_si512(y + i);
        sum = _mm512_add_epi64(sum, _mm512_mul_epi32(a, b));
    }
    if (i < len) {
        __mmask8 tail = (__mmask8)((1U << (len - i)) - 1);
        __m512i a = _mm512_maskz_loadu_epi64(tail, x + i);
        __m512i b = _mm512_maskz_loadu_epi64(tail, y + i);
        sum = _mm512_add_epi64(sum, _mm512_mul_epi32(a, b));
    }
    return _mm512_reduce_add_epi64(sum);
}
#endif

static int valid_matrix(int kind, int rows, int cols, int a, int b, int c,
                        const int64_t *m)
{
    if ((kind == CD_SYMMETRIC || kind == CD_SKEW) && rows < 2)
        return 0;
    if (kind == CD_INCIDENCE &&
        (cols < rows || c <= 1 || c >= rows || b == 0 || b >= a))
        return 0;
    if (kind == CD_SRG && (a == 0 || a >= rows - 1 || b >= a || c > a))
        return 0;

    int weights[CD_MAX_DIM] = {0};
    for (int i = 0; i < rows; ++i) {
        int weight = 0;
        for (int j = 0; j < cols; ++j) {
            int64_t x = m[i * cols + j];
            if (kind == CD_HADAMARD) {
                if (x != 1 && x != -1)
                    return 0;
            } else if (kind == CD_SYMMETRIC || kind == CD_SKEW) {
                if (i == j ? x != 0 : (x != 1 && x != -1))
                    return 0;
                if (m[j * cols + i] != (kind == CD_SKEW ? -x : x))
                    return 0;
            } else {
                if (x != 0 && x != 1)
                    return 0;
                if (kind == CD_SRG && ((i == j && x != 0) || x != m[j * cols + i]))
                    return 0;
                weight += (int)x;
                weights[j] += (int)x;
            }
        }
        if ((kind == CD_INCIDENCE || kind == CD_SRG) && weight != a)
            return 0;
    }
    if (kind == CD_INCIDENCE)
        for (int j = 0; j < cols; ++j)
            if (weights[j] != c)
                return 0;
    return 1;
}

int cd_verify(int isa, int kind, int rows, int cols, int a, int b, int c,
              const int64_t *matrix, int64_t *gram)
{
    if (!cd_available(isa))
        return CD_UNAVAILABLE;
    if (!matrix || !gram || matrix == gram || kind < CD_HADAMARD || kind > CD_SRG ||
        rows <= 0 || rows > CD_MAX_DIM || cols <= 0 || cols > CD_MAX_DIM ||
        (kind != CD_INCIDENCE && rows != cols) ||
        a < 0 || b < 0 || c < 0 || a > CD_MAX_DIM || b > CD_MAX_DIM || c > CD_MAX_DIM ||
        (kind <= CD_SKEW && (a || b || c)))
        return CD_ARGUMENT;
    if (!valid_matrix(kind, rows, cols, a, b, c, matrix))
        return CD_INVALID;

    dot_fn dot = dot_scalar;
#if CD_SIMD
    if (isa == CD_AVX2)
        dot = dot_avx2;
    if (isa == CD_AVX512F)
        dot = dot_avx512f;
#endif
    int64_t transpose[CD_MAX_DIM * CD_MAX_DIM];
    const int64_t *vectors = matrix;
    if (kind <= CD_SKEW) {
        for (int i = 0; i < rows; ++i)
            for (int j = 0; j < cols; ++j)
                transpose[j * rows + i] = matrix[i * cols + j];
        vectors = transpose;
        a = kind == CD_HADAMARD ? rows : rows - 1;
    }

    /* A is symmetric, so the row Gram in the SRG case is A squared. */
    for (int i = 0; i < rows; ++i) {
        for (int j = i; j < rows; ++j) {
            int64_t value = dot(vectors + i * cols, vectors + j * cols, cols);
            int expected = i == j ? a : b;
            if (kind == CD_SRG && i != j && matrix[i * cols + j] == 0)
                expected = c;
            if (value != expected)
                return CD_INVALID;
            gram[i * rows + j] = gram[j * rows + i] = value;
        }
    }
    return CD_OK;
}

int cd_verify_repeat(int isa, int kind, int rows, int cols, int a, int b, int c,
                     const int64_t *matrix, int64_t *gram, int count)
{
    if (count < 1 || count > CD_MAX_COUNT)
        return CD_ARGUMENT;
    /* Keep every timed call observable even with link-time optimization. */
    int (*volatile run)(int, int, int, int, int, int, int,
                        const int64_t *, int64_t *) = cd_verify;
    for (int i = 0; i < count; ++i) {
        int status = run(isa, kind, rows, cols, a, b, c, matrix, gram);
        if (status != CD_OK)
            return status;
    }
    return CD_OK;
}

enum { MAX_ORDER = 24 };
typedef int64_t signs[MAX_ORDER][MAX_ORDER];

/* Store one column of sign masks per input coordinate. H=I+C where
 * C[0,j]=1, C[i,0]=-1 and C[i,j]=chi(j-i) inside the finite field. */
static void paley_masks(int n, signs neg)
{
    int q = n - 1;
    int square[MAX_ORDER] = {0};
    for (int i = 0; i < q; ++i)
        square[i * i % q] = 1;  /* Include zero for the +1 diagonal. */
    for (int i = 1; i < n; ++i) {
        neg[0][i] = -1;
        for (int j = 1; j < n; ++j)
            neg[j][i] = square[(j - i + q) % q] - 1;
    }
}

/* A mask m=0 or -1 selects x or -x via (x XOR m) - m. The coordinate
 * bound makes each sign change and every partial sum representable. */
static SCALAR void paley_scalar(int n, int count, const int64_t *x, int64_t *y,
                                signs neg)
{
    for (int t = 0; t < count; ++t, x += n, y += n) {
        int64_t acc[MAX_ORDER] = {0};
        for (int j = 0; j < n; ++j) {
            SERIAL
            for (int i = 0; i < n; ++i)
                acc[i] += (x[j] ^ neg[j][i]) - neg[j][i];
        }
        for (int i = 0; i < n; ++i)
            y[i] = acc[i];
    }
}

#if CD_SIMD
static AVX2 inline __attribute__((always_inline))
void paley_avx2(int n, int count, const int64_t *x, int64_t *y, signs neg)
{
    for (int t = 0; t < count; ++t, x += n, y += n) {
        __m256i acc[MAX_ORDER / 4] = {0};
        for (int j = 0; j < n; ++j) {
            __m256i v = _mm256_set1_epi64x(x[j]);
            for (int i = 0; i < n / 4; ++i) {
                __m256i m = _mm256_loadu_si256((const __m256i *)&neg[j][4 * i]);
                __m256i term = _mm256_sub_epi64(_mm256_xor_si256(v, m), m);
                acc[i] = _mm256_add_epi64(acc[i], term);
            }
        }
        for (int i = 0; i < n / 4; ++i)
            _mm256_storeu_si256((__m256i *)&y[4 * i], acc[i]);
    }
}

static AVX512F inline __attribute__((always_inline))
void paley_avx512f(int n, int count, const int64_t *x, int64_t *y, signs neg)
{
    const int blocks = (n + 7) / 8;
    for (int t = 0; t < count; ++t, x += n, y += n) {
        __m512i acc[MAX_ORDER / 8] = {0};
        for (int j = 0; j < n; ++j) {
            __m512i v = _mm512_set1_epi64(x[j]);
            for (int i = 0; i < blocks; ++i) {
                __m512i m = _mm512_loadu_si512(&neg[j][8 * i]);
                __m512i term = _mm512_sub_epi64(_mm512_xor_si512(v, m), m);
                acc[i] = _mm512_add_epi64(acc[i], term);
            }
        }
        for (int i = 0; i < n / 8; ++i)
            _mm512_storeu_si512(&y[8 * i], acc[i]);
        if (n % 8)
            _mm512_mask_storeu_epi64(y + n - 4, 0x0f, acc[blocks - 1]);
    }
}

/* Specializing the three small orders lets the compiler retain sums in registers. */
static AVX2 void batch_avx2(int n, int count, const int64_t *x, int64_t *y, signs neg)
{
    if (n == 12)
        paley_avx2(12, count, x, y, neg);
    else if (n == 20)
        paley_avx2(20, count, x, y, neg);
    else
        paley_avx2(24, count, x, y, neg);
}

static AVX512F void batch_avx512f(int n, int count, const int64_t *x, int64_t *y, signs neg)
{
    if (n == 12)
        paley_avx512f(12, count, x, y, neg);
    else if (n == 20)
        paley_avx512f(20, count, x, y, neg);
    else
        paley_avx512f(24, count, x, y, neg);
}
#endif

int cd_paley(int isa, int n, int count, const int64_t *x, int64_t *y)
{
    if (!cd_available(isa))
        return CD_UNAVAILABLE;
    if ((n != 12 && n != 20 && n != 24) || count < 1 || count > CD_MAX_COUNT ||
        !x || !y)
        return CD_ARGUMENT;
    int64_t limit = INT64_MAX / n;
    for (int i = 0; i < count * n; ++i)
        if (x[i] < -limit || x[i] > limit)
            return CD_ARGUMENT;

    signs neg = {{0}};
    paley_masks(n, neg);
#if CD_SIMD
    if (isa == CD_AVX512F)
        batch_avx512f(n, count, x, y, neg);
    else if (isa == CD_AVX2)
        batch_avx2(n, count, x, y, neg);
    else
#endif
        paley_scalar(n, count, x, y, neg);
    return CD_OK;
}
