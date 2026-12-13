#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { VARS = 8, DEG = 12, ROWS = 4099 };

typedef struct {
    int32_t x[VARS][ROWS];
    int32_t e[DEG + 1][ROWS];
    uint32_t h[DEG + 1][ROWS], p[DEG + 1][ROWS];
} Batch;

typedef struct {
    uint32_t newton[DEG][ROWS], wronski[DEG][ROWS];
    int64_t gap[VARS - 1][ROWS], disc[2][ROWS];
} Results;

typedef void (*Kernel)(const Batch *, Results *, size_t);
typedef struct { const char *name; Kernel run; } Engine;

static Batch input;
static Results expected, actual;

static void fail(const char *reason)
{
    fprintf(stderr, "native error: %s\n", reason);
    exit(EXIT_FAILURE);
}

static void scalar_range(const Batch *in, Results *out, size_t first, size_t count)
{
    for (size_t r = first; r < count; ++r) {
        for (int k = 1; k <= DEG; ++k) {
            uint32_t ng = (uint32_t)k * (uint32_t)in->e[k][r];
            uint32_t wr = 0;
            for (int j = 0; j <= k; ++j) {
                uint32_t e = (uint32_t)in->e[j][r];
                uint32_t term = e * in->h[k-j][r];
                wr += j % 2 ? 0u - term : term;
                if (j < k) {
                    uint32_t product = e * in->p[k-j][r];
                    ng += (k-j) % 2 ? 0u - product : product;
                }
            }
            out->newton[k-1][r] = ng;
            out->wronski[k-1][r] = wr;
        }
        for (int k = 1; k < VARS; ++k) {
            int64_t a = in->e[k][r], b = in->e[k-1][r], c = in->e[k+1][r];
            out->gap[k-1][r] = k * (VARS-k) * a * a - (k+1) * (VARS-k+1) * b * c;
        }
        int64_t delta = 1;
        for (int i = 1; i < 4; ++i) {
            for (int j = 0; j < i; ++j)
                delta *= in->x[j][r] - in->x[i][r];
            if (i >= 2)
                out->disc[i-2][r] = delta * delta;
        }
    }
}

static void scalar(const Batch *in, Results *out, size_t count)
{
    scalar_range(in, out, 0, count);
}

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>
#define VEC __m256i
#define WIDTH 8
#define OP(name) _mm256_##name
#define ISA "avx2"
#define KERNEL avx2
#define LOAD(p) _mm256_loadu_si256((const __m256i_u *)(p))
#define STORE(p, v) _mm256_storeu_si256((__m256i_u *)(p), (v))
#define WIDEN(p) _mm256_cvtepi32_epi64(_mm_loadu_si128((const __m128i_u *)(p)))
#include "packed.h"

#define VEC __m512i
#define WIDTH 16
#define OP(name) _mm512_##name
#define ISA "avx512f"
#define KERNEL avx512f
#define LOAD(p) _mm512_loadu_si512(p)
#define STORE(p, v) _mm512_storeu_si512((p), (v))
#define WIDEN(p) _mm512_cvtepi32_epi64(_mm256_loadu_si256((const __m256i_u *)(p)))
#include "packed.h"
#endif

static int dispatch(Engine engines[3])
{
    int n = 0;
    engines[n++] = (Engine){"scalar", scalar};
#if defined(__x86_64__) || defined(__i386__)
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        engines[n++] = (Engine){"avx2", avx2};
    if (__builtin_cpu_supports("avx512f"))
        engines[n++] = (Engine){"avx512f", avx512f};
#endif
    return n;
}

/* Laplace expansion of the Hankel matrix of moments. Its determinant
   equals det(V V^T) = det(V)^2. Bound the absolute term sum by
   4! * 4^4 * 6^12, including the repeated-root cases. */
static int64_t hankel(const int64_t *moments, int row, unsigned columns)
{
    if (!columns)
        return 1;
    if (row >= 4)
        fail("invalid Hankel order");
    int sign = 1;
    int64_t sum = 0;
    for (int col = 0; col < 4; ++col) {
        unsigned bit = 1u << col;
        if (columns & bit) {
            sum += sign * moments[row+col] * hankel(moments, row+1, columns ^ bit);
            sign = -sign;
        }
    }
    return sum;
}

static int64_t discriminant(size_t r, int n)
{
    int64_t moments[7] = {0};
    for (int j = 0; j < n; ++j) {
        int64_t power = 1;
        for (int k = 0; k <= 2*(n-1); ++k) {
            moments[k] += power;
            power *= input.x[j][r];
        }
    }
    return hankel(moments, 0, (1u << n) - 1u);
}

/* Compute the full binomial cross-product first, then convert units.
   |e_k| <= 2,239,488, so even 2 * 70^2 * max(|e_k|)^2 * 16 fits. */
static int64_t scaled_gap(size_t r, int k)
{
    static const int64_t choose[] = {1,8,28,56,70,56,28,8,1};
    int64_t denom = choose[k-1] * choose[k+1];
    int64_t raw = denom * input.e[k][r] * input.e[k][r]
                - choose[k] * choose[k] * input.e[k-1][r] * input.e[k+1][r];
    int64_t scaled = raw * k * (VARS-k);
    if (scaled % denom)
        fail("nonintegral gap conversion");
    return scaled / denom;
}

static void prepare(void)
{
    uint32_t state = 1;
    memset(&input, 0, sizeof input);
    memset(&expected, 0, sizeof expected);
    for (size_t r = 0; r < ROWS; ++r) {
        int32_t x[VARS];
        int64_t h[DEG+1] = {1}, p[DEG+1] = {0};
        int positive = 1, equal = 1;
        for (int j = 0; j < VARS; ++j) {
            state = state * 1664525u + 1013904223u;
            x[j] = r % 2 ? 1 + (int)((state >> 8) % 6)
                         : (int)((state >> 8) % 13) - 6;
            if (r == 0) x[j] = -6;
            if (r == 1) x[j] = 6;
            if (r == 2) x[j] = 4 * (j % 4) - 6;
            if (r == 3) x[j] = 0;
            if (r == 4) x[j] = j % 2 ? 6 : -6;
            positive &= x[j] > 0;
            equal &= x[j] == x[0];
            input.x[j][r] = x[j];
            /* Multiply by a geometric series via the ascending recurrence.
               |h_k| <= C(19,7) * 6^12, |p_k| <= 8 * 6^12. */
            int64_t power = 1;
            for (int k = 1; k <= DEG; ++k) {
                h[k] += x[j] * h[k-1];
                power *= x[j];
                p[k] += power;
            }
        }
        for (unsigned mask = 0; mask < (1u << VARS); ++mask) {
            int k = 0, term = 1;
            for (int j = 0; j < VARS; ++j)
                if (mask & (1u << j)) {
                    ++k;
                    term *= x[j];
                }
            input.e[k][r] += term;
        }
        for (int k = 0; k <= DEG; ++k) {
            input.h[k][r] = (uint32_t)h[k];
            input.p[k][r] = (uint32_t)p[k];
        }
        for (int k = 1; k < VARS; ++k) {
            int64_t gap = scaled_gap(r, k);
            if (gap < 0 || (positive && ((gap == 0) != equal)))
                fail("log-concavity oracle");
            expected.gap[k-1][r] = gap;
        }
        for (int n = 3; n <= 4; ++n)
            expected.disc[n-3][r] = discriminant(r, n);
    }
    if (expected.disc[1][2] <= INT32_MAX || expected.gap[6][4] <= UINT32_MAX)
        fail("missing wide arithmetic coverage");
}

/* A sparse input error has an exactly known response in every degree.
   Exercise all k, high bits, both signs and carry propagation. */
static void damage_sums(void)
{
    for (size_t r = 0; r < ROWS; ++r) {
        int j = 1 + (int)(r % DEG);
        uint32_t dp = 0x913579bdu + 2u * (uint32_t)r;
        uint32_t dh = 0xcacaf00du - 2u * (uint32_t)r;
        input.p[j][r] += dp;
        input.h[j][r] += dh;
        for (int k = j; k <= DEG; ++k) {
            uint32_t e = (uint32_t)input.e[k-j][r];
            expected.newton[k-1][r] = (j % 2 ? 0u - dp : dp) * e;
            expected.wronski[k-1][r] = ((k-j) % 2 ? 0u - dh : dh) * e;
        }
    }
}

static void damage_roots_and_coefficients(void)
{
    int negative = 0, collapsed[2] = {0};
    for (size_t r = 0; r < ROWS; ++r) {
        int j = 1 + (int)(r % VARS);
        int32_t old = input.e[j][r];
        input.e[j][r] = (old == 0);
        uint32_t de = (uint32_t)(input.e[j][r] - old);
        for (int k = j; k <= DEG; ++k) {
            uint32_t multiplier = k == j ? (uint32_t)j : input.p[k-j][r];
            if ((k-j) % 2)
                multiplier = 0u - multiplier;
            expected.newton[k-1][r] = multiplier * de;
            expected.wronski[k-1][r] = (j % 2 ? 0u - de : de) * input.h[k-j][r];
        }
        for (int k = 1; k < VARS; ++k) {
            expected.gap[k-1][r] = scaled_gap(r, k);
            negative += expected.gap[k-1][r] < 0;
        }
        input.x[0][r] = input.x[1][r];
        for (int d = 0; d < 2; ++d) {
            collapsed[d] += expected.disc[d][r] != 0;
            expected.disc[d][r] = discriminant(r, d + 3);
            if (expected.disc[d][r])
                fail("repeated-root oracle");
        }
    }
    if (!negative || !collapsed[0] || !collapsed[1])
        fail("ineffective input mutation");
    printf("native mutations: p,h,e each=%d negative-gaps=%d collapsed-3=%d collapsed-4=%d\n",
           ROWS, negative, collapsed[0], collapsed[1]);
}

static int identical(void)
{
    return memcmp(&actual, &expected, sizeof expected) == 0;
}

/* Flip one bit in every output field, one at a time. Include both
   packed lanes and the last scalar element. */
static void require_rejection(void *field)
{
    unsigned char *byte = field;
    *byte ^= 1u;
    if (identical())
        fail("undetected output corruption");
    *byte ^= 1u;
}

static void test_comparator(void)
{
    for (int k = 0; k < DEG; ++k) {
        require_rejection(&actual.newton[k][k]);
        require_rejection(&actual.wronski[k][ROWS-1-k]);
    }
    for (int k = 0; k < VARS-1; ++k)
        require_rejection(&actual.gap[k][ROWS/2+k]);
    require_rejection(&actual.disc[0][0]);
    require_rejection(&actual.disc[1][ROWS-1]);
}

static void check(Engine engine, size_t count, const char *stage)
{
    memset(&actual, 0xa5, sizeof actual);
    engine.run(&input, &actual, count);
    if (!identical()) {
        fprintf(stderr, "%s failed %s at count %zu\n", engine.name, stage, count);
        fail("bit mismatch");
    }
}

static void dump(Engine engine)
{
    prepare();
    check(engine, ROWS, "dump");
    for (size_t r = 0; r < ROWS; ++r) {
        for (int i = 0; i < VARS; ++i)
            printf("%" PRId32 " ", input.x[i][r]);
        for (int i = 0; i <= DEG; ++i)
            printf("%" PRId32 " ", input.e[i][r]);
        for (int i = 0; i <= DEG; ++i)
            printf("%" PRIu32 " ", input.h[i][r]);
        for (int i = 1; i <= DEG; ++i)
            printf("%" PRIu32 " ", input.p[i][r]);
        for (int i = 0; i < VARS-1; ++i)
            printf("%" PRId64 " ", actual.gap[i][r]);
        printf("%" PRId64 " %" PRId64 "\n", actual.disc[0][r], actual.disc[1][r]);
    }
    if (fflush(stdout) || ferror(stdout))
        fail("dump write");
}

static void verify(Engine engines[], int n)
{
    prepare();
    for (int i = 0; i < n; ++i) {
        check(engines[i], ROWS, "valid");
        test_comparator();
    }
    damage_sums();
    for (int i = 0; i < n; ++i)
        check(engines[i], ROWS, "damaged sums");
    prepare();
    damage_roots_and_coefficients();
    for (int i = 0; i < n; ++i)
        check(engines[i], ROWS, "damaged coefficients and roots");

    /* Check all remainders with poisoned suffixes, including zero work.
       Use damaged inputs so zero-filling the residuals cannot pass. */
    for (size_t count = 0; count <= 32; ++count) {
        memset(&expected, 0xa5, sizeof expected);
        scalar(&input, &expected, count);
        for (int i = 0; i < n; ++i)
            check(engines[i], count, "tail");
    }
    printf("native dispatch=%s kernels=", engines[n-1].name);
    for (int i = 0; i < n; ++i)
        printf("%s%s", i ? "," : "", engines[i].name);
    const int fields = 2*DEG + VARS-1 + 2;
    printf(" rows=%d fields=%d batches=3 tail-lengths=33 bit-flips=%d differing-bits=0\n",
           ROWS, fields, fields * n);
}

static double seconds(void)
{
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts))
        fail("clock");
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static void benchmark(Engine engines[], int n)
{
    enum { TRIALS = 7, REPS = 32 };
    double times[3][TRIALS];
    prepare();
    for (int trial = 0; trial < TRIALS; ++trial) {
        for (int slot = 0; slot < n; ++slot) {
            int i = (trial + slot) % n;
            Kernel volatile run = engines[i].run;
            check(engines[i], ROWS, "warmup");
            double start = seconds();
            for (int rep = 0; rep < REPS; ++rep)
                run(&input, &actual, ROWS);
            double elapsed = seconds() - start;
            if (elapsed <= 0 || !identical())
                fail("timed run");
            int j = trial;
            while (j && times[i][j-1] > elapsed) {
                times[i][j] = times[i][j-1];
                --j;
            }
            times[i][j] = elapsed;
        }
    }
    printf("native benchmark: median of %d trials, %d batches per trial\n", TRIALS, REPS);
    for (int i = 0; i < n; ++i)
        printf("%s %.2f ns/tuple %.3fx\n", engines[i].name,
               1e9 * times[i][TRIALS/2] / (REPS * ROWS),
               times[0][TRIALS/2] / times[i][TRIALS/2]);
}

int main(int argc, char **argv)
{
    Engine engines[3];
    int n = dispatch(engines);
    if (argc == 2 && !strcmp(argv[1], "--dump")) {
        dump(engines[n-1]);
        return EXIT_SUCCESS;
    }
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--bench")))
        fail("usage: verify [--bench|--dump]");
    verify(engines, n);
    if (argc == 2)
        benchmark(engines, n);
    return EXIT_SUCCESS;
}
