#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>
#define SIMD 1
#else
#define SIMD 0
#endif

/* Positive common factors keep all recurrences division-free.
 * P,L carry n! d^n, H,He carry d^n. Every grid pair uses a common d. */
enum { DEG = 6, SIZE = DEG + 1, LIMIT = 6, DEN = 5,
       POINTS = DEN * (2 * LIMIT + 1) * (2 * LIMIT + 1),
       PAIRS = 4 * SIZE * SIZE };
enum { P = 0, H = SIZE, HE = 2 * SIZE, L = 3 * SIZE,
       K = 4 * SIZE, CD = K + DEG, T = CD + DEG, ROWS = T + DEG - 1 };

typedef struct {
    int64_t a[POINTS], b[POINTS], d[POINTS];
    int64_t left[SIZE][PAIRS], right[SIZE][PAIRS];
    int64_t moment[2 * DEG + 1][PAIRS];
} Inputs;

typedef struct {
    int64_t value[ROWS][POINTS];
    int64_t gram[PAIRS];
} Results;

static void fail(const char *message)
{
    fprintf(stderr, "native verification failed at %s\n", message);
    exit(EXIT_FAILURE);
}

/* Closed forms produce the reference values independently of the recurrence
 * kernels. For degrees <= 6, all factorials and powers below fit in int64_t.
 */
static int64_t factorial(int n)
{
    int64_t f = 1;
    for (int j = 2; j <= n; ++j)
        f *= j;
    return f;
}

static int64_t choose(int n, int k)
{
    return factorial(n) / (factorial(k) * factorial(n - k));
}

static int64_t power(int64_t a, int n)
{
    int64_t p = 1;
    for (int i = 0; i < n; ++i)
        p *= a;
    return p;
}

static int64_t coefficient(int family, int n, int j)
{
    if (j > n)
        return 0;
    if (family == L)
        return power(-1, j) * choose(n, j) * (factorial(n) / factorial(j));
    if ((n - j) % 2)
        return 0;
    int k = (n - j) / 2;
    int64_t top = power(-1, k), bottom = factorial(j);
    if (family == P) {
        /* Differentiate the term x^(2n-2k) in (x^2 - 1)^n. */
        top *= choose(n, k) * factorial(n + j);
        bottom *= power(2, n);
    } else {
        top *= factorial(n);
        bottom *= factorial(k);
        if (family == H)
            top *= power(2, j);
        else
            bottom *= power(2, k);
    }
    if (top % bottom)
        fail("nonintegral coefficient");
    return top / bottom;
}

static int64_t evaluate(int family, int n, int a, int d, int derivative)
{
    int64_t result = 0;
    for (int j = derivative; j <= n; ++j) {
        int64_t c = coefficient(family, n, j) * (derivative ? j : 1);
        result += c * power(a, j - derivative) * power(d, n - j);
    }
    return result;
}

static int sign_of(int64_t x)
{
    return (x > 0) - (x < 0);
}

static void reference_point(Results *out, int i, int a, int b, int d)
{
    int64_t px[SIZE], py[SIZE];
    for (int n = 0; n <= DEG; ++n) {
        px[n] = evaluate(P, n, a, d, 0);
        py[n] = evaluate(P, n, b, d, 0);
        out->value[P + n][i] = px[n];
        out->value[H + n][i] = evaluate(H, n, a, d, 0);
        out->value[HE + n][i] = evaluate(HE, n, a, d, 0);
        out->value[L + n][i] = evaluate(L, n, a, d, 0);
    }
    for (int n = 0; n < DEG; ++n) {
        int64_t sum = 0;
        for (int k = 0; k <= n; ++k) {
            int64_t scale = factorial(n) / factorial(k) * power(d, n - k);
            sum += (2 * k + 1) * (scale * px[k]) * (scale * py[k]);
        }
        if ((a - b) * sum != px[n + 1] * py[n] - py[n + 1] * px[n])
            fail("Christoffel-Darboux");
        if (a == b) {
            int64_t wronskian = evaluate(P, n + 1, a, d, 1) * px[n]
                              - evaluate(P, n, a, d, 1) * px[n + 1];
            if (sum <= 0 || wronskian != sum)
                fail("diagonal kernel");
        }
        out->value[K + n][i] = sum;
        out->value[CD + n][i] = 0;
        if (n > 0) {
            int64_t delta = (n + 1) * px[n] * px[n] - n * px[n - 1] * px[n + 1];
            if (sign_of(delta) != sign_of(d - abs(a)))
                fail("Turan sign");
            out->value[T + n - 1][i] = delta;
        }
    }
}

/* Clear the denominators of each moment functional through degree 12. */
static int64_t moment(int family, int j)
{
    if (family == L)
        return factorial(j);
    if (j % 2)
        return 0;
    if (family == P)
        return 2 * 45045 / (j + 1);
    int64_t odd_product = 1;
    for (int k = 1; k < j; k += 2)
        odd_product *= k;
    return family == H ? power(2, DEG - j / 2) * odd_product : odd_product;
}

static int64_t norm(int family, int n)
{
    int64_t f = factorial(n);
    switch (family) {
    case P:  return 2 * 45045 * f * f / (2 * n + 1);
    case H:  return power(2, DEG + n) * f;
    case HE: return f;
    default: return f * f;
    }
}

static void prepare(Inputs *in, Results *out)
{
    int i = 0;
    for (int d = 1; d <= DEN; ++d)
        for (int a = -LIMIT; a <= LIMIT; ++a)
            for (int b = -LIMIT; b <= LIMIT; ++b) {
                in->a[i] = a;
                in->b[i] = b;
                in->d[i] = d;
                reference_point(out, i, a, b, d);
                ++i;
            }
    i = 0;
    for (int family = P; family <= L; family += SIZE)
        for (int m = 0; m <= DEG; ++m)
            for (int n = 0; n <= DEG; ++n) {
                for (int j = 0; j <= DEG; ++j) {
                    in->left[j][i] = coefficient(family, m, j);
                    in->right[j][i] = coefficient(family, n, j);
                }
                for (int j = 0; j <= 2 * DEG; ++j)
                    in->moment[j][i] = moment(family, j);
                out->gram[i++] = m == n ? norm(family, n) : 0;
            }
}

static int64_t checked_add(int64_t x, int64_t y)
{
    int64_t z;
    if (__builtin_add_overflow(x, y, &z))
        fail("signed addition overflow");
    return z;
}

static int64_t checked_sub(int64_t x, int64_t y)
{
    int64_t z;
    if (__builtin_sub_overflow(x, y, &z))
        fail("signed subtraction overflow");
    return z;
}

static int64_t checked_wide(int64_t x, int64_t y)
{
    int64_t z;
    if (__builtin_mul_overflow(x, y, &z))
        fail("signed multiplication overflow");
    return z;
}

static int64_t checked_mul(int64_t x, int64_t y)
{
    if (x < INT32_MIN || x > INT32_MAX || y < INT32_MIN || y > INT32_MAX)
        fail("packed multiply input width");
    return x * y;
}

#define V int64_t
#define LANES 1
#define NAME(f) checked_##f
#define TARGET
#define LOAD(ptr) (*(ptr))
#define STORE(ptr, x) (*(ptr) = (x))
#define BROADCAST(x) ((int64_t)(x))
#define ADD checked_add
#define SUB checked_sub
#define MUL checked_mul
#define WIDE checked_wide
#include "kernels.h"

#define V int64_t
#define LANES 1
#define NAME(f) scalar_##f
#define TARGET
#define LOAD(ptr) (*(ptr))
#define STORE(ptr, x) (*(ptr) = (x))
#define BROADCAST(x) ((int64_t)(x))
#define ADD(x, y) ((x) + (y))
#define SUB(x, y) ((x) - (y))
#define MUL(x, y) ((x) * (y))
#define WIDE MUL
#include "kernels.h"

#if SIMD
#define V __m256i
#define LANES 4
#define NAME(f) avx2_##f
#define TARGET __attribute__((target("avx2")))
#define LOAD(ptr) _mm256_loadu_si256((const __m256i *)(ptr))
#define STORE(ptr, x) _mm256_storeu_si256((__m256i *)(ptr), (x))
#define BROADCAST _mm256_set1_epi64x
#define ADD _mm256_add_epi64
#define SUB _mm256_sub_epi64
#define MUL _mm256_mul_epi32
#define UMUL _mm256_mul_epu32
#define HIGH(x) _mm256_srli_epi64((x), 32)
#define SHIFT(x) _mm256_slli_epi64((x), 32)
#include "kernels.h"

#define V __m512i
#define LANES 8
#define NAME(f) avx512f_##f
#define TARGET __attribute__((target("avx512f")))
#define LOAD _mm512_loadu_si512
#define STORE _mm512_storeu_si512
#define BROADCAST _mm512_set1_epi64
#define ADD _mm512_add_epi64
#define SUB _mm512_sub_epi64
#define MUL _mm512_mul_epi32
#define UMUL _mm512_mul_epu32
#define HIGH(x) _mm512_srli_epi64((x), 32)
#define SHIFT(x) _mm512_slli_epi64((x), 32)
#include "kernels.h"
#endif

typedef void (*Kernel)(const Inputs *, Results *, size_t, size_t);
typedef struct {
    const char *name;
    Kernel grid, gram;
} Backend;

static Inputs inputs;
static Results expected, actual;

static void run(Backend backend)
{
    backend.grid(&inputs, &actual, 0, POINTS);
    backend.gram(&inputs, &actual, 0, PAIRS);
}

static bool matches(void)
{
    return memcmp(actual.value, expected.value, sizeof actual.value) == 0
        && memcmp(actual.gram, expected.gram, sizeof actual.gram) == 0;
}

static void flip_lane(int i)
{
    for (int row = 0; row < ROWS; ++row)
        actual.value[row][i] ^= 1;
    actual.gram[i] ^= 1;
}

/* Deliberately misalign each slice and leave a corrupt value immediately
 * before and after it. Only the interior should be overwritten. */
static void test_slices(Backend backend)
{
    for (int length = 0; length <= 15; ++length) {
        for (int i = 0; i <= length + 1; ++i)
            flip_lane(i);
        backend.grid(&inputs, &actual, 1, 1 + length);
        backend.gram(&inputs, &actual, 1, 1 + length);
        flip_lane(0);
        flip_lane(length + 1);
        if (!matches())
            fail("partial batch");
    }
}

static void flip_and_check(int64_t *slot)
{
    *slot ^= 1;
    if (matches())
        fail("undetected output corruption");
    *slot ^= 1;
}

static int mutations(Backend backend)
{
    int count = 0;
    for (int row = 0; row < ROWS; ++row) {
        flip_and_check(&actual.value[row][7]);
        flip_and_check(&actual.value[row][POINTS - 1]);
        count += 2;
    }
    for (int i = 0; i < PAIRS; ++i) {
        flip_and_check(&actual.gram[i]);
        ++count;
    }

    /* Inject upstream faults within the certified operand bounds. */
    inputs.a[0] += 1;
    backend.grid(&inputs, &actual, 0, POINTS);
    if (matches())
        fail("undetected changed numerator");
    inputs.a[0] -= 1;
    backend.grid(&inputs, &actual, 0, POINTS);
    if (!matches())
        fail("grid restoration");

    inputs.moment[0][0] -= 1;
    backend.gram(&inputs, &actual, 0, PAIRS);
    if (matches())
        fail("undetected changed moment");
    inputs.moment[0][0] += 1;
    backend.gram(&inputs, &actual, 0, PAIRS);
    if (!matches())
        fail("Gram restoration");
    return count + 2;
}

static void dump(void)
{
    for (int i = 0; i < POINTS; ++i)
        for (int n = 0; n <= DEG; ++n) {
            printf("%" PRId64 " %" PRId64 " %" PRId64 " %d",
                   inputs.a[i], inputs.b[i], inputs.d[i], n);
            for (int family = P; family <= L; family += SIZE)
                printf(" %" PRId64, actual.value[family + n][i]);
            printf(" %" PRId64 " %" PRId64 " %" PRId64 "\n",
                   n < DEG ? actual.value[K + n][i] : INT64_C(0),
                   n < DEG ? actual.value[CD + n][i] : INT64_C(0),
                   n > 0 && n < DEG ? actual.value[T + n - 1][i] : INT64_C(0));
        }
    for (int i = 0; i < PAIRS; ++i)
        printf("G %d %d %d %" PRId64 "\n",
               i / SIZE / SIZE, i / SIZE % SIZE, i % SIZE, actual.gram[i]);
    if (fflush(stdout) != 0 || ferror(stdout))
        fail("dump output");
}

static double now(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t))
        fail("clock");
    return t.tv_sec + t.tv_nsec * 1e-9;
}

enum { MAX_BACKENDS = 3, SAMPLES = 9, REPEATS = 500 };

static void benchmark(const Backend *backends, int count)
{
    double times[MAX_BACKENDS][SAMPLES];
    for (int sample = 0; sample < SAMPLES; ++sample) {
        for (int j = 0; j < count; ++j) {
            int i = (j + sample) % count;
            Backend backend = backends[i];
            run(backend);
            double start = now();
            for (int k = 0; k < REPEATS; ++k)
                run(backend);
            double elapsed = now() - start;
            if (!matches() || elapsed <= 0)
                fail("benchmark");
            int pos = sample;
            while (pos > 0 && times[i][pos - 1] > elapsed) {
                times[i][pos] = times[i][pos - 1];
                --pos;
            }
            times[i][pos] = elapsed;
        }
    }
    for (int i = 0; i < count; ++i) {
        double median = times[i][SAMPLES / 2];
        printf("bench %s median=%.3f us/batch speedup=%.3fx\n",
               backends[i].name, median * 1e6 / REPEATS,
               times[0][SAMPLES / 2] / median);
    }
}

int main(int argc, char **argv)
{
    bool emit = argc == 2 && strcmp(argv[1], "--dump") == 0;
    bool bench = argc == 2 && strcmp(argv[1], "--bench") == 0;
    if (argc != 1 && !emit && !bench)
        fail("usage: verify [--dump | --bench]");
    Backend backends[MAX_BACKENDS] = {{"scalar", scalar_grid, scalar_gram}};
    int count = 1;
#if SIMD
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        backends[count++] = (Backend){"avx2", avx2_grid, avx2_gram};
    if (__builtin_cpu_supports("avx512f"))
        backends[count++] = (Backend){"avx512f", avx512f_grid, avx512f_gram};
#endif
    prepare(&inputs, &expected);
    run((Backend){"checked", checked_grid, checked_gram});
    if (!matches())
        fail("checked integer preflight");
    for (int i = 0; i < count; ++i) {
        Backend backend = backends[i];
        memset(&actual, 0x5a, sizeof actual);
        run(backend);
        if (!matches())
            fail(backend.name);
        if (emit) {
            dump();
            return EXIT_SUCCESS;
        }
        test_slices(backend);
        int killed = mutations(backend);
        printf("native %s grid=%d values=%d gram=%d differing_bits=0 mutations=%d\n",
               backend.name, POINTS, ROWS * POINTS, PAIRS, killed);
    }
    if (bench)
        benchmark(backends, count);
    return EXIT_SUCCESS;
}
