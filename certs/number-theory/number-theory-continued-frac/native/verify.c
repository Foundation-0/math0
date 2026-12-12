#define _POSIX_C_SOURCE 200809L
#include "kernels.h"

#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static _Alignas(64) Batch inputs;
static _Alignas(64) Result steps, neighbors, actual;

static void require(bool condition, const char *message)
{
    if (!condition) {
        fprintf(stderr, "FAIL %s\n", message);
        exit(EXIT_FAILURE);
    }
}

/* A rejected row never reaches the arithmetic kernels. Check intermediate
   products too, even if the final determinant would be small. */
static bool safe_step(const Batch *x, size_t i)
{
    int64_t p = x->p[i], q = x->q[i], k = x->k[i];
    int64_t u, v, left, right, det;
    return (x->sign[i] == 1 || x->sign[i] == -1)
        && !__builtin_mul_overflow(k, p, &u)
        && !__builtin_add_overflow(u, x->r[i], &u)
        && !__builtin_mul_overflow(k, q, &v)
        && !__builtin_add_overflow(v, x->s[i], &v)
        && !__builtin_mul_overflow(u, q, &left)
        && !__builtin_mul_overflow(v, p, &right)
        && !__builtin_sub_overflow(left, right, &det);
}

static bool safe_farey(const Batch *x, size_t i)
{
    int64_t a = x->a[i], b = x->b[i], c = x->c[i], d = x->d[i];
    int64_t u, v, left, right, tmp;
    return b > 0 && d > 0
        && !__builtin_add_overflow(a, c, &u)
        && !__builtin_add_overflow(b, d, &v)
        && !__builtin_mul_overflow(b, c, &left)
        && !__builtin_mul_overflow(a, d, &right)
        && !__builtin_sub_overflow(left, right, &tmp)
        && !__builtin_mul_overflow(b, u, &tmp)
        && !__builtin_mul_overflow(a, v, &tmp)
        && !__builtin_mul_overflow(v, c, &tmp)
        && !__builtin_mul_overflow(u, d, &tmp);
}

static void put(Result *y, size_t i, int64_t u, int64_t v, int64_t det, int64_t flags)
{
    y->u[i] = u;
    y->v[i] = v;
    y->det[i] = det;
    y->flags[i] = flags;
}

/* Evaluate each finite prefix from the innermost digit outward. The oracle
   does not run the forward matrix step used by the kernels. */
static void backward(const int64_t *digit, size_t length, int64_t *p, int64_t *q)
{
    int64_t u = 1, v = 0;
    while (length > 0) {
        int64_t t;
        require(!__builtin_mul_overflow(digit[--length], u, &t)
                && !__builtin_add_overflow(t, v, &t), "backward expansion overflow");
        v = u;
        u = t;
    }
    *p = u;
    *q = v;
}

static bool append_step(size_t i, const int64_t *digit, size_t n)
{
    require(i < CAPACITY, "continuant batch too large");
    inputs.k[i] = digit[n];
    backward(digit, n, &inputs.p[i], &inputs.q[i]);
    if (n == 0) {
        inputs.r[i] = 0;
        inputs.s[i] = 1;
    } else {
        backward(digit, n - 1, &inputs.r[i], &inputs.s[i]);
    }
    inputs.sign[i] = n % 2 ? 1 : -1;
    if (!safe_step(&inputs, i))
        return false;
    int64_t u, v;
    backward(digit, n + 1, &u, &v);
    put(&steps, i, u, v, inputs.sign[i], DET_OK);
    return true;
}

#define WIDE (INT64_C(1) << 48)

static size_t generate_steps(void)
{
    static const struct {
        size_t index;
        int64_t digits[3];
    } extra[] = {
        {0, {INT64_MIN}}, {0, {INT64_MAX}},
        {1, {1, WIDE + 5}}, {1, {-WIDE - 1, 3}},
        {2, {0, WIDE + 9, 2}}, {1, {-1, WIDE - 3}},
        {1, {WIDE + 1, 7}}, {2, {-1, 1, WIDE + 1}}
    };
    size_t count = 0;
    for (size_t j = 0; j < sizeof extra / sizeof *extra; ++j) {
        require(append_step(count, extra[j].digits, extra[j].index), "wide step rejected");
        ++count;
    }
    for (int D = 2; D <= 120; ++D) {
        int root = 1;
        while ((root + 1) * (root + 1) <= D)
            ++root;
        if (root * root == D)
            continue;
        int m = 0, d = 1, a = root;
        int64_t digit[64];
        for (size_t n = 0; ; ++n) {
            require(n < sizeof digit / sizeof *digit, "missing continuant cutoff");
            digit[n] = a;
            if (!append_step(count, digit, n))
                break;
            if (D == 61 && n == 21)
                require(steps.u[count] == 1766319049 && steps.v[count] == 226153980,
                        "Pell anchor mismatch");
            ++count;
            m = d * a - m;
            require(D > m * m && (D - m * m) % d == 0, "invalid complete quotient");
            d = (D - m * m) / d;
            a = (root + m) / d;
        }
    }
    require(count == 2103, "unexpected continuant coverage");
    return count;
}

static void append_pair(size_t i, int64_t a, int64_t b, int64_t c, int64_t d)
{
    require(i < CAPACITY, "Farey batch too large");
    inputs.a[i] = a;
    inputs.b[i] = b;
    inputs.c[i] = c;
    inputs.d[i] = d;
    require(safe_farey(&inputs, i), "unsafe Farey pair");
    /* Both cleared order gaps equal bc-ad. */
    require(b * c - a * d == 1, "nonadjacent Farey pair");
    put(&neighbors, i, a + c, b + d, 1, FAREY_OK);
}

static size_t generate_neighbors(void)
{
    size_t count = 0;
    for (int n = 1; n <= 4; ++n) {
        int64_t b = WIDE + 5 * n;
        append_pair(count++, 0, 1, 1, INT64_MAX - n);
        append_pair(count++, 1, b, n, n * b - 1);
    }
    enum { ORDER = 128 };
    int a = 0, b = 1, c = 1, d = ORDER;
    while (c <= d) {
        require(b <= ORDER && d <= ORDER && b + d > ORDER, "Farey order mismatch");
        append_pair(count++, a, b, c, d);
        int k = (ORDER + b) / d;
        int next_num = k * c - a, next_den = k * d - b;
        a = c;
        b = d;
        c = next_num;
        d = next_den;
    }
    require(count == 5030 && a == 1 && b == 1, "incomplete Farey sequence");
    return count;
}

static unsigned differing_bits(const Result *x, const Result *y, size_t n)
{
    unsigned bits = 0;
    for (size_t i = 0; i < n; ++i) {
        bits += __builtin_popcountll((uint64_t)x->u[i] ^ (uint64_t)y->u[i]);
        bits += __builtin_popcountll((uint64_t)x->v[i] ^ (uint64_t)y->v[i]);
        bits += __builtin_popcountll((uint64_t)x->det[i] ^ (uint64_t)y->det[i]);
        bits += __builtin_popcountll((uint64_t)x->flags[i] ^ (uint64_t)y->flags[i]);
    }
    return bits;
}

static void check_batch(Kernel run, const Result *expected, size_t count)
{
    /* Exercise all residues modulo 4 and 8, and guard the first unused lane. */
    for (size_t n = 0; n <= 16; ++n) {
        memset(&actual, 0, sizeof actual);
        run(&inputs, &actual, n);
        require(!differing_bits(&actual, expected, n), "short batch mismatch");
        require(!actual.u[n] && !actual.v[n] && !actual.det[n] && !actual.flags[n],
                "wrote past tail");
    }
    memset(&actual, 0, sizeof actual);
    run(&inputs, &actual, count);
    require(!differing_bits(&actual, expected, count), "full batch mismatch");
}

static size_t reject_unsafe(void)
{
    static Batch x;
    static const int64_t bad_steps[][5] = {
        {2, INT64_MAX, 1, 0, 0}, {-1, INT64_MIN, 1, 0, 0},
        {1, INT64_MAX, 0, 1, 0}, {1, 0, INT64_MAX, 0, 1},
        {1, WIDE, WIDE, 1, 0}, {0, 1, 1, INT64_MAX, -1}
    };
    static const int64_t bad_pairs[][4] = {
        {0, 0, 1, 1}, {0, 1, 1, -1}, {INT64_MAX, 1, 1, 1},
        {0, INT64_MAX, 1, 1}, {0, WIDE, WIDE, 1}, {0, 1, INT64_MAX, 1}
    };
    size_t rejected = 0;
    for (size_t i = 0; i < sizeof bad_steps / sizeof *bad_steps; ++i) {
        x.k[i] = bad_steps[i][0];
        x.p[i] = bad_steps[i][1];
        x.q[i] = bad_steps[i][2];
        x.r[i] = bad_steps[i][3];
        x.s[i] = bad_steps[i][4];
        x.sign[i] = 1;
        require(!safe_step(&x, i), "unsafe step accepted");
        ++rejected;
    }
    for (size_t i = 0; i < sizeof bad_pairs / sizeof *bad_pairs; ++i) {
        x.a[i] = bad_pairs[i][0];
        x.b[i] = bad_pairs[i][1];
        x.c[i] = bad_pairs[i][2];
        x.d[i] = bad_pairs[i][3];
        require(!safe_farey(&x, i), "unsafe pair accepted");
        ++rejected;
    }
    return rejected;
}

static size_t inject(const Engine *engine)
{
    /* Change one lane at a time. In particular, changing k alone preserves
       the determinant, so checking the entire output is essential. */
    static Batch x;
    static Result expected;
    enum { N = 15 };
    int64_t *columns[] = {x.k, x.p, x.q, x.r, x.s, x.sign, x.a, x.b, x.c, x.d, x.d};
    static const int64_t changes[][5] = {
        /* increment, expected numerator, denominator, determinant, flags */
        {1, 23, 14, -1, DET_OK}, {1, 21, 11, -3, 0}, {1, 18, 14, 2, 0},
        {1, 19, 11, 2, 0}, {1, 18, 12, -6, 0}, {2, 18, 11, -1, 0},
        /* Start at 1/2 < 3/5. Changing d to 6 gives equality. */
        {1, 5, 7, -4, 0}, {1, 4, 8, 4, LEFT_OK | RIGHT_OK},
        {1, 5, 7, 3, LEFT_OK | RIGHT_OK}, {1, 4, 8, 0, 0}, {2, 4, 9, -1, 0}
    };
    for (size_t i = 0; i < N; ++i) {
        x.k[i] = 3;
        x.p[i] = 5;
        x.q[i] = 3;
        x.r[i] = 3;
        x.s[i] = 2;
        x.sign[i] = -1;
        x.a[i] = 1;
        x.b[i] = 2;
        x.c[i] = 3;
        x.d[i] = 5;
    }
    size_t caught = 0;
    for (size_t fault = 0; fault < sizeof changes / sizeof *changes; ++fault) {
        bool cf = fault < 6;
        Kernel run = cf ? engine->step : engine->farey;
        const int64_t *row = changes[fault];
        for (size_t i = 0; i < N; ++i) {
            if (cf)
                put(&expected, i, 18, 11, -1, DET_OK);
            else
                put(&expected, i, 4, 7, 1, FAREY_OK);
        }
        for (size_t i = 0; i < N; ++i) {
            columns[fault][i] += row[0];
            require(cf ? safe_step(&x, i) : safe_farey(&x, i), "invalid injected input");
            run(&x, &actual, N);
            require(differing_bits(&actual, &expected, N), "undetected input fault");
            put(&expected, i, row[1], row[2], row[3], row[4]);
            require(!differing_bits(&actual, &expected, N), "wrong mutation response");
            columns[fault][i] -= row[0];
            if (cf)
                put(&expected, i, 18, 11, -1, DET_OK);
            else
                put(&expected, i, 4, 7, 1, FAREY_OK);
            ++caught;
        }
    }
    return caught;
}

/* Confirm that each bit in every output field is observed, including the
   fallback lanes after the final packed block. */
static size_t corrupt_output(Kernel run, const Result *expected)
{
    enum { N = 15 };
    int64_t *columns[] = {actual.u, actual.v, actual.det, actual.flags};
    size_t caught = 0;
    run(&inputs, &actual, N);
    require(!differing_bits(&actual, expected, N), "invalid corruption baseline");
    for (size_t j = 0; j < sizeof columns / sizeof *columns; ++j) {
        for (size_t i = 0; i < N; ++i) {
            for (unsigned bit = 0; bit < 64; ++bit) {
                int64_t mask = bit == 63 ? INT64_MIN : INT64_C(1) << bit;
                columns[j][i] ^= mask;
                require(differing_bits(&actual, expected, N) == 1, "missed bit flip");
                columns[j][i] ^= mask;
                ++caught;
            }
        }
    }
    return caught;
}

static double now(void)
{
    struct timespec ts;
    require(clock_gettime(CLOCK_MONOTONIC, &ts) == 0, "clock_gettime failed");
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static int compare_times(const void *a, const void *b)
{
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static uint64_t checksum(const Result *y, size_t count)
{
    uint64_t hash = 0;
    for (size_t i = 0; i < count; ++i) {
        hash = hash * 257 + (uint64_t)y->u[i];
        hash = hash * 257 + (uint64_t)y->v[i];
        hash = hash * 257 + (uint64_t)y->det[i];
        hash = hash * 257 + (uint64_t)y->flags[i];
    }
    return hash;
}

static void benchmark(const Engine *engines, size_t count, bool cf)
{
    enum { ROWS = 2048, CALLS = 2048, SAMPLES = 9 };
    double times[MAX_ENGINES][SAMPLES];
    const Result *expected = cf ? &steps : &neighbors;
    uint64_t digest[MAX_ENGINES] = {0};
    for (size_t round = 0; round < SAMPLES; ++round) {
        for (size_t j = 0; j < count; ++j) {
            size_t i = (j + round) % count;
            Kernel run = cf ? engines[i].step : engines[i].farey;
            for (size_t warm = 0; warm < 32; ++warm)
                run(&inputs, &actual, ROWS);
            double start = now();
            for (size_t call = 0; call < CALLS; ++call)
                run(&inputs, &actual, ROWS);
            double elapsed = now() - start;
            require(elapsed > 0, "invalid timing sample");
            times[i][round] = elapsed * 1e9 / (ROWS * CALLS);
            require(!differing_bits(&actual, expected, ROWS), "benchmark output mismatch");
            digest[i] = checksum(&actual, ROWS);
        }
    }
    for (size_t i = 0; i < count; ++i) {
        qsort(times[i], SAMPLES, sizeof(double), compare_times);
        double median = times[i][SAMPLES / 2];
        printf("bench %s %s median=%.3f ns/row speedup=%.3fx checksum=%016" PRIx64 "\n",
               cf ? "step" : "farey", engines[i].name, median,
               times[0][SAMPLES / 2] / median, digest[i]);
    }
}

int main(int argc, char **argv)
{
    require(argc == 1 || (argc == 2 && strcmp(argv[1], "--bench") == 0),
            "expected no arguments or --bench");
    Engine engines[MAX_ENGINES];
    size_t count = detect_engines(engines);
    size_t nsteps = generate_steps(), npairs = generate_neighbors();
    size_t rejected = reject_unsafe(), faults = 0, flips = 0;
    for (size_t i = 0; i < count; ++i) {
        check_batch(engines[i].step, &steps, nsteps);
        check_batch(engines[i].farey, &neighbors, npairs);
        faults += inject(&engines[i]);
        flips += corrupt_output(engines[i].step, &steps);
        flips += corrupt_output(engines[i].farey, &neighbors);
        printf("native %s step=%zu farey=%zu differing_bits=0\n",
               engines[i].name, nsteps, npairs);
    }
    printf("PASS native preferred=%s unsafe_rejected=%zu mutations=%zu bit_flips=%zu\n",
           engines[count - 1].name, rejected, faults, flips);
    if (argc == 2) {
        benchmark(engines, count, true);
        benchmark(engines, count, false);
    }
    return EXIT_SUCCESS;
}
