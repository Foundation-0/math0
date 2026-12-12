/* Exact, range-checked reference kernels and runtime-selected x86 kernels. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define COUNT(a) (sizeof(a) / sizeof((a)[0]))
enum { CAP = 32, KMAX = 16 };
_Static_assert(CAP == 32, "SIMD padding, sign masks and histogram bins require 32 entries");
struct transform {
    unsigned n, q;
    int64_t a[CAP], dual[CAP];
};
struct witness {
    unsigned n, q, d;
    int64_t f[CAP], value[CAP];
};
struct binary {
    unsigned n, k;
    uint32_t rows[KMAX];
    uint64_t histogram[CAP];
};

#include "fixtures.h"

struct product {
    unsigned m, d;
    bool narrow;
    int64_t col[CAP][CAP], x[CAP], expected[CAP];
};
struct enumeration {
    uint32_t words[1u << KMAX];
    uint64_t histogram[CAP];
};
struct engine {
    const char *name;
    void (*multiply)(const struct product *, int64_t *);
    bool (*signs)(const struct product *, const int64_t *);
    void (*enumerate)(const struct binary *, struct enumeration *);
};

static struct product mac[COUNT(transforms)], lp[COUNT(witnesses)];
static struct enumeration result;

static void check(bool valid, const char *reason)
{
    if (!valid) {
        fprintf(stderr, "native failure: %s\n", reason);
        exit(EXIT_FAILURE);
    }
}

static uint64_t magnitude(int64_t x)
{
    return x < 0 ? 0 - (uint64_t)x : (uint64_t)x;
}

/* Bound the sum of absolute products in each row before *any* kernel runs.
   This also bounds every partial sum, in any reduction order. */
static bool in_range(struct product *p)
{
    p->narrow = true;
    for (unsigned i = 0; i < p->m; ++i) {
        uint64_t budget = INT64_MAX;
        for (unsigned j = 0; j < p->m; ++j) {
            uint64_t a = magnitude(p->col[j][i]), b = magnitude(p->x[j]);
            if (b && a > budget / b)
                return false;
            budget -= a * b;
            p->narrow &= a <= INT32_MAX && b <= INT32_MAX;
        }
    }
    return true;
}

/* Extract coefficients of (1+(q-1)z)^(n-i) (1-z)^i. The l1 norm
   throughout the multiplication is at most q^n. d=0 selects K, else K^T. */
static void prepare(struct product *p, unsigned n, unsigned q, unsigned d,
                    const int64_t *x, const int64_t *expected)
{
    check(n > 0 && n < CAP && q >= 2 && d <= n, "matrix dimensions");
    int64_t order = 1, scale = 1;
    for (unsigned j = 0; j < n; ++j) {
        check(order <= INT64_MAX / q, "field power overflow");
        order *= q;
    }
    if (!d) {
        scale = 0;
        for (unsigned i = 0; i <= n; ++i) {
            check(x[i] >= 0 && x[i] <= order - scale, "distribution range");
            scale += x[i];
        }
        check(x[0] == 1 && expected[0] == 1, "distribution origin");
    }
    p->m = n + 1;
    p->d = d;
    for (unsigned i = 0; i <= n; ++i) {
        int64_t a[CAP] = {1};
        for (unsigned t = 0; t < n; ++t) {
            int64_t factor = t < i ? -1 : (int64_t)q - 1;
            for (unsigned j = t + 1; j > 0; --j)
                a[j] += factor * a[j - 1];
        }
        for (unsigned j = 0; j <= n; ++j)
            p->col[d ? j : i][d ? i : j] = a[j];
        p->x[i] = x[i];
        if (!d)
            check(expected[i] >= 0 && expected[i] <= order / scale, "dual range");
        p->expected[i] = scale * expected[i];
    }
    check(in_range(p), "dot product overflow");
}

static void scalar_multiply(const struct product *p, int64_t *y)
{
    for (unsigned i = 0; i < p->m; ++i) {
        int64_t sum = 0;
        for (unsigned j = 0; j < p->m; ++j)
            sum += p->col[j][i] * p->x[j];
        y[i] = sum;
    }
}

static bool scalar_signs(const struct product *p, const int64_t *y)
{
    bool valid = p->x[0] > 0;
    for (unsigned j = 1; j < p->m; ++j)
        valid &= p->x[j] >= 0;
    for (unsigned i = p->d; i < p->m; ++i)
        valid &= y[i] <= 0;
    return valid;
}

static uint32_t weight(uint32_t x)
{
    x -= (x >> 1) & UINT32_C(0x55555555);
    x = (x & UINT32_C(0x33333333)) + ((x >> 2) & UINT32_C(0x33333333));
    x = (x + (x >> 4)) & UINT32_C(0x0f0f0f0f);
    return (x * UINT32_C(0x01010101)) >> 24;
}

/* Appending row b doubles the span, keeping message-index order. */
static void scalar_enumerate(const struct binary *code, struct enumeration *out)
{
    out->words[0] = 0;
    for (unsigned b = 0; b < code->k; ++b) {
        unsigned half = 1u << b;
        for (unsigned i = 0; i < half; ++i)
            out->words[half + i] = out->words[i] ^ code->rows[b];
    }
    memset(out->histogram, 0, sizeof out->histogram);
    for (unsigned i = 0; i < (1u << code->k); ++i)
        ++out->histogram[weight(out->words[i])];
}

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>

#define LANES 8
#include "simd.h"
#undef LANES
#define LANES 16
#include "simd.h"
#undef LANES
#endif

static size_t dispatch(struct engine *engines)
{
    size_t count = 0;
    engines[count++] = (struct engine){"scalar", scalar_multiply, scalar_signs, scalar_enumerate};
#if defined(__x86_64__) || defined(__i386__)
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        engines[count++] = (struct engine){"avx2", avx2_multiply, avx2_signs, avx2_enumerate};
    if (__builtin_cpu_supports("avx512f"))
        engines[count++] = (struct engine){"avx512f", avx512_multiply, avx512_signs, avx512_enumerate};
#endif
    return count;
}

static size_t rejected;

static void reject(bool accepted, const char *fault)
{
    check(!accepted, fault);
    ++rejected;
}

static bool same_vector(const struct product *p, const int64_t *y)
{
    return !memcmp(p->expected, y, p->m * sizeof *y);
}

static void test_product(const struct engine *e, const struct product *p)
{
    int64_t reference[CAP] = {0}, y[CAP] = {0};
    scalar_multiply(p, reference);
    e->multiply(p, y);
    check(same_vector(p, y) && !memcmp(reference, y, p->m * sizeof *y),
          "matrix output differs from scalar or fixture");
    if (p->d) {
        check(scalar_signs(p, reference) && e->signs(p, y), "witness signs");
        struct product bad = *p;
        bad.x[0] = 0;
        reject(e->signs(&bad, y), "zero leading coefficient");
        bad.x[0] = p->x[0];
        for (unsigned j = 1; j < p->m; ++j) {
            bad.x[j] = -(INT64_C(1) << 40);
            reject(e->signs(&bad, y), "negative coefficient");
            bad.x[j] = p->x[j];
        }
        for (unsigned i = p->d; i < p->m; ++i) {
            y[i] = INT64_C(1) << 40;
            reject(e->signs(p, y), "positive value on prohibited interval");
            y[i] = reference[i];
        }
    }

    y[p->m - 1] ^= 1;
    reject(same_vector(p, y), "output bit flip");
    struct product altered = *p;
    altered.col[0][0] ^= 1;
    check(in_range(&altered), "mutation preflight");
    e->multiply(&altered, y);
    reject(same_vector(p, y), "matrix bit flip");
}

static void test_width(const struct engine *e)
{
    struct product p = {.m = CAP, .d = CAP - 1};
    p.x[0] = (INT64_C(1) << 34) + 3;
    p.x[1] = -11;
    for (unsigned i = 0; i < CAP; ++i) {
        p.col[0][i] = (int64_t)i - 17;
        p.col[1][i] = (INT64_C(1) << 39) - i;
    }
    check(in_range(&p) && !p.narrow, "wide arithmetic preflight");
    int64_t y[CAP];
    scalar_multiply(&p, p.expected);
    e->multiply(&p, y);
    check(same_vector(&p, y), "wide signed multiplication");
    p.x[1] = 0;
    check(e->signs(&p, y), "last sign lane");
    y[CAP - 1] = 1;
    reject(e->signs(&p, y), "last sign lane corruption");
    p.col[0][0] = INT64_MIN;
    reject(in_range(&p), "unsafe multiply");
    p.col[0][0] = 1;
    p.x[2] = INT64_MAX;
    p.col[2][0] = 1;
    reject(in_range(&p), "unsafe accumulation");
}

/* Deliberately dependent rows stress histogram carry propagation. Every
   lane hits one bin 255 times before a flush, then repeats across blocks. */
static void test_histogram(const struct engine *e)
{
    struct binary stress = {.n = CAP - 1, .k = KMAX};
    stress.histogram[0] = UINT64_C(1) << KMAX;
    e->enumerate(&stress, &result);
    check(!memcmp(result.histogram, stress.histogram, sizeof result.histogram),
          "single-bin histogram");
    stress.rows[0] = UINT32_MAX >> 1;
    stress.histogram[0] /= 2;
    stress.histogram[CAP - 1] = stress.histogram[0];
    e->enumerate(&stress, &result);
    check(!memcmp(result.histogram, stress.histogram, sizeof result.histogram),
          "endpoint histogram");
}

static bool same_enumeration(const struct binary *code, const struct enumeration *ref)
{
    return !memcmp(result.words, ref->words, (1u << code->k) * sizeof(uint32_t)) &&
           !memcmp(result.histogram, ref->histogram, sizeof result.histogram) &&
           !memcmp(result.histogram, code->histogram, sizeof result.histogram);
}

static void test_binary(const struct engine *e, const struct binary *code)
{
    check(code->n > 0 && code->n < CAP && code->k > 0 && code->k <= KMAX,
          "binary dimensions");
    for (unsigned j = 0; j < code->k; ++j)
        check((code->rows[j] >> code->n) == 0, "binary row width");
    static struct enumeration ref;
    scalar_enumerate(code, &ref);
    check(ref.histogram[0] == 1, "binary rank");
    /* Independent traversal using the message bits directly. */
    for (unsigned i = 0; i < (1u << code->k); ++i) {
        uint32_t word = 0;
        for (unsigned j = 0; j < code->k; ++j)
            if ((i >> j) & 1u)
                word ^= code->rows[j];
        check(ref.words[i] == word, "binary word order");
    }
    e->enumerate(code, &result);
    check(same_enumeration(code, &ref), "binary output differs from scalar or fixture");
    result.histogram[0] ^= 1;
    reject(same_enumeration(code, &ref), "histogram corruption");
    result.histogram[0] ^= 1;
    result.words[1] ^= 1;
    reject(same_enumeration(code, &ref), "word corruption");
    struct binary altered = *code;
    altered.rows[0] ^= 1;
    e->enumerate(&altered, &result);
    reject(same_enumeration(code, &ref), "generator corruption");
}

enum task { MAC, LP, BINARY };
static volatile uint64_t sink;

static double sample(const struct engine *e, enum task task, unsigned repeats)
{
    int64_t y[CAP] = {0};
    uint64_t total = 0;
    clock_t start = clock();
    for (unsigned r = 0; r < repeats; ++r) {
        if (task == BINARY) {
            for (size_t i = 0; i < COUNT(binaries); ++i) {
                e->enumerate(&binaries[i], &result);
                total += result.histogram[r % CAP];
            }
        } else {
            const struct product *batch = task == MAC ? mac : lp;
            size_t count = task == MAC ? COUNT(mac) : COUNT(lp);
            for (size_t i = 0; i < count; ++i) {
                e->multiply(&batch[i], y);
                if (task == LP)
                    total += e->signs(&batch[i], y);
                total += (uint64_t)y[r % batch[i].m];
            }
        }
    }
    clock_t stop = clock();
    check(start != (clock_t)-1 && stop >= start, "benchmark clock");
    sink = total;
    return (double)(stop - start) / CLOCKS_PER_SEC;
}

static double median_ns(const struct engine *e, enum task task)
{
    unsigned repeats = 1;
    while (sample(e, task, repeats) < 0.01) {
        check(repeats <= (1u << 28), "benchmark duration");
        repeats *= 2;
    }
    double samples[7];
    for (size_t i = 0; i < COUNT(samples); ++i) {
        double t = sample(e, task, repeats);
        size_t j = i;
        while (j > 0 && samples[j - 1] > t) {
            samples[j] = samples[j - 1];
            --j;
        }
        samples[j] = t;
    }
    return 1e9 * samples[COUNT(samples) / 2] / repeats;
}

static void benchmark(const struct engine *engines, size_t count)
{
    const char *names[] = {"mac", "lp", "binary"};
    for (enum task task = MAC; task <= BINARY; ++task) {
        double base = median_ns(&engines[0], task);
        for (size_t i = 0; i < count; ++i) {
            double ns = i ? median_ns(&engines[i], task) : base;
            printf("bench %-6s %-7s %9.1f ns/batch %.2fx\n",
                   names[task], engines[i].name, ns, base / ns);
        }
    }
}

int main(int argc, char **argv)
{
    check(argc == 1 || (argc == 2 && !strcmp(argv[1], "--bench")), "usage: engine [--bench]");
    struct engine engines[3];
    size_t count = dispatch(engines);
    for (size_t i = 0; i < COUNT(mac); ++i) {
        const struct transform *t = &transforms[i];
        prepare(&mac[i], t->n, t->q, 0, t->a, t->dual);
    }
    for (size_t i = 0; i < COUNT(lp); ++i) {
        const struct witness *w = &witnesses[i];
        check(w->d > 0, "witness distance");
        prepare(&lp[i], w->n, w->q, w->d, w->f, w->value);
    }
    size_t words = 0;
    for (size_t b = 0; b < count; ++b) {
        size_t before = rejected;
        const struct engine *e = &engines[b];
        test_width(e);
        test_histogram(e);
        for (size_t i = 0; i < COUNT(mac); ++i)
            test_product(e, &mac[i]);
        for (size_t i = 0; i < COUNT(lp); ++i)
            test_product(e, &lp[i]);
        for (size_t i = 0; i < COUNT(binaries); ++i) {
            test_binary(e, &binaries[i]);
            if (b == 0)
                words += 1u << binaries[i].k;
        }
        printf("native %s PASS differing_bits=0 rejected=%zu\n", e->name, rejected - before);
    }
    printf("native dispatch=%s transforms=%zu witnesses=%zu binary=%zu words=%zu rejected=%zu\n",
           engines[count - 1].name, COUNT(mac), COUNT(lp), COUNT(binaries), words, rejected);
    if (argc == 2)
        benchmark(engines, count);
    return EXIT_SUCCESS;
}
