#define _POSIX_C_SOURCE 200809L
#include "kernel.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { SYSTEMS = 64, ROWS = CAPACITY - 33, SAMPLES = 9, REPEATS = 2048 };
_Alignas(64) static Grid grid;
_Alignas(64) static Quartics quartics;
_Alignas(64) static Residuals expected_cross, actual_cross;
_Alignas(64) static Decisions expected_poles, actual_poles;
static Engine engines[MAX_ENGINES];
static size_t count;

static void require(int ok, const char *reason)
{
    if (!ok) {
        fprintf(stderr, "FAIL %s\n", reason);
        exit(EXIT_FAILURE);
    }
}

static int64_t residue(int64_t scale, int64_t pole, int64_t b, int64_t c,
                       int64_t n1, int64_t n0)
{
    const int64_t divisor = (pole - b) * (pole - c);
    require(divisor != 0 && scale % divisor == 0, "inexact cover-up");
    return (scale / divisor) * (n1 * pole + n0);
}

/* F = u/(s-a), G = (v*s+w)/((s-b)(s-c)). Store the expanded numerator
 * and denominator of H independently of its scaled cover-up residues.
 * For each single-field fault predict the change analytically, using
 * the original factors. Neither oracle calls a kernel. */
static size_t make_grid(int id, int fault)
{
    const int a0 = (11 * id + 3) % 15;
    const int step = 1 + id % 14;
    const int64_t a = a0 - 7;
    const int64_t b = (a0 + step) % 15 - 7;
    const int64_t c = (a0 + 1 + (step + id / 14) % 14) % 15 - 7;
    const int64_t u = (1 + id % 8) * ((id & 1) ? -1 : 1);
    const int64_t v = (2 + id % 7) * ((id & 2) ? -1 : 1);
    const int64_t w = (1 + id % (1 + id % 7)) * ((id & 4) ? -1 : 1);
    const int64_t scale = llabs((a - b) * (a - c) * (b - c));
    const int64_t n1 = u * v, n0 = u * w;
    const int64_t ra = residue(scale, a, b, c, n1, n0);
    const int64_t rb = residue(scale, b, a, c, n1, n0);
    const int64_t rc = residue(scale, c, a, b, n1, n0);
    size_t i = 0;
    for (int64_t x = -64; x <= 64; ++x) {
        for (int64_t q = 1; q <= 13; ++q) {
            const int64_t A = x - a * q, B = x - b * q, C = x - c * q;
            const int64_t den = A * B * C;
            const int64_t num = u * (v * x + w * q);
            if (x == 0 || den == 0 || num == 0)
                continue;
            grid.x[i] = x; grid.q[i] = q;
            grid.a[i] = a; grid.b[i] = b; grid.c[i] = c;
            grid.u[i] = u; grid.v[i] = v; grid.w[i] = w;
            grid.scale[i] = scale;
            grid.ra[i] = ra; grid.rb[i] = rb; grid.rc[i] = rc;
            grid.n0[i] = n0; grid.n1[i] = n1;
            grid.d0[i] = -a * b * c;
            grid.d1[i] = a * b + a * c + b * c;
            grid.d2[i] = -a - b - c;

            int64_t pf = 0, product = 0;
            switch (fault) {
            case 0: break;
            case 1: ++grid.ra[i]; pf = B * C * den; break;
            case 2: ++grid.rb[i]; pf = A * C * den; break;
            case 3: ++grid.rc[i]; pf = A * B * den; break;
            case 4: ++grid.scale[i]; pf = -q * num * den; break;
            case 5: ++grid.n0[i]; product = -q * den; break;
            case 6: ++grid.n1[i]; product = -x * den; break;
            case 7: ++grid.d0[i]; product = q * q * q * num; break;
            case 8: ++grid.d1[i]; product = q * q * x * num; break;
            case 9: ++grid.d2[i]; product = q * x * x * num; break;
            case 10: ++grid.u[i]; product = (v * x + w * q) * den; break;
            case 11: ++grid.v[i]; product = u * x * den; break;
            case 12: ++grid.w[i]; product = u * q * den; break;
            default: require(0, "unexpected grid fault");
            }
            if (fault >= 5 && fault <= 9)
                pf = q * scale * product;
            require(!fault || pf != 0 || product != 0, "undetectable grid fault");
            expected_cross.partial[i] = pf;
            expected_cross.product[i] = product;
            ++i;
        }
    }
    require(i > 1500, "insufficient grid coverage");
    return i;
}

/* D = (s+p)(s+q)(s^2+r*s+t). Factor signs give an independent
 * classification, even with non-real roots and repeated zeros. */
static void make_quartics(int batch, int fault)
{
    for (int i = 0; i < ROWS; ++i) {
        const int k = batch * CAPACITY + i;
        int64_t p = 1 + k % 40, q = 1 + (k / 40) % 40;
        int64_t r = 1 + (k / 1600) % 40, t = 1 + (k * 37) % 999;
        if (batch % 4 != 0) {
            switch ((k + batch) % 16) {
            case 0: p = 0; break;
            case 1: t = 0; break;
            case 2: p = 0; q = 0; break;
            case 3: p = 0; t = 0; break;
            case 4: r = 0; break;
            case 5: r = 0; t = 0; break;
            case 6: r = 0; p = 0; break;
            case 7: p = -1; break;
            case 8: q = -q; break;
            case 9: r = -r; break;
            case 10: t = -t; break;
            case 11: q = -q; p = 0; break;
            }
        }
        const int stable = p > 0 && q > 0 && r > 0 && t > 0;
        const int zeros = (p == 0) + (q == 0) + (t == 0);
        const int admissible = p >= 0 && q >= 0 && r > 0 && t >= 0 && zeros <= 1;
        int flags = BIBO * stable + FVT * admissible;
        int64_t b = p + q + r, c = p * q + (p + q) * r + t;
        int64_t d = p * q * r + (p + q) * t, e = p * q * t;
        if (fault) {
            require(stable, "quartic fault requires a stable input");
            /* Negative coefficient rules out strict Hurwitz stability.
             * Erasing e leaves a single zero and a stable cubic. */
            flags = 0;
            switch (fault) {
            case 1: b = -b; break;
            case 2: c = -c; break;
            case 3: d = -d; break;
            case 4: e = -e; break;
            case 5: e = 0; flags = FVT; break;
            default: require(0, "unexpected quartic fault");
            }
        }
        quartics.b[i] = b; quartics.c[i] = c;
        quartics.d[i] = d; quartics.e[i] = e;
        expected_poles.delta2[i] = b * c - d;
        expected_poles.delta3[i] = b * (c * d - b * e) - d * d;
        expected_poles.flags[i] = flags;
    }
}

static void compare(const Engine *engine, const char *test, const void *actual,
                    const void *expected, size_t bytes, int batch, int fault)
{
    if (memcmp(actual, expected, bytes)) {
        fprintf(stderr, "FAIL %s %s batch=%d fault=%d\n", engine->name, test, batch, fault);
        exit(EXIT_FAILURE);
    }
}

/* Bytes after the active prefix retain a sentinel. Comparing whole arrays
 * also checks for stray stores, including every tail length below 16. */
static void verify_grid(int id, int fault, size_t n)
{
    memset(expected_cross.partial + n, 0xa5, (CAPACITY - n) * sizeof(int64_t));
    memset(expected_cross.product + n, 0xa5, (CAPACITY - n) * sizeof(int64_t));
    for (size_t i = 0; i < count; ++i) {
        memset(&actual_cross, 0xa5, sizeof(actual_cross));
        engines[i].cross(&grid, &actual_cross, n);
        compare(&engines[i], "grid", &actual_cross, &expected_cross,
                sizeof(actual_cross), id, fault);
    }
}

static void verify_quartics(int batch, int fault, size_t n)
{
    memset(expected_poles.delta2 + n, 0xa5, (CAPACITY - n) * sizeof(int64_t));
    memset(expected_poles.delta3 + n, 0xa5, (CAPACITY - n) * sizeof(int64_t));
    memset(expected_poles.flags + n, 0xa5, (CAPACITY - n) * sizeof(int64_t));
    for (size_t i = 0; i < count; ++i) {
        memset(&actual_poles, 0xa5, sizeof(actual_poles));
        engines[i].poles(&quartics, &actual_poles, n);
        compare(&engines[i], "quartics", &actual_poles, &expected_poles,
                sizeof(actual_poles), batch, fault);
    }
}

static void verify(void)
{
    size_t rows = 0, faults = 0, pole_faults = 0;
    for (int i = 0; i < SYSTEMS; ++i) {
        for (int fault = 0; fault <= 12; ++fault) {
            size_t n = make_grid(i, fault);
            verify_grid(i, fault, n);
            if (fault) faults += n;
            else rows += n;
        }
        for (int fault = 0; fault <= ((i % 4 == 0) ? 5 : 0); ++fault) {
            make_quartics(i, fault);
            verify_quartics(i, fault, ROWS);
            if (fault) pole_faults += ROWS;
        }
    }
    for (int n = 15; n >= 0; --n) {
        verify_grid(SYSTEMS - 1, 12, (size_t)n);
        verify_quartics(SYSTEMS - 1, 0, (size_t)n);
    }
    printf("native grid=%zu quartics=%d grid_faults=%zu quartic_faults=%zu "
           "tail_lengths=16 differing_bits=0\n", rows, ROWS * SYSTEMS, faults, pole_faults);
}

static double seconds(void)
{
    struct timespec t;
    require(clock_gettime(CLOCK_MONOTONIC, &t) == 0, "monotonic clock");
    return (double)t.tv_sec + 1e-9 * (double)t.tv_nsec;
}

static int time_order(const void *a, const void *b)
{
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static void benchmark(int poles)
{
    const size_t n = poles ? ROWS : make_grid(17, 0);
    if (poles) {
        make_quartics(17, 0);
        verify_quartics(17, 0, n);
    } else {
        verify_grid(17, 0, n);
    }
    double elapsed[MAX_ENGINES][SAMPLES];
    for (size_t sample = 0; sample < SAMPLES; ++sample) {
        for (size_t j = 0; j < count; ++j) {
            size_t i = (j + sample) % count;
            const Engine *e = &engines[i];
            double start = seconds();
            if (poles) {
                for (int repeat = 0; repeat < REPEATS; ++repeat)
                    e->poles(&quartics, &actual_poles, n);
            } else {
                for (int repeat = 0; repeat < REPEATS; ++repeat)
                    e->cross(&grid, &actual_cross, n);
            }
            elapsed[i][sample] = seconds() - start;
            if (poles)
                compare(e, "timed quartics", &actual_poles, &expected_poles,
                        sizeof(actual_poles), 17, 0);
            else
                compare(e, "timed grid", &actual_cross, &expected_cross,
                        sizeof(actual_cross), 17, 0);
        }
    }
    printf("%s rows=%zu repeats=%d median_of=%d", poles ? "poles" : "cross", n, REPEATS, SAMPLES);
    for (size_t i = 0; i < count; ++i) {
        qsort(elapsed[i], SAMPLES, sizeof(double), time_order);
        const double median = elapsed[i][SAMPLES / 2];
        require(median > 0, "invalid timing");
        printf(" %s=%.3fns/row (%.2fx)", engines[i].name,
               median * 1e9 / (double)(n * REPEATS), elapsed[0][SAMPLES / 2] / median);
    }
    putchar('\n');
}

int main(int argc, char **argv)
{
    require(argc == 1 || (argc == 2 && strcmp(argv[1], "--test") == 0), "usage: verify [--test]");
    count = detect_engines(engines);
    printf("verified engines");
    for (size_t i = 0; i < count; ++i)
        printf(" %s", engines[i].name);
    printf(" (dispatch=%s)\n", engines[count - 1].name);
    verify();
    if (argc == 1) {
        benchmark(0);
        benchmark(1);
    }
    return EXIT_SUCCESS;
}
