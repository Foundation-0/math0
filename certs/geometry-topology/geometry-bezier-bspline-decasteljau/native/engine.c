/* Independent, bounded integer certificates for rational parameter grids. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(__x86_64__) || defined(__i386__)
#include <immintrin.h>
#define PACKED 1
#endif

enum {
    MAX_Q = 96, ROWS = MAX_Q * (MAX_Q + 3) / 2, SCALE = 12, INSERTIONS = 8,
    BERNSTEIN = 0, CASTELJAU, ELEVATED, X, Y, W, SUM_SQUARES, W_SQUARED,
    ORIGINAL, INSERTED = ORIGINAL + 3, FIELDS = INSERTED + INSERTIONS
};

typedef struct {
    int64_t j[ROWS], q[ROWS], complement[ROWS], point[5][ROWS];
} Grid;

typedef struct {
    int64_t field[FIELDS][ROWS];
} Results;

/* Indices 0..last label the degree-p basis. The knot at last+1
   starts the final run of p+1 equal knots. */
typedef struct {
    int p, last, knot[10], factor[4][6];
} Basis;

typedef struct {
    Basis basis;
    int alpha[5];
} Refinement;

typedef struct {
    int binomial, middle, weight;
    Basis original[3];
    Refinement refined[INSERTIONS];
} Plan;

static const int cases[INSERTIONS][2] = {
    {1, 3}, {1, 4}, {2, 2}, {2, 3}, {2, 4}, {3, 2}, {3, 3}, {3, 4}
};

static void require(int ok, const char *message)
{
    if (!ok) {
        fprintf(stderr, "native verification failed (%s)\n", message);
        exit(EXIT_FAILURE);
    }
}

static Basis clamped(int p, int extra)
{
    Basis u = {.p = p, .last = p + 1 + (extra != 0)};
    u.knot[p + 1] = 2;
    if (extra)
        u.knot[p + 2] = extra;
    for (int i = u.last + 1; i <= u.last + p + 1; ++i)
        u.knot[i] = 6;
    for (int d = 1; d <= p; ++d) {
        for (int i = p - d + 1; i <= u.last; ++i) {
            int span = u.knot[i + d] - u.knot[i];
            if (span) {
                require(SCALE % span == 0, "nonintegral basis factor");
                u.factor[d][i] = SCALE / span;
            }
        }
    }
    return u;
}

static Plan setup(void)
{
    Plan plan = {.binomial = 3, .middle = 2, .weight = 2};
    for (int p = 1; p <= 3; ++p)
        plan.original[p - 1] = clamped(p, 0);
    for (int z = 0; z < INSERTIONS; ++z) {
        int p = cases[z][0], extra = cases[z][1];
        const int *u = plan.original[p - 1].knot;
        Refinement *r = &plan.refined[z];
        r->basis = clamped(p, extra);
        for (int i = 2; i <= p + 1; ++i) {
            int span = u[i + p] - u[i];
            require(span && SCALE % span == 0, "nonintegral Boehm factor");
            r->alpha[i] = (extra - u[i]) * (SCALE / span);
        }
    }
    return plan;
}

static void populate(Grid *g)
{
    int row = 0;
    uint32_t state = 17;
    for (int q = 1; q <= MAX_Q; ++q) {
        for (int j = 0; j <= q; ++j, ++row) {
            /* Hold one signed control polygon fixed across each grid. */
            g->j[row] = j;
            g->q[row] = q;
            g->complement[row] = q - j;
            for (int i = 0; i < 5; ++i) {
                if (j == 0)
                    state = state * UINT32_C(1664525) + UINT32_C(1013904223);
                g->point[i][row] = j ? g->point[i][row - 1] : (int)(state % 27) - 13;
            }
        }
    }
    require(row == ROWS && ROWS % 8 == 0, "partial batch");
}

/* No basis table, Boehm coefficients or Bernstein evaluation from the
   kernels enter this oracle. Use the de Boor triangle on the original
   clamped knots, evaluating the right limit at the interior knot. */
static int64_t de_boor(int p, int64_t t, int64_t q, const int64_t *point)
{
    int64_t d[4];
    int k = p + (t >= 2 * q);
    for (int i = 0; i <= p; ++i)
        d[i] = point[k - p + i];
    for (int r = 1; r <= p; ++r) {
        for (int i = p; i >= r; --i) {
            int lo = (k - p + i <= p) ? 0 : 2;
            int hi = (k + i + 1 - r == p + 1) ? 2 : 6;
            d[i] = ((hi * q - t) * d[i - 1] + (t - lo * q) * d[i])
                   * (12 / (hi - lo));
        }
    }
    return 12 * d[p];
}

static void oracle(const Grid *g, Results *r)
{
    for (int row = 0; row < ROWS; ++row) {
        int64_t j = g->j[row], q = g->q[row], a[5];
        for (int i = 0; i < 5; ++i)
            a[i] = g->point[i][row];
        int64_t c3 = a[3] - 3 * a[2] + 3 * a[1] - a[0];
        int64_t c2 = 3 * (a[2] - 2 * a[1] + a[0]);
        int64_t c1 = 3 * (a[1] - a[0]);
        int64_t cubic = ((c3 * j + c2 * q) * j + c1 * q * q) * j + a[0] * q * q * q;
        for (int f = BERNSTEIN; f <= ELEVATED; ++f)
            r->field[f][row] = 4 * q * cubic;

        int64_t w = q * q + j * j;
        r->field[X][row] = q * q - j * j;
        r->field[Y][row] = 2 * q * j;
        r->field[W][row] = w;
        r->field[SUM_SQUARES][row] = w * w;
        r->field[W_SQUARED][row] = w * w;

        for (int p = 1; p <= 3; ++p)
            r->field[ORIGINAL + p - 1][row] = de_boor(p, 6 * j, q, a);
        for (int z = 0; z < INSERTIONS; ++z)
            r->field[INSERTED + z][row] = r->field[ORIGINAL + cases[z][0] - 1][row];
    }
}

typedef void (*Kernel)(const Grid *, const Plan *, Results *);

#define LANES 1
#include "kernels.inc"
#ifdef PACKED
#define LANES 4
#include "kernels.inc"
#define LANES 8
#include "kernels.inc"
#endif

static Grid grid;
static Results reference, output;

static int differs(int field)
{
    return memcmp(output.field[field], reference.field[field], sizeof(output.field[0])) != 0;
}

static void check_results(void)
{
    for (int f = 0; f < FIELDS; ++f) {
        if (differs(f)) {
            for (int i = 0; i < ROWS; ++i) {
                if (output.field[f][i] != reference.field[f][i]) {
                    fprintf(stderr, "field %d, row %d, got %" PRId64 ", expected %" PRId64 "\n",
                            f, i, output.field[f][i], reference.field[f][i]);
                    exit(EXIT_FAILURE);
                }
            }
            require(0, "bitwise mismatch");
        }
    }
}

static int corrupt(Kernel run, const Plan *plan, int *value, int field)
{
    --*value;
    run(&grid, plan, &output);
    ++*value;
    require(differs(field), "undetected coefficient mutation");
    return 1;
}

static int verify(Kernel run, Plan plan)
{
    memset(&output, 0xa5, sizeof(output));
    run(&grid, &plan, &output);
    check_results();

    int rejected = 0;
    for (int f = 0; f < FIELDS; ++f) {
        int row = ROWS - 1 - (f % 8);
        output.field[f][row] ^= INT64_C(1) << (f % 2 ? 40 : 0);
        require(differs(f), "undetected bit flip");
        output.field[f][row] = reference.field[f][row];
        ++rejected;
    }

    /* Feed a bad complementary parameter to the de Casteljau triangle. */
    --grid.complement[3];
    run(&grid, &plan, &output);
    ++grid.complement[3];
    require(differs(CASTELJAU), "undetected parameter mutation");
    ++rejected;

    rejected += corrupt(run, &plan, &plan.binomial, BERNSTEIN);
    rejected += corrupt(run, &plan, &plan.middle, ELEVATED);
    rejected += corrupt(run, &plan, &plan.weight, SUM_SQUARES);
    for (int i = 0; i < 3; ++i) {
        Basis *u = &plan.original[i];
        rejected += corrupt(run, &plan, &u->factor[1][u->p], ORIGINAL + i);
    }
    for (int i = 0; i < INSERTIONS; ++i) {
        Basis *u = &plan.refined[i].basis;
        rejected += corrupt(run, &plan, &u->factor[1][u->p], INSERTED + i);
        rejected += corrupt(run, &plan, &plan.refined[i].alpha[2], INSERTED + i);
    }
    run(&grid, &plan, &output);
    check_results();
    return rejected;
}

static double seconds(void)
{
    struct timespec ts;
    require(clock_gettime(CLOCK_MONOTONIC, &ts) == 0, "monotonic clock");
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static double benchmark(Kernel run, const Plan *plan)
{
    enum { SAMPLES = 7, REPEATS = 32 };
    double trials[SAMPLES];
    for (int sample = 0; sample < SAMPLES; ++sample) {
        double start = seconds();
        for (int i = 0; i < REPEATS; ++i)
            run(&grid, plan, &output);
        double elapsed = seconds() - start;
        check_results();
        require(elapsed > 0.0, "timer resolution");
        int pos = sample;
        while (pos > 0 && trials[pos - 1] > elapsed) {
            trials[pos] = trials[pos - 1];
            --pos;
        }
        trials[pos] = elapsed;
    }
    return 1e9 * trials[SAMPLES / 2] / (REPEATS * ROWS);
}

int main(int argc, char **argv)
{
    int bench = argc == 2 && strcmp(argv[1], "--bench") == 0;
    int dump = argc == 2 && strcmp(argv[1], "--dump") == 0;
    require(argc == 1 || bench || dump, "expected no arguments, --bench or --dump");

    struct { const char *name; Kernel run; } paths[] = {
        {"scalar", scalar_run}, {"AVX2", NULL}, {"AVX-512F", NULL}
    };
#ifdef PACKED
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        paths[1].run = avx2_run;
    if (__builtin_cpu_supports("avx512f"))
        paths[2].run = avx512_run;
#endif
    Plan plan = setup();
    populate(&grid);
    oracle(&grid, &reference);
    if (dump) {
        scalar_run(&grid, &plan, &output);
        check_results();
        for (int row = 0; row < ROWS; ++row) {
            for (int f = 0; f < FIELDS; ++f)
                printf("%" PRId64 "%c", output.field[f][row], f + 1 == FIELDS ? '\n' : ' ');
        }
        return fflush(stdout) == 0 && !ferror(stdout) ? EXIT_SUCCESS : EXIT_FAILURE;
    }
    double baseline = 0;
    printf("native rows=%d fields=%d int64_per_kernel=%d\n", ROWS, FIELDS, ROWS * FIELDS);
    for (int i = 0; i < 3; ++i) {
        if (!paths[i].run) {
            printf("%s skipped (unsupported)\n", paths[i].name);
            continue;
        }
        int mutations = verify(paths[i].run, plan);
        printf("%s differing_bits=0 mutations_rejected=%d\n", paths[i].name, mutations);
        if (bench) {
            double ns = benchmark(paths[i].run, &plan);
            if (i == 0)
                baseline = ns;
            printf("%s median_ns_per_row=%.2f speedup=%.3fx\n", paths[i].name, ns, baseline / ns);
        }
    }
    return EXIT_SUCCESS;
}
