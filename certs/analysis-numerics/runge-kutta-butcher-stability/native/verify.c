#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if (defined(__x86_64__) || defined(__i386__)) && defined(__GNUC__)
#include <immintrin.h>
#define SIMD 1
#else
#define SIMD 0
#endif

enum { ROWS = 32771, SAMPLE = 257 };
#define INPUT_FIELDS(F) F(x) F(y) F(t) F(d) F(q) F(p) F(bi) F(bj) F(aij) F(aji) F(rij) F(rji)
#define OUTPUT_FIELDS(F) F(e_be) F(e_mid) F(e_radau) F(e_gauss) F(disk_fe) F(disk_rk4) \
                         F(q_num) F(p_num) F(den) F(energy_before) F(energy_after) \
                         F(m0) F(m1) F(flags)
#define COLUMN(name) _Alignas(64) int64_t name[ROWS];
typedef struct { INPUT_FIELDS(COLUMN) } Inputs;
typedef struct { OUTPUT_FIELDS(COLUMN) } Outputs;
#undef COLUMN

typedef void (*Kernel)(const Inputs *, Outputs *, size_t);
typedef struct { const char *name; Kernel run; } Backend;

static Inputs inputs;
static Outputs baseline, results;

/* All entries have denominator 12. A = (a + r sqrt(3))/12. */
typedef struct {
    size_t stages;
    int b[4], a[4][4], r[4][4];
} Tableau;

static const Tableau methods[] = {
    {1, {12}, {{0}}, {{0}}},                         /* Forward Euler */
    {1, {12}, {{12}}, {{0}}},                        /* Backward Euler */
    {1, {12}, {{6}}, {{0}}},                         /* Implicit midpoint */
    {2, {6,6}, {{0,0},{6,6}}, {{0}}},                /* Trapezoid */
    {2, {9,3}, {{5,-1},{9,3}}, {{0}}},               /* Radau IIA */
    {2, {6,6}, {{3,3},{3,3}}, {{0,-2},{2,0}}},       /* Gauss */
    {4, {2,4,4,2}, {{0},{6},{0,6},{0,0,12}}, {{0}}}, /* Classical RK4 */
    {2, {6,6}, {{3,3},{3,3}}, {{0,-1},{2,0}}}        /* Damaged Gauss */
};

#define COUNT(a) (sizeof(a) / sizeof((a)[0]))
static int64_t draw(uint32_t *state, int32_t lo, int32_t hi)
{
    *state = UINT32_C(1664525) * *state + UINT32_C(1013904223);
    return lo + (int64_t)((*state >> 8) % (uint32_t)(hi - lo + 1));
}

static void generate(Inputs *in)
{
    uint32_t state = UINT32_C(20261211);
    for (size_t i = 0; i < ROWS; ++i) {
        in->x[i] = (int64_t)(i % 33) - 16;
        in->y[i] = (int64_t)((i / 33) % 33) - 16;
        in->t[i] = draw(&state, -1024, 1024);
        in->d[i] = draw(&state, 1, 1024);
        in->q[i] = draw(&state, -128, 128);
        in->p[i] = draw(&state, -128, 128);

        const Tableau *m = &methods[i / 16 % COUNT(methods)];
        size_t j = i % m->stages, k = i / m->stages % m->stages;
        in->bi[i] = m->b[j];
        in->bj[i] = m->b[k];
        in->aij[i] = m->a[j][k];
        in->aji[i] = m->a[k][j];
        in->rij[i] = m->r[j][k];
        in->rji[i] = m->r[k][j];
    }
    /* Include the origin, z=-3, both sides of the RK4 boundary,
     * extreme step sizes and signed endpoints in the short dump. */
    const int edges[][6] = {
        {0,0,1024,1024,128,128}, {-12,0,-1024,1024,128,-128},
        {-8,0,0,1,0,0}, {-11,0,1024,1,-128,128},
        {-16,-16,1,1024,-128,-128}, {16,16,-1024,1,128,128},
        {-16,16,1024,512,-128,0}, {16,-16,-1024,512,0,-128},
        {0,1,1,1,1,1}, {1,0,-1,1,1,-1}
    };
    for (size_t i = 0; i < COUNT(edges); ++i) {
        in->x[i] = edges[i][0];
        in->y[i] = edges[i][1];
        in->t[i] = edges[i][2];
        in->d[i] = edges[i][3];
        in->q[i] = edges[i][4];
        in->p[i] = edges[i][5];
    }
}

static inline int64_t sq(int64_t a)
{
    return a * a;
}

static inline void scalar_row(const Inputs *in, Outputs *out, size_t i)
{
    const int64_t x = in->x[i], y = in->y[i], xx = sq(x), yy = sq(y);
    const int64_t be = 16 + yy - 16, im = 64 + yy - (64 + sq(-y));
    const int64_t ra = sq(96 - yy) + sq(16*y) - 9216 - sq(8*y);
    const int64_t ga = sq(192 - yy) + sq(24*y) - sq(192 - yy) - sq(-24*y);
    out->e_be[i] = be;
    out->e_mid[i] = im;
    out->e_radau[i] = ra;
    out->e_gauss[i] = ga;

    const int64_t fe = 16 - sq(x + 4) - yy;
    const int64_t re = 6144 + 1536*x + 192*(xx - yy) + 16*x*(xx - 3*yy)
                       + sq(xx) - 6*xx*yy + sq(yy);
    const int64_t im4 = y*(1536 + 384*x + 16*(3*xx - yy) + 4*x*(xx - yy));
    const int64_t rk4 = sq(6144) - sq(re) - sq(im4);
    out->disk_fe[i] = fe;
    out->disk_rk4[i] = rk4;

    const int64_t t = in->t[i], d = in->d[i], q = in->q[i], p = in->p[i];
    const int64_t u = 4*d*d - t*t, v = 4*d*t, den = 4*d*d + t*t;
    const int64_t qn = u*q + v*p, pn = u*p - v*q;
    const int64_t old = sq(den) * (sq(q) + sq(p)), next = sq(qn) + sq(pn);
    out->q_num[i] = qn;
    out->p_num[i] = pn;
    out->den[i] = den;
    out->energy_before[i] = old;
    out->energy_after[i] = next;

    const int64_t bi = in->bi[i], bj = in->bj[i];
    const int64_t m0 = bi*(in->aij[i] - bj) + bj*in->aji[i];
    const int64_t m1 = bi*in->rij[i] + bj*in->rji[i];
    out->m0[i] = m0;
    out->m1[i] = m1;
    out->flags[i] = (be >= 0) + 2*(im >= 0) + 4*(ra >= 0) + 8*(ga >= 0)
                    + 16*(fe >= 0) + 32*(rk4 >= 0) + 64*(old == next)
                    + 128*(m0 == 0 && m1 == 0);
}

static void scalar(const Inputs *in, Outputs *out, size_t n)
{
    for (size_t i = 0; i < n; ++i)
        scalar_row(in, out, i);
}

#if SIMD
#define LANES 4
#include "kernel.h"
#undef LANES
#define LANES 8
#include "kernel.h"
#undef LANES
#endif

static size_t detect(Backend backends[3])
{
    size_t n = 0;
    backends[n++] = (Backend){"scalar", scalar};
#if SIMD
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        backends[n++] = (Backend){"avx2", avx2};
    if (__builtin_cpu_supports("avx512f"))
        backends[n++] = (Backend){"avx512f", avx512f};
#endif
    return n;
}

/* Untimed checks use simplified imaginary-axis identities, a complex power
 * sum, the two implicit stage equations and precomputed matrix entries.
 * Even a corrupted output must be safe to pass to this function. */
static bool valid_row(const Inputs *in, const Outputs *out, size_t i)
{
    const int64_t x = in->x[i], y = in->y[i];
    if (out->e_be[i] != sq(y) || out->e_mid[i] != 0 ||
        out->e_radau[i] != sq(sq(y)) || out->e_gauss[i] != 0)
        return false;

    int64_t a = 1, b = 0, re = 6144, im = 0;
    const int64_t coeff[] = {1536, 192, 16, 1};
    for (size_t j = 0; j < COUNT(coeff); ++j) {
        const int64_t ar = a*x - b*y;
        b = a*y + b*x;
        a = ar;
        re += coeff[j]*a;
        im += coeff[j]*b;
    }
    int64_t fe = -8*x - x*x - y*y, rk4 = 37748736 - re*re - im*im;
    if (out->disk_fe[i] != fe || out->disk_rk4[i] != rk4)
        return false;

    const int64_t t = in->t[i], d = in->d[i], q = in->q[i], p = in->p[i];
    const int64_t den = sq(2*d) + t*t, limit = INT64_C(1) << 30;
    int64_t qn = out->q_num[i], pn = out->p_num[i];
    if (out->den[i] != den || qn < -limit || qn > limit || pn < -limit || pn > limit)
        return false;
    if (2*d*(qn - den*q) != t*(pn + den*p) ||
        2*d*(pn - den*p) != -t*(qn + den*q))
        return false;
    int64_t energy = sq(q*den) + sq(p*den);
    if (energy != sq(qn) + sq(pn) || out->energy_before[i] != energy ||
        out->energy_after[i] != energy)
        return false;

    static const int expected[][4][4] = {
        {{-144}}, {{144}}, {{0}}, {{-36,0},{0,36}}, {{9,-9},{-9,9}}, {{0}},
        {{-4,16,-8,-4},{16,-16,8,-8},{-8,8,-16,16},{-4,-8,16,-4}}, {{0}}
    };
    _Static_assert(COUNT(expected) == COUNT(methods), "incomplete M oracle");
    size_t method = i / 16 % COUNT(methods);
    size_t s = methods[method].stages, j = i % s, k = i / s % s;
    int64_t m0 = expected[method][j][k];
    int64_t m1 = method == 7 && j != k ? 6 : 0;
    if (out->m0[i] != m0 || out->m1[i] != m1)
        return false;
    /* The four boundary checks and energy equality must always pass. */
    int64_t flags = 15 | 64 | (fe >= 0 ? 16 : 0) | (rk4 >= 0 ? 32 : 0)
                       | ((m0 == 0 && m1 == 0) ? 128 : 0);
    return out->flags[i] == flags;
}

static bool same(const Outputs *a, const Outputs *b)
{
#define MATCH(field) if (memcmp(a->field, b->field, sizeof(a->field)) != 0) return false;
    OUTPUT_FIELDS(MATCH)
#undef MATCH
    return true;
}

static size_t mutations(Outputs *out)
{
    const size_t rows[] = {0, 7, ROWS - 1};
    size_t killed = 0;
    for (size_t k = 0; k < COUNT(rows); ++k) {
        const size_t i = rows[k];
#define ADDRESS(field) &out->field[i],
        int64_t *fields[] = { OUTPUT_FIELDS(ADDRESS) };
#undef ADDRESS
        for (size_t j = 0; j < COUNT(fields); ++j) {
            for (size_t bit = 0; bit < 64; ++bit) {
                const int64_t mask = bit == 63 ? INT64_MIN : INT64_C(1) << bit;
                *fields[j] ^= mask;
                bool survived = valid_row(&inputs, out, i);
                *fields[j] ^= mask;
                if (survived) {
                    fprintf(stderr, "surviving mutation row=%zu column=%zu bit=%zu\n", i, j, bit);
                    exit(EXIT_FAILURE);
                }
                ++killed;
            }
        }
    }
    return killed;
}

static void check(const Backend *backends, size_t n, bool quiet)
{
    generate(&inputs);
    scalar(&inputs, &baseline, ROWS);
    for (size_t k = 0; k < n; ++k) {
        memset(&results, 0x5a, sizeof(results));
        backends[k].run(&inputs, &results, ROWS);
        for (size_t i = 0; i < ROWS; ++i) {
            if (!valid_row(&inputs, &results, i)) {
                fprintf(stderr, "%s failed on row %zu\n", backends[k].name, i);
                exit(EXIT_FAILURE);
            }
        }
        size_t killed = mutations(&results);
        if (!same(&baseline, &results)) {
            fprintf(stderr, "%s differs from scalar\n", backends[k].name);
            exit(EXIT_FAILURE);
        }
        if (!quiet)
            printf("PASS %s rows=%d differing_bits=0 mutations_rejected=%zu\n",
                   backends[k].name, ROWS, killed);
    }
}

static void dump(size_t n)
{
    for (size_t i = 0; i < n; ++i) {
#define INPUT(name) inputs.name[i],
#define OUTPUT(name) results.name[i],
        const int64_t row[] = { INPUT_FIELDS(INPUT) OUTPUT_FIELDS(OUTPUT) };
#undef INPUT
#undef OUTPUT
        for (size_t j = 0; j < COUNT(row); ++j)
            printf("%" PRId64 "%c", row[j], j + 1 == COUNT(row) ? '\n' : ' ');
    }
}

static double seconds(void)
{
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        perror("clock_gettime");
        exit(EXIT_FAILURE);
    }
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static int order_time(const void *p, const void *q)
{
    double a = *(const double *)p, b = *(const double *)q;
    return (a > b) - (a < b);
}

static void benchmark(const Backend *backends, size_t n)
{
    enum { TRIALS = 7, REPEATS = 64 };
    double times[3][TRIALS];
    for (size_t trial = 0; trial < TRIALS; ++trial) {
        for (size_t j = 0; j < n; ++j) {
            size_t k = (j + trial) % n;
            Kernel volatile run = backends[k].run;
            run(&inputs, &results, ROWS);
            double start = seconds();
            for (size_t rep = 0; rep < REPEATS; ++rep)
                run(&inputs, &results, ROWS);
            double elapsed = seconds() - start;
            if (elapsed <= 0 || !same(&baseline, &results)) {
                fputs("invalid benchmark sample\n", stderr);
                exit(EXIT_FAILURE);
            }
            times[k][trial] = elapsed * 1e9 / (REPEATS * ROWS);
        }
    }
    for (size_t k = 0; k < n; ++k) {
        qsort(times[k], TRIALS, sizeof(double), order_time);
        double ns = times[k][TRIALS / 2];
        printf("bench %s median_ns_per_row=%.3f speedup=%.3fx\n",
               backends[k].name, ns, times[0][TRIALS / 2] / ns);
    }
}

int main(int argc, char **argv)
{
    const char *arg = argc < 2 ? "--check" : argv[1];
    bool bench = strcmp(arg, "--bench") == 0;
    bool all = strcmp(arg, "--dump-all") == 0;
    bool emit = all || strcmp(arg, "--dump") == 0;
    if (argc > 2 || (!bench && !emit && strcmp(arg, "--check") != 0)) {
        fputs("usage: verify [--check|--bench|--dump|--dump-all]\n", stderr);
        return EXIT_FAILURE;
    }
    Backend backends[3];
    size_t n = detect(backends);
    check(backends, n, emit);
    if (bench)
        benchmark(backends, n);
    if (emit)
        dump(all ? ROWS : SAMPLE);
    return fflush(stdout) == 0 && !ferror(stdout) ? EXIT_SUCCESS : EXIT_FAILURE;
}
