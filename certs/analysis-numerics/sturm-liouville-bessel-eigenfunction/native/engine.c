#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "fixtures.h"
#include "variants.h"

typedef struct {
    const char *name;
    void (*chain)(const Chain *, Spectrum *, enum fault);
    void (*sphere)(const Point *, Pair *, enum fault);
} Backend;

static Backend supported[3] = {{"scalar", scalar_chain, scalar_sphere}};
static int dispatch(void)
{
    int count = 1;
#if SIMD
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        supported[count++] = (Backend){"avx2", avx2_chain, avx2_sphere};
    if (__builtin_cpu_supports("avx512f"))
        supported[count++] = (Backend){"avx512f", avx512_chain, avx512_sphere};
#endif
    return count;
}

static Chain chains[N];
static Point points[M+1];
static Spectrum spectral_ref[N], spectra[N];
static Pair spherical_ref[M+1], pairs[M+1];

static int same_spectrum(const Spectrum *x, const Spectrum *y, int n)
{
    return memcmp(x->minor, y->minor, sizeof(Row)*n) == 0
        && memcmp(x->count, y->count, sizeof(Row)) == 0
        && memcmp(x->green, y->green, sizeof(Row)) == 0
        && memcmp(x->residual, y->residual, sizeof(Row)) == 0;
}

static int same_pair(const Pair *x, const Pair *y)
{
    return memcmp(x->p, y->p, sizeof(Row)) == 0
        && memcmp(x->q, y->q, sizeof(Row)) == 0
        && memcmp(x->dp, y->dp, sizeof(Row)) == 0
        && memcmp(x->dq, y->dq, sizeof(Row)) == 0
        && memcmp(x->w, y->w, sizeof(Row)) == 0;
}

static void fail(const Backend *op, const char *reason, int index)
{
    fprintf(stderr, "%s failed %s (%d)\n", op->name, reason, index);
    exit(EXIT_FAILURE);
}

static void verify(const Backend *op)
{
    memset(spectra, 0xa5, sizeof spectra);
    memset(pairs, 0xa5, sizeof pairs);
    for (int j = 0; j < N; ++j) {
        op->chain(&chains[j], &spectra[j], OK);
        if (!same_spectrum(&spectra[j], &spectral_ref[j], j+1))
            fail(op, "spectral n", j+1);
    }
    for (int m = 0; m <= M; ++m) {
        op->sphere(&points[m], &pairs[m], OK);
        if (!same_pair(&pairs[m], &spherical_ref[m]))
            fail(op, "spherical m", m);
    }
}

static int mutations(const Backend *op)
{
    Spectrum s;
    Pair p;
    int killed = 0;
    for (int f = BAD_MINOR; f <= BAD_FLUX; ++f) {
        op->chain(&chains[N-1], &s, (enum fault)f);
        if (same_spectrum(&s, &spectral_ref[N-1], N))
            fail(op, "surviving spectral fault", f);
        ++killed;
    }
    for (int f = BAD_ORDER; f <= BAD_SIGN; ++f) {
        op->sphere(&points[M], &p, (enum fault)f);
        if (same_pair(&p, &spherical_ref[M]))
            fail(op, "surviving spherical fault", f);
        ++killed;
    }
    /* Isolated bit flips cover every output field, including the last
     * lane, even when a field would normally be identically zero. */
    s = spectra[N-1];
    p = pairs[M];
    int64_t *tail[] = {s.count, s.green, s.residual};
    int64_t *fields[] = {p.p, p.q, p.dp, p.dq, p.w};
    for (int j = 0; j < N+3; ++j) {
        int64_t *row = j < N ? s.minor[j] : tail[j-N];
        row[BATCH-1] ^= 1;
        if (same_spectrum(&s, &spectral_ref[N-1], N))
            fail(op, "surviving spectral bit flip", j);
        row[BATCH-1] ^= 1;
        ++killed;
    }
    for (int j = 0; j < 5; ++j) {
        fields[j][BATCH-1] ^= 1;
        if (same_pair(&p, &spherical_ref[M]))
            fail(op, "surviving spherical bit flip", j);
        fields[j][BATCH-1] ^= 1;
        ++killed;
    }
    return killed;
}

static void column(const char *name, Row *values, int n, int i)
{
    printf(",\"%s\":[", name);
    for (int j = 0; j < n; ++j)
        printf("%s%" PRId64, j ? "," : "", values[j][i]);
    putchar(']');
}

static void dump(void)
{
    for (int j = 0; j < N; ++j) {
        Chain *c = &chains[j];
        Spectrum *s = &spectra[j];
        for (int i = 0; i < BATCH; ++i) {
            printf("{\"n\":%d,\"a\":%" PRId64 ",\"b\":%" PRId64, c->n, c->a[i], c->b[i]);
            column("p", c->p, c->n+1, i);
            column("q", c->q, c->n, i);
            column("w", c->w, c->n, i);
            column("u", c->u, c->n+2, i);
            column("v", c->v, c->n+2, i);
            column("D", s->minor, c->n, i);
            printf(",\"count\":%" PRId64 ",\"green\":%" PRId64 ",\"residual\":%" PRId64 "}\n",
                   s->count[i], s->green[i], s->residual[i]);
        }
    }
    for (int m = 0; m <= M; ++m) {
        const Point *z = &points[m];
        const Pair *r = &pairs[m];
        for (int i = 0; i < BATCH; ++i) {
            printf("{\"m\":%d,\"a\":%" PRId64 ",\"b\":%" PRId64, m, z->a[i], z->b[i]);
            printf(",\"P\":%" PRId64 ",\"Q\":%" PRId64 ",\"dP\":%" PRId64
                   ",\"dQ\":%" PRId64 ",\"W\":%" PRId64 "}\n",
                   r->p[i], r->q[i], r->dp[i], r->dq[i], r->w[i]);
        }
    }
}

static int64_t nanoseconds(void)
{
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now) != 0) {
        perror("clock_gettime");
        exit(EXIT_FAILURE);
    }
    return INT64_C(1000000000)*now.tv_sec + now.tv_nsec;
}

static double measure(const Backend *op, int spherical)
{
    int repeats = spherical ? 4096 : 512;
    int64_t start = nanoseconds();
    if (spherical) {
        for (int k = 0; k < repeats; ++k)
            for (int m = 0; m <= M; ++m)
                op->sphere(&points[m], &pairs[m], OK);
    } else {
        for (int k = 0; k < repeats; ++k)
            for (int j = 0; j < N; ++j)
                op->chain(&chains[j], &spectra[j], OK);
    }
    int64_t elapsed = nanoseconds() - start;
    if (elapsed <= 0)
        fail(op, "nonpositive elapsed time", spherical);
    /* Check the last output of each timed block outside the interval. */
    if (spherical) {
        for (int m = 0; m <= M; ++m)
            if (!same_pair(&pairs[m], &spherical_ref[m]))
                fail(op, "timed spherical m", m);
    } else {
        for (int j = 0; j < N; ++j)
            if (!same_spectrum(&spectra[j], &spectral_ref[j], j+1))
                fail(op, "timed spectral n", j+1);
    }
    int rows = BATCH*(spherical ? M+1 : N);
    return (double)elapsed/(rows*repeats);
}

static void benchmark(int count)
{
    enum { SAMPLES = 7 };
    /* Rotate the first backend. One warmup, then seven trials per task
     * and backend, collected in sorted order for median selection. */
    for (int task = 0; task < 2; ++task) {
        double times[3][SAMPLES];
        for (int trial = -1; trial < SAMPLES; ++trial) {
            for (int k = 0; k < count; ++k) {
                int i = (trial + 1 + k)%count;
                double ns = measure(&supported[i], task);
                if (trial >= 0) {
                    int j = trial;
                    while (j > 0 && times[i][j-1] > ns) {
                        times[i][j] = times[i][j-1];
                        --j;
                    }
                    times[i][j] = ns;
                }
            }
        }
        for (int i = 0; i < count; ++i) {
            double ns = times[i][SAMPLES/2];
            printf("%s %-7s %.3f ns/row %.3fx\n", task ? "spherical" : "spectral ",
                   supported[i].name, ns, times[0][SAMPLES/2]/ns);
        }
    }
}

int main(int argc, char **argv)
{
    if (argc != 2 || (strcmp(argv[1], "--check") && strcmp(argv[1], "--bench")
                      && strcmp(argv[1], "--dump"))) {
        fputs("usage: engine --check | --bench | --dump\n", stderr);
        return EXIT_FAILURE;
    }
    int count = dispatch();
    for (int j = 0; j < N; ++j) {
        make_chain(&chains[j], j+1);
        reference_chain(&chains[j], &spectral_ref[j]);
    }
    for (int m = 0; m <= M; ++m) {
        make_point(&points[m], m);
        reference_sphere(&points[m], &spherical_ref[m]);
    }
    if (strcmp(argv[1], "--dump") == 0) {
        verify(&supported[count-1]);
        dump();
    } else {
        for (int i = 0; i < count; ++i) {
            verify(&supported[i]);
            int killed = mutations(&supported[i]);
            printf("PASS %s spectral=%d spherical=%d differing_bits=0 mutations=%d\n",
                   supported[i].name, N*BATCH, (M+1)*BATCH, killed);
        }
        if (strcmp(argv[1], "--bench") == 0)
            benchmark(count);
    }
    return fflush(stdout) == 0 && !ferror(stdout) ? EXIT_SUCCESS : EXIT_FAILURE;
}
