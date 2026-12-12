#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { MAX_N = 16, CAPACITY = 4099, FIELDS = 6, ROUNDS = 7, REPEATS = 64 };
enum family { CHEBYSHEV, LEGENDRE, JACOBI_10, JACOBI_01 };

struct plan {
    enum family family;
    int n;
    int64_t d, coeff[MAX_N + 1], target;
    int64_t slope[MAX_N], offset, back[MAX_N], weight[MAX_N];
};
struct inputs { int64_t x[CAPACITY], y[CAPACITY]; };
struct results { int64_t v[FIELDS][CAPACITY]; };

static void fail(const char *why)
{
    fprintf(stderr, "native verification failed: %s\n", why);
    exit(EXIT_FAILURE);
}

#include "backends.h"

static int64_t power(int64_t x, int n)
{
    int64_t v = 1;
    while (n-- > 0)
        v *= x;
    return v;
}

static int64_t divide(int64_t a, int64_t b)
{
    if (b == 0 || a % b != 0)
        fail("inexact division");
    return a / b;
}

static struct plan prepare(enum family family, int n, int d)
{
    struct plan p = { .family = family, .n = n, .d = d };
    if (family == CHEBYSHEV) {
        p.target = power(d, 2*n);
        for (int k = 0; k <= n; ++k)
            p.coeff[k] = (k % 3 == 0 ? k+1 : -k-1) * power(d, n-k);
        return p;
    }

    /* G_k(t) = S_k P_k(t/d), with an integral three-term recurrence.
     * Express the kernel weights using the norm and S_n/S_k. */
    int64_t ratio = 1;
    if (family != LEGENDRE)
        p.offset = family == JACOBI_10 ? d : -d;
    for (int k = n; k >= 0; --k) {
        if (family == LEGENDRE) {
            p.slope[k] = 2*k+1;
            p.back[k] = k*k*d*d;
            p.weight[k] = (2*k+1) * ratio * ratio;
            ratio *= k*d;
        } else {
            p.slope[k] = (2*k+1)*(2*k+3);
            p.back[k] = k*(k+1)*(2*k-1)*(2*k+3)*d*d;
            p.weight[k] = divide((k+1)*(2*n+1)*(2*n+3)*ratio*ratio, n+1);
            ratio *= (k+1)*(2*k-1)*d;
        }
    }
    return p;
}

/* Reference evaluations use only explicit powers and binomial coefficients.
 * No recurrence state or scaled kernel weights enter these formulas. */
static int64_t choose(int n, int k)
{
    int64_t c = 1;
    for (int i = 1; i <= k; ++i)
        c = divide(c * (n+1-i), i);
    return c;
}

static void chebyshev_reference(int n, int64_t d, int64_t t,
                                struct results *out, size_t i)
{
    /* (t + z)^k = T + z U in Z[z] / (z^2 - t^2 + d^2). */
    int64_t sum = 0;
    for (int k = 0; k <= n; ++k) {
        int64_t part[2] = {0, 0};
        for (int j = 0; j <= k; ++j)
            part[j % 2] += choose(k, j) * power(t, k-j)
                           * power(t*t-d*d, j/2);
        int64_t sign = k % 3 ? -1 : 1;
        sum += sign * (k+1) * part[0] * power(d, n-k);
        if (k == n) {
            out->v[0][i] = part[0];
            out->v[1][i] = part[1];
        }
    }
    out->v[2][i] = sum;
    out->v[3][i] = 0;
}

/* Binomial Jacobi expansion. Differentiate in t for the diagonal CD limit. */
static int64_t jacobi(enum family family, int n, int64_t d, int64_t t, int diff)
{
    int a = family == JACOBI_10, b = family == JACOBI_01;
    int64_t num = 0, scale = power(d, n);
    for (int j = 1; j <= n; ++j)
        scale *= a+b ? (j+1)*(2*j-1) : j;
    for (int k = 0; k <= n; ++k) {
        int h = n-k;
        int64_t prod = 0;
        if (!diff) {
            prod = power(t-d, h) * power(t+d, k);
        } else {
            if (h > 0)
                prod += h * power(t-d, h-1) * power(t+d, k);
            if (k > 0)
                prod += k * power(t-d, h) * power(t+d, k-1);
        }
        num += choose(n+a, k) * choose(n+b, h) * prod;
    }
    return divide(num * scale, power(2*d, n));
}

static void reference(const struct plan *p, const struct inputs *in,
                      struct results *out, size_t count)
{
    const int n = p->n;
    const enum family f = p->family;
    const int64_t d = p->d;
    for (size_t i = 0; i < count; ++i) {
        int64_t x = in->x[i], y = in->y[i];
        if (f == CHEBYSHEV) {
            chebyshev_reference(n, d, x, out, i);
            continue;
        }
        int64_t qx = jacobi(f, n, d, x, 0), qy = jacobi(f, n, d, y, 0);
        int64_t px = jacobi(f, n+1, d, x, 0), py = jacobi(f, n+1, d, y, 0);
        out->v[0][i] = qx;
        out->v[1][i] = qy;
        out->v[2][i] = px;
        out->v[3][i] = py;
        out->v[4][i] = x == y
            ? jacobi(f, n+1, d, x, 1)*qx - jacobi(f, n, d, x, 1)*px
            : divide(px*qy-py*qx, x-y);
        out->v[5][i] = 0;
    }
}

static void populate(struct inputs *in, int d)
{
    int span = 2*d+1;
    for (int i = 0; i < CAPACITY; ++i) {
        in->x[i] = i % span - d;
        in->y[i] = i / span % span - d;
    }
}

static int fields(const struct plan *p)
{
    return p->family == CHEBYSHEV ? 4 : 6;
}

static int equal(const struct plan *p, const struct results *a,
                 const struct results *b, size_t count)
{
    for (int j = 0; j < fields(p); ++j)
        if (memcmp(a->v[j], b->v[j], count * sizeof(int64_t)) != 0)
            return 0;
    return 1;
}

static struct inputs data;
static struct results expected, actual;

struct stats {
    int cheb, cd, batches, faults;
};

static void verify_case(const struct plan *p, const struct backend *backends,
                        int num, struct stats *stats)
{
    const int cheb = p->family == CHEBYSHEV;
    const int span = 2*(int)p->d+1;
    const int unique = cheb ? span : span*span;
    if (cheb)
        stats->cheb += unique;
    else
        stats->cd += unique;
    populate(&data, (int)p->d);
    /* At least one complete copy of the grid goes through vector lanes. */
    size_t full = ((size_t)unique+7)/8*8;
    reference(p, &data, &expected, full+7);
    for (int j = 0; j < num; ++j) {
        batch_fn run = backends[j].run;
        for (size_t tail = 0; tail < 8; ++tail) {
            size_t count = full+tail;
            for (int k = 0; k < fields(p); ++k)
                for (size_t i = 0; i < count+8; ++i)
                    actual.v[k][i] = INT64_MIN;
            run(p, &data, &actual, 0, count);
            if (!equal(p, &expected, &actual, count)) {
                fprintf(stderr, "%s family=%d n=%d d=%" PRId64 " tail=%zu\n",
                        backends[j].name, (int)p->family, p->n, p->d, tail);
                fail("output differs from closed form");
            }
            for (int k = 0; k < fields(p); ++k)
                for (size_t i = count; i < count+8; ++i)
                    if (actual.v[k][i] != INT64_MIN)
                        fail("output past end");
            ++stats->batches;
        }
        /* A one-bit corruption in every output column and two independent
         * coefficient faults per batch must all trip the same comparator. */
        for (int k = 0; k < fields(p); ++k) {
            actual.v[k][k] ^= 1;
            if (equal(p, &expected, &actual, full))
                fail("undetected output corruption");
            actual.v[k][k] ^= 1;
            ++stats->faults;
        }
        for (int k = 0; k < 2; ++k) {
            struct plan fault = *p;
            if (cheb) {
                if (k == 0)
                    ++fault.coeff[0];
                else
                    --fault.target;
            } else if (k == 0) {
                ++fault.weight[0];
            } else {
                --fault.slope[p->n];
            }
            run(&fault, &data, &actual, 0, full);
            if (equal(p, &expected, &actual, full))
                fail("undetected coefficient fault");
            ++stats->faults;
        }
    }
}

static double now(void)
{
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) != 0)
        fail("clock unavailable");
    return (double)t.tv_sec + t.tv_nsec * 1e-9;
}

static int compare(const void *a, const void *b)
{
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static void benchmark(const struct plan *p, const char *name,
                      const struct backend *backends, int num)
{
    double samples[3][ROUNDS];
    populate(&data, (int)p->d);
    reference(p, &data, &expected, CAPACITY);
    for (int round = 0; round < ROUNDS; ++round) {
        for (int j = 0; j < num; ++j) {
            int k = (j+round) % num;
            batch_fn run = backends[k].run;
            run(p, &data, &actual, 0, CAPACITY);
            double start = now();
            for (int r = 0; r < REPEATS; ++r)
                run(p, &data, &actual, 0, CAPACITY);
            samples[k][round] = (now()-start)*1e9 / (REPEATS*CAPACITY);
            if (!equal(p, &actual, &expected, CAPACITY))
                fail("benchmark output differs");
        }
    }
    printf("%s n=%d median ns/point", name, p->n);
    for (int k = 0; k < num; ++k) {
        qsort(samples[k], ROUNDS, sizeof(double), compare);
        double median = samples[k][ROUNDS/2];
        printf(" %s=%.2f (%.2fx)", backends[k].name, median,
               samples[0][ROUNDS/2]/median);
    }
    putchar('\n');
}

int main(int argc, char **argv)
{
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--bench") != 0)) {
        fprintf(stderr, "usage: verify [--bench]\n");
        return EXIT_FAILURE;
    }
    struct backend backends[3];
    int num = dispatch(backends);
    struct stats stats = {0};
    printf("native backends:");
    for (int j = 0; j < num; ++j)
        printf(" %s", backends[j].name);
    putchar('\n');
    for (int d = 3; d <= 4; ++d) {
        for (int n = 1; n <= (d == 3 ? MAX_N : 15); ++n) {
            struct plan p = prepare(CHEBYSHEV, n, d);
            verify_case(&p, backends, num, &stats);
        }
    }
    for (enum family f = LEGENDRE; f <= JACOBI_01; ++f) {
        for (int n = 0; n <= (f == LEGENDRE ? 7 : 4); ++n) {
            struct plan p = prepare(f, n, 4);
            verify_case(&p, backends, num, &stats);
        }
    }
    printf("PASS chebyshev=%d cd=%d batches=%d differing_bits=0 faults_rejected=%d\n",
           stats.cheb, stats.cd, stats.batches, stats.faults);
    if (argc == 2) {
        const struct plan cheb = prepare(CHEBYSHEV, 16, 3);
        const struct plan leg = prepare(LEGENDRE, 7, 4);
        const struct plan jac = prepare(JACOBI_10, 4, 4);
        benchmark(&cheb, "Chebyshev", backends, num);
        benchmark(&leg, "Legendre", backends, num);
        benchmark(&jac, "Jacobi(1,0)", backends, num);
    }
    return EXIT_SUCCESS;
}
