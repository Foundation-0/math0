#include "corpus.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { BATCHES = 128, CASES = FAMILIES + 2, ROUNDS = 7, REPEATS = 4096 };

static void triples(const Triple *p, int n, size_t i)
{
    for (int j = 0; j < n; ++j)
        printf(" %" PRId64 " %" PRId64 " %" PRId64, p[j].x[i], p[j].y[i], p[j].z[i]);
}

static void verdict(const Test *t, size_t i)
{
    printf(" %" PRId64 " %" PRId64 "\n", t->residual[i], t->zero[i]);
}

static void emit(const Batch *b, const Results *r)
{
    const char *name[FAMILIES] = {"desargues", "pappus", "pascal", "brianchon"};
    for (size_t i = 0; i < LANES; ++i) {
        printf("det");
        triples(b->det, 3, i);
        triples(&r->product, 1, i);
        verdict(&r->det, i);
        for (int f = 0; f < FAMILIES; ++f) {
            printf("%s", name[f]);
            triples(b->hex[f], 6, i);
            triples(r->hex[f].side, 6, i);
            triples(r->hex[f].meet, 3, i);
            verdict(&r->hex[f].test, i);
        }
        printf("ratio");
        triples(b->point, 4, i);
        triples(b->row, 3, i);
        triples(r->image, 4, i);
        printf(" %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64,
               r->num[i], r->den[i], r->hnum[i], r->hden[i]);
        verdict(&r->ratio, i);
    }
}

static bool same(const Results *a, const Results *b)
{
    return memcmp(a, b, sizeof(*a)) == 0;
}

/* One bit per output word, cycling through all 64 bit positions per column. */
static void inject(Results *actual, const Results *expected)
{
    unsigned char *bytes = (unsigned char *)actual;
    for (size_t i = 0; i < sizeof(*actual)/sizeof(int64_t); ++i) {
        size_t offset = i*sizeof(int64_t) + i%64/8;
        unsigned char bit = (unsigned char)(1u << (i%8));
        bytes[offset] ^= bit;
        require(!same(actual, expected), "undetected output bit flip");
        bytes[offset] ^= bit;
    }
}

/* A uniform verdict could hide comparisons that mix adjacent SIMD lanes. */
static void interleave(Batch *bad, const Batch *good)
{
    for (size_t i = 0; i < LANES; i += 2) {
        put(&bad->det[2], i, get(&good->det[2], i));
        put(&bad->point[3], i, get(&good->point[3], i));
        for (int f = 0; f < FAMILIES; ++f)
            for (int j = 0; j < 6; ++j)
                put(&bad->hex[f][j], i, get(&good->hex[f][j], i));
    }
}

static void test_bounds(Batch b)
{
    b.det[1].x[0] = -DET_BOUND-1;
    require(!bounded(&b), "determinant overflow guard");
    b.det[1].x[0] = 1;
    b.row[2].y[1] = BOUND+1;
    require(!bounded(&b), "map overflow guard");
    b.row[2].y[1] = 1;
    b.hex[PAPPUS][3].z[LANES-1] = INT64_MIN;
    require(!bounded(&b), "hexagon overflow guard");
}

static int compare_time(const void *a, const void *b)
{
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static void bench(const Engine *engines, size_t n, const Batch *b, const Results *r)
{
    double times[3][ROUNDS];
    _Alignas(64) Results out = {0};
    for (size_t k = 0; k < ROUNDS; ++k)
        for (size_t j = 0; j < n; ++j) {
            const size_t e = (k+j)%n;
            engines[e].run(b, &out);
            clock_t start = clock();
            for (int a = 0; a < REPEATS; ++a)
                engines[e].run(b, &out);
            clock_t end = clock();
            require(start != (clock_t)-1 && end > start, "CPU timer");
            require(same(&out, r), "benchmark result");
            times[e][k] = (double)(end-start)/CLOCKS_PER_SEC;
        }
    for (size_t e = 0; e < n; ++e) {
        qsort(times[e], ROUNDS, sizeof(double), compare_time);
        double elapsed = times[e][ROUNDS/2];
        printf("bench %s %.2f M cases/s %.3fx scalar\n", engines[e].name,
               (double)REPEATS * LANES * CASES / (elapsed * 1e6), times[0][ROUNDS/2]/elapsed);
    }
}

int main(int argc, char **argv)
{
    bool samples = argc == 2 && strcmp(argv[1], "--samples") == 0;
    bool benchmark = argc == 2 && strcmp(argv[1], "--bench") == 0;
    require(argc == 1 || samples || benchmark, "usage: verifier [--bench | --samples]");
    Engine engines[3];
    size_t n = available(engines);
    _Alignas(64) Batch b;
    _Alignas(64) Results expected = {0}, actual = {0};
    for (int j = 0; j < BATCHES; ++j) {
        generate(&b);
        if (!j)
            boundary_cases(&b);
        require(bounded(&b), "input range");
        scalar(&b, &expected);
        check_valid(&b, &expected);
        for (size_t e = 1; e < n; ++e) {
            engines[e].run(&b, &actual);
            require(same(&actual, &expected), engines[e].name);
        }
        if (samples)
            emit(&b, &expected);
        if (!j) {
            require(expected.hnum[0] > INT32_MAX || expected.hnum[0] < INT32_MIN,
                    "missing wide ratio");
            test_bounds(b);
            _Alignas(64) Batch bad = b;
            corrupt(&bad, &expected);
            for (size_t e = 0; e < n; ++e) {
                engines[e].run(&bad, &actual);
                require(same(&actual, &expected), "negative control mismatch");
                inject(&actual, &expected);
            }
            if (samples)
                emit(&bad, &expected);

            interleave(&bad, &b);
            require(bounded(&bad), "interleaved input range");
            scalar(&bad, &expected);
            for (size_t e = 1; e < n; ++e) {
                engines[e].run(&bad, &actual);
                require(same(&actual, &expected), "interleaved mask mismatch");
            }
        }
    }
    if (!samples) {
        printf("native %d families x %d valid, %d negative, %zu bit flips, 3 range faults\n",
               CASES, LANES*BATCHES, CASES*LANES, n*sizeof(actual)/sizeof(int64_t));
        for (size_t j = 0; j < n; ++j)
            printf("%s PASS, differing bits=0\n", engines[j].name);
        if (benchmark)
            bench(engines, n, &b, &expected);
    }
    return EXIT_SUCCESS;
}
