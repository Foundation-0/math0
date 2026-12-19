#include "engine.h"
#include <ctype.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { MAX_CASES = 4096, MAX_BATCHES = MAX_CASES / LANES + PLAYERS };
typedef struct {
    Batch game;
    Answer expected;
    unsigned count;
} Pack;
typedef struct {
    const char *name;
    Kernel *run;
} Engine;
static Pack packs[MAX_BATCHES];
static Result reference, trial;
static Engine engines[3] = {{"scalar", scalar}};
static unsigned paths = 1;
static uint64_t pair_count, padded_pairs;

static void fail(const char *message)
{
    fprintf(stderr, "native verification failed: %s\n", message);
    exit(EXIT_FAILURE);
}

static void dispatch(void)
{
#ifdef HAVE_TARGETS
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx2"))
        engines[paths++] = (Engine){"avx2", avx2};
    if (__builtin_cpu_supports("avx512f"))
        engines[paths++] = (Engine){"avx512f", avx512f};
#endif
}

/* Even malformed inputs cannot overflow a conversion. The largest admitted
   product sum is at most 64 * 10^6 * 10^8. A marginal has magnitude <= 2*10^8
   and its multiplicities for one player sum to at most 720. */
static int64_t number(FILE *file, int64_t low, int64_t high)
{
    int c;
    do c = fgetc(file); while (isspace(c));
    int negative = c == '-';
    if (negative || c == '+')
        c = fgetc(file);
    if (!isdigit(c))
        fail("expected signed decimal integer");
    int64_t value = 0;
    do {
        if (value > (INT64_MAX - (c - '0')) / 10)
            fail("integer overflow");
        value = value * 10 + (c - '0');
        c = fgetc(file);
    } while (isdigit(c));
    if (negative)
        value = -value;
    if ((c != EOF && !isspace(c)) || value < low || value > high)
        fail("invalid or out-of-bounds integer");
    return value;
}

static void read_lane(FILE *file, Pack *p)
{
    Batch *g = &p->game;
    Answer *a = &p->expected;
    unsigned k = p->count++, size = 1u << g->n;
    for (unsigned s = 0; s < size; ++s)
        g->v[s][k] = number(file, -100000000, 100000000);
    if (g->v[0][k] != 0)
        fail("nonzero empty coalition");
    for (unsigned i = 0; i < g->n; ++i)
        g->x[i][k] = number(file, -100000000, 100000000);
    for (unsigned s = 0; s < size; ++s)
        a->excess[s][k] = number(file, -700000000, 700000000);
    for (unsigned i = 0; i < g->n; ++i)
        a->shapley[i][k] = number(file, -144000000000LL, 144000000000LL);
    for (unsigned s = 0; s < size; ++s)
        g->weight[s][k] = number(file, -1000000, 1000000);
    g->denominator[k] = number(file, 1, 1000000);
    a->core[k] = number(file, 0, 1);
    a->convex[k] = number(file, 0, 1);
    a->obstruction[k] = number(file, 0, 1);
    pair_count += size * size;
}

static void pad(Pack *p)
{
    Batch *g = &p->game;
    Answer *a = &p->expected;
    unsigned size = 1u << g->n;
    for (unsigned k = p->count; k < LANES; ++k) {
        unsigned j = k % p->count;
        for (unsigned s = 0; s < size; ++s) {
            g->v[s][k] = g->v[s][j];
            g->weight[s][k] = g->weight[s][j];
            a->excess[s][k] = a->excess[s][j];
        }
        for (unsigned i = 0; i < g->n; ++i) {
            g->x[i][k] = g->x[i][j];
            a->shapley[i][k] = a->shapley[i][j];
        }
        g->denominator[k] = g->denominator[j];
        a->core[k] = a->core[j];
        a->convex[k] = a->convex[j];
        a->obstruction[k] = a->obstruction[j];
    }
    padded_pairs += LANES * size * size;
}

static unsigned read_packs(FILE *file, unsigned count)
{
    unsigned used = 0;
    Pack *partial[PLAYERS + 1] = {NULL};
    for (unsigned i = 0; i < count; ++i) {
        unsigned n = (unsigned)number(file, 3, PLAYERS);
        if (partial[n] == NULL || partial[n]->count == LANES) {
            if (used == MAX_BATCHES)
                fail("batch limit exceeded");
            partial[n] = &packs[used++];
            partial[n]->game.n = n;
        }
        read_lane(file, partial[n]);
    }
    int c;
    do c = fgetc(file); while (isspace(c));
    if (c != EOF || ferror(file))
        fail("trailing input or read error");
    for (unsigned b = 0; b < used; ++b)
        pad(&packs[b]);
    return used;
}

static int matches(const Answer *a, const Answer *b, unsigned n)
{
    return memcmp(a->excess, b->excess, (1u << n) * sizeof(Row)) == 0
        && memcmp(a->shapley, b->shapley, n * sizeof(Row)) == 0
        && memcmp(a->core, b->core, sizeof(Row)) == 0
        && memcmp(a->convex, b->convex, sizeof(Row)) == 0
        && memcmp(a->obstruction, b->obstruction, sizeof(Row)) == 0;
}

static int identical(const Result *a, const Result *b, unsigned n)
{
    return matches(&a->answer, &b->answer, n)
        && memcmp(a->lhs, b->lhs, sizeof(Row)) == 0
        && memcmp(a->rhs, b->rhs, sizeof(Row)) == 0
        && memcmp(a->incidence, b->incidence, n * sizeof(Row)) == 0
        && memcmp(a->slack, b->slack, (1u << (2 * n)) * sizeof(Row)) == 0;
}

static void check(const Batch *g, const Answer *expected, unsigned index)
{
    scalar(g, &reference);
    if (expected && !matches(&reference.answer, expected, g->n)) {
        fprintf(stderr, "batch %u (n=%u) ", index, g->n);
        fail("incorrect excess, Shapley sum or certificate verdict");
    }
    for (unsigned i = 1; i < paths; ++i) {
        engines[i].run(g, &trial);
        if (!identical(&reference, &trial, g->n)) {
            fprintf(stderr, "batch %u (n=%u) ", index, g->n);
            fail(engines[i].name);
        }
    }
}

/* Majority scaled by three, with distinct corruptions in lanes 1..4.
   Lanes 5 and 6 check the strict dual boundary and overpayment respectively.
   The last lane exercises signed products and large dual sums. */
static void controls(Batch *g, Answer *want)
{
    const unsigned pairs[] = {3, 5, 6};
    g->n = 3;
    for (unsigned k = 0; k < LANES; ++k) {
        int additive = k == 5 || k == 6;
        int64_t unit = k == 7 ? 33333333 : 1;
        g->denominator[k] = k == 7 ? 1000000 : 2;
        for (unsigned i = 0; i < 3; ++i) {
            g->x[i][k] = unit + (k == 6 && i == 0);
            want->shapley[i][k] = 6 * unit;
            unsigned s = additive ? (1u << i) : pairs[i];
            g->weight[s][k] = additive ? 2 : g->denominator[k] / 2;
        }
        for (unsigned s = 0; s < 8; ++s) {
            int64_t size = __builtin_popcount(s);
            int64_t worth = additive ? size : (size >= 2 ? 3 * unit : 0);
            if (k == 7 && size == 1)
                worth = -100000000;
            g->v[s][k] = worth;
            want->excess[s][k] = worth - size * unit - (k == 6 && (s & 1u));
        }
        want->core[k] = k == 5;
        want->convex[k] = additive;
        want->obstruction[k] = k == 0 || k == 7;
    }
    g->weight[3][1]++;           /* excessive coverage, still strict */
    for (unsigned i = 0; i < 3; ++i) {
        g->weight[1u << i][2] = -2;
        g->weight[pairs[i]][2] = 2; /* balanced and strict, signed */
    }
    g->weight[0][3] = 1;
    g->weight[7][4] = 1;
    g->denominator[4] = 3;
}

static unsigned mutations(void)
{
    Batch g = {0};
    Answer want = {0};
    controls(&g, &want);
    check(&g, &want, 0);
    unsigned killed = 5; /* four invalid supports/weights, one overpayment */
    for (unsigned i = 0; i < paths; ++i) {
        engines[i].run(&g, &trial);
        int64_t *fields[] = {
            &trial.answer.excess[5][1], &trial.answer.shapley[1][7],
            &trial.answer.core[5], &trial.answer.convex[0],
            &trial.answer.obstruction[2], &trial.incidence[1][4],
            &trial.lhs[7], &trial.rhs[0], &trial.slack[3 * 8 + 6][2]
        };
        for (unsigned j = 0; j < sizeof fields / sizeof *fields; ++j) {
            *fields[j] ^= 1;
            if (identical(&reference, &trial, g.n))
                fail("undetected result mutation");
            *fields[j] ^= 1;
            ++killed;
        }
    }
    /* Signed stress cases including factorial sums beyond 32 bits. */
    for (unsigned n = 3; n <= PLAYERS; ++n) {
        g.n = n;
        for (unsigned k = 0; k < LANES; ++k) {
            g.denominator[k] = 1000000;
            for (unsigned i = 0; i < n; ++i)
                g.x[i][k] = (k & (1u << i)) ? 100000000 : -100000000;
            for (unsigned s = 0; s < (1u << n); ++s) {
                g.v[s][k] = !s ? 0 : (s & (1u << (k % n))) ? 100000000 : -100000000;
                g.weight[s][k] = (s & k) ? 1000000 : -1000000;
            }
        }
        check(&g, NULL, 0);
        if (reference.answer.shapley[0][0] !=
            (int64_t[]){0, 0, 0, 1000000000, 4200000000LL, 21600000000LL,
                        132000000000LL}[n])
            fail("wide Shapley accumulation");
    }
    return killed;
}

static double benchmark(Kernel *run, unsigned used, unsigned rounds, uint64_t *sum)
{
    double samples[5];
    *sum = 0;
    for (unsigned i = 0; i < 5; ++i) {
        clock_t start = clock();
        for (unsigned r = 0; r < rounds; ++r) {
            for (unsigned b = 0; b < used; ++b) {
                run(&packs[b].game, &trial);
                *sum += (uint64_t)trial.answer.shapley[0][r % LANES]
                      + (uint64_t)trial.slack[17][b % LANES];
            }
        }
        clock_t end = clock();
        if (start == (clock_t)-1 || end <= start)
            fail("process timer unavailable");
        double value = (double)(end - start) / CLOCKS_PER_SEC;
        unsigned j = i;
        while (j && samples[j - 1] > value) {
            samples[j] = samples[j - 1];
            --j;
        }
        samples[j] = value;
    }
    return samples[2];
}

static void report(unsigned used)
{
    unsigned rounds = (unsigned)(10000000 / padded_pairs) + 1;
    printf("benchmark median_of=5 rounds=%u games_per_sample=%u\n",
           rounds, rounds * used * LANES);
    uint64_t checksum = 0;
    double baseline = 0;
    for (unsigned i = 0; i < paths; ++i) {
        uint64_t sum;
        double seconds = benchmark(engines[i].run, used, rounds, &sum);
        if (i == 0) {
            baseline = seconds;
            checksum = sum;
        }
        if (sum != checksum)
            fail("benchmark checksum");
        printf("%s ms=%.3f speedup=%.3fx checksum=%016" PRIx64 "\n",
               engines[i].name, seconds * 1000, baseline / seconds, sum);
    }
}

int main(int argc, char **argv)
{
    if (argc < 2 || argc > 3 || (argc == 3 && strcmp(argv[2], "--bench")))
        fail("usage: verify cases.txt [--bench]");
    FILE *file = fopen(argv[1], "r");
    if (!file)
        fail("cannot open cases");
    unsigned count = (unsigned)number(file, 1, MAX_CASES);
    unsigned used = read_packs(file, count);
    if (fclose(file))
        fail("cannot close cases");
    dispatch();
    unsigned killed = mutations();
    for (unsigned b = 0; b < used; ++b)
        check(&packs[b].game, &packs[b].expected, b + 1);
    printf("native PASS cases=%u ordered_pairs=%" PRIu64 " paths=scalar",
           count, pair_count);
    for (unsigned i = 1; i < paths; ++i)
        printf(",%s", engines[i].name);
    printf(" differing_bits=0 mutations_killed=%u\n", killed);
    if (argc == 3)
        report(used);
    return EXIT_SUCCESS;
}
