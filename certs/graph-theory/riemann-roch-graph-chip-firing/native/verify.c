#include "engine.h"

#include <ctype.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { PATHS = 3, BATCHES = 128, TRIALS = 7, REPEATS = 300 };
static Engine *const engines[PATHS] = {scalar, avx2, avx512f};
static const char *const names[PATHS] = {"scalar", "AVX2", "AVX-512F"};
static Input in;
static Output expected, result[PATHS];
static int32_t supplied_e[MAX_N][CAPACITY], supplied_round[MAX_N][CAPACITY];

static void require(int valid, const char *message)
{
    if (!valid) {
        fprintf(stderr, "%s\n", message);
        exit(EXIT_FAILURE);
    }
}

/* An independent adjacency list for the integer oracle. */
typedef struct {
    int start[MAX_N + 1], neighbour[2 * MAX_M];
} Adjacency;

static void index_edges(const Graph *g, Adjacency *a)
{
    int cursor[MAX_N];
    for (int j = 0; j < g->m; ++j) {
        ++a->start[g->u[j] + 1];
        ++a->start[g->v[j] + 1];
    }
    for (int v = 0; v < g->n; ++v) {
        a->start[v + 1] += a->start[v];
        cursor[v] = a->start[v];
    }
    for (int j = 0; j < g->m; ++j) {
        a->neighbour[cursor[g->u[j]]++] = g->v[j];
        a->neighbour[cursor[g->v[j]]++] = g->u[j];
    }
    int queue[MAX_N] = {g->q}, seen[MAX_N] = {0}, tail = 1;
    seen[g->q] = 1;
    for (int i = 0; i < tail; ++i) {
        const int u = queue[i];
        for (int j = a->start[u]; j < a->start[u + 1]; ++j) {
            const int v = a->neighbour[j];
            if (!seen[v]) {
                seen[v] = 1;
                queue[tail++] = v;
            }
        }
    }
    require(tail == g->n, "disconnected graph");
}

/* Direct matrix rows in 64 bits, then a first-in first-out queue.
   Each incident edge contributes once when its source leaves the queue. */
static void reference(const Graph *g, const Adjacency *a, int i)
{
    int64_t before = 0, after = 0;
    int admissible = 1;
    for (int v = 0; v < g->n; ++v) {
        const int degree = a->start[v + 1] - a->start[v];
        int64_t e = in.d[v][i] - (int64_t)degree * in.f[v][i];
        for (int j = a->start[v]; j < a->start[v + 1]; ++j)
            e += in.f[a->neighbour[j]][i];
        require(e >= INT32_MIN && e <= INT32_MAX, "out of range firing result");
        before += in.d[v][i];
        after += e;
        if (v != g->q && e < 0)
            admissible = 0;
        expected.e[v][i] = (int32_t)e;
        expected.round[v][i] = -1;
    }
    require(before == after, "degree changed in reference calculation");
    expected.before[i] = (int32_t)before;
    expected.after[i] = (int32_t)after;
    expected.effective[i] = admissible && expected.e[g->q][i] >= 0;

    int queue[MAX_N] = {g->q}, hits[MAX_N] = {0}, tail = 1;
    expected.round[g->q][i] = 0;
    for (int head = 0; admissible && head < tail; ++head) {
        const int u = queue[head];
        for (int j = a->start[u]; j < a->start[u + 1]; ++j) {
            const int v = a->neighbour[j];
            if (expected.round[v][i] < 0 && ++hits[v] > expected.e[v][i]) {
                queue[tail++] = v;
                expected.round[v][i] = expected.round[u][i] + 1;
            }
        }
    }
    expected.reduced[i] = tail == g->n;
}

static void compare(const Output *x, const Output *y, const char *name)
{
    if (memcmp(x, y, sizeof(*x)) == 0)
        return;
    const unsigned char *a = (const unsigned char *)x;
    const unsigned char *b = (const unsigned char *)y;
    size_t bits = 0, first = sizeof(*x);
    for (size_t i = 0; i < sizeof(*x); ++i) {
        unsigned diff = a[i] ^ b[i];
        if (diff != 0 && first == sizeof(*x))
            first = i;
        for (; diff != 0; diff &= diff - 1)
            ++bits;
    }
    fprintf(stderr, "kernel mismatch in %s at byte %zu, %zu differing bits\n",
            name, first, bits);
    exit(42);
}

static void verify_batch(const Graph *g, int lanes, int supplied)
{
    Adjacency a = {0};
    index_edges(g, &a);
    /* Guard the unused lanes and rows as part of the comparison. */
    memset(&expected, 0xa5, sizeof(expected));
    for (int i = 0; i < lanes; ++i) {
        reference(g, &a, i);
        if (supplied) {
            for (int v = 0; v < g->n; ++v) {
                require(expected.e[v][i] == supplied_e[v][i], "divisor disagrees with certificate");
                require(expected.round[v][i] == supplied_round[v][i], "wave disagrees with certificate");
            }
        }
    }
    for (int p = 0; p < PATHS; ++p) {
        memset(&result[p], 0xa5, sizeof(result[p]));
        engines[p](g, &in, &result[p], lanes);
        compare(p == 0 ? &expected : &result[0], &result[p], names[p]);
    }
}

static int next_char(FILE *file)
{
    int c;
    do {
        c = fgetc(file);
    } while (isspace(c));
    return c;
}

static int integer(FILE *file, int low, int high)
{
    int c = next_char(file);
    const int negative = c == '-';
    if (negative)
        c = fgetc(file);
    require(isdigit(c), "missing integer in certificate");
    int64_t value = 0;
    do {
        value = 10 * value + c - '0';
        require(value <= INT32_MAX, "oversized integer in certificate");
        c = fgetc(file);
    } while (isdigit(c));
    require(c == EOF || isspace(c), "invalid integer in certificate");
    if (negative)
        value = -value;
    require(low <= value && value <= high, "certificate field outside supported bounds");
    return (int)value;
}

static int same_graph(const Graph *a, const Graph *b)
{
    return a->n == b->n && a->m == b->m && a->q == b->q &&
           memcmp(a->u, b->u, a->m * sizeof(int)) == 0 &&
           memcmp(a->v, b->v, a->m * sizeof(int)) == 0;
}

/* Group consecutive certificates on the same rooted graph into batches. */
static int replay(const char *path)
{
    FILE *file = fopen(path, "r");
    require(file != NULL, "cannot read native certificates");
    const int cases = integer(file, 1, INT32_MAX);
    Graph batch = {0};
    int lanes = 0;
    for (int i = 0; i < cases; ++i) {
        Graph g = {0};
        g.n = integer(file, 1, MAX_N);
        g.m = integer(file, 0, MAX_M);
        g.q = integer(file, 0, g.n - 1);
        for (int j = 0; j < g.m; ++j) {
            g.u[j] = integer(file, 0, g.n - 1);
            g.v[j] = integer(file, 0, g.n - 1);
            require(g.u[j] != g.v[j], "loops are unsupported");
        }
        if (lanes && (lanes == CAPACITY || !same_graph(&g, &batch))) {
            verify_batch(&batch, lanes, 1);
            lanes = 0;
        }
        if (lanes == 0)
            batch = g;
        for (int v = 0; v < g.n; ++v)
            in.d[v][lanes] = integer(file, -LIMIT, LIMIT);
        for (int v = 0; v < g.n; ++v)
            in.f[v][lanes] = integer(file, -LIMIT, LIMIT);
        for (int v = 0; v < g.n; ++v)
            supplied_e[v][lanes] = integer(file, v == g.q ? -INT32_MAX : 0, INT32_MAX);
        for (int v = 0; v < g.n; ++v)
            supplied_round[v][lanes] = integer(file, -1, g.n - 1);
        ++lanes;
    }
    verify_batch(&batch, lanes, 1);
    require(next_char(file) == EOF && !ferror(file), "trailing data or read error");
    require(fclose(file) == 0, "cannot close native certificates");
    return cases;
}

static uint32_t state = UINT32_C(1756219);
static int sample(int bound)
{
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return (int)(state % (uint32_t)bound);
}

static Graph make_graph(int n, int m, int q, int path)
{
    Graph g = {.n = n, .m = m, .q = q};
    for (int j = 0; j < n - 1; ++j) {
        g.u[j] = path ? j : sample(j + 1);
        g.v[j] = j + 1;
    }
    for (int j = n - 1; j < m; ++j) {
        g.u[j] = sample(n);
        g.v[j] = (g.u[j] + 1 + sample(n - 1)) % n;
    }
    return g;
}

static void make_inputs(const Graph *g, int lanes)
{
    int degree[MAX_N] = {0};
    for (int j = 0; j < g->m; ++j) {
        ++degree[g->u[j]];
        ++degree[g->v[j]];
    }
    for (int i = 0; i < lanes; ++i) {
        const int mode = i % 8;
        for (int v = 0; v < g->n; ++v) {
            if (mode == 0) {
                in.f[v][i] = v % 2 ? LIMIT : -LIMIT;
                in.d[v][i] = -in.f[v][i];
            } else if (mode == 1) {
                in.f[v][i] = sample(2 * LIMIT + 1) - LIMIT;
                in.d[v][i] = sample(2 * LIMIT + 1) - LIMIT;
            } else {
                /* Plant complete burns, root debt, blocked sets, partial
                   burns and inadmissible states, then undo the firing. */
                in.f[v][i] = sample(33) - 16;
                int e = 0;
                if (mode == 3 || mode == 4)
                    e = v == g->q ? -1 : (mode == 4 ? degree[v] : 0);
                if (mode == 5)
                    e = sample(degree[v] + 1);
                if (mode == 6)
                    e = v == g->q ? 2 : sample(2);
                if (mode == 7)
                    e = v == g->q ? 0 : -1;
                in.d[v][i] = e;
            }
        }
        if (mode >= 2) {
            for (int j = 0; j < g->m; ++j) {
                const int u = g->u[j], v = g->v[j];
                const int diff = in.f[u][i] - in.f[v][i];
                in.d[u][i] += diff;
                in.d[v][i] -= diff;
            }
        }
    }
}

static int exercise(void)
{
    int tests = 0;
    for (int b = 0; b < BATCHES; ++b) {
        Graph g;
        if (b == 0)
            g = make_graph(2, MAX_M, 0, 0);
        else if (b == 1)
            g = make_graph(MAX_N, MAX_N - 1, 0, 1);
        else if (b == 2)
            g = make_graph(1, 0, 0, 0);
        else if (b == 3)
            g = make_graph(MAX_N, MAX_M, MAX_N - 1, 0);
        else {
            const int n = 2 + sample(MAX_N - 1);
            const int m = n - 1 + sample(3 * n);
            g = make_graph(n, m, sample(n), 0);
        }
        const int lanes = CAPACITY - BATCHES + 1 + b;
        make_inputs(&g, lanes);
        verify_batch(&g, lanes, 0);
        tests += lanes;
    }
    return tests;
}

static void benchmark(void)
{
    const Graph g = make_graph(32, 64, 0, 0);
    make_inputs(&g, CAPACITY);
    verify_batch(&g, CAPACITY, 0);
    clock_t ticks[PATHS][TRIALS];
    for (int t = 0; t < TRIALS; ++t) {
        for (int j = 0; j < PATHS; ++j) {
            const int p = (t + j) % PATHS;
            const clock_t start = clock();
            for (int k = 0; k < REPEATS; ++k)
                engines[p](&g, &in, &result[p], CAPACITY);
            const clock_t end = clock();
            require(start != (clock_t)-1 && end != (clock_t)-1 && end > start, "CPU timer failed");
            compare(&expected, &result[p], names[p]);
            int i = t;
            while (i > 0 && ticks[p][i - 1] > end - start) {
                ticks[p][i] = ticks[p][i - 1];
                --i;
            }
            ticks[p][i] = end - start;
        }
    }
    printf("%d-trial CPU medians, %d scripts/trial, n=%d m=%d\n",
           TRIALS, REPEATS * CAPACITY, g.n, g.m);
    for (int p = 0; p < PATHS; ++p) {
        const uint64_t median = (uint64_t)ticks[p][TRIALS / 2];
        const uint64_t us = median * 1000000 / CLOCKS_PER_SEC;
        const uint64_t speed = (100 * (uint64_t)ticks[0][TRIALS / 2] + median / 2) / median;
        printf("%-9s %7" PRIu64 " us  %" PRIu64 ".%02" PRIu64 "x\n",
               names[p], us, speed / 100, speed % 100);
    }
}

int main(int argc, char **argv)
{
    require(argc == 2, "expected a certificate path or --bench");
    require(__builtin_cpu_supports("avx2") && __builtin_cpu_supports("avx512f"),
            "verification requires AVX2 and AVX-512F");
    if (strcmp(argv[1], "--bench") == 0) {
        benchmark();
        return EXIT_SUCCESS;
    }
    const int tests = exercise();
    const int supplied = replay(argv[1]);
    printf("scalar/AVX2/AVX-512F: %d generated + %d certified scripts, 0 differing bits\n",
           tests, supplied);
    return EXIT_SUCCESS;
}
