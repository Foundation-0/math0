#include "checks.h"
#include <ctype.h>
#include <float.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static Flow *flows;
static Bipartite *graphs;
static size_t nflow, ngraph;
static const Backend *backends[3];
static size_t count;

static _Noreturn void fail(const char *why)
{
    fprintf(stderr, "native: %s\n", why);
    exit(EXIT_FAILURE);
}

static size_t batches(size_t n)
{
    return (n + LANES - 1) / LANES;
}

static void release(void)
{
    if (flows)
        for (size_t i = 0; i < batches(nflow); ++i)
            free(flows[i].edges);
    if (graphs)
        for (size_t i = 0; i < batches(ngraph); ++i)
            free(graphs[i].rows);
    free(flows);
    free(graphs);
}

static int next(void)
{
    int c;
    do {
        c = getchar();
    } while (isspace(c));
    return c;
}

/* Decimal only. Check the limit before multiplying, including on malformed
   numbers longer than the machine's integer range. */
static uint64_t number(uint64_t limit)
{
    int c = next();
    uint64_t x = 0;
    if (!isdigit(c))
        fail("expected unsigned decimal integer");
    do {
        unsigned digit = (unsigned)(c - '0');
        if (digit > limit || x > (limit - digit) / 10)
            fail("integer out of range");
        x = 10 * x + digit;
        c = getchar();
    } while (isdigit(c));
    if (c != EOF && !isspace(c))
        fail("invalid integer");
    return x;
}

static size_t positive(size_t limit)
{
    size_t n = (size_t)number(limit);
    if (!n)
        fail("expected positive count");
    return n;
}

static uint64_t bits(size_t n)
{
    return (UINT64_C(1) << n) - 1;
}

static void *extend(void *rows, size_t old, size_t n, size_t width)
{
    static size_t remaining = 128u * 1024 * 1024;
    size_t extra = (n - old) * width;
    if (extra > remaining)
        fail("packed input too large");
    remaining -= extra;
    unsigned char *q = realloc(rows, n * width);
    if (!q)
        fail("allocation failed");
    memset(q + old * width, 0, extra);
    return q;
}

static void read_input(void)
{
    if (atexit(release))
        fail("cannot register cleanup");
    nflow = positive(131072);
    ngraph = positive(131072);
    flows = calloc(batches(nflow), sizeof *flows);
    graphs = calloc(batches(ngraph), sizeof *graphs);
    if (!flows || !graphs)
        fail("allocation failed");

    for (size_t i = 0; i < nflow; ++i) {
        Flow *p = flows + i / LANES;
        size_t k = i % LANES, n = positive(VERTICES), m = (size_t)number(EDGES);
        if (n < 2)
            fail("identical terminals");
        if (p->n < n)
            p->n = n;
        if (p->m < m) {
            p->edges = extend(p->edges, p->m, m, sizeof *p->edges);
            p->m = m;
        }
        p->sink.x[k] = n - 1;
        p->value.x[k] = number(INT64_MAX);
        p->side.x[k] = number(bits(n));
        uint64_t budget = INT64_MAX;
        for (size_t j = 0; j < m; ++j) {
            Edge *e = p->edges + j;
            e->u.x[k] = number(n - 1);
            e->v.x[k] = number(n - 1);
            e->capacity.x[k] = number(budget);
            e->flow.x[k] = number(INT64_MAX);
            if (e->u.x[k] == e->v.x[k] || !e->capacity.x[k])
                fail("loop or zero capacity");
            budget -= e->capacity.x[k];
        }
    }
    /* The final packet's unused lanes are valid empty two-vertex flows. */
    for (size_t i = nflow; i < batches(nflow) * LANES; ++i) {
        Flow *p = flows + i / LANES;
        p->sink.x[i % LANES] = 1;
        p->side.x[i % LANES] = 1;
    }
    for (size_t i = 0; i < ngraph; ++i) {
        Bipartite *p = graphs + i / LANES;
        size_t k = i % LANES, l = positive(VERTICES), r = positive(VERTICES);
        if (p->n < l) {
            p->rows = extend(p->rows, p->n, l, sizeof *p->rows);
            p->n = l;
        }
        p->left_size.x[k] = l;
        p->cover_l.x[k] = number(bits(l));
        p->cover_r.x[k] = number(bits(r));
        p->hall.x[k] = number(bits(l));
        p->deficit.x[k] = number(l);
        for (size_t j = 0; j < l; ++j) {
            p->rows[j].adjacent.x[k] = number(bits(r));
            p->rows[j].matched.x[k] = number(bits(r));
        }
    }
    if (next() != EOF || ferror(stdin))
        fail("trailing input or read error");
}

/* Compare every output word, including all quantities from rejected cases.
   The highest available ISA handles the first pass. */
static void verify(const Flow *p, const Bipartite *g, size_t corrupt, unsigned required)
{
    Result ref = {0}, other = {0};
    for (size_t i = count; i-- > 0;) {
        Result *r = i == count - 1 ? &ref : &other;
        if (p)
            backends[i]->flow(p, r);
        else
            backends[i]->matching(g, r);
        if (r != &ref && memcmp(&ref, r, sizeof ref) != 0)
            fail("different result bits across backends");
    }
    for (size_t k = 0; k < LANES; ++k) {
        if (k == corrupt) {
            if (!(ref.errors.x[k] & required))
                fail("mutation escaped detection");
        } else if (ref.errors.x[k]) {
            fprintf(stderr, "%s lane %zu error bits %#" PRIx64 "\n",
                    p ? "flow" : "matching", k, ref.errors.x[k]);
            fail("invalid certificate");
        }
    }
}

static void binary32(void)
{
    if (sizeof(float) != 4 || FLT_RADIX != 2 || FLT_MANT_DIG != 24 || FLT_MAX_EXP != 128)
        fail("binary32 float required");
    const int64_t large[] = {16777216, 100000000};
    for (size_t i = 0; i < 2; ++i) {
        volatile float f = (float)large[i];
        volatile float c = f + 1.0f;
        volatile float residual = c - f;
        int64_t exact = large[i] + 1;
        if (residual != 0.0f || exact - large[i] != 1)
            fail("lost-unit witness failed");
    }
}

static size_t faults(void)
{
    Edge e[5] = {0};
    Choices rows[4] = {0};
    Flow p = {.n = 4, .m = 5, .edges = e};
    Bipartite g = {.n = 4, .rows = rows};
    const uint64_t network[5][4] = {
        {0, 1, 3, 2}, {0, 2, 1, 1}, {1, 3, 2, 2}, {2, 3, 1, 1}, {2, 1, 1, 0}
    };
    const uint64_t adj[4] = {3, 3, 2, 12}, matched[4] = {1, 2, 0, 4};
    for (size_t k = 0; k < LANES; ++k) {
        p.sink.x[k] = p.value.x[k] = p.side.x[k] = 3;
        for (size_t j = 0; j < 5; ++j) {
            e[j].u.x[k] = network[j][0];
            e[j].v.x[k] = network[j][1];
            e[j].capacity.x[k] = network[j][2];
            e[j].flow.x[k] = network[j][3];
        }
        g.left_size.x[k] = 4;
        g.cover_l.x[k] = 8;
        g.cover_r.x[k] = 3;
        g.hall.x[k] = 7;
        g.deficit.x[k] = 1;
        for (size_t j = 0; j < 4; ++j) {
            rows[j].adjacent.x[k] = adj[j];
            rows[j].matched.x[k] = matched[j];
        }
    }
    verify(&p, NULL, LANES, 0);
    verify(NULL, &g, LANES, 0);

    struct Mutation { Row *field; uint64_t value; unsigned flag; };
    const struct Mutation edits[] = {
        {&e[0].flow, UINT64_MAX, BOUNDS}, {&e[1].flow, 2, BOUNDS},
        {&e[0].flow, 1, SOURCE}, {&e[2].flow, 1, SINK},
        {&e[0].flow, 3, INTERIOR}, {&e[1].capacity, 2, FORWARD},
        {&e[4].flow, 1, BACKWARD}, {&p.value, 2, CUT_VALUE},
        {&p.side, 2, PARTITION}, {&p.side, 11, PARTITION}
    };
    const struct Mutation flips[] = {
        {&rows[0].matched, 8, NONEDGE}, {&rows[0].matched, 3, LEFT_REPEAT},
        {&rows[2].matched, 2, RIGHT_REPEAT}, {&g.cover_r, 1, UNCOVERED},
        {&g.cover_l, 9, CARDINALITY}, {&g.deficit, 0, DEFICIT},
        {&g.hall, 3, HALL}, {&rows[2].adjacent, 10, HALL}
    };
    size_t total = 0;
    for (size_t family = 0; family < 2; ++family) {
        size_t n = family ? sizeof flips / sizeof *flips : sizeof edits / sizeof *edits;
        const struct Mutation *a = family ? flips : edits;
        for (size_t j = 0; j < n; ++j) {
            for (size_t k = 0; k < LANES; ++k) {
                uint64_t *slot = a[j].field->x + k, old = *slot;
                *slot = a[j].value;
                verify(family ? NULL : &p, family ? &g : NULL, k, a[j].flag);
                *slot = old;
                ++total;
            }
        }
    }
    /* Toggle each bit in one signed flow and each legal bit in a matching
       row. The initial value 2 stays in bounds only for bits 0 and 1.
       Toggling bit 2 of the matched mask removes its sole edge. */
    for (size_t k = 0; k < LANES; ++k) {
        for (size_t bit = 0; bit < 64; ++bit) {
            uint64_t flip = UINT64_C(1) << bit;
            e[0].flow.x[k] ^= flip;
            verify(&p, NULL, k, bit < 2 ? SOURCE : BOUNDS);
            e[0].flow.x[k] ^= flip;
            ++total;
            if (bit < VERTICES) {
                rows[3].matched.x[k] ^= flip;
                verify(NULL, &g, k, bit == 2 ? CARDINALITY : LEFT_REPEAT);
                rows[3].matched.x[k] ^= flip;
                ++total;
            }
        }
    }
    return total;
}

static double measure(const Backend *backend, int matching)
{
    const size_t n = matching ? ngraph : nflow;
    const size_t repeat = 1 + 400000 / n;
    double samples[5];
    for (size_t j = 0; j < 5; ++j) {
        Result out;
        uint64_t errors = 0;
        clock_t start = clock();
        for (size_t r = 0; r < repeat; ++r) {
            for (size_t i = 0; i < batches(n); ++i) {
                if (matching)
                    backend->matching(graphs + i, &out);
                else
                    backend->flow(flows + i, &out);
                errors |= out.errors.x[0];
            }
        }
        clock_t end = clock();
        if (errors || start == (clock_t)-1 || end <= start)
            fail("invalid timing sample");
        double ns = 1e9 * (double)(end - start) / CLOCKS_PER_SEC / (double)(repeat * n);
        size_t k = j;
        while (k && ns < samples[k - 1]) {
            samples[k] = samples[k - 1];
            --k;
        }
        samples[k] = ns;
    }
    return samples[2];
}

int main(int argc, char **argv)
{
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--bench")))
        fail("usage: engine [--bench] < instances.txt");
    read_input();
    count = available(backends);
    for (size_t i = 0; i < batches(nflow); ++i)
        verify(flows + i, NULL, LANES, 0);
    for (size_t i = 0; i < batches(ngraph); ++i)
        verify(NULL, graphs + i, LANES, 0);
    binary32();
    size_t mutations = faults();
    printf("native: flows=%zu bipartite=%zu binary32=2 mutations=%zu "
           "backends=%zu dispatch=%s differing_bits=0\n",
           nflow, ngraph, mutations, count, backends[count - 1]->name);
    if (argc == 2) {
        for (int matching = 0; matching <= 1; ++matching) {
            double base = 0;
            printf("%s ns/certificate:", matching ? "bipartite" : "flow");
            for (size_t i = 0; i < count; ++i) {
                double ns = measure(backends[i], matching);
                if (!i)
                    base = ns;
                printf(" %s=%.2f (%.2fx)", backends[i]->name, ns, base / ns);
            }
            putchar('\n');
        }
    }
    return EXIT_SUCCESS;
}
