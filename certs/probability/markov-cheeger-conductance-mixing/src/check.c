#include "walk.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* The on-disk format is little-endian, as are both target instruction sets. */
typedef struct {
    Graph graph;
    size_t size;
    int32_t *masks, *expected, *out;
} Table;

static Table tables[GRAPHS];
static size_t rows;
static uint32_t rounding[DRIFT_WORDS];

static void *allocate(size_t words)
{
    void *p = calloc(words, sizeof(int32_t));
    if (!p) {
        fputs("allocation failed\n", stderr);
        exit(2);
    }
    return p;
}

static int load(FILE *file)
{
    char magic[8];
    if (fread(magic, 1, 8, file) != 8 || memcmp(magic, "MCWALK01", 8))
        return 0;

    for (int i = 0; i < GRAPHS; ++i) {
        Table *t = &tables[i];
        t->graph = graph_at(i);
        if (t->graph.low <= 0 || t->graph.low > t->graph.high)
            return 0;
        t->size = (1u << t->graph.n) - 2;
        uint32_t header[3];
        if (fread(header, sizeof *header, 3, file) != 3 ||
            header[0] != (uint32_t)i || header[1] != (uint32_t)t->graph.n ||
            header[2] != t->size)
            return 0;
        size_t words = FIELDS * t->size;
        t->masks = allocate(t->size);
        t->expected = allocate(words);
        t->out = allocate(words);
        if (fread(t->out, sizeof *t->out, words, file) != words)
            return 0;
        /* Transpose the reference once, outside every timed region. */
        for (size_t k = 0; k < t->size; ++k) {
            t->masks[k] = (int32_t)(k + 1);
            for (size_t j = 0; j < FIELDS; ++j)
                t->expected[j*t->size + k] = t->out[k*FIELDS + j];
        }
        rows += t->size;
    }
    if (fread(rounding, sizeof *rounding, DRIFT_WORDS, file) != DRIFT_WORDS)
        return 0;
    return fgetc(file) == EOF && !ferror(file);
}

static int agrees(const Table *t, const Method *method, int report)
{
    size_t words = FIELDS * t->size;
    if (memcmp(t->expected, t->out, words * sizeof *t->out) == 0)
        return 1;
    if (report) {
        size_t i = 0;
        while (i < words && t->out[i] == t->expected[i])
            ++i;
        fprintf(stderr, "%s mismatch: graph %td, mask %zu, column %zu\n",
                method->name, t - tables, i % t->size + 1, i / t->size);
    }
    return 0;
}

/* Exercise short and long remainders on permuted inputs. Shift the pointers
   one word and end the last lane exactly at the allocation boundary. */
static int tail(const Table *t, const Method *method, size_t n)
{
    int32_t *x = allocate(n + 1), *y = allocate(n * FIELDS + 1);
    const int32_t guard = 0x2468ace;
    y[0] = guard;
    for (size_t i = 0; i < n; ++i)
        x[i+1] = t->masks[(73*i + 17) % t->size];
    for (size_t i = 1; i <= n * FIELDS; ++i)
        y[i] = INT32_MIN;
    method->run(&t->graph, x + 1, n, y + 1);
    int ok = y[0] == guard;
    for (size_t i = 0; i < n; ++i) {
        size_t k = (73*i + 17) % t->size;
        for (size_t j = 0; j < FIELDS; ++j)
            if (y[1 + j*n + i] != t->expected[j*t->size + k])
                ok = 0;
    }
    free(x);
    free(y);
    if (!ok)
        fprintf(stderr, "%s tail failed at length %zu\n", method->name, n);
    return ok;
}

static int verify(void)
{
    float words[DRIFT_WORDS];
    drift(words);
    if (memcmp(words, rounding, sizeof words)) {
        fputs("binary32 mismatch\n", stderr);
        return 0;
    }
    printf("binary32: all %d words agree\n", DRIFT_WORDS);
    const size_t starts[] = {0, 16, 32, 63, 255, 1021};
    for (int e = 0; e < ENGINES; ++e) {
        const Method *m = &methods[e];
        if (!supported(m->engine)) {
            printf("%s unavailable\n", m->name);
            continue;
        }
        uint64_t tested = rows;
        size_t eligible = 0;
        for (int i = 0; i < GRAPHS; ++i) {
            Table *t = &tables[i];
            size_t n = t->size;
            memset(t->out, 0xa5, FIELDS*n*sizeof *t->out);
            m->run(&t->graph, t->masks, n, t->out);
            if (!agrees(t, m, 1))
                return 0;
            int attained = 0;
            for (size_t k = 0; k < n; ++k) {
                int spread = t->out[2*n+k], margin = t->out[3*n+k];
                if (2*t->out[k] <= t->graph.total) {
                    if (margin < 0 || (!margin && t->out[8*n+k] < 0))
                        return 0;
                    attained |= margin == 0;
                    ++eligible;
                }
                if (t->out[9*n+k] < 0 || t->out[4*n+k] > 2*spread || t->out[5*n+k] > 4*spread ||
                    t->out[6*n+k] <= 0 || t->out[7*n+k] <= 0)
                    return 0;
            }
            if (!attained)
                return 0;
            for (size_t a = 0; a < sizeof starts / sizeof *starts; ++a)
                for (size_t length = starts[a]; length < starts[a] + 16; ++length) {
                    if (!tail(t, m, length))
                        return 0;
                    tested += length;
                }
        }
        printf("%s: %zu rows, %zu admissible, %" PRIu64
               " bits including tails, 0 differing bits\n",
               m->name, rows, eligible, tested * FIELDS * 32);
    }
    return 1;
}

#ifdef MUTATION_TEST
extern const Method mutants[];
extern const size_t mutant_count, drift_count;
extern Drift *const drift_faults[];

static int inject(void)
{
    size_t killed = 0, skipped = 0;
    for (size_t e = 0; e < mutant_count; ++e) {
        const Method *m = &mutants[e];
        if (!supported(m->engine)) {
            ++skipped;
            continue;
        }
        int differs = 0;
        for (int i = 0; i < GRAPHS && !differs; ++i) {
            Table *t = &tables[i];
            memset(t->out, 0xa5, t->size * FIELDS * sizeof *t->out);
            m->run(&t->graph, t->masks, t->size, t->out);
            differs = !agrees(t, m, 0);
        }
        if (!differs) {
            fprintf(stderr, "survived: %s\n", m->name);
            return 0;
        }
        ++killed;
    }
    for (size_t i = 0; i < drift_count; ++i) {
        float words[DRIFT_WORDS] = {0};
        drift_faults[i](words);
        if (!memcmp(words, rounding, sizeof words)) {
            fprintf(stderr, "drift mutant %zu survived\n", i);
            return 0;
        }
        ++killed;
    }
    printf("Native source mutations killed: %zu/%zu (%zu unsupported)\n",
           killed, mutant_count + drift_count - skipped, skipped);
    return killed > 0;
}
#else
enum { TRIALS = 7, PASSES = 8 };

static int benchmark(void)
{
    double times[ENGINES][TRIALS] = {{0}};
    /* Rotate the first implementation. No parsing or comparison on the clock. */
    for (int r = 0; r < TRIALS; ++r) {
        for (int offset = 0; offset < ENGINES; ++offset) {
            int e = (r + offset) % ENGINES;
            const Method *m = &methods[e];
            if (!supported(m->engine))
                continue;
            clock_t start = clock();
            for (int pass = 0; pass < PASSES; ++pass)
                for (int i = 0; i < GRAPHS; ++i) {
                    Table *t = &tables[i];
                    m->run(&t->graph, t->masks, t->size, t->out);
                }
            clock_t end = clock();
            if (start == (clock_t)-1 || end <= start)
                return 0;
            double elapsed = (double)(end - start) / CLOCKS_PER_SEC;
            for (int i = 0; i < GRAPHS; ++i)
                if (!agrees(&tables[i], m, 1))
                    return 0;

            int j = r;
            while (j && times[e][j-1] > elapsed) {
                times[e][j] = times[e][j-1];
                --j;
            }
            times[e][j] = elapsed;
        }
    }
    for (int e = 0; e < ENGINES; ++e) {
        if (!supported(methods[e].engine))
            continue;
        const double median = times[e][TRIALS / 2];
        printf("%-8s %d CPU trials, median %.6f s, %.3f ns/row, %.3fx\n",
               methods[e].name, TRIALS, median, median * 1e9 / (rows * PASSES),
               times[SCALAR][TRIALS / 2] / median);
    }
    return 1;
}
#endif

int main(int argc, char **argv)
{
    int bench = argc == 3 && !strcmp(argv[2], "--bench");
    if (argc != 2 && !bench)
        return 2;
    FILE *file = fopen(argv[1], "rb");
    if (!file)
        return 2;
    int ok = load(file);
    if (fclose(file))
        ok = 0;
    if (!ok)
        fputs("invalid table\n", stderr);
    if (ok)
        ok = verify();
#ifdef MUTATION_TEST
    if (ok)
        ok = inject();
#else
    if (ok && bench)
        ok = benchmark();
#endif
    for (int i = 0; i < GRAPHS; ++i) {
        free(tables[i].masks);
        free(tables[i].expected);
        free(tables[i].out);
    }
    return ok ? 0 : 1;
}
