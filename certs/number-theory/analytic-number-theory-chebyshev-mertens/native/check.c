#include "kernels.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

const int bases[BASES] = {2, 3, 5, 7, 11, 13, 17, 31, 97, 257};
static const struct engine *const engines[] = {&scalar, &avx2, &avx512f};
enum { ENGINES = sizeof engines / sizeof engines[0], TRIALS = 7 };
static struct tables tables;
static struct output expected, baseline, candidate;

static void fail(const char *message)
{
    fprintf(stderr, "%s\n", message);
    exit(EXIT_FAILURE);
}

static void read_oracle(const char *path)
{
    FILE *file = fopen(path, "rb");
    if (!file)
        fail("Cannot open the oracle file");
    /* Every x86 target here reads little-endian 32-bit words. */
    for (int n = 1; n <= LIMIT; ++n) {
        int32_t row[FIELDS];
        if (fread(row, sizeof row, 1, file) != 1)
            fail("Truncated oracle file");
        for (int f = 0; f < FIELDS; ++f)
            expected.column[f][n] = row[f];
    }
    int trailing = fgetc(file);
    int error = ferror(file);
    if (fclose(file) != 0 || trailing != EOF || error)
        fail("Oracle read error or trailing data");
}

static void prepare_tables(void)
{
    static int used[LIMIT + 1];
    tables.least[1] = tables.greatest[1] = 1;
    for (int p = 2; p <= LIMIT; ++p) {
        if (tables.least[p])
            continue;
        for (int n = p; n <= LIMIT; n += p) {
            if (!tables.least[n])
                tables.least[n] = p;
            tables.greatest[n] = p;
        }
        /* Only prime powers can contribute a non-unit factor. */
        for (int d = p; ; d *= p) {
            for (int n = d; n <= LIMIT; n += d) {
                if (used[n] >= MAX_POWERS)
                    fail("Prime-power table overflow");
                tables.power[used[n]++][n] = d;
            }
            if (d > LIMIT / p)
                break;
        }
    }
}

static void run(const struct engine *engine, struct output *out, int limit, int family)
{
    if (family == FAMILIES) {
        for (int f = 0; f < FAMILIES; ++f)
            engine->run[f](&tables, out, limit, CORRECT);
    } else {
        engine->run[family](&tables, out, limit, CORRECT);
    }
}

static void compare(const char *name, const struct output *got,
                    const struct output *ref, int limit)
{
    uint64_t bits = 0;
    for (int f = 0; f < FIELDS; ++f) {
        for (int n = 1; n <= limit; ++n) {
            uint32_t diff = (uint32_t)got->column[f][n] ^ (uint32_t)ref->column[f][n];
            if (diff && !bits)
                fprintf(stderr, "%s field %d n=%d got %" PRId32 ", expected %" PRId32 "\n",
                        name, f, n, got->column[f][n], ref->column[f][n]);
            for (; diff; diff &= diff - 1)
                ++bits;
        }
    }
    if (bits != 0) {
        fprintf(stderr, "%s differing bits=%" PRIu64 "\n", name, bits);
        exit(EXIT_FAILURE);
    }
}

static void check_prefixes(const struct engine *engine)
{
    const int ends[] = {1, 7, 8, 9, 15, 16, 17, LIMIT - 5};
    for (size_t k = 0; k < sizeof ends / sizeof ends[0]; ++k) {
        int end = ends[k];
        memset(&candidate, 0xff, sizeof candidate);
        run(engine, &candidate, end, FAMILIES);
        compare(engine->name, &candidate, &expected, end);
        for (int f = 0; f < FIELDS; ++f) {
            if (candidate.column[f][0] != (f == FACTOR ? 1 : -1))
                fail("Unexpected write before the first element");
            for (int n = end + 1; n <= LIMIT; ++n)
                if (candidate.column[f][n] != -1)
                    fail("Unexpected write after the final element");
        }
    }
}

static void check_mutations(const struct engine *engine)
{
    /* Require exactly the predicted set of columns to change. An unrelated
       failure, a missing field or a process crash cannot count as a kill. */
    unsigned factorials = 0, odd_carries = 0;
    for (int b = 0; b < BASES; ++b) {
        factorials |= 1u << (2 * b);
        if (bases[b] != 2)
            odd_carries |= 1u << (2 * b + 1);
    }
    const struct {
        enum family family;
        enum fault fault;
        unsigned changed;
    } cases[] = {
        {DIGITS, INCLUDE_ZEROTH_POWER, factorials},
        {DIGITS, DISCARD_CARRY, odd_carries},
        {MANGOLDT, ONLY_PRIMES, (1u << FACTOR) | (1u << PRODUCT)},
        {MANGOLDT, OMIT_FIRST_DIVISOR, 1u << PRODUCT},
        {RACE, COUNT_UNIT, 1u << CLASS_1},
        {RACE, SWAP_RESIDUES, (1u << CLASS_1) | (1u << CLASS_3)}
    };
    size_t total = sizeof cases / sizeof cases[0];
    for (size_t i = 0; i < total; ++i) {
        candidate = baseline;
        engine->run[cases[i].family](&tables, &candidate, LIMIT, cases[i].fault);
        unsigned changed = 0;
        for (int f = 0; f < FIELDS; ++f) {
            if (memcmp(candidate.column[f] + 1, expected.column[f] + 1,
                       LIMIT * sizeof(int32_t)) != 0)
                changed |= 1u << f;
        }
        if (changed != cases[i].changed) {
            fprintf(stderr, "%s fault %d changed mask %x, expected %x\n",
                    engine->name, cases[i].fault, changed, cases[i].changed);
            fail("Mutation escaped or affected unexpected columns");
        }
    }
    printf("%s killed %zu/%zu native mutations\n", engine->name, total, total);
}

static void verify(void)
{
    for (int e = 0; e < ENGINES; ++e) {
        const struct engine *engine = engines[e];
        memset(&candidate, 0xff, sizeof candidate);
        run(engine, &candidate, LIMIT, FAMILIES);
        compare(engine->name, &candidate, &expected, LIMIT);
        if (e == 0)
            baseline = candidate;
        else
            compare(engine->name, &candidate, &baseline, LIMIT);
        check_prefixes(engine);
        printf("%s n=1..%d words=%d differing bits=0, prefix guards passed\n",
               engine->name, LIMIT, LIMIT * FIELDS);
        check_mutations(engine);
    }
}

static uint64_t measure(const struct engine *engine, int family, int repeats)
{
    clock_t start = clock();
    for (int r = 0; r < repeats; ++r)
        run(engine, &candidate, LIMIT, family);
    clock_t stop = clock();
    if (start == (clock_t)-1 || stop <= start)
        fail("Insufficient process clock resolution");
    compare(engine->name, &candidate, &expected, LIMIT);
    uint64_t ticks = (uint64_t)(stop - start);
    uint64_t divisor = (uint64_t)repeats * CLOCKS_PER_SEC;
    return (ticks * UINT64_C(1000000000) + divisor / 2) / divisor;
}

static uint64_t median(uint64_t values[TRIALS])
{
    for (int i = 1; i < TRIALS; ++i) {
        uint64_t x = values[i];
        int j = i;
        while (j > 0 && values[j - 1] > x) {
            values[j] = values[j - 1];
            --j;
        }
        values[j] = x;
    }
    return values[TRIALS / 2];
}

static void benchmark(void)
{
    const char *names[] = {"Legendre+Kummer", "Mangoldt", "mod-4", "combined"};
    const int repeats[] = {3, 8, 32, 3};
    puts("Process CPU time, 7-trial medians in ns per sweep, relative to scalar");
    for (int e = 0; e < ENGINES; ++e) {
        run(engines[e], &candidate, LIMIT, FAMILIES);
        compare(engines[e]->name, &candidate, &expected, LIMIT);
    }
    for (int f = 0; f <= FAMILIES; ++f) {
        uint64_t samples[ENGINES][TRIALS];
        for (int t = 0; t < TRIALS; ++t) {
            for (int j = 0; j < ENGINES; ++j) {
                int e = (j + t) % ENGINES;
                samples[e][t] = measure(engines[e], f, repeats[f]);
            }
        }
        uint64_t reference = median(samples[0]);
        printf("%-16s", names[f]);
        for (int e = 0; e < ENGINES; ++e) {
            uint64_t ns = median(samples[e]);
            if (ns == 0)
                fail("Zero benchmark median");
            uint64_t gain = (1000 * reference + ns / 2) / ns;
            printf(" %s=%" PRIu64 " (%" PRIu64 ".%03" PRIu64 "x)",
                   engines[e]->name, ns, gain / 1000, gain % 1000);
        }
        putchar('\n');
    }
}

int main(int argc, char **argv)
{
    if (argc != 3)
        fail("Expected verify or benchmark followed by the oracle file");
    if (!__builtin_cpu_supports("avx2") || !__builtin_cpu_supports("avx512f"))
        fail("AVX2 and AVX-512F support is required to check all three paths");
    read_oracle(argv[2]);
    prepare_tables();
    if (strcmp(argv[1], "verify") == 0)
        verify();
    else if (strcmp(argv[1], "benchmark") == 0)
        benchmark();
    else
        fail("Unknown mode");
    return EXIT_SUCCESS;
}
