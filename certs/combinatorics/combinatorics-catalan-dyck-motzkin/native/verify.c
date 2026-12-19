#include "kernels.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t words[MASKS];
static Paths expected, result;
static Inputs table;
static Sums truth, sums;
static int64_t binom[2 * TERMS][2 * TERMS];

static void require(int ok, const char *engine, const char *test, size_t index)
{
    if (!ok) {
        fprintf(stderr, "FAIL %s %s at %zu\n", engine, test, index);
        exit(EXIT_FAILURE);
    }
}

/* Construct the input by Pascal addition. For the oracle, advance C by
   successive ratios and count Motzkin prefixes by their current height. */
static void prepare(void)
{
    for (size_t n = 0; n < 2 * TERMS; ++n) {
        binom[n][0] = 1;
        for (size_t k = 1; k <= n; ++k)
            binom[n][k] = binom[n - 1][k - 1] + binom[n - 1][k];
    }
    int64_t c = 1;
    int64_t walks[TERMS + 2] = {0, 1};  /* height h stored at h+1 */
    for (int64_t n = 0; n < TERMS; ++n) {
        table.cat[PAD + n] = binom[2*n][n] / (n + 1);
        for (int64_t k = 0; 2*k <= n; ++k)
            table.choose[k][n] = binom[n][2*k];

        require(table.cat[PAD + n] == c, "oracle", "Catalan input", n);
        int64_t numerator = (4*n + 2) * c;
        require(numerator % (n + 2) == 0, "oracle", "Catalan ratio", n);
        c = numerator / (n + 2);
        truth.segner[n] = c;
        truth.motzkin[n] = walks[1];

        int64_t next[TERMS + 2] = {0};
        for (int64_t j = 1; j <= TERMS; ++j)
            next[j] = walks[j - 1] + walks[j] + walks[j + 1];
        memcpy(walks, next, sizeof walks);
    }
    for (size_t i = 0; i < MASKS; ++i)
        words[i] = i;
}

static int64_t population(uint64_t x)
{
    int64_t count = 0;
    for (; x; x &= x - 1)
        ++count;
    return count;
}

/* Rank each prefix independently. The midpoint of an edge is below
   zero exactly when the sum of its endpoint heights is negative. */
static void reference(size_t count, unsigned length)
{
    uint64_t mask = (UINT64_C(1) << length) - 1;
    for (size_t i = 0; i < count; ++i) {
        uint64_t word = words[i] & mask;
        int64_t h = 0, low = 0, below = 0;
        for (unsigned j = 1; j <= length; ++j) {
            int64_t rank = population(word & ((UINT64_C(1) << j) - 1));
            int64_t y = 2 * rank - j;
            below += h + y < 0;
            low = y < low ? y : low;
            h = y;
        }
        expected.low[i] = low;
        expected.height[i] = h;
        expected.peaks[i] = population((word << 1) & ~word & mask);
        expected.below[i] = below;
    }
}

static int paths_match(size_t count)
{
    size_t bytes = count * sizeof(int64_t);
    return memcmp(expected.low, result.low, bytes) == 0
        && memcmp(expected.height, result.height, bytes) == 0
        && memcmp(expected.peaks, result.peaks, bytes) == 0
        && memcmp(expected.below, result.below, bytes) == 0;
}

static int sums_match(size_t count)
{
    size_t bytes = count * sizeof(int64_t);
    return memcmp(truth.segner, sums.segner, bytes) == 0
        && memcmp(truth.motzkin, sums.motzkin, bytes) == 0;
}

static void check_histograms(const Engine *e, size_t n)
{
    int64_t below[STEPS / 2 + 1] = {0}, peaks[STEPS / 2 + 1] = {0};
    size_t count = (size_t)1 << (2*n);
    for (size_t i = 0; i < count; ++i) {
        if (result.height[i] != 0)
            continue;
        require(result.below[i] % 2 == 0, e->name, "odd occupation", i);
        ++below[result.below[i] / 2];
        if (result.low[i] >= 0)
            ++peaks[result.peaks[i]];
    }
    for (size_t k = 0; k <= n; ++k) {
        require(below[k] == table.cat[PAD + n], e->name, "Chung-Feller", n);
        if (k == 0)
            require(peaks[k] == (n == 0), e->name, "empty path", n);
        else
            require(peaks[k] * (int64_t)n == binom[n][k] * binom[n][k-1],
                    e->name, "Narayana", n);
    }
}

/* Rebuild each published reflection row directly from packed prefixes.
   At the first negative odd prefix, toggle every remaining bit. */
static size_t check_reflections(unsigned length)
{
    static unsigned char seen[MASKS];
    size_t count = (size_t)1 << length;
    memset(seen, 0, count);
    size_t rows = 0;
    for (size_t word = 0; word < count; ++word) {
        if (result.height[word] != 0 || result.low[word] >= 0)
            continue;
        unsigned hit = 1;
        while (hit < length && population(word & (((size_t)1 << hit) - 1)) > hit / 2)
            hit += 2;
        require(hit < length, "reflection", "missing hit", word);
        size_t image = word ^ (count - ((size_t)1 << hit));
        require(!seen[image], "reflection", "collision", word);
        seen[image] = 1;
        char row[64], actual[64];
        int len = snprintf(row, sizeof row, "[%u,%zu,%u,%zu]\n", length/2, word, hit, image);
        require(len > 0 && (size_t)len < sizeof row, "reflection", "format", word);
        require(fread(actual, 1, (size_t)len, stdin) == (size_t)len &&
                memcmp(actual, row, (size_t)len) == 0, "reflection", "dataset", word);
        ++rows;
    }
    for (size_t i = 0; i < count; ++i)
        require(seen[i] == (result.height[i] == -2), "reflection", "coverage", i);
    return rows;
}

static void verify_paths(const Engine **engines, size_t number, int read_pairs)
{
    size_t rows = 0;
    for (unsigned length = 0; length <= STEPS; ++length) {
        size_t count = (size_t)1 << length;
        reference(count, length);
        for (size_t j = 0; j < number; ++j) {
            const Engine *e = engines[j];
            size_t bytes = count * sizeof(int64_t);
            memset(result.low, 0x5a, bytes);
            memset(result.height, 0x5a, bytes);
            memset(result.peaks, 0x5a, bytes);
            memset(result.below, 0x5a, bytes);
            e->paths(words, count, length, &result);
            require(paths_match(count), e->name, "path length", length);
            if (length % 2 == 0)
                check_histograms(e, length / 2);
        }
        if (read_pairs && length % 2 == 0)
            rows += check_reflections(length);
    }
    if (read_pairs) {
        require(getchar() == EOF && !ferror(stdin), "reflection", "trailing data", rows);
        printf("PASS packed reflections=%zu\n", rows);
    }
}

/* Check every remainder, including empty batches. An extra vector of
   sentinels catches stores past the end of a partial batch. */
static void verify_tails(const Engine *e)
{
    /* Unused high bits must have no effect, including on the last peak. */
    for (size_t i = 0; i < 23; ++i)
        words[i] = UINT64_MAX - i * UINT64_C(37027);
    for (size_t count = 0; count <= 23; ++count) {
        for (size_t i = 0; i < count + 8; ++i) {
            result.low[i] = result.height[i] = result.peaks[i] = result.below[i] = 99;
            if (i >= count)
                expected.low[i] = expected.height[i] = expected.peaks[i] = expected.below[i] = 99;
        }
        reference(count, STEPS);
        e->paths(words, count, STEPS, &result);
        require(paths_match(count + 8), e->name, "path tail", count);
    }
    for (size_t i = 0; i < 23; ++i)
        words[i] = i;
    for (size_t count = 0; count <= TERMS; ++count) {
        memset(&sums, 0, sizeof sums);
        e->sums(&table, count, &sums);
        require(sums_match(count), e->name, "sequence prefix", count);
        for (size_t i = count; i < TERMS; ++i)
            require(!sums.segner[i] && !sums.motzkin[i], e->name, "sequence tail", i);
    }
}

/* Flip every bit in every output field, one at a time. Exercise the
   same comparator as the real check, including vector and tail lanes. */
static size_t flip_bits(const Engine *e, int64_t *field, size_t count,
                        int (*match)(size_t))
{
    require(match(count), e->name, "mutation baseline", count);
    for (size_t i = 0; i < count; ++i) {
        for (unsigned bit = 0; bit < 64; ++bit) {
            int64_t change = bit == 63 ? INT64_MIN : INT64_C(1) << bit;
            field[i] ^= change;
            require(!match(count), e->name, "undetected bit", 64*i + bit);
            field[i] ^= change;
        }
    }
    return count * 64;
}

static size_t mutations(const Engine *e)
{
    const size_t count = 23;
    reference(count, STEPS);
    e->paths(words, count, STEPS, &result);
    e->sums(&table, TERMS, &sums);
    size_t killed = flip_bits(e, result.low, count, paths_match)
                  + flip_bits(e, result.height, count, paths_match)
                  + flip_bits(e, result.peaks, count, paths_match)
                  + flip_bits(e, result.below, count, paths_match)
                  + flip_bits(e, sums.segner, TERMS, sums_match)
                  + flip_bits(e, sums.motzkin, TERMS, sums_match);

    for (size_t i = 0; i < count; ++i) {
        uint64_t change = UINT64_C(1) << (i % STEPS);
        words[i] ^= change;
        e->paths(words, count, STEPS, &result);
        words[i] ^= change;
        require(!paths_match(count), e->name, "undetected step", i);
        ++killed;
    }
    for (size_t n = 0; n < TERMS; ++n) {
        ++table.choose[n/2][n];
        e->sums(&table, TERMS, &sums);
        --table.choose[n/2][n];
        require(sums.motzkin[n] != truth.motzkin[n], e->name, "binomial fault", n);
        table.cat[PAD + n] ^= 1;
        e->sums(&table, TERMS, &sums);
        table.cat[PAD + n] ^= 1;
        require(sums.segner[n] != truth.segner[n], e->name, "Catalan fault", n);
        killed += 2;
    }
    return killed;
}

enum { TRIALS = 9, REPEATS = 16384 };

static double median(double times[TRIALS])
{
    for (size_t i = 1; i < TRIALS; ++i) {
        double t = times[i];
        size_t j = i;
        while (j > 0 && times[j - 1] > t) {
            times[j] = times[j - 1];
            --j;
        }
        times[j] = t;
    }
    return times[TRIALS / 2];
}

static double elapsed(clock_t start)
{
    clock_t end = clock();
    require(start != (clock_t)-1 && end > start, "timer", "clock resolution", 0);
    return 1e9 * (double)(end - start) / CLOCKS_PER_SEC;
}

static void benchmark(const Engine **engines, size_t number)
{
    double paths[MAX_ENGINES][TRIALS], seq[MAX_ENGINES][TRIALS];
    for (size_t round = 0; round < TRIALS; ++round) {
        for (size_t pos = 0; pos < number; ++pos) {
            size_t j = (pos + round) % number;
            const Engine *e = engines[j];
            clock_t t = clock();
            e->paths(words, MASKS, STEPS, &result);
            paths[j][round] = elapsed(t) / MASKS;
            require(paths_match(MASKS), e->name, "benchmark paths", round);

            t = clock();
            for (size_t i = 0; i < REPEATS; ++i)
                e->sums(&table, TERMS, &sums);
            seq[j][round] = elapsed(t) / (TERMS * REPEATS);
            require(sums_match(TERMS), e->name, "benchmark sums", round);
        }
    }
    printf("median of %d trials, %d paths of length %d, %d batches of %d pairs\n",
           TRIALS, MASKS, STEPS, REPEATS, TERMS);
    double base_p = 0, base_s = 0;
    for (size_t j = 0; j < number; ++j) {
        double p = median(paths[j]), s = median(seq[j]);
        if (!j) {
            base_p = p;
            base_s = s;
        }
        printf("%-8s %.3f ns/path (%.2fx)  %.3f ns/pair (%.2fx)\n",
               engines[j]->name, p, base_p / p, s, base_s / s);
    }
}

int main(int argc, char **argv)
{
    int read_pairs = argc == 2 && strcmp(argv[1], "--reflection") == 0;
    int bench = argc == 2 && strcmp(argv[1], "--bench") == 0;
    if (argc > 1 && !read_pairs && !bench) {
        fputs("usage: verify [--bench | --reflection < data/reflection.jsonl]\n", stderr);
        return EXIT_FAILURE;
    }
    const Engine *engines[MAX_ENGINES];
    size_t number = available(engines);
    const Engine *selected = dispatch();
    printf("native dispatch=%s  masks=%d  sequence_pairs=%d\n",
           selected->name, 2 * MASKS - 1, TERMS);
    prepare();
    verify_paths(engines, number, read_pairs);
    for (size_t i = 0; i < number; ++i) {
        const Engine *e = engines[i];
        verify_tails(e);
        size_t killed = mutations(e);
        printf("PASS %s  differing_bits=0  mutations_rejected=%zu\n", e->name, killed);
    }
    /* Recheck the restored inputs through the default dispatch path. */
    reference(MASKS, STEPS);
    selected->paths(words, MASKS, STEPS, &result);
    selected->sums(&table, TERMS, &sums);
    require(paths_match(MASKS) && sums_match(TERMS), selected->name, "dispatch", 0);
    if (bench)
        benchmark(engines, number);
    return EXIT_SUCCESS;
}
