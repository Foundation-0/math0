#include "kernels.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum {
    FAMILY_VERTICES = 7, MASKS = 1 << FAMILY_VERTICES,
    COMPLEXES = 1 << 12, BACKENDS = 3,
    TRIALS = 7, REPEATS = 4096
};
static const Backend *const good[] = { &scalar, &avx2, &avx512f };
static const Backend *const mutant[] = { &broken_scalar, &broken_avx2, &broken_avx512f };
static const char *const label[] = { "boundary-square", "matching", "V-step" };

static void require(int ok, const char *why)
{
    if (!ok) {
        fprintf(stderr, "verification failed: %s\n", why);
        exit(EXIT_FAILURE);
    }
}

typedef struct {
    Batch batch;
    uint32_t expected[CAPACITY];
    size_t n, count, rejected;
} Stream;

static Stream stream[KERNELS];
static Batch sample[KERNELS];
static unsigned killed[KERNELS][BACKENDS];

static void compare(enum Kernel k)
{
    Stream *s = &stream[k];
    size_t n = s->n;
    if (s->count == 0 && n == CAPACITY)
        sample[k] = s->batch;
    for (unsigned b = 0; b < BACKENDS; ++b) {
        uint32_t out[CAPACITY + 1];
        for (size_t i = 0; i < n; ++i)
            out[i] = ~s->expected[i];
        out[n] = 0x33aa55ccu;
        good[b]->run[k](&s->batch, out, 0, n);
        require(out[n] == 0x33aa55ccu, "write beyond output");
        for (size_t i = 0; i < n; ++i) {
            uint32_t delta = s->expected[i] ^ out[i];
            if (delta) {
                fprintf(stderr, "%s %s row %zu XOR %08" PRIx32 "\n",
                        good[b]->name, label[k], s->count + i, delta);
                exit(EXIT_FAILURE);
            }
        }
        /* Each altered routine must disagree on at least one full lane. */
        if (n >= 16 && !killed[k][b]) {
            size_t bulk = n - n % 16;
            mutant[b]->run[k](&s->batch, out, 0, bulk);
            if (memcmp(out, s->expected, bulk * sizeof *out) != 0)
                killed[k][b] = 1;
        }
    }
    s->count += n;
    s->n = 0;
}

static void emit(enum Kernel k, const uint32_t row[COLUMNS], uint32_t oracle)
{
    Stream *s = &stream[k];
    for (unsigned j = 0; j < COLUMNS; ++j)
        s->batch.column[j][s->n] = row[j];
    s->expected[s->n++] = oracle;
    s->rejected += k == SQUARE ? oracle != 0 : oracle == 0;
    if (s->n == CAPACITY)
        compare(k);
}

/* Rows and expected words regenerated from the verified certificates. */
#include "named.h"

/* The dense oracle builds columns by deleting vertices in order. */
static unsigned size[MASKS];
static int d[MASKS][MASKS];

static void orient(void)
{
    for (unsigned b = 1; b < MASKS; ++b) {
        for (unsigned v = 1; v < MASKS; v *= 2) {
            if (b & v) {
                if (b != v)
                    d[b - v][b] = size[b] % 2 ? -1 : 1;
                ++size[b];
            }
        }
    }
}

/* Independently encode an incidence from the parity of the number
 * of vertices below the omitted bit. */
static int sign_of(unsigned a, unsigned b)
{
    if ((a & b) != a || size[a] + 1 != size[b])
        return 0;
    unsigned lower_bits = (b - a) - 1;
    return size[a & lower_bits] % 2 ? -1 : 1;
}

static void composition(const unsigned present[MASKS], unsigned b)
{
    for (unsigned a = 1; a < MASKS; ++a) {
        if (!present[a] || size[a] + 2 != size[b])
            continue;
        int dense = 0, last = 0;
        for (unsigned m = 1; m < MASKS; ++m) {
            if (!present[m])
                continue;
            int term = d[a][m] * d[m][b];
            dense += term;
            if (term)
                last = term;
        }
        require(dense == 0, "dense boundary product");

        uint32_t row[COLUMNS] = {0};
        unsigned j = 0;
        for (unsigned v = 1; v < MASKS; v *= 2) {
            if (!(b & v))
                continue;
            unsigned m = b ^ v;
            require(present[m] && j < TERMS, "missing facet");
            row[j] = (uint32_t)sign_of(a, m);
            row[j + TERMS] = (uint32_t)sign_of(m, b);
            require(row[j] == (uint32_t)d[a][m] &&
                    row[j + TERMS] == (uint32_t)d[m][b], "incidence encoding");
            ++j;
        }
        emit(SQUARE, row, 0);
        /* Flip one incidence to turn a cancelling pair into +/-2. */
        for (unsigned t = 0; t < j; ++t) {
            if (row[t]) {
                row[t] = 0u - row[t];
                /* Deleting the least differing bit first gives the
                 * last contributing facet in increasing mask order. */
                require(last != 0, "missing middle face");
                emit(SQUARE, row, (uint32_t)(-2 * last));
                break;
            }
        }
    }
}

static void stars(const unsigned present[MASKS], const unsigned mate[MASKS],
                  unsigned root)
{
    for (unsigned x = 1; x < MASKS; ++x) {
        if (!present[x])
            continue;
        uint32_t row[COLUMNS] = {0};
        unsigned count = 0;
        for (unsigned b = 1; b < MASKS; ++b) {
            if (present[b] && x != b && (mate[b] == x || mate[x] == b))
                ++count;
        }
        require(count <= 1, "overlapping pairs");
        for (unsigned j = 0; j < FAMILY_VERTICES; ++j) {
            unsigned y = x ^ (1u << j);
            row[j] = (y && mate[x] == y);
        }
        emit(STAR, row, UINT32_MAX);
        if (count == 1) {
            /* Try every second incident pair, including a duplicate. */
            for (unsigned j = 0; j < FAMILY_VERTICES; ++j) {
                if (present[x ^ (1u << j)]) {
                    ++row[j];
                    emit(STAR, row, 0);
                    --row[j];
                }
            }
        }
        unsigned partner = x ^ root;
        require(mate[x] == (present[partner] ? partner : 0), "wrong cone pair");
    }
}

static void steps(const unsigned present[MASKS], const unsigned mate[MASKS], unsigned b)
{
    /* Try every ordered pair of facets, including returns and
     * unpaired first legs, plus a non-incident last leg. */
    for (unsigned x = 1; x < MASKS; ++x) {
        if (!d[x][b])
            continue;
        for (unsigned y = 1; y < MASKS; ++y) {
            if (!d[y][b])
                continue;
            uint32_t row[COLUMNS] = { x, b, y, mate[x], present[b] };
            int ok = present[b] && mate[b] == x && x != y;
            emit(STEP, row, ok ? UINT32_MAX : 0);
        }
        uint32_t outside[COLUMNS] = { x, b, MASKS - 1 - b, mate[x], present[b] };
        emit(STEP, outside, 0);
    }
}

static void complex_case(unsigned mask)
{
    unsigned root = 1u << (mask % FAMILY_VERTICES);
    unsigned present[MASKS] = {0}, mate[MASKS] = {0};
    unsigned common = MASKS - 1, index = 0;
    for (unsigned b = 1; b < MASKS; ++b) {
        if (size[b] <= 3)
            present[b] = 1;
        if (size[b] == 4 && (b & root)) {
            if (index < 8 || ((mask >> (index - 8)) & 1u)) {
                present[b] = 1;
                common &= b;
            }
            ++index;
        }
        if (present[b] && (b & root) && b != root) {
            unsigned x = b - root;
            require(present[x] && d[x][b] && !mate[x] && !mate[b], "invalid cone pair");
            mate[x] = b;
            mate[b] = x;
        }
    }
    /* The intersection of all tetrahedra recovers the root. The
     * ordered list of the other twelve choices then recovers mask.
     * Upward moves add the root. No downward move can remove it. */
    require(index == 20 && common == root, "tetrahedral family");
    stars(present, mate, root);
    for (unsigned b = 1; b < MASKS; ++b) {
        if (!present[b])
            continue;
        if (size[b] >= 3)
            composition(present, b);
        if (size[b] >= 2)
            steps(present, mate, b);
    }
}

static void controls(void)
{
    /* Exercise all remainders, including inputs too short for SIMD. */
    static const uint32_t path[][COLUMNS] = {
        { 1, 3, 2, 3, 1 },  /* valid */
        { 1, 3, 2, 3, 0 },  /* absent upper */
        { 1, 3, 2, 5, 1 },  /* wrong mate */
        { 1, 3, 1, 3, 1 },  /* backtracking */
        { 0, 1, 2, 1, 1 },  /* empty face */
        { 1, 7, 3, 7, 1 },  /* non-cover */
        { 7, 3, 2, 3, 1 },  /* reversed first incidence */
        { 1, 3, 7, 3, 1 },  /* reversed second incidence */
        { 3, 3, 2, 3, 1 },  /* missing first move */
        { 1, 3, 3, 3, 1 }   /* missing second move */
    };
    for (unsigned n = 0; n <= 33; ++n) {
        for (unsigned i = 0; i < n; ++i) {
            unsigned j = (i + n) % (sizeof path / sizeof path[0]);
            emit(STEP, path[j], j == 0 ? UINT32_MAX : 0);
            uint32_t star[COLUMNS] = {0};
            star[i % VERTICES] = (i + n) % 3;
            emit(STAR, star, (i + n) % 3 <= 1 ? UINT32_MAX : 0);
            uint32_t square[COLUMNS] = {0};
            square[i % TERMS] = (uint32_t)((int)(i % 3) - 1);
            square[i % TERMS + TERMS] = UINT32_MAX;
            emit(SQUARE, square, (uint32_t)(1 - (int)(i % 3)));
        }
        for (enum Kernel k = 0; k < KERNELS; ++k)
            compare(k);
    }
}

static void verify(void)
{
    orient();
    for (unsigned m = 0; m < COMPLEXES; ++m)
        complex_case(m);
    printf("%d complexes, %d acyclic matchings\n", COMPLEXES, COMPLEXES);
    size_t before[KERNELS];
    for (enum Kernel k = 0; k < KERNELS; ++k) {
        compare(k);
        require(stream[k].count >= CAPACITY && stream[k].rejected > 0, "missing test cases");
        before[k] = stream[k].count;
    }

    named_fields();
    size_t named = 0;
    for (enum Kernel k = 0; k < KERNELS; ++k) {
        compare(k);
        require(stream[k].count > before[k], "missing certificate rows");
        named += stream[k].count - before[k];
    }
    printf("%zu additional rows from exact certificates\n", named);
    controls();
    unsigned total = 0;
    for (enum Kernel k = 0; k < KERNELS; ++k) {
        printf("  %-16s %zu rows (%zu negative)\n", label[k], stream[k].count, stream[k].rejected);
        for (unsigned b = 0; b < BACKENDS; ++b) {
            if (!killed[k][b]) {
                fprintf(stderr, "surviving mutation in %s %s\n", good[b]->name, label[k]);
                exit(EXIT_FAILURE);
            }
            ++total;
        }
    }
    puts("reference / scalar / AVX2 / AVX-512F: 0 differing bits");
    printf("native code mutations killed: %u/%d (100%%)\n", total, KERNELS * BACKENDS);
}

static volatile uint32_t sink;

static clock_t timed(enum Kernel k, unsigned b)
{
    uint32_t out[CAPACITY];
    clock_t start = clock();
    for (unsigned i = 0; i < REPEATS; ++i)
        good[b]->run[k](&sample[k], out, 0, CAPACITY);
    clock_t end = clock();
    require(start != (clock_t)-1 && end != (clock_t)-1 && end > start, "CPU clock");
    for (unsigned i = 0; i < CAPACITY; ++i)
        sink ^= out[i];
    return end - start;
}

static clock_t median(clock_t values[TRIALS])
{
    for (unsigned i = 1; i < TRIALS; ++i) {
        clock_t x = values[i];
        unsigned j = i;
        while (j && values[j - 1] > x) {
            values[j] = values[j - 1];
            --j;
        }
        values[j] = x;
    }
    return values[TRIALS / 2];
}

static void benchmark(void)
{
    printf("CPU-time medians, %d trials of %d x %d rows, %ld ticks/s\n",
           TRIALS, REPEATS, CAPACITY, (long)CLOCKS_PER_SEC);
    for (enum Kernel k = 0; k < KERNELS; ++k) {
        clock_t readings[BACKENDS][TRIALS];
        for (unsigned trial = 0; trial < TRIALS; ++trial)
            for (unsigned j = 0; j < BACKENDS; ++j) {
                unsigned b = (j + trial) % BACKENDS;
                readings[b][trial] = timed(k, b);
            }
        printf("  %-16s", label[k]);
        uint64_t base = 0;
        for (unsigned b = 0; b < BACKENDS; ++b) {
            uint64_t ticks = (uint64_t)median(readings[b]);
            if (b == 0)
                base = ticks;
            uint64_t ratio = (base * 100 + ticks / 2) / ticks;
            printf("  %s %" PRIu64 " (%" PRIu64 ".%02" PRIu64 "x)",
                   good[b]->name, ticks, ratio / 100, ratio % 100);
        }
        putchar('\n');
    }
}

int main(int argc, char **argv)
{
    int bench = argc == 2 && strcmp(argv[1], "--bench") == 0;
    require(argc == 1 || bench, "expected no arguments or --bench");
    require(__builtin_cpu_supports("avx2") && __builtin_cpu_supports("avx512f"),
            "AVX2 and AVX-512F support required for all three paths");
    verify();
    if (bench)
        benchmark();
    return EXIT_SUCCESS;
}
