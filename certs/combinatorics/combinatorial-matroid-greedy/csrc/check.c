/* Independent finite rank-table and intersection witness checker.
   Record layout: k, n (each one byte), then k rank tables of 2^n bytes.
   For k > 1, a common set and k partition masks follow as little-endian
   16-bit words. A clean EOF between records terminates a nonempty stream. */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { MAX_N = 10, CAPACITY = 1 << MAX_N };

typedef struct {
    uint8_t rank[CAPACITY];
} Table;

static unsigned low_bit(unsigned x)
{
    return x & (0u - x);
}

static bool matroid(const uint8_t *rank, const uint8_t *size, unsigned full)
{
    unsigned extend[CAPACITY] = {0};
    unsigned circuit[CAPACITY] = {0};
    if (rank[0] != 0)
        return false;

    for (unsigned a = 0; a <= full; ++a) {
        if (rank[a] > size[a])
            return false;
        for (unsigned bits = a; bits; bits &= bits - 1) {
            unsigned b = a ^ low_bit(bits);
            if (rank[b] > rank[a] || rank[a] > rank[b] + 1)
                return false;
            if (circuit[b])
                circuit[a] = circuit[b];
        }
        if (rank[a] < size[a] && !circuit[a])
            circuit[a] = a;  /* Minimal dependent set. */
        if (rank[a] == size[a]) {
            for (unsigned bits = full ^ a; bits; bits &= bits - 1) {
                unsigned bit = low_bit(bits);
                if (rank[a | bit] == size[a | bit])
                    extend[a] |= bit;
            }
        }
    }

    for (unsigned a = 0; a <= full; ++a) {
        /* Recover rank in the restriction to a. In any greedy order the
           accepted set at a prefix is maximal in that prefix. Checking all
           restrictions therefore certifies every prefix of every order. */
        unsigned best = 0;
        for (unsigned b = a; ; b = (b - 1) & a) {
            if (rank[b] == size[b]) {
                if (best < size[b])
                    best = size[b];
                if (!(extend[b] & a) && size[b] != rank[a])
                    return false;
            } else if (rank[a] == size[a]) {
                return false;  /* Heredity. */
            }
            if (!b)
                break;
        }
        if (best != rank[a])
            return false;

        for (unsigned b = 0; b <= full; ++b) {
            if (rank[a] + rank[b] < rank[a | b] + rank[a & b])
                return false;
            if (rank[a] == size[a] && rank[b] == size[b] &&
                size[a] < size[b] && !(extend[a] & b))
                return false;  /* Augmentation. */
            if (a && b && a < b && circuit[a] == a && circuit[b] == b) {
                for (unsigned bits = a & b; bits; bits &= bits - 1) {
                    unsigned remaining = (a | b) ^ low_bit(bits);
                    if (!circuit[remaining])
                        return false;
                }
            }
        }
    }
    return true;
}

static bool read_mask(unsigned full, unsigned *mask)
{
    int lo = fgetc(stdin);
    int hi = fgetc(stdin);
    if (lo == EOF || hi == EOF)
        return false;
    *mask = (unsigned)lo | ((unsigned)hi << 8);
    return *mask <= full;
}

static bool common(const Table *tables, unsigned k, unsigned set, unsigned size)
{
    for (unsigned i = 0; i < k; ++i)
        if (tables[i].rank[set] != size)
            return false;
    return true;
}

static bool intersection(const Table *tables, unsigned k, const uint8_t *size,
                         unsigned full)
{
    unsigned witness;
    if (!read_mask(full, &witness) || !common(tables, k, witness, size[witness]))
        return false;
    unsigned used = 0, claimed = 0;
    for (unsigned i = 0; i < k; ++i) {
        unsigned part;
        if (!read_mask(full, &part) || (used & part))
            return false;
        used |= part;
        claimed += tables[i].rank[part];
    }
    if (used != full)
        return false;

    unsigned primal = 0, dual = MAX_N * k + 1;
    for (unsigned a = 0; a <= full; ++a) {
        if (common(tables, k, a, size[a]) && primal < size[a])
            primal = size[a];

        /* Fix the first part. For three tables enumerate every split of
           its complement, including both possibilities for an empty part. */
        unsigned rest = full ^ a;
        for (unsigned b = rest; ; b = (b - 1) & rest) {
            unsigned cost = tables[0].rank[a] + tables[1].rank[b];
            if (k == 3)
                cost += tables[2].rank[rest ^ b];
            if (dual > cost)
                dual = cost;
            if (k == 2 || !b)
                break;
        }
    }
    return primal == size[witness] && dual == claimed &&
           (k == 2 ? primal == dual : primal < dual);
}

static bool record(unsigned k)
{
    int n = fgetc(stdin);
    if (n < 0 || n > MAX_N)
        return false;
    unsigned full = (1u << n) - 1;
    uint8_t size[CAPACITY] = {0};
    for (unsigned a = 1; a <= full; ++a)
        size[a] = size[a & (a - 1)] + 1;

    Table tables[3];
    for (unsigned i = 0; i < k; ++i) {
        if (fread(tables[i].rank, 1, full + 1, stdin) != full + 1)
            return false;
        if (!matroid(tables[i].rank, size, full))
            return false;
    }
    return k == 1 || intersection(tables, k, size, full);
}

int main(void)
{
    size_t singles = 0, intersections = 0;
    int k;
    while ((k = fgetc(stdin)) != EOF) {
        if (k < 1 || k > 3 || !record((unsigned)k)) {
            fprintf(stderr, "invalid record %zu\n", singles + intersections + 1);
            return EXIT_FAILURE;
        }
        if (k == 1)
            ++singles;
        else
            ++intersections;
    }
    if (ferror(stdin) || (!singles && !intersections)) {
        fputs("empty stream or input error\n", stderr);
        return EXIT_FAILURE;
    }
    printf("tables=%zu intersections=%zu\n", singles, intersections);
    return EXIT_SUCCESS;
}
