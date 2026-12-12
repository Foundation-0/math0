/* One weight of Hoffman coordinates modulo several independent primes.
   In increasing summation order each part k is 1 followed by k-1 zeros. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { LIMIT = 12, WORDS = 1 << LIMIT, COLS = WORDS / 4 };
static const uint32_t primes[] = {2147483647, 1000000007, 1000000009, 998244353, 1004535809};
static unsigned first, cols, unknowns, column[WORDS], basis[COLS];
static int count[WORDS];
static uint32_t rows[COLS][COLS], p;

static unsigned dual(unsigned x) {
    unsigned y = 0;
    for (; x; x >>= 1)
        y = (y << 1) | (1 - (x & 1));
    return y;
}

/* Length of the last part of a nonempty index. */
static unsigned last(unsigned x) {
    unsigned n = 1;
    while (!(x & 1)) {
        ++n;
        x >>= 1;
    }
    return n;
}

static int hoffman(unsigned x) {
    while (x) {
        unsigned k = last(x);
        if (k != 2 && k != 3)
            return 0;
        x >>= k;
    }
    return 1;
}

static void columns(unsigned w) {
    first = 1u << (w - 1);
    /* Identify dual words and put the prescribed free columns last. */
    for (unsigned x = first; x < 2 * first; x += 2) {
        unsigned y = dual(x);
        if (x <= y && !hoffman(x) && !hoffman(y))
            column[x] = column[y] = cols++;
    }
    unknowns = cols;
    for (unsigned x = first; x < 2 * first; x += 2) {
        if (hoffman(x)) {
            basis[cols - unknowns] = x;
            column[x] = column[dual(x)] = cols++;
        }
    }
}

/* Interleave bits for the shuffle and entire parts for the stuffle.
   Only the latter admits a diagonal, combining two parts by addition. */
static void products(unsigned x, unsigned y, unsigned suffix, unsigned bits, int stuffle) {
    if (!x || !y) {
        count[((x | y) << bits) | suffix] += stuffle ? -1 : 1;
        return;
    }
    unsigned a = stuffle ? last(x) : 1;
    unsigned b = stuffle ? last(y) : 1;
    products(x >> a, y, suffix | ((x & ((1u << a) - 1)) << bits), bits + a, stuffle);
    products(x, y >> b, suffix | ((y & ((1u << b) - 1)) << bits), bits + b, stuffle);
    if (stuffle)
        products(x >> a, y >> b, suffix | (1u << (bits + a + b - 1)), bits + a + b, 1);
}

static uint32_t inverse(uint64_t a) {
    uint64_t r = 1;
    for (unsigned n = p - 2; n; n >>= 1) {
        if (n & 1)
            r = r * a % p;
        a = a * a % p;
    }
    return (uint32_t)r;
}

static int insert(unsigned x, unsigned y) {
    uint32_t v[COLS] = {0};
    memset(count, 0, sizeof count);
    products(x, y, 0, 0, 0);
    products(x, y, 0, 0, 1);
    for (unsigned z = first; z < 2 * first; z += 2) {
        /* Even for x = (1), the single divergent term cancels. */
        if (count[z + 1])
            return -1;
        unsigned j = column[z];
        v[j] = ((int64_t)v[j] + p + count[z]) % p;
    }
    for (unsigned i = 0; i < unknowns; ++i) {
        if (!v[i])
            continue;
        if (!rows[i][i]) {
            uint64_t scale = inverse(v[i]);
            for (unsigned j = i; j < cols; ++j)
                rows[i][j] = scale * v[j] % p;
            return 1;
        }
        uint64_t factor = p - v[i];
        for (unsigned j = i + 1; j < cols; ++j)
            v[j] = (v[j] + factor * rows[i][j]) % p;
    }
    for (unsigned j = unknowns; j < cols; ++j)
        if (v[j])
            return -1;
    return 0;
}

static int solve(unsigned w) {
    unsigned rank = 0;
    memset(rows, 0, sizeof rows);
    for (unsigned k = 1; k <= w / 2 && rank < unknowns; ++k) {
        unsigned a = 1u << (k - 1), b = 1u << (w - k - 1);
        for (unsigned x = a; x < 2 * a && rank < unknowns; x += 2) {
            for (unsigned y = b; y < 2 * b && rank < unknowns; y += 2) {
                if (x > y)
                    continue;
                int gain = insert(x, y);
                if (gain < 0)
                    return 0;
                rank += gain;
            }
        }
    }
    if (rank != unknowns) {
        fprintf(stderr, "weight %u: rank %u, expected %u\n", w, rank, unknowns);
        return 0;
    }
    /* A U + B H = 0. Replace B with -A^{-1} B by back substitution. */
    for (unsigned i = unknowns; i-- > 0;) {
        for (unsigned j = unknowns; j < cols; ++j) {
            uint64_t t = rows[i][j];
            for (unsigned k = i + 1; k < unknowns; ++k)
                t = (t + (uint64_t)rows[i][k] * rows[k][j]) % p;
            rows[i][j] = t ? p - t : 0;
        }
    }
    for (unsigned i = unknowns; i < cols; ++i)
        rows[i][i] = 1;
    return 1;
}

int main(int argc, char **argv) {
    char *end = NULL;
    long w = argc == 2 ? strtol(argv[1], &end, 10) : 0;
    if (w < 2 || w > LIMIT || *end) {
        fprintf(stderr, "usage: hoffman WEIGHT (2..%d)\n", LIMIT);
        return 2;
    }
    columns((unsigned)w);
    for (unsigned i = 0; i < sizeof primes / sizeof primes[0]; ++i) {
        p = primes[i];
        if (!solve((unsigned)w))
            return 1;
        printf("%" PRIu32, p);
        for (unsigned j = 0; j < cols - unknowns; ++j)
            printf(" %u", basis[j]);
        putchar('\n');
        for (unsigned x = first; x < 2 * first; x += 2) {
            printf("%u", x);
            for (unsigned j = unknowns; j < cols; ++j)
                printf(" %" PRIu32, rows[column[x]][j]);
            putchar('\n');
        }
    }
    return 0;
}
