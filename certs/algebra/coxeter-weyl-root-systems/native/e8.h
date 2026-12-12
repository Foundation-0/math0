#ifndef E8_H
#define E8_H

#include <stdbool.h>
#include <stdint.h>

enum { D = 8, N = 240, H = 30, SLOTS = 4096, RADIX = 13, STRIDE = 256 };
typedef int64_t row[N];

struct lattice {
    row x[D], key, id;
    int64_t simple[D][D];
    int64_t table[SLOTS];
};

struct result {
    row dot[N], product[N], image[N], orbit[H];
};

/*
 * K(x) = sum x[d] * 13^d is injective on [-6,6]^8 by balanced radix
 * expansion. Root digits have absolute value <= 2. Thus even before
 * proving closure, K(beta) - q*K(alpha) identifies the reflected vector
 * uniquely (|q| <= 2). All such codes fit a signed 32-bit operand.
 *
 * Bits 2..13 happen to separate the 240 root keys. Construction checks
 * this property and stores STRIDE*key + index in each occupied slot.
 * Subtracting STRIDE*query yields a valid index only on an exact match.
 * The sentinel N in empty slots cannot match any query.
 */
static inline unsigned slot(int64_t key)
{
    return (unsigned)(((uint64_t)key >> 2) & (SLOTS - 1));
}

typedef bool (*kernel)(const struct lattice *, struct result *);

struct engine {
    const char *name;
    kernel pairs, orbit;
};

int available(struct engine engines[3]);
bool check_finite(void);

#endif
