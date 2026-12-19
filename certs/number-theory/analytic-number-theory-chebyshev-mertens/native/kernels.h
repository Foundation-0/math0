#ifndef KERNELS_H
#define KERNELS_H

#include <stdint.h>

enum {
    LIMIT = 65536,
    BASES = 10,
    MAX_POWERS = 16,
    FACTOR = 2 * BASES,
    PRODUCT,
    CLASS_1,
    CLASS_3,
    FIELDS
};

extern const int bases[BASES];

/* One column per integer. Index zero is reserved for padding. */
typedef int32_t series[LIMIT + 1];
struct tables {
    series least, greatest;
    series power[MAX_POWERS];
};

struct output {
    series column[FIELDS];
};

enum fault {
    CORRECT,
    INCLUDE_ZEROTH_POWER, DISCARD_CARRY,
    ONLY_PRIMES, OMIT_FIRST_DIVISOR,
    COUNT_UNIT, SWAP_RESIDUES
};

typedef void kernel(const struct tables *, struct output *, int, enum fault);
enum family { DIGITS, MANGOLDT, RACE, FAMILIES };

struct engine {
    const char *name;
    kernel *run[FAMILIES];
};

extern const struct engine scalar, avx2, avx512f;

#endif
