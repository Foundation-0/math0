#ifndef ENGINE_H
#define ENGINE_H

#include <stdint.h>

enum {
    PRIMES = 128, LIMIT = 60, EXPONENTS = 21, SAMPLES = 16,
    BERNOULLI = 0, SHIFTED = LIMIT + 1, DENOMINATOR = SHIFTED + LIMIT / 2,
    SUMS = DENOMINATOR + LIMIT / 2, ROWS = SUMS + EXPONENTS * SAMPLES,
    SHIFT = 20
};

typedef uint32_t row[PRIMES];
typedef struct {
    row prime, reciprocal, inverse[LIMIT + 2], argument[SAMPLES];
} fields;
typedef struct {
    row data[ROWS];
} results;

enum fault {
    CLEAN, DROP_CONSTANT, DROP_RECIPROCAL, DROP_FACTOR,
    NEGATIVE_B1, WRONG_DIVISOR, MISSING_POWER, FAULT_COUNT
};

typedef void kernel(const fields *, results *, enum fault);
kernel scalar, avx2, avx512f;

#endif
