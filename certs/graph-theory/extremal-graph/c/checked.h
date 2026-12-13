#ifndef CHECKED_H
#define CHECKED_H

#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>

typedef __int128 i128;

static inline void require(bool ok, const char *message) {
    if (!ok) {
        fprintf(stderr, "rejected: %s\n", message);
        exit(EXIT_FAILURE);
    }
}

static inline i128 add(i128 x, i128 y) {
    i128 z;
    require(!__builtin_add_overflow(x, y, &z), "addition overflow");
    return z;
}

static inline i128 sub(i128 x, i128 y) {
    i128 z;
    require(!__builtin_sub_overflow(x, y, &z), "subtraction overflow");
    return z;
}

static inline i128 mul(i128 x, i128 y) {
    i128 z;
    require(!__builtin_mul_overflow(x, y, &z), "multiplication overflow");
    return z;
}

static inline i128 neg(i128 x) {
    return sub(0, x);
}

static inline i128 gcd128(i128 x, i128 y) {
    if (x < 0) x = neg(x);
    if (y < 0) y = neg(y);
    while (y) {
        i128 r = x % y;
        x = y;
        y = r;
    }
    return x;
}

#endif
