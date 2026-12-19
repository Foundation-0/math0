#ifndef CERT_H
#define CERT_H

#include <stdbool.h>
#include <stdint.h>

enum kind {
    LOGISTIC, THRESHOLD, TENT, DOUBLING, CRITICAL, CHEBYSHEV, FOLD,
    AREA, SPLIT, CAT, BAKER, COLLISION, COLLAPSE, REORDER, NONMINIMAL, KINDS
};

struct record {
    enum kind kind;
    unsigned count;
    int64_t field[18];
};

/* Slot zero requests a standalone proof. Positive slots pin the corpus order. */
bool interval_check(const struct record *r, unsigned slot);
bool torus_check(const struct record *r, unsigned slot);
bool obstruction_check(const struct record *r, unsigned slot);

static inline int64_t gcd64(int64_t a, int64_t b)
{
    while (b) {
        int64_t next = a % b;
        a = b;
        b = next;
    }
    return a;
}
#endif
