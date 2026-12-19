#ifndef CHECKS_H
#define CHECKS_H

#include "engine.h"

enum { LIMIT = 4096, Q_MAX = 32, PAIRS = 3 };

struct fault {
    int64_t *target;
    int word;
    int64_t delta;
};

struct test {
    const char *name;
    struct packed dots;
    struct horner *polys;
    int count, groups;
    struct fault faults[PAIRS][LANES];
    int64_t *expected, *baseline, *result;
};

void require(int success, const char *message);
void setup(struct test *conv, struct test *poly, struct test *ram);
int factorization_ok(const struct horner *p, int n);

#endif
