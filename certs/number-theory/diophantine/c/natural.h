#ifndef DIOPHANTINE_NATURAL_H
#define DIOPHANTINE_NATURAL_H

#include "check.h"
#include <stdint.h>

/* Nonnegative, little endian. Only the first n words are live. */
enum { CAP = 6144 };
typedef struct {
    unsigned n;
    uint64_t w[CAP];
} Nat;

void natural(Nat *out, Int a);
void times(Nat *out, const Nat *a, const Nat *b);
int compare(const Nat *a, const Nat *b);
int power_test(const Nat *a, unsigned u, Int b, unsigned v);

#endif
