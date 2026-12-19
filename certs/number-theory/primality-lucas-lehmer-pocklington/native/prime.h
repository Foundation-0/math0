#ifndef PRIMALITY_PRIME_H
#define PRIMALITY_PRIME_H

#include "engine.h"

/* Deterministic on the full unsigned 64-bit domain. Output is 0 or 1. */
void prime64(enum backend b, size_t count, const uint64_t *n, uint64_t *out);

#endif
