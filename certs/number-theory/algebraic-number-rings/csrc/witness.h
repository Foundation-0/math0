#ifndef RINGS_WITNESS_H
#define RINGS_WITNESS_H

#include <stddef.h>
#include <stdint.h>

/* Both functions return 0 on success, -1 for invalid or out-of-domain input.
 * Callers provide arrays with the stated extents.
 *
 * Forms are (a,b,c), matrices row-major. Components must have absolute value
 * at most 10^6. Operands and result must be primitive and reduced. */
int check_product(const int64_t left_form[3], const int64_t right_form[3],
                  const int64_t left[4], const int64_t right[4],
                  const int64_t product[3], const int64_t reduction[4],
                  const int64_t result[3]);

/* 2 <= d <= 10000, 1 <= length <= 10000. Pairs contains count consecutive
 * (x,y) pairs, from (floor(sqrt(d)),1) through the first positive unit.
 * Each component lies in [1,10^17]. Pass NULL for an absent negative unit. */
int check_pell(int64_t d, const int64_t *period, size_t length,
               const int64_t *pairs, size_t count, const int64_t positive[2],
               const int64_t negative[2]);

#endif
