#ifndef RINGS_EXACT_H
#define RINGS_EXACT_H

#include <stddef.h>
#include <stdint.h>

/* Check Phi_n in ascending coefficient order, 1 <= n <= 105.
 * Both check functions return 0 on success and -1 on invalid input. */
int check_cyclotomic(int32_t n, const int32_t *coeff, size_t length);

/* Supply B_0, B_2, ..., B_60 in lowest terms with 0 < denominator < 10^9.
 * Numerators are NUL-terminated canonical signed decimal integers of at
 * most 44 digits, without a plus sign, leading zeros or negative zero. */
int check_bernoulli(const char *const numerators[31],
                    const uint32_t denominators[31]);

/* Reduce one such numerator modulo an odd prime in [3,59].
 * The result is in [0,p) on success, or -1 on invalid input. */
int32_t kummer_residue(const char *numerator, int32_t p);

#endif
