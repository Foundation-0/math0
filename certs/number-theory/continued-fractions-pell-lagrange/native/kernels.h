#ifndef PELL_KERNELS_H
#define PELL_KERNELS_H

#include <stddef.h>
#include <stdint.h>

#define INPUT_FIELDS 6
#define OUTPUT_FIELDS 6

/*
 * Non-overlapping arrays, one field per row, n <= stride. For each i < n,
 * field f is at f * stride + i. There is no vector alignment requirement.
 *
 * Input   a, p1, p2, q1, q2, d      (1 = previous, 2 = one before that)
 * Output  p, q, det_lo, det_hi, norm_lo, norm_hi
 *
 * p = a*p1 + p2, q = a*q1 + q2 and d*q must fit uint64_t, with d <= 120.
 * The differences p*q1 - p1*q and p*p - d*q*q use two's complement
 * modulo 2^128. For signed interpretation they must lie in [-2^127, 2^127).
 */
void scalar(size_t n, size_t stride, const uint64_t *in, uint64_t *out);
void avx2(size_t n, size_t stride, const uint64_t *in, uint64_t *out);
void avx512(size_t n, size_t stride, const uint64_t *in, uint64_t *out);

#endif
