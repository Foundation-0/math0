#ifndef BP_H
#define BP_H

#include <stddef.h>
#include <stdint.h>

enum bp_op { BP_SUM_PRODUCT, BP_MAX_PRODUCT, BP_MAX_SUM };
enum bp_isa { BP_AUTO, BP_SCALAR, BP_AVX2, BP_AVX512F };
enum bp_status { BP_OK, BP_INVALID, BP_OVERFLOW, BP_NOMEM, BP_UNSUPPORTED };

struct bp_plan;

int bp_available(enum bp_isa isa);

/*
 * Copy a rows-by-cols pairwise potential in source-major order. Product
 * operands are nonnegative numerators with one positive denominator per
 * table or vector. Keep the product of denominators separately. Max-sum
 * uses signed integer log scores, all expressed in the same unit.
 */
enum bp_status bp_open(struct bp_plan **plan, enum bp_op op, enum bp_isa isa,
                       size_t rows, size_t cols, const int64_t *table);
void bp_close(struct bp_plan *plan);

/*
 * Combine local[rows] with count incoming vectors of length rows, contract
 * with the plan's table, and write out[cols]. For either max operation,
 * arg[cols] receives the least maximizing source index. It may be NULL for
 * sum-product. Use disjoint buffers. A plan owns mutable scratch space.
 *
 * BP_OVERFLOW also covers inconclusive range checks. Sum-product bounds
 * each destination by the sum of the weighted row maxima. On error no
 * output is written.
 */
enum bp_status bp_step(struct bp_plan *plan, const int64_t *local, size_t count,
                       const int64_t *const incoming[], int64_t *out, uint64_t *arg);

#endif
