#ifndef TABLEAUX_CHECK_H
#define TABLEAUX_CHECK_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum { MAX_CELLS = 20, MAX_ENGINES = 3 };

/* Arrays are packed by position. Entry p of case i is at p * count + i.
   Inputs and outputs must be disjoint. All output arrays have count entries. */
struct engine {
    const char *name;

    /* Zero-padded nonempty partitions of equal weight, signed 64-bit prefixes.
       Write 1 for dominance and 0 for failure or malformed input. */
    void (*dominance)(size_t count, int side, const int64_t *lambda,
                      const int64_t *mu, int64_t *out);

    /* Rows and columns padded to side <= MAX_CELLS. Write the exact product
       on agreement with the claim and 0 on any failure. Weight in 1..20. */
    void (*hooks)(size_t count, int side, const int64_t *rows,
                  const int64_t *columns, const int64_t *claim, int64_t *out);

    /* One unpadded partition per batch. Pack 1..20 cells in row-major order.
       Set standard for SYT, clear for positive SSYT. Write 1 or 0. */
    void (*tableau32)(size_t count, int height, const int *widths, bool standard,
                      const int32_t *cells, int32_t *out);
    void (*tableau64)(size_t count, int height, const int *widths, bool standard,
                      const int64_t *cells, int64_t *out);
};

/* Fill up to MAX_ENGINES entries, scalar first and preferred backend last. */
size_t available_engines(const struct engine **out);

#endif
