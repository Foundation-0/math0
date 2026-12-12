#include "kernels.h"

static void digits(const struct tables *tables, struct output *out, int limit,
                   enum fault fault)
{
    (void)tables;
    for (int b = 0; b < BASES; ++b) {
        int p = bases[b];
        for (int n = 1; n <= limit; ++n) {
            int valuation = fault == INCLUDE_ZEROTH_POWER ? n : 0;
            int carries = 0, incoming = 0;
            for (int x = n; x != 0; x /= p) {
                valuation += x / p;
                int carry = 2 * (x % p) + incoming >= p;
                carries += carry;
                incoming = fault == DISCARD_CARRY ? 0 : carry;
            }
            out->column[2 * b][n] = valuation;
            out->column[2 * b + 1][n] = carries;
        }
    }
}

static void mangoldt(const struct tables *tables, struct output *out, int limit,
                     enum fault fault)
{
    int32_t *factor = out->column[FACTOR];
    factor[0] = 1;
    for (int n = 1; n <= limit; ++n) {
        int last = fault == ONLY_PRIMES ? n : tables->greatest[n];
        factor[n] = tables->least[n] == last ? last : 1;
    }
    for (int n = 1; n <= limit; ++n) {
        int product = 1;
        for (int j = fault == OMIT_FIRST_DIVISOR; j < MAX_POWERS; ++j) {
            int d = tables->power[j][n];
            if (d == 0)
                break;
            product *= factor[d];
        }
        out->column[PRODUCT][n] = product;
    }
}

static void race(const struct tables *tables, struct output *out, int limit,
                 enum fault fault)
{
    int ones = 0, threes = 0;
    for (int n = 1; n <= limit; ++n) {
        if (tables->least[n] == n && (n > 1 || fault == COUNT_UNIT)) {
            ones += n % 4 == (fault == SWAP_RESIDUES ? 3 : 1);
            threes += n % 4 == (fault == SWAP_RESIDUES ? 1 : 3);
        }
        out->column[CLASS_1][n] = ones;
        out->column[CLASS_3][n] = threes;
    }
}

const struct engine scalar = {"scalar", {digits, mangoldt, race}};
