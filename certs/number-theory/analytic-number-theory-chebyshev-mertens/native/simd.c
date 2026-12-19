#include "kernels.h"
#include "lanes.h"

_Static_assert(LIMIT % WIDTH == 0, "The final load must fit the input tables");

static void digits(const struct tables *tables, struct output *out, int limit,
                   enum fault fault)
{
    (void)tables;
    vec zero = splat(0), one = splat(1);
    vec propagate = splat(fault == DISCARD_CARRY ? 0 : 1);
    for (int b = 0; b < BASES; ++b) {
        int p = bases[b];
        /* x*p < 2^32, so rounding 2^32/p upwards cannot change floor(x/p).
           For p=2 the unsigned multiplier has just the sign bit set. */
        vec reciprocal = splat(p == 2 ? INT32_MIN : (int)(UINT32_MAX / p + 1u));
        vec divisor = splat(p);
        for (int i = 1; i <= limit; i += WIDTH) {
            vec x = add(splat(i), indices());
            vec value = fault == INCLUDE_ZEROTH_POWER ? x : zero;
            vec carries = zero, incoming = zero;
            do {
                vec q = multiply_high(x, reciprocal);
                value = add(value, q);
                vec digit = sub(x, mul(q, divisor));
                vec total = add(add(digit, digit), incoming);
                vec carry = gt(total, splat(p - 1));
                carries = add(carries, bit_and(carry, one));
                incoming = bit_and(carry, propagate);
                x = q;
            } while (any(x));
            store(out->column[2 * b] + i, value, limit - i + 1);
            store(out->column[2 * b + 1] + i, carries, limit - i + 1);
        }
    }
}

static void mangoldt(const struct tables *tables, struct output *out, int limit,
                     enum fault fault)
{
    int32_t *factor = out->column[FACTOR];
    factor[0] = 1;
    vec one = splat(1);
    for (int i = 1; i <= limit; i += WIDTH) {
        vec lo = load(tables->least + i);
        vec hi = fault == ONLY_PRIMES ? add(splat(i), indices())
                                      : load(tables->greatest + i);
        vec weight = add(one, bit_and(eq(lo, hi), sub(lo, one)));
        store(factor + i, weight, limit - i + 1);
    }
    for (int i = 1; i <= limit; i += WIDTH) {
        vec product = one;
        vec active = gt(splat(limit - i + 1), indices());
        for (int j = fault == OMIT_FIRST_DIVISOR; j < MAX_POWERS; ++j) {
            /* Padding refers to factor[0] = 1, also for inactive lanes. */
            vec d = bit_and(active, load(tables->power[j] + i));
            if (!any(d))
                break;
            product = mul(product, gather(factor, d));
        }
        store(out->column[PRODUCT] + i, product, limit - i + 1);
    }
}

static void race(const struct tables *tables, struct output *out, int limit,
                 enum fault fault)
{
    vec ones = splat(fault == SWAP_RESIDUES ? 3 : 1);
    vec threes = splat(fault == SWAP_RESIDUES ? 1 : 3);
    vec threshold = splat(fault == COUNT_UNIT ? 0 : 1);
    vec prior = splat(0);
    for (int i = 1; i <= limit; i += WIDTH) {
        vec n = add(splat(i), indices());
        vec prime = bit_and(eq(load(tables->least + i), n), gt(n, threshold));
        vec residue = bit_and(n, splat(3));
        /* At most LIMIT/4 entries in either residue class, so neither
           packed 16-bit prefix count can run into its neighbour. */
        vec lo = bit_and(eq(residue, ones), splat(1));
        vec hi = bit_and(eq(residue, threes), splat(1 << 16));
        vec packed = bit_and(prime, bit_or(lo, hi));
        for (int step = 1; step < WIDTH; step *= 2) {
            vec earlier = permute(sub(indices(), splat(step)), packed);
            vec valid = gt(indices(), splat(step - 1));
            packed = add(packed, bit_and(valid, earlier));
        }
        packed = add(packed, prior);
        prior = permute(splat(WIDTH - 1), packed);
        store(out->column[CLASS_1] + i, bit_and(packed, splat(65535)), limit - i + 1);
        store(out->column[CLASS_3] + i, high_half(packed), limit - i + 1);
    }
}

#if defined(__AVX512F__)
const struct engine avx512f = {"AVX-512F", {digits, mangoldt, race}};
#else
const struct engine avx2 = {"AVX2", {digits, mangoldt, race}};
#endif
