/* Low 64 bits of the product from three 32x32 products, including both
   cross terms. Signed and unsigned products agree modulo 2^64. */
static inline TARGET Vec mul(Vec a, Vec b)
{
    Vec cross = add(mul32(a, right(b, 32)), mul32(right(a, 32), b));
    return add(mul32(a, b), left(cross, 32));
}

/* The determinant is divisible by the leading coefficient. Divide by
   its magnitude in {1,2,3}. For 3 use the inverse modulo 2^64. */
static inline TARGET Vec quotient(Vec num, Vec den)
{
    Vec zero = splat(0);
    Vec n = pick(gt(zero, num), sub(zero, num), num);
    Vec d = pick(gt(zero, den), sub(zero, den), den);
    Vec third = mul(n, splat(-INT64_C(6148914691236517205)));
    Vec q = pick(eq(d, splat(3)), third, pick(eq(d, splat(2)), right(n, 1), n));
    q = pick(gt(zero, num), sub(zero, q), q);
    return pick(gt(zero, den), sub(zero, q), q);
}
