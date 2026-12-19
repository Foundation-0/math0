/* Fixed-window arithmetic for the standalone verifier. All inputs to the
 * calculations below are local. Only field() looks at certificate bytes. */
#ifndef MODULAR_CERT_SERIES_H
#define MODULAR_CERT_SERIES_H

typedef __int128 series_int;
enum {
    E_LIMIT = 60,
    TAU_LIMIT = 280,
    HECKE_LIMIT = 40,
    J_DEGREE = 41,    /* last degree of q*j */
    PART_LIMIT = 150
};

static bool series_field(const char *name, int index, series_int x)
{
    /* Take the magnitude of each remainder, safe even at the minimum. */
    char buffer[41];
    char *p = buffer + sizeof buffer;
    bool negative = x < 0;
    *--p = '\0';
    do {
        int d = (int)(x % 10);
        *--p = (char)('0' + (d < 0 ? -d : d));
    } while ((x /= 10) != 0);
    if (negative)
        *--p = '-';
    return field(name, index, p);
}

static bool series_fields(const char *name, int last, const series_int *v)
{
    for (int i = 0; i <= last; ++i)
        if (!series_field(name, i, v[i]))
            return false;
    return true;
}

static series_int series_power(int x, int k)
{
    series_int t = 1;
    for (int i = 0; i < k; ++i)
        t *= x;
    return t;
}

static series_int series_sigma(int n, int k)
{
    series_int sum = 0;
    for (int d = 1; d <= n; ++d)
        if (n % d == 0)
            sum += series_power(d, k);
    return sum;
}

static bool derive_tau(int64_t *tau)
{
    /* q*Delta' = (1 - 24 sum sigma_1(k) q^k)*Delta.
     * With checked int64 coefficients each accumulator is bounded by
     * 24 * 280^3 * 2^63. The division by n-1 must be exact. */
    series_int sigma[TAU_LIMIT + 1];
    tau[0] = 0;
    tau[1] = 1;
    for (int n = 2; n <= TAU_LIMIT; ++n) {
        sigma[n - 1] = series_sigma(n - 1, 1);
        series_int t = 0;
        for (int k = 1; k < n; ++k)
            t -= 24 * sigma[k] * tau[n - k];
        series_int quotient = t / (n - 1);
        if (t % (n - 1) || quotient < INT64_MIN || quotient > INT64_MAX)
            return false;
        tau[n] = (int64_t)quotient;
    }
    return true;
}

static bool hecke_checks(const int64_t *tau)
{
    /* Products of two int64 values fit. The recurrence has p <= 16,
     * so even adding a term of size 16^11 * 2^63 is safe. */
    for (int m = 1; m <= TAU_LIMIT; ++m) {
        for (int n = 1; m * n <= TAU_LIMIT; ++n) {
            int a = m, b = n;
            while (b != 0) {
                int r = a % b;
                a = b;
                b = r;
            }
            if (a == 1 && tau[m * n] != (series_int)tau[m] * tau[n])
                return false;
        }
    }
    for (int p = 2; p <= 37; ++p) {
        bool prime = true;
        for (int d = 2; d * d <= p; ++d)
            if (p % d == 0)
                prime = false;
        if (!prime)
            continue;
        series_int factor = series_power(p, 11);
        if ((series_int)tau[p] * tau[p] > 4 * factor)
            return false;
        for (int m = p; m * p <= TAU_LIMIT; m *= p)
            if ((series_int)tau[p] * tau[m] - factor * tau[m / p] != tau[m * p])
                return false;
        if (p <= 7) {
            for (int n = 1; n <= HECKE_LIMIT; ++n) {
                series_int lhs = tau[p * n];
                if (n % p == 0)
                    lhs += factor * tau[n / p];
                if (lhs != (series_int)tau[p] * tau[n])
                    return false;
            }
        }
    }
    return true;
}

static series_int product_coeff(const series_int *a, const series_int *b, int n)
{
    series_int t = 0;
    for (int i = 0; i <= n; ++i)
        t += a[i] * b[n - i];
    return t;
}

static bool eisenstein_checks(const int64_t *tau, series_int *cube)
{
    /* sigma_k(n) <= 60^(k+1) here. Even the crude bound
     * 441*61^2*(240*60^4)^3 + 250*61*(504*60^6)^2 < 10^36
     * for the weighted products is well within signed 128 bits. */
    series_int e4[E_LIMIT + 1] = {1}, e6[E_LIMIT + 1] = {1};
    series_int e8[E_LIMIT + 1] = {1}, e10[E_LIMIT + 1] = {1};
    series_int scaled[E_LIMIT + 1] = {691}, square[E_LIMIT + 1];
    for (int n = 0; n <= E_LIMIT; ++n) {
        if (n != 0) {
            e4[n] = 240 * series_sigma(n, 3);
            e6[n] = -504 * series_sigma(n, 5);
            e8[n] = 480 * series_sigma(n, 7);
            e10[n] = -264 * series_sigma(n, 9);
            series_int s = series_sigma(n, 11);
            scaled[n] = 65520 * s;
            if ((tau[n] - s) % 691 != 0)
                return false;
        }
        square[n] = product_coeff(e4, e4, n);
        cube[n] = product_coeff(square, e4, n);
        series_int sixth_squared = product_coeff(e6, e6, n);
        if (square[n] != e8[n] || product_coeff(e4, e6, n) != e10[n] ||
            cube[n] - sixth_squared != (series_int)1728 * tau[n] ||
            441 * cube[n] + 250 * sixth_squared != scaled[n])
            return false;
    }
    return series_fields("E4", 60, e4) && series_fields("E6", 60, e6) &&
           series_fields("E8", 40, e8) && series_fields("E10", 40, e10) &&
           series_fields("691E12", 60, scaled);
}

/* Fixed-capacity natural numbers. Collect the two signs separately in
 * Laurent division and multiplication. A final carry or borrow fails. */
enum { DEC_BASE = 1000000000, DEC_LIMBS = 8 };
typedef struct { uint32_t limb[DEC_LIMBS]; } natural;

static natural from_cube(series_int x)
{
    /* All inputs are nonnegative and 10^72 exceeds 2^127. */
    natural out = {{0}};
    for (int i = 0; i < DEC_LIMBS; ++i) {
        out.limb[i] = (uint32_t)(x % DEC_BASE);
        x /= DEC_BASE;
    }
    return out;
}

static bool add_multiple(natural *sum, const natural *x, series_int scale)
{
    /* 0 <= scale <= 2^63. Each intermediate is < 10^9 * (2^63+1). */
    series_int carry = 0;
    for (int i = 0; i < DEC_LIMBS; ++i) {
        carry += sum->limb[i] + scale * x->limb[i];
        sum->limb[i] = (uint32_t)(carry % DEC_BASE);
        carry /= DEC_BASE;
    }
    return carry == 0;
}

static bool difference(natural *out, const natural *a, const natural *b)
{
    int64_t borrow = 0;
    for (int i = 0; i < DEC_LIMBS; ++i) {
        int64_t d = (int64_t)a->limb[i] - b->limb[i] - borrow;
        borrow = d < 0;
        out->limb[i] = (uint32_t)(d + DEC_BASE * borrow);
    }
    return borrow == 0;
}

static bool j_field(int index, const natural *x)
{
    char decimal[9 * DEC_LIMBS + 1];
    char *cursor = decimal + sizeof decimal;
    *--cursor = '\0';
    for (int i = 0; i < DEC_LIMBS; ++i) {
        uint32_t v = x->limb[i];
        for (int j = 0; j < 9; ++j) {
            *--cursor = (char)('0' + v % 10);
            v /= 10;
        }
    }
    while (*cursor == '0' && cursor[1] != '\0')
        ++cursor;
    return field("J", index, cursor);
}

static bool j_checks(const int64_t *tau, const series_int *cube)
{
    /* Divide by the unit Delta/q. Degree 41 needs tau(42). */
    natural j[J_DEGREE + 1];
    for (int n = 0; n <= J_DEGREE; ++n) {
        natural a = from_cube(cube[n]), b = {{0}};
        for (int k = 1; k <= n; ++k) {
            series_int t = tau[k + 1];
            if (!add_multiple(t < 0 ? &a : &b, &j[n - k], t < 0 ? -t : t))
                return false;
        }
        if (!difference(&j[n], &a, &b))
            return false;
    }

    /* Multiply back, scattering each Laurent coefficient over Delta. */
    natural positive[J_DEGREE + 1] = {0}, negative[J_DEGREE + 1];
    for (int i = 0; i <= J_DEGREE; ++i)
        negative[i] = from_cube(cube[i]);
    for (int i = 0; i <= J_DEGREE; ++i) {
        for (int k = 0; k + i <= J_DEGREE; ++k) {
            series_int t = tau[k + 1];
            natural *side = t < 0 ? negative : positive;
            if (!add_multiple(&side[k + i], &j[i], t < 0 ? -t : t))
                return false;
        }
    }
    const int prefix[] = {1, 744, 196883 + 1, 21296876 + 196883 + 1, 864299970};
    for (int i = 0; i <= J_DEGREE; ++i) {
        if (memcmp(positive[i].limb, negative[i].limb, sizeof j[i].limb) != 0)
            return false;
        if (i < (int)(sizeof prefix / sizeof prefix[0])) {
            natural expected = from_cube(prefix[i]);
            if (memcmp(j[i].limb, expected.limb, sizeof j[i].limb) != 0)
                return false;
        }
        if (!j_field(i - 1, &j[i]))
            return false;
    }
    return true;
}

static bool partition_checks(void)
{
    int64_t p[PART_LIMIT + 1] = {1};
    for (int n = 1; n <= PART_LIMIT; ++n) {
        series_int total = 0;
        for (int k = 1; ; ++k) {
            int a = k * (3 * k - 1) / 2;
            if (a > n)
                break;
            int b = a + k;
            series_int pair = p[n - a];
            if (b <= n)
                pair += p[n - b];
            total += k % 2 ? pair : -pair;
        }
        if (total < 1 || total > INT64_MAX)
            return false;
        p[n] = (int64_t)total;
        if ((n % 5 == 4 && p[n] % 5) ||
            (n % 7 == 5 && p[n] % 7) ||
            (n % 11 == 6 && p[n] % 11))
            return false;
    }
    for (int n = 0; n <= PART_LIMIT; ++n)
        if (!series_field("P", n, p[n]))
            return false;
    for (int r = 0; r < 13; ++r) {
        int n = r;
        while (n <= PART_LIMIT && p[n] % 13 == 0)
            n += 13;
        if (n > PART_LIMIT || !series_field("W13", r, n))
            return false;
    }
    return true;
}

static bool verify_series(void)
{
    int64_t tau[TAU_LIMIT + 1];
    series_int cube[E_LIMIT + 1];
    if (!derive_tau(tau) || !hecke_checks(tau) || !eisenstein_checks(tau, cube))
        return false;
    for (int n = 1; n <= TAU_LIMIT; ++n)
        if (!series_field("TAU", n, tau[n]))
            return false;
    return j_checks(tau, cube) && partition_checks();
}
#endif
