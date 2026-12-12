#include "exact.h"

#include <string.h>

static uint32_t gcd_u32(uint32_t a, uint32_t b)
{
    while (b != 0) {
        uint32_t r = a % b;
        a = b;
        b = r;
    }
    return a;
}

static int mobius(int n)
{
    int sign = 1;
    for (int d = 2; d <= n; ++d) {
        if (n % d == 0) {
            n /= d;
            if (n % d == 0)
                return 0;
            sign = -sign;
        }
    }
    return sign;
}

int check_cyclotomic(int32_t n, const int32_t *coeff, size_t length)
{
    if (n < 1 || n > 105 || !coeff)
        return -1;
    if (n == 1)
        return length == 2 && coeff[0] == -1 && coeff[1] == 1 ? 0 : -1;

    int degree = 0;
    for (int j = 1; j < n; ++j)
        degree += gcd_u32(j, n) == 1;
    if (length != (size_t)degree + 1)
        return -1;

    /* Mobius inversion gives the product of (1-x^d)^mu(n/d) for d|n.
     * Work modulo x^(degree+1). At most three distinct primes divide n,
     * so at most four factors have each sign. Even the intermediate
     * coefficients are bounded by 2^4 * 106^4 via the geometric series. */
    int64_t series[106] = {1};
    for (int d = 1; d <= degree; ++d) {
        if (n % d != 0)
            continue;
        int exponent = mobius(n / d);
        if (exponent > 0) {
            for (int j = degree; j >= d; --j)
                series[j] -= series[j - d];
        } else if (exponent < 0) {
            for (int j = d; j <= degree; ++j)
                series[j] += series[j - d];
        }
    }
    for (int j = 0; j <= degree; ++j) {
        if (series[j] != coeff[j])
            return -1;
    }
    return 0;
}

static int prime(uint32_t p)
{
    if (p < 2 || p % 2 == 0)
        return p == 2;
    for (uint32_t d = 3; (uint64_t)d * d <= p; d += 2) {
        if (p % d == 0)
            return 0;
    }
    return 1;
}

static int canonical_decimal(const char *s)
{
    if (!s || (*s == '-' && s[1] == '0'))
        return 0;
    if (*s == '-')
        ++s;
    if (!*s || (*s == '0' && s[1]))
        return 0;
    for (int i = 0; s[i]; ++i) {
        if (i >= 44 || s[i] < '0' || s[i] > '9')
            return 0;
    }
    return 1;
}

static uint32_t residue(const char *s, uint32_t modulus)
{
    int negative = *s == '-';
    uint64_t r = 0;
    for (s += negative; *s; ++s)
        r = (10 * r + (*s - '0')) % modulus;
    return negative && r ? modulus - (uint32_t)r : (uint32_t)r;
}

int32_t kummer_residue(const char *numerator, int32_t p)
{
    if (p < 3 || p > 59 || !prime(p) || !canonical_decimal(numerator))
        return -1;
    return (int32_t)residue(numerator, p);
}

/* Fermat inversion. The caller guarantees 0 < denominator < q prime. */
static uint64_t inverse(uint64_t denominator, uint32_t q)
{
    uint64_t v = 1;
    for (uint32_t e = q - 2; e; e >>= 1) {
        if (e & 1)
            v = v * denominator % q;
        denominator = denominator * denominator % q;
    }
    return v;
}

static int recurrence_mod(const char *const nums[31], const uint32_t dens[31],
                          uint32_t q)
{
    uint64_t values[31];
    for (int i = 0; i <= 30; ++i)
        values[i] = residue(nums[i], q) * inverse(dens[i], q) % q;

    /* With B_1 = -1/2 and higher odd terms zero, row m = n+1 checks
     * 2 * sum_{even j<m} binom(m,j) B_j = m for n = 2,4,...,60.
     * The largest intermediate is below 2*q^2 + q < 2^63. */
    uint64_t row[62] = {1};
    for (int m = 1; m <= 61; ++m) {
        for (int j = m; j > 0; --j)
            row[j] = (row[j] + row[j - 1]) % q;
        if (m >= 3 && (m & 1)) {
            uint64_t total = 0;
            for (int j = 0; j < m; j += 2)
                total = (total + 2 * row[j] * values[j / 2]) % q;
            if (total != (uint64_t)m)
                return -1;
        }
    }
    return 0;
}

int check_bernoulli(const char *const numerators[31],
                    const uint32_t denominators[31])
{
    if (!numerators || !denominators)
        return -1;
    for (int i = 0; i <= 30; ++i) {
        uint32_t d = denominators[i];
        if (d == 0 || d >= 1000000000 || !canonical_decimal(numerators[i]))
            return -1;
        if (gcd_u32(residue(numerators[i], d), d) != 1)
            return -1;
    }
    if (strcmp(numerators[0], "1") != 0 || denominators[0] != 1)
        return -1;

    /* Multiply each residual by all 31 denominators. Its magnitude is
     * below 2^62 * 10^44 * 10^(9*30) + 61 * 10^(9*31) < 10^334.
     * Forty distinct primes above 10^9 have product above 10^360.
     * Hence all-zero residues force an exactly zero integer. */
    int checked = 0;
    for (uint32_t q = 1000000001; q < 2000000000 && checked < 40; q += 2) {
        if (prime(q)) {
            if (recurrence_mod(numerators, denominators, q) != 0)
                return -1;
            ++checked;
        }
    }
    return checked == 40 ? 0 : -1;
}
