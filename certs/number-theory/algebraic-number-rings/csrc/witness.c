#include "witness.h"

typedef __int128 wide;

static int bounded(const int64_t *values, size_t size)
{
    if (!values)
        return 0;
    for (size_t i = 0; i < size; ++i)
        if (values[i] < -1000000 || values[i] > 1000000)
            return 0;
    return 1;
}

static wide gcd(wide a, wide b)
{
    while (b) {
        wide r = a % b;
        a = b;
        b = r;
    }
    return a < 0 ? -a : a;
}

static wide discriminant(const int64_t f[3])
{
    return (wide)f[1] * f[1] - 4 * (wide)f[0] * f[2];
}

static int reduced(const int64_t f[3])
{
    int64_t a = f[0], b = f[1], c = f[2];
    return a > 0 && a <= c && -a < b && b <= a && (a < c || b >= 0) &&
           gcd(gcd(a, b), c) == 1;
}

/* Leading coefficients after a basis change are bounded by 3*10^18,
 * so their product is at most 9*10^36 and fits in signed 128 bits. */
static int image(const int64_t form[3], const int64_t matrix[4], wide out[3])
{
    if (!bounded(matrix, 4))
        return -1;
    wide p = matrix[0], q = matrix[1], r = matrix[2], s = matrix[3];
    wide a = form[0], b = form[1], c = form[2];
    if (p*s - q*r != 1)
        return -1;
    out[0] = a*p*p + b*p*r + c*r*r;
    out[1] = 2*a*p*q + b*(p*s + q*r) + 2*c*r*s;
    out[2] = a*q*q + b*q*s + c*s*s;
    return 0;
}

int check_product(const int64_t left_form[3], const int64_t right_form[3],
                  const int64_t left[4], const int64_t right[4],
                  const int64_t product[3], const int64_t reduction[4],
                  const int64_t result[3])
{
    if (!bounded(left_form, 3) || !bounded(right_form, 3) ||
        !bounded(product, 3) || !bounded(result, 3) ||
        !reduced(left_form) || !reduced(right_form) || !reduced(result))
        return -1;
    wide d = discriminant(left_form);
    if (d >= 0 || discriminant(right_form) != d ||
        discriminant(product) != d || discriminant(result) != d)
        return -1;
    wide f[3], g[3], h[3];
    if (image(left_form, left, f) || image(right_form, right, g) ||
        image(product, reduction, h))
        return -1;
    /* Concordant forms give (A*C,B,T) from (A,B,C*T) and (C,B,A*T). */
    if (gcd(f[0], g[0]) != 1 || f[0]*g[0] != product[0] ||
        f[1] != product[1] || g[1] != product[1] ||
        f[2] != g[0]*product[2] || g[2] != f[0]*product[2])
        return -1;
    for (size_t i = 0; i < 3; ++i)
        if (h[i] != result[i])
            return -1;
    return 0;
}

static int period_matches(int64_t d, int64_t a0, const int64_t *period,
                          size_t length)
{
    int64_t m = 0, q = 1, a = a0;
    for (size_t i = 0; i < length; ++i) {
        /* q <= d and a <= 2*a0. No untrusted digit enters the recurrence. */
        m = q*a - m;
        if (m < 0 || m > a0 || (d - m*m) % q)
            return 0;
        q = (d - m*m) / q;
        a = (a0 + m) / q;
        if (period[i] != a)
            return 0;
        /* The next step after (a0,1) restarts the periodic part. */
        if ((m == a0 && q == 1) != (i + 1 == length))
            return 0;
    }
    return 1;
}

int check_pell(int64_t d, const int64_t *period, size_t length,
               const int64_t *pairs, size_t count, const int64_t positive[2],
               const int64_t negative[2])
{
    if (!period || !pairs || !positive || d < 2 || d > 10000 ||
        !length || length > 10000 || count != length * (1 + length % 2) ||
        (negative != NULL) != (length % 2 != 0))
        return -1;
    int64_t a0 = 1;
    while ((a0 + 1)*(a0 + 1) <= d)
        ++a0;
    if (a0*a0 == d || !period_matches(d, a0, period, length))
        return -1;

    /* d*y*y <= 10^38, below 2^127. All earlier convergents are checked. */
    const wide limit = INT64_C(100000000000000000);
    wide x0 = 0, x1 = 1, y0 = 1, y1 = 0;
    for (size_t i = 0; i < count; ++i) {
        wide a = i ? period[(i - 1) % length] : a0;
        wide x = pairs[2*i], y = pairs[2*i + 1];
        if (x < 1 || x > limit || y < 1 || y > limit ||
            x != a*x1 + x0 || y != a*y1 + y0 ||
            x*y1 - x1*y != (i % 2 ? 1 : -1))
            return -1;
        wide norm = x*x - d*y*y;
        if (i + 1 == count) {
            if (norm != 1 || x != positive[0] || y != positive[1])
                return -1;
        } else if (negative && i + 1 == length) {
            if (norm != -1 || x != negative[0] || y != negative[1])
                return -1;
        } else if (norm == 1 || norm == -1) {
            return -1;
        }
        x0 = x1;
        x1 = x;
        y0 = y1;
        y1 = y;
    }
    return 0;
}
