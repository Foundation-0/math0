#include "engine.h"

/* Use unsigned negation so INT64_MIN has a representable magnitude. */
static int64_t symbol(int64_t a, uint64_t n)
{
    uint64_t u = a < 0 ? 0 - (uint64_t)a : (uint64_t)a;
    int64_t sign = (a < 0 && (n & 2)) ? -1 : 1;
    u %= n;
    while (u) {
        unsigned shift = (unsigned)__builtin_ctzll(u);
        if ((shift & 1) && ((n & 7) == 3 || (n & 7) == 5))
            sign = -sign;
        u >>= shift;
        if (u & n & 2)
            sign = -sign;
        uint64_t r = n % u;
        n = u;
        u = r;
    }
    return n == 1 ? sign : 0;
}

void jacobi_scalar(const int64_t *a, const uint64_t *n, int64_t *j,
                   int64_t *flip, size_t count)
{
    for (size_t i = 0; i < count; ++i) {
        j[i] = symbol(a[i], n[i]);
        flip[i] = (((uint64_t)a[i] & n[i] & 3) == 3) ? -1 : 1;
    }
}

static uint64_t multiply(uint64_t a, uint64_t b, uint64_t n)
{
    return (uint64_t)((__uint128_t)a * b % n);
}

void power_scalar(const uint64_t *a, const uint64_t *n, uint64_t *euler,
                  uint64_t *strong, size_t count)
{
    for (size_t i = 0; i < count; ++i) {
        uint64_t m = n[i], x = a[i] % m, y = 1;
        unsigned s = (unsigned)__builtin_ctzll(m - 1);
        uint64_t d = (m - 1) >> s;
        for (;;) {
            if (d & 1)
                y = multiply(y, x, m);
            d >>= 1;
            if (!d)
                break;
            x = multiply(x, x, m);
        }
        uint64_t pass = (y == 1 || y == m - 1);
        for (unsigned r = 1; r < s; ++r) {
            y = multiply(y, y, m);
            pass |= (y == m - 1);
        }
        euler[i] = y;
        strong[i] = pass;
    }
}
