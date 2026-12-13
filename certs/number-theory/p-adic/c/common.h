/* The input domain has magnitude < 2^62. W products and sums may be wider. */
#include <stdbool.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef long long I;
typedef __int128 W;
_Static_assert(sizeof(I) == 8 && CHAR_BIT == 8, "requires 64-bit long long");

static unsigned long line_number;
static void check(bool ok) {
    if (!ok) {
        fprintf(stderr, "invalid certificate on line %lu\n", line_number);
        exit(1);
    }
}

static W add(W a, W b) {
    W r;
    check(!__builtin_add_overflow(a, b, &r));
    return r;
}

static W sub(W a, W b) {
    W r;
    check(!__builtin_sub_overflow(a, b, &r));
    return r;
}

static W mul(W a, W b) {
    W r;
    check(!__builtin_mul_overflow(a, b, &r));
    return r;
}

static I narrow(W n) {
    check(LLONG_MIN <= n && n <= LLONG_MAX);
    return (I)n;
}

static I gcdll(I a, I b) {
    check(a != LLONG_MIN && b != LLONG_MIN);
    a = llabs(a);
    b = llabs(b);
    while (b) {
        I t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static I mod(W x, I m) {
    check(m > 0);
    I r = (I)(x % m);
    return r < 0 ? r + m : r;
}

static I powmod(I x, I e, I m) {
    check(e >= 0 && m > 1);
    I r = 1;
    x = mod(x, m);
    while (e) {
        if (e & 1) r = mod(mul(r, x), m);
        x = mod(mul(x, x), m);
        e >>= 1;
    }
    return r;
}

/* Exact trial division below 10000, then deterministic Miller-Rabin. */
static bool prime(I n) {
    if (n < 2) return false;
    if (!(n & 1)) return n == 2;
    if (n < 10000) {
        for (I d = 3; d*d <= n; d += 2)
            if (n % d == 0) return false;
        return true;
    }
    const I bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    I d = n - 1;
    while (d % 2 == 0) d /= 2;
    for (size_t i = 0; i < sizeof bases / sizeof *bases; ++i) {
        I x = powmod(bases[i], d, n);
        if (x == 1) continue;
        for (I k = d; k < (n-1)/2 && x != n-1; k *= 2)
            x = mod(mul(x, x), n);
        if (x != n-1) return false;
    }
    return true;
}

static int wide_order(W x, I p) {
    check(x != 0 && p > 1);
    int count = 0;
    while (x % p == 0) {
        x /= p;
        ++count;
    }
    return count;
}

static int vp(I x, int p) {
    return wide_order(x, p);
}
