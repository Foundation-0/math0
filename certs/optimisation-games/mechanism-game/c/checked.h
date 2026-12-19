/* All Q values are reduced with d > 0. Symmetric bounds permit exact negation. */
#ifndef CHECKED_H
#define CHECKED_H

typedef __int128 I128;
typedef struct { I128 n, d; } Q;
static const I128 bound = (I128)(((unsigned __int128)1 << 127) - 1);

static I128 checked_sum(I128 a, I128 b) {
    I128 r;
    check(!__builtin_add_overflow(a, b, &r) && r >= -bound, "sum overflow");
    return r;
}

static I128 checked_product(I128 a, I128 b) {
    I128 r;
    check(!__builtin_mul_overflow(a, b, &r) && r >= -bound, "product overflow");
    return r;
}

static I128 magnitude(I128 a) {
    return a < 0 ? -a : a;
}

static I128 gcd128(I128 a, I128 b) {
    while (b) {
        I128 next = a % b;
        a = b;
        b = next;
    }
    return a;
}

static Q num(int64_t n) {
    return (Q){n, 1};
}

static Q add(Q a, Q b) {
    I128 g = gcd128(a.d, b.d);
    I128 n = checked_sum(checked_product(a.n, b.d / g), checked_product(b.n, a.d / g));
    I128 h = gcd128(magnitude(n), g);
    return (Q){n / h, checked_product(a.d / g, b.d / h)};
}

static Q sub(Q a, Q b) {
    return add(a, (Q){-b.n, b.d});
}

static Q mul(Q a, Q b) {
    I128 g = gcd128(magnitude(a.n), b.d);
    I128 h = gcd128(magnitude(b.n), a.d);
    return (Q){checked_product(a.n / g, b.n / h), checked_product(a.d / h, b.d / g)};
}

static inline Q divq(Q a, Q b) {
    check(b.n != 0, "division by zero");
    return mul(a, (Q){b.n < 0 ? -b.d : b.d, magnitude(b.n)});
}

/* Compare positive fractions via continued fractions if cross products overflow. */
static int cmp(Q a, Q b) {
    I128 x, y;
    if (!__builtin_mul_overflow(a.n, b.d, &x) && !__builtin_mul_overflow(b.n, a.d, &y))
        return (x > y) - (x < y);
    if ((a.n < 0) != (b.n < 0)) return a.n < 0 ? -1 : 1;
    int sign = a.n < 0 ? -1 : 1;
    a.n = magnitude(a.n);
    b.n = magnitude(b.n);
    for (;;) {
        x = a.n / a.d;
        y = b.n / b.d;
        if (x != y) return sign * ((x > y) - (x < y));
        x = a.n % a.d;
        y = b.n % b.d;
        if (!x || !y) return sign * ((x > y) - (x < y));
        a = (Q){a.d, x};
        b = (Q){b.d, y};
        sign = -sign;
    }
}
#endif
