#ifndef ITC_EXACT_H
#define ITC_EXACT_H
#include <stdint.h>
#include <stdbool.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <limits.h>

typedef __int128 I;
typedef struct { I n, d; } Q;

static unsigned line_no;
static _Noreturn void fail(void) {
    fprintf(stderr, "rejected at line %u\n", line_no);
    exit(EXIT_FAILURE);
}
#define CHECK(expr) do { if (!(expr)) fail(); } while (0)

/* Allow a symmetric interval so that negation and absolute value are total. */
static inline I checked_i(I a) {
    CHECK(a >= -((((I)1 << 126) - 1) * 2 + 1));
    return a;
}
static inline I iadd(I a, I b) {
    I c;
    if (__builtin_add_overflow(a, b, &c)) fail();
    return checked_i(c);
}
static inline I imul(I a, I b) {
    I c;
    if (__builtin_mul_overflow(a, b, &c)) fail();
    return checked_i(c);
}
static inline I iabsq(I n) {
    return n < 0 ? -checked_i(n) : n;
}
static inline I gcdq(I a, I b) {
    a = iabsq(a);
    b = iabsq(b);
    while (b != 0) {
        I r = a % b;
        a = b;
        b = r;
    }
    return a;
}
static inline Q q(I n, I d) {
    checked_i(n);
    CHECK(checked_i(d) != 0);
    if (d < 0) { n = -n; d = -d; }
    I g = gcdq(n,d);
    return (Q){n/g, d/g};
}
static inline Q z(I n) { return (Q){checked_i(n),1}; }
static inline Q neg(Q a) { return (Q){-checked_i(a.n), a.d}; }
static inline Q add(Q a, Q b) {
    I g = gcdq(a.d, b.d);
    return q(iadd(imul(a.n,b.d/g), imul(b.n,a.d/g)), imul(a.d/g,b.d));
}
static inline Q sub(Q a, Q b) { return add(a,neg(b)); }
static inline Q mul(Q a, Q b) {
    I g = gcdq(a.n,b.d), h = gcdq(b.n,a.d);
    return q(imul(a.n/g,b.n/h), imul(a.d/h,b.d/g));
}
static inline Q divq(Q a, Q b) { return mul(a,q(b.d,b.n)); }
static inline int cmp(Q a, Q b) {
    I g = gcdq(a.d,b.d), x = imul(a.n,b.d/g), y = imul(b.n,a.d/g);
    return (x > y) - (x < y);
}
static inline bool eq(Q a, Q b) { return a.n == b.n && a.d == b.d; }
static inline int integer(Q a, int lo, int hi) {
    CHECK(a.d == 1 && a.n >= lo && a.n <= hi);
    return (int)a.n;
}
static inline Q power(Q a, int k) {
    CHECK(k >= 0);
    Q y = z(1);
    while (k) {
        if (k & 1) y = mul(y,a);
        k >>= 1;
        if (k) a = mul(a,a);
    }
    return y;
}
#endif
