#ifndef ITC_BOUNDS_H
#define ITC_BOUNDS_H
#include "exact.h"

static inline I ceil_pos(I a, I b) {
    CHECK(a >= 0 && b > 0);
    return iadd(a/b, a%b != 0);
}

/* Positive fixed point endpoints, in units of 2^-48. */
static inline void ln_fixed(Q m, I *lower, I *upper) {
    const I s = (I)1 << 48;
    CHECK(cmp(m,z(1)) >= 0 && cmp(m,z(2)) <= 0);
    I a = imul(m.n - m.d,s), b = iadd(m.n,m.d);
    I left = a/b, right = ceil_pos(a,b);
    I l2 = imul(left,left)/s, r2 = ceil_pos(imul(right,right),s);
    *lower = 0;
    *upper = 1; /* tail beyond degree 31 */
    for (int d = 1; d <= 31; d += 2) {
        *lower = iadd(*lower, imul(2,left)/d);
        *upper = iadd(*upper, ceil_pos(imul(2,right),d));
        left = imul(left,l2)/s;
        right = ceil_pos(imul(right,r2),s);
    }
}
static inline void log_bounds(Q x, Q *lo, Q *hi) {
    CHECK(x.n > 0);
    int e = 0;
    while (cmp(x,z(1)) < 0) { x = mul(x,z(2)); --e; }
    while (cmp(x,z(2)) >= 0) { x = divq(x,z(2)); ++e; }
    if (eq(x,z(1))) { *lo = *hi = z(e); return; }
    I u,v,l,h,scale = (I)1 << 32;
    ln_fixed(z(2), &u,&v);
    ln_fixed(x,&l,&h);
    *lo = add(z(e),q(imul(l,scale)/v,scale));
    *hi = add(z(e),q(ceil_pos(imul(h,scale),u),scale));
}
#endif
