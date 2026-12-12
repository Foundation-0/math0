#ifndef RAMCERT_POLYNOMIAL_H
#define RAMCERT_POLYNOMIAL_H

/* Include after defining the rejection routine die().  The public functions
 * take descending, monic coefficient vectors, including the leading one.
 * All arithmetic on certificate-sized values is exact or fails closed. */
#define POLY_MAX 32
typedef __int128 Z;

static inline Z add(Z x, Z y)
{
    Z z;
    if (__builtin_add_overflow(x, y, &z))
        die();
    return z;
}

static inline Z sub(Z x, Z y)
{
    Z z;
    if (__builtin_sub_overflow(x, y, &z))
        die();
    return z;
}

static inline Z mul(Z x, Z y)
{
    Z z;
    if (__builtin_mul_overflow(x, y, &z))
        die();
    return z;
}

static inline Z neg(Z x)
{
    return sub(0, x);
}

static inline int poly_sign(Z x)
{
    return (x > 0) - (x < 0);
}

static inline Z poly_abs(Z x)
{
    return x < 0 ? neg(x) : x;
}

static Z poly_gcd(Z a, Z b)
{
    a = poly_abs(a);
    b = poly_abs(b);
    while (b) {
        Z t = a % b;
        a = b;
        b = t;
    }
    return a;
}

/* Compare a/b with c/d by Euclidean division.  All arguments are positive.
 * Reciprocal steps reverse order and avoid products of large coefficients. */
static int poly_compare(Z a, Z b, Z c, Z d)
{
    int order = 1;
    for (;;) {
        Z q = a / b, t = c / d, r = a % b, s = c % d;
        if (q != t)
            return q > t ? order : -order;
        if (!r || !s)
            return order * ((r != 0) - (s != 0));
        a = b;
        b = r;
        c = d;
        d = s;
        order = -order;
    }
}

/* Sign of a + b sqrt(k).  Opposing signs require comparing |a|^2 and
 * k |b|^2, equivalently |a|/|b| and (k |b|)/|a|. */
static int poly_surd(Z a, Z b, Z k)
{
    int sa = poly_sign(a), sb = poly_sign(b);
    if (!a || !b || sa == sb)
        return a ? sa : sb;
    Z u = poly_abs(a), v = poly_abs(b);
    return sa * poly_compare(u, v, mul(k, v), u);
}

/* Internal storage in ascending order.  Degree -1 denotes zero. */
typedef struct {
    int degree;
    Z c[POLY_MAX + 1];
} SturmPoly;

static void poly_reduce(SturmPoly *a)
{
    while (a->degree >= 0 && !a->c[a->degree])
        --a->degree;
    Z content = 0;
    for (int i = a->degree; i >= 0 && content != 1; --i)
        content = poly_gcd(content, a->c[i]);
    if (content > 1)
        for (int i = 0; i <= a->degree; ++i)
            a->c[i] /= content;
}

static void poly_differentiate(SturmPoly *a)
{
    for (int i = 1; i <= a->degree; ++i)
        a->c[i - 1] = mul(i, a->c[i]);
    --a->degree;
    poly_reduce(a);
}

/* Negative Euclidean remainder up to a POSITIVE factor.  The sign of the
 * divisor moves into the quotient, preserving Sturm variations. */
static void poly_sturm_step(SturmPoly *a, const SturmPoly *b)
{
    if (b->degree <= 0) {
        a->degree = -1;
        return;
    }
    Z lead = b->c[b->degree];
    while (a->degree >= b->degree) {
        int offset = a->degree - b->degree;
        Z top = a->c[a->degree];
        Z g = poly_gcd(lead, top);
        Z scale = poly_abs(lead) / g;
        Z quotient = lead < 0 ? neg(top / g) : top / g;
        --a->degree;  /* leading terms cancel exactly */
        for (int i = 0; i <= a->degree; ++i) {
            Z x = mul(scale, a->c[i]);
            if (i >= offset)
                x = sub(x, mul(quotient, b->c[i - offset]));
            a->c[i] = x;
        }
        poly_reduce(a);
    }
    for (int i = 0; i <= a->degree; ++i)
        a->c[i] = neg(a->c[i]);
}

/* At side * sqrt(k), take the limit from OUTSIDE the interval.  This
 * handles multiple endpoint roots even when the entire chain vanishes. */
static int poly_outside(SturmPoly p, Z k, int side, int *root)
{
    int direction = 1;
    for (;;) {
        Z a = 0, b = 0;
        for (int i = p.degree; i >= 0; --i) {
            Z tmp = add(p.c[i], mul(k, b));
            b = a;
            a = tmp;
        }
        int sign = poly_surd(a, side == 1 ? b : neg(b), k);
        if (sign)
            return direction * sign;
        if (root)
            *root = 1;
        direction *= side;
        poly_differentiate(&p);
        if (p.degree < 0)
            die();
    }
}

typedef struct {
    int below, left, right, above;
} Bounds;

/* Distinct roots in the two open tails and at the two endpoints. */
static inline Bounds bounds(const Z *p, int n, int d)
{
    if (n < 0 || n > POLY_MAX || d < 2 || p[0] != 1)
        die();
    Z k = mul(4, d - 1);
    SturmPoly a = {.degree = n};
    for (int i = 0; i <= n; ++i)
        a.c[i] = p[n - i];
    SturmPoly b = a;
    poly_differentiate(&b);
    Bounds result = {0};
    int prev[4] = {0}, changes[4] = {0};
    for (;;) {
        int lead = poly_sign(a.c[a.degree]);
        int signs[4] = {
            a.degree % 2 ? -lead : lead,
            poly_outside(a, k, -1, a.degree == n ? &result.left : 0),
            poly_outside(a, k, 1, a.degree == n ? &result.right : 0),
            lead
        };
        for (int j = 0; j < 4; ++j) {
            if (prev[j] && prev[j] != signs[j])
                ++changes[j];
            prev[j] = signs[j];
        }
        if (b.degree < 0)
            break;
        poly_sturm_step(&a, &b);
        SturmPoly next = a;
        a = b;
        b = next;
    }
    result.below = changes[0] - changes[1];
    result.above = changes[2] - changes[3];
    return result;
}

/* Closed quadratic Jury test, batched over the REAL roots lambda of p.
 * In z = sqrt(d-1) u each normalized Bass quadratic is reciprocal with
 * constant 1.  The two endpoint inequalities 2 +/- lambda/sqrt(d-1) >= 0
 * hold together iff k - lambda^2 >= 0.  Test every pair at once via
 * H(t) = product(t + k - lambda^2).  All its roots are real, so it has no
 * positive roots iff all its coefficients are nonnegative.  This route is
 * independent of the Sturm chain and includes double roots at z = +/-1. */
static inline int jury(const Z *p, int n, int d)
{
    if (n < 0 || n > POLY_MAX || d < 2 || p[0] != 1)
        die();
    Z k = mul(4, d - 1);
    Z c[POLY_MAX + 1] = {0};
    /* (-1)^n p(sqrt(x)) p(-sqrt(x)) */
    for (int i = 0; i <= n; ++i) {
        for (int j = i % 2; j <= n; j += 2) {
            Z term = mul(p[i], p[j]);
            int index = (i + j) / 2;
            c[index] = j % 2 ? sub(c[index], term) : add(c[index], term);
        }
    }
    /* Horner shift x = t + k. */
    for (int i = 1; i <= n; ++i)
        for (int j = i; j > 0; --j)
            c[j] = add(c[j], mul(k, c[j - 1]));
    for (int i = 0; i <= n; ++i)
        if (c[i] < 0)
            return 0;
    return 1;
}

#endif
