"""Independent coefficient comparison and exact polynomial identities."""

from fractions import Fraction as Q
from math import comb, factorial

from .explicit import coefficients
from .poly import (ONE, ZERO, add, derivative, integral, mul, reject, require,
                   scale, value, weight)
from .recurrence import family

FAMILIES = (("T", 0, 0), ("U", 0, 0), ("P", 0, 0)) + tuple(
    ("J", a, b) for a in range(4) for b in range(4))
PAIRS = ((-1, 1), (Q(-2, 3), Q(1, 5)), (Q(3, 4), Q(-5, 7)),
         (Q(11, 10), 0), (Q(1, 2), Q(1, 2)), (1, 1))
POINTS = (-1, Q(-5, 6), Q(-1, 4), 0, Q(2, 7), Q(7, 8), 1, Q(4, 3))


def norm(kind, n, a=0, b=0):
    """Squared norms. Both Chebyshev measures are divided by pi."""
    if kind == "T" and n == 0:
        return Q(1)
    if kind in ("T", "U"):
        return Q(1, 2)
    if kind == "P":
        return Q(2, 2*n + 1)
    return Q(2**(a+b+1) * factorial(n+a) * factorial(n+b),
             (2*n+a+b+1) * factorial(n) * factorial(n+a+b))


def compare(p, q, n):
    require(len(p) == len(q) == n+1 and p[-1] and p == q,
            f"oracle disagreement in degree {n}")


def polynomials():
    for kind, a, b in FAMILIES:
        for n, p in enumerate(family(kind, 17, a, b)):
            compare(p, coefficients(kind, n, a, b), n)
            yield dict(family=kind, alpha=a, beta=b, n=n, coefficients=p,
                       norm2=norm(kind, n, a, b))


def inner(product, kind, a, b):
    if kind in ("T", "U"):
        # Normalised arcsine moments. The U measure has an extra 1-x^2.
        if kind == "U":
            product = mul(product, (1, 0, -1))
        return sum(product[i] * Q(comb(i, i//2), 2**i)
                   for i in range(0, len(product), 2))
    return integral(mul(product, weight(a, b)))


def gram_entry(p, q, expected, kind, a, b):
    actual = inner(mul(p, q), kind, a, b)
    require(actual == expected, f"Gram entry for {kind}({a},{b})")
    return actual


def orthogonality():
    for kind, a, b in FAMILIES:
        rows = family(kind, 12, a, b)
        for m, p in enumerate(rows):
            for n, q in enumerate(rows):
                expected = norm(kind, n, a, b) if m == n else Q(0)
                actual = gram_entry(p, q, expected, kind, a, b)
                yield dict(family=kind, alpha=a, beta=b, m=m, n=n, integral=actual)


def check_kernel(p, following, h, kernel):
    # Compare every coefficient of x^i y^j. The kernel is symmetric.
    factor = p[-1] / (h * following[-1])
    extended = p + (Q(0),)
    for i in range(len(following)):
        for j in range(i):
            lhs = kernel[i-1, j] - (kernel.get((i, j-1), 0) if j else 0)
            rhs = factor * (following[i]*extended[j] - extended[i]*following[j])
            require(lhs == rhs, f"kernel degree {len(p)-1}, term {i},{j}")
    return factor


def diagonal(p, q, factor, x, total):
    rhs = factor * (value(derivative(q), x) * value(p, x)
                    - value(derivative(p), x) * value(q, x))
    require(total == rhs, "confluent kernel mismatch")


def kernels():
    for kind, a, b in FAMILIES:
        rows = family(kind, 17, a, b)
        kernel = {}
        sums = [Q(0)] * len(PAIRS)
        for n, (p, q) in enumerate(zip(rows, rows[1:])):
            h = norm(kind, n, a, b)
            for i, u in enumerate(p):
                for j, v in enumerate(p):
                    kernel[i, j] = kernel.get((i, j), 0) + u*v/h
            factor = check_kernel(p, q, h, kernel)
            for t, (x, y) in enumerate(PAIRS):
                sums[t] += value(p, x) * value(p, y) / h
                if x == y:
                    diagonal(p, q, factor, x, sums[t])
                else:
                    det = value(q, x)*value(p, y) - value(p, x)*value(q, y)
                    require((x-y) * sums[t] == factor * det, "kernel mismatch")
                yield dict(family=kind, alpha=a, beta=b, n=n, x=x, y=y,
                           kernel=sums[t], factor=factor)


def composition(outer, inner_poly, expected):
    result = (0,)
    for c in reversed(outer):
        result = add(mul(result, inner_poly), (c,))
    require(result == expected, "composition mismatch")


def pell(t, u):
    result = add(mul(t, t), mul((1, 0, -1), mul(u, u)))
    require(result == ONE, "Pell mismatch")


def chebyshev():
    t = family("T", 16)
    u = (ZERO,) + family("U", 15)
    for n, p in enumerate(t):
        pell(p, u[n])
        yield dict(identity="Pell", n=n, constant=1)
        for m, q in enumerate(t):
            composition(q, p, coefficients("T", m*n))
            yield dict(identity="composition", m=m, n=n, degree=m*n)


def clenshaw(c, x):
    """Evaluate a Chebyshev series with the full constant term c[0]."""
    b1 = b2 = 0
    for coefficient in c[:0:-1]:
        b1, b2 = coefficient + 2*x*b1 - b2, b1
    return c[0] + x*b1 - b2


def backward_poly(c):
    b1 = b2 = ZERO
    for coefficient in c[:0:-1]:
        b1, b2 = add(add((coefficient,), mul((0, 2), b1)), scale(b2, -1)), b1
    return add(add((c[0],), mul((0, 1), b1)), scale(b2, -1))


def series_check(c, direct):
    require(backward_poly(c) == direct, "Clenshaw polynomial mismatch")
    values = tuple(clenshaw(c, x) for x in POINTS)
    require(values == tuple(value(direct, x) for x in POINTS), "Clenshaw values")
    return values


def series():
    basis = [coefficients("T", j) for j in range(17)]
    for n in range(17):
        # The unit vectors establish equivalence for every choice of c by linearity.
        columns = [tuple(int(i == j) for i in range(n+1)) for j in range(n+1)]
        columns.append(tuple(Q((-1)**k * (3*k+1), k+2) for k in range(n+1)))
        for c in columns:
            direct = ZERO
            for ck, p in zip(c, basis):
                direct = add(direct, scale(p, ck))
            values = series_check(c, direct)
            yield dict(n=n, c=c, monomials=direct, x=POINTS, values=values)


def mutations():
    killed = 0
    for kind, a, b in FAMILIES:
        rows = family(kind, 17, a, b)
        for n, p in enumerate(rows):
            ref = coefficients(kind, n, a, b)
            for i in range(n+1):
                damaged = p[:i] + (p[i] + Q(1, 7),) + p[i+1:]
                killed += reject(compare, damaged, ref, n)
        killed += reject(gram_entry, rows[0], rows[2], 1, kind, a, b)
        h = norm(kind, 0, a, b)
        killed += reject(check_kernel, rows[0], rows[1], h, {(0, 0): 2/h})
        killed += reject(diagonal, rows[0], rows[1], 1/(h*rows[1][-1]), 1, 0)
    t = family("T", 16)
    for n in range(1, 17):
        killed += reject(pell, t[n], t[n-1] if n > 1 else ZERO)
        killed += reject(composition, t[n], t[1], t[n-1])
        killed += reject(series_check, (1,) + (0,)*(n-1) + (1,), t[n])
    return killed
