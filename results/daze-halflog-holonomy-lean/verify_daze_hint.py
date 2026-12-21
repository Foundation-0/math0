#!/usr/bin/env python3
"""Finite certificates in Z, Q and Gaussian rationals. Ascending coefficients.
Analytic continuation, limits and infinite-dimensional claims need proofs.
The first failed check raises an exception, including under python -O.
"""
import ast
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb, factorial, prod
from pathlib import Path

counts = Counter()


def check(group, condition, label):
    if not condition:
        raise ArithmeticError(f"{group} failed: {label}")
    counts[group] += 1


def source_audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf8"))
    check("source", not any(isinstance(n, ast.Assert) for n in ast.walk(tree)),
          "bare assertion found")
    check("source", not any(isinstance(n, ast.Constant) and
                            isinstance(n.value, (float, complex)) for n in ast.walk(tree)),
          "inexact numeric literal found")


@dataclass(frozen=True)
class G:
    """Gaussian rational. No coercion from floating point."""
    a: Q
    b: Q = Q(0)

    def __post_init__(self):
        for name in ("a", "b"):
            value = getattr(self, name)
            if not isinstance(value, (int, Q)):
                raise TypeError(f"non-rational component {value}")
            object.__setattr__(self, name, Q(value))

    def bar(self):
        return G(self.a, -self.b)

    def norm2(self):
        return self.a**2 + self.b**2

    def __add__(self, w):
        w = gaussian(w)
        return G(self.a + w.a, self.b + w.b)

    __radd__ = __add__

    def __neg__(self):
        return G(-self.a, -self.b)

    def __sub__(self, w):
        return self + (-w)

    def __rsub__(self, w):
        return (-self) + w

    def __mul__(self, w):
        w = gaussian(w)
        return G(self.a*w.a - self.b*w.b, self.b*w.a + self.a*w.b)

    __rmul__ = __mul__

    def __truediv__(self, w):
        w = gaussian(w)
        if w == ZERO:
            raise ZeroDivisionError("Gaussian rational pole")
        return self * w.bar() * (Q(1) / w.norm2())

    def __pow__(self, n):
        if n < 0:
            return (ONE / self)**(-n)
        return prod([self]*n, start=ONE)


def gaussian(x):
    return x if isinstance(x, G) else G(x)


ZERO, ONE, I = G(0), G(1), G(0, 1)


def mat(n, f):
    return tuple(tuple(f(j, k) for k in range(n)) for j in range(n))


def diag(d):
    return mat(len(d), lambda j, k: gaussian(d[j]) if j == k else ZERO)


def add(a, b):
    return mat(len(a), lambda j, k: a[j][k] + b[j][k])


def neg(a):
    return mat(len(a), lambda j, k: -a[j][k])


def mul(a, b):
    n = len(a)
    return mat(n, lambda j, k: sum(a[j][l]*b[l][k] for l in range(n)))


def adj(a):
    return mat(len(a), lambda j, k: a[k][j].bar())


def det(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**j * x * det(tuple(row[:j] + row[j+1:] for row in a[1:]))
               for j, x in enumerate(a[0]))


def dv(v, z):
    e = diag([1]*len(z))
    return det(add(e, neg(mul(v, diag(z))))) / prod(1 + x for x in z)


def cayley():
    g = "Cayley"
    e = diag([1, 1])
    swap = ((ZERO, ONE), (ONE, ZERO))
    unit = ((G(Q(3, 5)), G(0, Q(4, 5))), (G(Q(4, 5)), G(0, Q(-3, 5))))
    a = G(Q(3, 5), Q(4, 5))
    for v in (e, neg(e), swap, unit, diag((I, a))):
        check(g, mul(adj(v), v) == e, "unitarity")
        phase = det(neg(v))
        check(g, phase.norm2() == 1, "phase")
        for p, q in ((2, 3), (Q(3, 2), Q(7, 3)), (Q(5, 4), Q(11, 10))):
            for d in range(-2, 3):
                z = (a*Q(p)**d, I*Q(q)**d)
                if v == unit:
                    check(g, mul(v, diag(z)) != mul(diag(z), v), "noncommuting witness")
                z1 = tuple(ONE/x.bar() for x in z)
                value = dv(v, z)
                check(g, dv(v, z1) == phase*value.bar(), "reflection")
                if d:
                    check(g, value != ZERO, "strict gap")
                inv = diag([ONE/(1+x) for x in z])
                lhs = mul(add(e, neg(mul(v, diag(z)))), inv)
                rhs = add(e, neg(mul(add(v, e), mul(diag(z), inv))))
                check(g, lhs == rhs and det(lhs) == value, "taming")
                if v == neg(e):
                    check(g, lhs == e and value == ONE, "antiperiodic vacuum")
                for x in z:
                    r = Q(3, 5)
                    theta = (x-r)/(1-r*x)
                    check(g, (1-theta.norm2())*(1-r*x).norm2() ==
                          (1-r*r)*(1-x.norm2()), "Julia defect")
    z = (2*a, I*3)
    mirror = tuple(ONE/x.bar() for x in z)
    check(g, dv(unit, mirror) != det(neg(unit))*dv(unit, z), "missing conjugate")
    bad = diag((2, 1))
    check(g, dv(bad, mirror) != det(neg(bad))*dv(bad, z).bar(), "nonunitary")
    check(g, dv(swap, (G(2), G(Q(1, 2)))) == ZERO, "mixed moduli")
    for sign in (-1, 1):
        check(g, 1-sign*(-1) == (0 if sign == -1 else 2), "hidden mode vs pole")
        try:
            dv(diag([sign]), (-ONE,))
        except ZeroDivisionError:
            check(g, True, "singular denominator rejected")
        else:
            raise ArithmeticError("unregularized denominator accepted")


def transports():
    g = "transport"
    for w in (G(Q(1, 2)), G(0, Q(1, 3)), G(Q(1, 5), Q(1, 7))):
        # Pull u=w² back to the cover. The deck involution is w -> -w.
        u = w*w
        z = (1-u)/(1+u)
        check(g, dv(diag([1]), (z,)) == u and (z-1)/(z+1) == -u, "scalar Cayley")
        check(g, dv(diag([-1]), (z,)) == ONE, "scalar vacuum")
        check(g, ((1+u.bar())/(1-u.bar())) == ONE/z.bar(), "u -> -conj u")
        for m in range(1, 8):
            check(g, (-w)**(2*m) == u**m and (-w)**m == (-1)**m*w**m,
                  f"deck action at order {m}")
            check(g, (-w)**(-2) == ONE/u and (-w)**(-m) == (-1)**m*w**(-m),
                  f"pole and half-pole {m}")
            check(g, ((-w)**m == w**m) == (m % 2 == 0), "parity only")
    check(g, (-1)**1 == (-1)**3 and (-1)**2 == (-1)**0, "lost multiplicity")
    check(g, dv(diag([1]), (ONE,)) == ZERO and det(diag([2])) != ZERO,
          "unrelated H=[2] has no zero eigenvector despite simple D zero")
    # Real symmetric pencil with x+iy=v². Rational lifts sample a semicircle.
    for v in (ONE, G(Q(3, 5), Q(4, 5)), I, G(Q(-3, 5), Q(4, 5)), -ONE):
        for m in range(1, 6):
            h = v**m
            x, y = (h*h).a, (h*h).b
            c, s = h.a, h.b
            a = ((x, y), (y, -x))
            check(g, c*c+s*s == 1 and (x*c+y*s, y*c-x*s) == (c, s), "Berry line")
            check(g, mul(a, a) == ((1, 0), (0, 1)) and det(a) == -1,
                  "nonzero loop gap")
            check(g, det(((x+3, y), (y, 3-x))) == 8, "shift removes zero energy")
            check(g, (-v)**m == (-1)**m*h and (-h)**2 == h**2, "eigenline deck")
    for a, b, c, d, e, f in ((2, 3, 5, -7, 11, 13), (0, 1, 2, 2, 4, 9),
                              (Q(1, 5), 0, 0, 0, 0, 1)):
        skew = ((0, a, b, c), (-a, 0, d, e), (-b, -d, 0, f), (-c, -e, -f, 0))
        check(g, det(skew) == (a*f-b*e+c*d)**2, "Pfaffian square")
    # Genuine Cayley transform of H-tI with repeated eigenvalue.
    for t in map(Q, (-1, 0, 1, 2, 3, 4)):
        h = [G(lam-t) for lam in (1, 1, 3)]
        b = [(r-I)/(r+I) for r in h]
        check(g, all(x.norm2() == 1 for x in b), "unitary spectral Cayley")
        check(g, [1+x for x in b] == [2*r/(r+I) for r in h], "kernel factor")
        check(g, b.count(-ONE) == h.count(ZERO), "seam multiplicity")
    for u in (I, G(Q(1, 2)), G(Q(-2, 3))):
        r = diag((-ONE/u, -ONE/u, ONE/(2-u)))
        p = diag((1, 1, 0))
        analytic = diag((0, 0, ONE/(2-u)))
        check(g, add(r, mul(diag([ONE/u]*3), p)) == analytic, "simple resolvent pole")
        check(g, mul(diag([-u, -u, 2-u]), r) == diag([1]*3), "inverse")
        check(g, mul(p, p) == p and det(diag([-u, -u, 2-u])) == u**2*(2-u),
              "rank two versus simple pole")


def poly_mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for j, x in enumerate(a):
        for k, y in enumerate(b):
            out[j+k] += x*y
    return tuple(out)


def poly_factors(factors):
    p = (1,)
    for f in factors:
        p = poly_mul(p, f)
    return p


def at(p, x):
    return sum(a*x**k for k, a in enumerate(p))


def translate(p, x):
    """Coefficients of p(X+x)."""
    return tuple(sum(comb(j, k)*p[j]*x**(j-k) for j in range(k, len(p)))
                 for k in range(len(p)))


def delays():
    g = "delay"
    v = ((0, 1, 0), (1, 0, 0), (0, 0, 1))

    def boundary(x):
        return mat(3, lambda j, k: int(j == k)-v[j][k]*x**(k+1))

    p = poly_mul((1, 0, 0, -1), (1, 0, 0, -1))
    # Both sides have degree at most 6 since column k contributes degree <= k+1.
    for x in range(-3, 4):
        check(g, det(boundary(x)) == at(p, x), "cycle determinant interpolation")
    check(g, translate(p, 1)[:3] == (0, 0, 9), "order two")
    check(g, prod(1+1**k for k in (1, 2, 3)) == 8, "regular denominator")
    check(g, boundary(1) == ((1, -1, 0), (-1, 1, 0), (0, 0, 0)), "kernel plane")
    kers = ((1, 1, 0), (0, 0, 1))
    d = mat(3, lambda j, k: -v[j][k]*(k+1))
    form = mat(2, lambda a, b: sum(kers[a][j]*d[j][k]*kers[b][k]
                                   for j in range(3) for k in range(3)))
    check(g, form == ((-3, 0), (0, -3)), "crossing form")
    check(g, translate((1, 1), -1) == (0, 1), "simple vacuum denominator zero")
    check(g, translate((0, 0, 1), 0) == (0, 0, 1), "scalar tangency, nullity one")
    for h in (Q(1, 2), Q(1, 7)):
        check(g, diff(lambda x: det(boundary(x)), 2, h, Q(1)) ==
              sum(c*h**k*(2**k-2) for k, c in enumerate(translate(p, 1)) if k >= 2),
              "determinant stencil")
    check(g, 2*translate(p, 1)[2] == 18, "scaled second jet")

    for eta in ((ONE, I, G(2)), (G(2, 1), G(3), G(0, -4))):
        norm = sum(x.norm2() for x in eta)
        w = [x.norm2()/norm for x in eta]
        proj = mat(3, lambda j, k: eta[j]*eta[k].bar()/norm)
        e = diag([1]*3)
        v = add(add(proj, proj), neg(e))
        check(g, mul(adj(v), v) == e and mul(proj, proj) == proj, "rank one")
        for x in (G(2), G(Q(1, 3)), I*2, G(Q(3, 5), Q(4, 5))):
            z = [x**k for k in (1, 2, 3)]
            check(g, dv(v, z) == sum(r*((1-u)/(1+u)) for r, u in zip(w, z)),
                  "rank-one relative determinant")
        # Differentiate numerator by column multilinearity using z_j'=-L_j at 0.
        terms = []
        for k in range(3):
            terms.append(det(mat(3, lambda a, b: v[a][b]*(k+1) if b == k
                                 else e[a][b]-v[a][b])))
        check(g, det(add(e, neg(v))) == ZERO and sum(terms)/8 ==
              G(sum((k+1)*r for k, r in enumerate(w))/2), "rank-one slope")


def walls():
    g = "W1-W5"
    # W1. For s=1, |z_p|²=1/p. Square delays admit rational loads.
    check(g, dv(diag([1, -1]), (G(Q(1, 2)), G(Q(1, 3)))) == G(Q(1, 3)),
          "regular finite sample at s=1 for bases 4,9")
    primes = (2, 3, 5, 7, 11, 13, 17, 19)
    check(g, all(0 < Q(1, p) < 1 for p in primes), "strict prime contraction")
    check(g, prod((1-Q(1, p*p))/(1-Q(1, p)) for p in primes) ==
          prod(1+Q(1, p) for p in primes), "finite shifted Euler ratio at 1")
    # W2. Rational coefficients of pi^-1 and pi^-2 after Gamma recurrence.
    c1, c2 = Q(-1, 4), Q(1, 4)*Q(-3, 4)
    check(g, c2 == Q(-3, 16) and c2/c1**2 == -3, "chi recurrence coefficients")
    # W3 and W5. X=16^(1/2-s). The actual Dirichlet polynomial is P(X).
    p = poly_factors(((1, 0, 1), (-2, 1), (-1, 2)))
    check(g, p == (2, -5, 4, -5, 2) and p == p[::-1], "reciprocal polynomial")
    for root in (I, -I, G(2), G(Q(1, 2))):
        jet = translate(p, root)
        check(g, jet[0] == ZERO and jet[1] != ZERO, "simple algebraic root")
    for sigma, x in ((Q(1, 4), Q(2)), (Q(3, 4), Q(1, 2))):
        check(g, Q(2)**int(4*(Q(1, 2)-sigma)) == x and at(p, x) == 0, "off-line")
    for x in (ONE, -ONE, I, -I, G(Q(3, 5), Q(4, 5)), G(Q(-5, 13), Q(12, 13))):
        y = x+ONE/x
        check(g, x.norm2() == 1 and y.b == 0 and 5-2*y.a >= 1 and
              -at(p, x)/x**2 == y*(5-2*y), "same line signs, extra complex roots")
    # W4. A reflected rational quotient can hide a pole of its reciprocal.
    rho = G(Q(3, 4), 2)
    alpha = 1-rho.bar()
    n = poly_mul((-rho, 1), (-rho.bar(), 1))
    d = poly_mul((-alpha, 1), (-alpha.bar(), 1))
    check(g, at(n, rho) == ZERO and at(d, rho) != ZERO and at(d, alpha) == ZERO,
          "hidden pole of inverse")
    for t in range(-5, 6):
        s = G(Q(1, 2), t)
        check(g, (at(n, s)/at(d, s)).norm2() == 1, "modulus on line")
        for sigma in (Q(3, 4), Q(1), Q(2)):
            s = G(sigma, t)
            check(g, (s-rho).norm2()-(s-alpha).norm2() ==
                  (1-2*rho.a)*(2*sigma-1), "Blaschke identity")
    # W5. Real-axis observations ignore these positive factors.
    for c in (Q(1), Q(1, 4)):
        q = (c*c, 0, 1)
        bi = poly_mul((-1, 0, 1), q)
        check(g, all(at(q, z) == ZERO and at(bi, z) == ZERO for z in (I*c, -I*c)),
              "conjugate pair")
        for t in [Q(k, 5) for k in range(-12, 13)]:
            check(g, at(q, t) > 0 and at(bi, t) == (t*t-1)*at(q, t), "line factor")
            check(g, t == 0 or t*t > 0 and t*t == (-t)**2, "invisible double root")
    check(g, translate((4, -4, 1), 2) == (0, 0, 1), "order exactly two")


def row(r, k):
    return (-1)**k*comb(r, k)


def diff(f, r, h, x):
    return sum(row(r, k)*f(x+k*h) for k in range(r+1))


def pascal():
    g = "Pascal"
    fib, signed = [1, 1], [1, 1]
    for n in range(2, 25):
        fib.append(fib[-1]+fib[-2])
        signed.append(signed[-1]-signed[-2])
    for n in range(25):
        check(g, sum(comb(n-k, k) for k in range(n//2+1)) == fib[n],
              "Fibonacci shallow diagonal")
        check(g, sum(row(n-k, k) for k in range(n//2+1)) == signed[n%6],
              "signed period six")
    p = mat(13, row)
    check(g, mul(p, p) == mat(13, lambda j, k: int(j == k)), "signed involution")
    for n in range(13):
        inds = range(n+1)
        check(g, all(row(n, n-k) == (-1)**n*row(n, k) for k in inds), "reversal")
        cols = [poly_factors([(1, 1)]*(n-k)+[(1, -1)]*k) for k in inds]
        a = mat(n+1, lambda j, k: cols[k][j])
        check(g, mul(a, a) == mat(n+1, lambda j, k: (2**n)*int(j == k)),
              "Krawtchouk square")
        check(g, all(a[n-j][k] == (-1)**k*a[j][k] for j in inds for k in inds)
              and cols[n] == p[n][:n+1], "Krawtchouk reversal")
        check(g, a == mat(n+1, lambda j, k: sum(comb(n-l, j-l)*2**l*row(k, l)
                                                 for l in range(j+1))), "Pascal factor")
        for m in inds:
            moment = sum(row(n, k)*k**m for k in inds)
            check(g, moment == ((-1)**n*factorial(n) if n == m else 0), "moment")
        # f(t0+x)=x^n*(3/5-2x+7x²). Recover all leading jets through n.
        t0 = Q(-1, 3)
        c = (Q(3, 5), -2, 7)

        def f(x):
            return (x-t0)**n*at(c, x-t0)

        for r in inds:
            coeffs = [a*sum(row(r, k)*k**(n+j) for k in range(r+1))
                      for j, a in enumerate(c)]
            scaled = [0]*(n-r) + coeffs
            check(g, scaled[0] == (0 if r < n else (-1)**n*factorial(n)*c[0]),
                  "constant coefficient of normalized difference")
            for h in (Q(1, 2), Q(-2, 7)):
                obs = diff(f, r, h, t0)
                check(g, obs/h**r == at(scaled, h), "jet polynomial with tail")
                check(g, diff(f, r, -h, t0+r*h) == (-1)**r*obs, "shifted reversal")
                check(g, diff(f, r, -h, t0+r*h/2) ==
                      (-1)**r*diff(f, r, h, t0-r*h/2), "centered reversal")
                samples = [f(t0+k*h) for k in range(r+1)]
                for _ in range(r):
                    samples = [a-b for a, b in zip(samples, samples[1:])]
                check(g, samples == [obs], "iterated signed difference")
    for h in (Q(1), Q(1, 5), Q(-2, 7)):
        check(g, diff(lambda x: x*x, 1, h, 0) == -h*h != 0, "false vanishing tower")
        check(g, diff(lambda x: x+x*x, 1, -h, 0) !=
              -diff(lambda x: x+x*x, 1, h, 0), "false fixed-base parity")


def hankel():
    g = "Hankel"
    roots = (-2, 1, 3)
    weights = (2, 1, 3)
    factors = [(-x, 1) for x, w in zip(roots, weights) for _ in range(w)]
    p = poly_factors(factors)
    dp = tuple(j*p[j] for j in range(1, len(p)))
    mu = [sum(w*x**k for x, w in zip(roots, weights)) for k in range(7)]
    for x, w in zip(roots, weights):
        shifted = translate(p, x)
        check(g, shifted[:w] == (0,)*w and shifted[w] != 0, "multiplicity")
        check(g, translate(dp, x)[w-1] == w*shifted[w], "log derivative residue")
    for y in (Q(0), Q(2), Q(7, 2), Q(-3)):
        check(g, Q(at(dp, y), at(p, y)) == sum(w/(y-x) for x, w in zip(roots, weights)),
              "log derivative expansion")
    v = mat(3, lambda j, k: roots[k]**j)
    h = mat(3, lambda j, k: mu[j+k])
    check(g, h == mat(3, lambda j, k: sum(v[j][r]*weights[r]*v[k][r] for r in range(3))),
          "Vandermonde factorization")
    check(g, det(h) == det(v)**2*prod(weights) != 0, "rank three")
    check(g, det(mat(4, lambda j, k: mu[j+k])) == 0 and mu[0] == 6, "rank vs mass")
    locator = poly_factors([(-x, 1) for x in roots])
    check(g, all(sum(locator[j]*mu[j+k] for j in range(4)) == 0 for k in range(4)),
          "locator recurrence")
    for j, weight in enumerate(weights):
        numer = mat(3, lambda a, b: mu[a] if b == j else v[a][b])
        check(g, Q(det(numer), det(v)) == weight, "Vandermonde weight recovery")
    pair = mat(2, lambda j, k: I**(j+k)+(-I)**(j+k))
    check(g, pair == diag([2, -2]) and det(pair) == G(-4), "nonreal Hankel obstruction")


def boundary_checks():
    g = "boundary"
    for z in (ONE, -ONE, I, G(Q(3, 5), Q(-4, 5)), G(Q(-7, 25), Q(24, 25))):
        for r in (Q(0), Q(1, 4), Q(2, 3), Q(15, 16)):
            den = (1+r*z).norm2()
            check(g, ((1-r*z)/(1+r*z)).a == (1-r*r)/den, "Poisson kernel")
            gap = 4*den-(1+r)**2*(1+z).norm2()
            check(g, gap == 2*(1-r)**2*(1-z.a) >= 0, "radial bound")
            if z == -ONE:
                check(g, ((1-r*z)/(1+r*z)).a == (1+r)/(1-r), "seam blowup")
            for m in range(7):
                coeff = sum(row(m, k)*z**k for k in range(m+1))
                check(g, coeff == (1-z)**m, "translation symbol")
                u = r*z
                b = (1-u)/(1+u)
                check(g, (1+u)**m*b**m == (1-u)**m, "homogeneous Cayley")
    # A nontrivial rank-one kernel at phases z and conjugate(z).
    z = G(Q(3, 5), Q(4, 5))
    pair = (z, z.bar())
    v = ((ZERO, ONE), (ONE, ZERO))
    eta = tuple(ONE/(1+x) for x in pair)
    check(g, dv(v, pair) == ZERO and eta[0] == pair[1]*eta[1]
          and eta[1] == pair[0]*eta[0], "boundary restoration")
    lengths = (2, 5)
    slope = sum(L*x/(1+x)**2 for L, x in zip(lengths, pair))
    check(g, slope == G(sum(L*y.norm2() for L, y in zip(lengths, eta))),
          "radial derivative equals twice mass with unit source")
    # Models of the two series used in the infinite proof (L_j >= j²).
    for n in (1, 2, 8, 32):
        check(g, sum(j*j*Q(1, j*j) for j in range(1, n+1)) == n,
              "mass lower bound")
        check(g, sum(Q(1, j*j) for j in range(1, n+1)) < 2, "finite trace norm bound")
    # Simultaneous reference and physical modes can have equal orders.
    for n in range(5):
        for d in range(5):
            check(g, Q(-1)**(n-d) == (-1)**n*(-1)**d, "relative character")
    # Finite sign data and finite jets can agree after inserting complex roots.
    nodes = (-2, 0, 3)
    a = poly_factors([(-x, 1) for x in nodes for _ in range(2)])
    q = list(poly_mul(a, a))
    q[0] += 1
    check(g, all(translate(q, x)[:4] == (1, 0, 0, 0) for x in nodes)
          and q[-1] == 1, "invisible through third jet")
    for k in range(-6, 7):
        t = Q(k, 2)
        check(g, at(q, t) == 1+at(a, t)**2 >= 1, "positive insertion")
    # Finite matrix form of the rank-one inverse identity.
    vcol = (G(1), I)
    wrow = (Q(1, 3), Q(1, 5))
    prod_vw = mat(2, lambda i, j: vcol[i]*wrow[j])
    d = ONE - sum(x*y for x, y in zip(vcol, wrow))
    a = add(diag((1, 1)), neg(prod_vw))
    inv = add(diag((1, 1)), mat(2, lambda i, j: prod_vw[i][j]/d))
    check(g, det(a) == d and mul(a, inv) == diag((1, 1)), "rank-one inverse")


def main():
    for test in (source_audit, cayley, transports, delays, walls, pascal, hankel, boundary_checks):
        test()
    for group, value in sorted(counts.items()):
        print(f"{group} {value}")
    print(f"PASS {sum(counts.values())} exact checks")


if __name__ == "__main__":
    main()
