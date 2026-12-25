#!/usr/bin/env python3
"""Exact oracle for the statements in README.md, independent of the Lean sources.

Everything is computed with int and fractions.Fraction. Complex numbers are pairs of rationals,
unit vectors and unit phases come from stereographic projection, analytic statements are checked as
identities of truncated power series with rational coefficients, and e^x is enclosed between rational
bounds. Prints a JSON certificate; any failed check ends the run with exit status 1.
"""

import hashlib
import json
import sys
from fractions import Fraction as Q
from math import isqrt

SEEDS = (1, 2, 3)
ZERO, ONE, TWO, HALF = Q(0), Q(1), Q(2), Q(1, 2)


class CheckFailed(Exception):
    pass


class Ledger:
    """Counts checks and hashes every label together with the exact values that were compared."""

    def __init__(self):
        self.counts = {}
        self.digest = hashlib.sha256()

    def _record(self, label, values):
        self.counts[label] = self.counts.get(label, 0) + 1
        self.digest.update((label + "|" + ";".join(show(v) for v in values) + "\n").encode())

    def equal(self, label, a, b):
        fa, fb = flat(a), flat(b)
        if len(fa) != len(fb) or any(x != y for x, y in zip(fa, fb)):
            raise CheckFailed(label)
        self._record(label, fa)

    def differ(self, label, a, b):
        fa, fb = flat(a), flat(b)
        if len(fa) != len(fb) or all(x == y for x, y in zip(fa, fb)):
            raise CheckFailed(label)
        self._record(label, fa + fb)

    def less(self, label, a, b):
        if not (type(a) is Q and type(b) is Q and a < b):
            raise CheckFailed(label)
        self._record(label, [a, b])

    def at_most(self, label, a, b):
        if not (type(a) is Q and type(b) is Q and a <= b):
            raise CheckFailed(label)
        self._record(label, [a, b])


def flat(x):
    if isinstance(x, (list, tuple)):
        return [z for y in x for z in flat(y)]
    if isinstance(x, G):
        return flat(x.re) + flat(x.im)
    if isinstance(x, S):
        return flat(x.c)
    if type(x) is int:
        return [Q(x)]
    if type(x) is Q:
        return [x]
    raise CheckFailed("inexact value of type " + type(x).__name__)


def show(q):
    return str(q.numerator) + "/" + str(q.denominator)


# ---------------------------------------------------------------- numbers


class G:
    """Gaussian rational. The parts may also be truncated power series."""

    __slots__ = ("re", "im")

    def __init__(self, re, im=ZERO):
        self.re, self.im = re, im

    def __add__(self, o):
        o = as_g(o)
        return G(self.re + o.re, self.im + o.im)

    __radd__ = __add__

    def __neg__(self):
        return G(-self.re, -self.im)

    def __sub__(self, o):
        return self + (-as_g(o))

    def __rsub__(self, o):
        return as_g(o) - self

    def __mul__(self, o):
        o = as_g(o)
        return G(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __rmul__ = __mul__

    def conj(self):
        return G(self.re, -self.im)

    def abs2(self):
        return self.re * self.re + self.im * self.im

    def inv(self):
        n = self.abs2()
        return G(self.re / n, -self.im / n)

    def __eq__(self, o):
        o = as_g(o)
        return self.re == o.re and self.im == o.im

    __hash__ = None


def as_g(x):
    return x if isinstance(x, G) else G(x if isinstance(x, S) else Q(x))


I = G(ZERO, ONE)
ORDER = 7


class S:
    """Power series in t with rational coefficients, truncated after t^(ORDER-1)."""

    __slots__ = ("c",)

    def __init__(self, c):
        self.c = (list(c) + [ZERO] * ORDER)[:ORDER]

    def __add__(self, o):
        o = as_s(o)
        return S([a + b for a, b in zip(self.c, o.c)])

    __radd__ = __add__

    def __neg__(self):
        return S([-a for a in self.c])

    def __sub__(self, o):
        return self + (-as_s(o))

    def __rsub__(self, o):
        return as_s(o) - self

    def __mul__(self, o):
        if isinstance(o, G):
            return NotImplemented
        o = as_s(o)
        return S([sum((self.c[j] * o.c[k - j] for j in range(k + 1)), ZERO) for k in range(ORDER)])

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = as_s(o)
        q = []
        for k in range(ORDER):
            q.append((self.c[k] - sum((q[j] * o.c[k - j] for j in range(k)), ZERO)) / o.c[0])
        return S(q)


    def deriv(self):
        """Derivative, correct up to t^(ORDER-2)."""
        return [Q(k) * self.c[k] for k in range(1, ORDER)]


def as_s(x):
    return x if isinstance(x, S) else S([Q(x)])


def exp_series(a):
    """e^{a t} for rational a."""
    out, term = [], ONE
    for k in range(ORDER):
        out.append(term)
        term = term * a / (k + 1)
    return S(out)


def cis_series(b):
    """(cos bt, sin bt) for rational b."""
    c, s, term = [], [], ONE
    for k in range(ORDER):
        sign = -ONE if k % 4 in (2, 3) else ONE
        c.append(sign * term if k % 2 == 0 else ZERO)
        s.append(sign * term if k % 2 == 1 else ZERO)
        term = term * b / (k + 1)
    return S(c), S(s)


def exp_bounds(x, terms=40):
    """Rational lo < e^x < hi for x > 0 with x < terms."""
    total, term = ZERO, ONE
    for k in range(terms):
        total += term
        term = term * x / (k + 1)
    return total, total + term / (1 - x / (terms + 1))


class Rng:
    """64-bit linear congruential generator on integers."""

    def __init__(self, seed):
        self.state = (seed * 0x9E3779B97F4A7C15 + 0x1234567) % 2**64

    def below(self, n):
        self.state = (self.state * 6364136223846793005 + 1442695040888963407) % 2**64
        return (self.state >> 33) % n

    def rat(self, size=6, den=5):
        return Q(self.below(2 * size + 1) - size, 1 + self.below(den))

    def nonzero(self, size=6, den=5):
        q = self.rat(size, den)
        return q if q != 0 else ONE

    def positive(self, size=6, den=5):
        return abs(self.nonzero(size, den))

    def radius(self):
        """Rational in (0, 1)."""
        d = 3 + self.below(7)
        return Q(1 + self.below(d - 1), d)

    def gauss(self):
        return G(self.rat(), self.rat())

    def phase(self):
        """Point of the unit circle other than 1."""
        t = self.nonzero()
        return G((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))

    def sphere(self, dim):
        """Rational point of the unit sphere in Q^dim, not a coordinate pole."""
        a = [self.nonzero(4, 3) for _ in range(dim - 1)]
        n = sum((x * x for x in a), ZERO)
        return [2 * x / (n + 1) for x in a] + [(n - 1) / (n + 1)]

    def unit(self, n):
        p = self.sphere(2 * n)
        return [G(p[2 * k], p[2 * k + 1]) for k in range(n)]


# ---------------------------------------------------------------- linear algebra


def eye(n):
    return [[G(ONE) if i == j else G(ZERO) for j in range(n)] for i in range(n)]


def mul(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), G(ZERO)) for j in range(len(b[0]))]
            for i in range(len(a))]


def add(a, b):
    return [[x + y for x, y in zip(r, s)] for r, s in zip(a, b)]


def sub(a, b):
    return [[x - y for x, y in zip(r, s)] for r, s in zip(a, b)]


def scale(c, a):
    return [[as_g(c) * x for x in r] for r in a]


def dagger(a):
    return [[a[i][j].conj() for i in range(len(a))] for j in range(len(a[0]))]


def apply(a, v):
    return [sum((x * y for x, y in zip(r, v)), G(ZERO)) for r in a]


def inner(u, v):
    return sum((x.conj() * y for x, y in zip(u, v)), G(ZERO))


def diag(d):
    return [[as_g(d[i]) if i == j else G(ZERO) for j in range(len(d))] for i in range(len(d))]


def det(a):
    """Gaussian elimination over Q(i)."""
    a = [list(r) for r in a]
    n, out = len(a), G(ONE)
    for k in range(n):
        p = next((i for i in range(k, n) if a[i][k] != 0), None)
        if p is None:
            return G(ZERO)
        if p != k:
            a[k], a[p] = a[p], a[k]
            out = -out
        out = out * a[k][k]
        piv = a[k][k].inv()
        for i in range(k + 1, n):
            f = a[i][k] * piv
            a[i] = [x - f * y for x, y in zip(a[i], a[k])]
    return out


def house(u, tau):
    """1 - tau u u^*."""
    n = len(u)
    return [[(ONE if i == j else ZERO) - tau * u[i] * u[j].conj() for j in range(n)]
            for i in range(n)]


def factor(u, r, ph):
    return house(u, ONE - r * ph)


# ---------------------------------------------------------------- family 1


def family_factors(L, rng):
    L.equal("determinant of a swap", det([[G(ZERO), G(ONE)], [G(ONE), G(ZERO)]]), G(-ONE))
    for n in (1, 2, 3, 4):
        for _ in range(6):
            u, r, ph = rng.unit(n), rng.radius(), rng.phase()
            uu = [[x * y.conj() for y in u] for x in u]
            h = factor(u, r, ph)
            v = [rng.gauss() for _ in range(n)]
            L.equal("unit vector", inner(u, u), G(ONE))
            L.equal("H u = r e^{i phi} u", apply(h, u), [r * ph * x for x in u])
            c = inner(u, v)
            perp = [x - c * y for x, y in zip(v, u)]
            L.equal("H v = v on the complement", apply(h, perp), perp)
            defect = sub(eye(n), scale(1 - r * r, uu))
            L.equal("H* H", mul(dagger(h), h), defect)
            L.equal("H H*", mul(h, dagger(h)), defect)
            hv = apply(h, v)
            L.equal("norm identity", inner(hv, hv).re, inner(v, v).re - (1 - r * r) * c.abs2())
            L.at_most("contraction", inner(hv, hv).re, inner(v, v).re)
            L.differ("r < 1 is not unitary", mul(dagger(h), h), eye(n))
            iso = factor(u, ONE, ph)
            L.equal("r = 1 is unitary", mul(dagger(iso), iso), eye(n))
            minus = factor(u, -ONE, ph)
            L.equal("r = -1 is unitary too", mul(dagger(minus), minus), eye(n))
            L.equal("r = -1, determinant", det(minus), G(ZERO) - ph)
            L.equal("determinant", det(h), r * ph)
            tau, x = rng.gauss(), [rng.gauss() for _ in range(n)]
            L.equal("determinant lemma", det(house(x, tau)), ONE - tau * inner(x, x))
            r2, ph2 = rng.radius(), rng.phase()
            L.equal("semigroup", mul(h, factor(u, r2, ph2)), factor(u, r * r2, ph * ph2))
            real = factor(u, r, G(ONE))
            L.equal("phi = 0 is Hermitian", dagger(real), real)
            L.at_most("phi = 0 is positive", ZERO, inner(v, apply(real, v)).re)
            L.at_most("phi = 0 is at most 1", inner(v, apply(real, v)).re, inner(v, v).re)
            L.equal("phi = pi, r = 1", factor(u, ONE, G(-ONE)), sub(eye(n), scale(2, uu)))
            L.equal("r = 0 is singular", det(factor(u, ZERO, ph)), G(ZERO))


def t_low(us, taus):
    t = []
    for k, (u, tau) in enumerate(zip(us, taus)):
        g = [inner(u, us[j]) for j in range(k)]
        row = [-tau * sum((g[j] * t[j][c] for j in range(k)), G(ZERO)) for c in range(k)]
        t = [r + [G(ZERO)] for r in t] + [row + [tau]]
    return t


def t_up(us, taus):
    t = []
    for k, (u, tau) in enumerate(zip(us, taus)):
        g = [inner(us[j], u) for j in range(k)]
        col = [-tau * sum((t[i][j] * g[j] for j in range(k)), G(ZERO)) for i in range(k)]
        t = [r + [c] for r, c in zip(t, col)] + [[G(ZERO)] * k + [tau]]
    return t


def check_wy(L, us, taus, unitary, radii=None):
    n, m = len(us[0]), len(us)
    U = [[us[k][i] for k in range(m)] for i in range(n)]
    left, right = eye(n), eye(n)
    for u, tau in zip(us, taus):
        left, right = mul(house(u, tau), left), mul(right, house(u, tau))
    low, up = t_low(us, taus), t_up(us, taus)
    L.equal("H_m ... H_1 = 1 - U T_low U*", left, sub(eye(n), mul(mul(U, low), dagger(U))))
    L.equal("H_1 ... H_m = 1 - U T_up U*", right, sub(eye(n), mul(mul(U, up), dagger(U))))
    L.equal("T_low is lower triangular", [low[i][j] for i in range(m) for j in range(i + 1, m)],
            [G(ZERO)] * (m * (m - 1) // 2))
    L.equal("T_up is upper triangular", [up[i][j] for i in range(m) for j in range(i)],
            [G(ZERO)] * (m * (m - 1) // 2))
    L.equal("diagonal of T", [low[k][k] for k in range(m)] + [up[k][k] for k in range(m)],
            list(taus) + list(taus))
    L.equal("T_up(tau) = T_low(conj tau)*", up, dagger(t_low(us, [t.conj() for t in taus])))
    prod = G(ONE)
    for u, tau in zip(us, taus):
        prod = prod * (ONE - tau * inner(u, u))
    L.equal("determinant of the product", [det(left), det(right)], [prod, prod])
    gram = mul(dagger(U), U)
    strict = [[gram[i][j] if j < i else G(ZERO) for j in range(m)] for i in range(m)]
    defects = [t + t.conj() - t.conj() * t * inner(u, u) for u, t in zip(us, taus)]
    if radii is not None:
        L.equal("defect is 1 - r^2", defects, [G(1 - r * r) for r in radii])
    delta = diag(defects)
    for name, t, s in (("low", low, strict), ("up", up, dagger(strict))):
        k = sub(eye(m), mul(s, t))
        both = add(t, dagger(t))
        gtt = mul(mul(dagger(t), gram), t)
        L.equal("identity with defect, " + name, both, add(gtt, mul(mul(dagger(k), delta), k)))
        if unitary:
            L.equal("unitary identity, " + name, both, gtt)
        else:
            L.differ("unitary identity fails, " + name, both, gtt)
        L.equal("resolvent, " + name, mul(add(eye(m), mul(s, diag(taus))), k), eye(m))
    v = mul(U, dagger(sub(eye(m), mul(strict, low))))
    L.equal("1 - P* P", sub(eye(n), mul(dagger(left), left)), mul(mul(v, delta), dagger(v)))


def family_wy(L, rng):
    for n, m in ((1, 2), (2, 2), (2, 3), (3, 3), (3, 4), (2, 5)):
        for _ in range(2):
            us = [rng.unit(n) for _ in range(m)]
            phs = [rng.phase() for _ in range(m)]
            rs = [rng.radius() for _ in range(m)]
            check_wy(L, us, [ONE - r * p for r, p in zip(rs, phs)], False, rs)
            check_wy(L, us, [ONE - p for p in phs], True, [ONE] * m)
            rs[rng.below(m)] = ONE
            check_wy(L, us, [ONE - r * p for r, p in zip(rs, phs)], False, rs)
            total, angle = ONE, G(ONE)
            for r, p in zip(rs, phs):
                total, angle = total * r, angle * p
            prod = eye(n)
            for u, r, p in zip(us, rs, phs):
                prod = mul(factor(u, r, p), prod)
            L.equal("radii multiply, phases add", det(prod), total * angle)
            free = [[rng.gauss() for _ in range(n)] for _ in range(m)]
            free[0][0] = G(ONE, ONE)
            check_wy(L, free, [G(-rng.positive(), rng.rat()) for _ in range(m)], False)
    zero = [G(ZERO), G(ZERO)]
    L.equal("zero vector gives the identity", house(zero, G(ONE)), eye(2))
    check_wy(L, [zero, rng.unit(2)], [G(ONE), ONE - rng.phase()], False)
    check_wy(L, [zero, rng.unit(2)], [G(ZERO, rng.nonzero()), ONE - rng.phase()], True)
    t = t_low([[G(ONE), G(ZERO)]], [G(HALF)])
    L.equal("contractive counterexample", [t[0][0] + t[0][0].conj(), t[0][0].conj() * t[0][0]],
            [G(ONE), G(Q(1, 4))])
    for _ in range(6):
        u, v = rng.unit(2), rng.unit(2)
        a, b = house(u, G(rng.nonzero(), rng.rat())), house(v, G(rng.nonzero(), rng.rat()))
        independent = u[0] * v[1] - u[1] * v[0] != 0
        if independent and inner(u, v) != 0:
            L.differ("order matters", mul(b, a), mul(a, b))
        c = rng.gauss()
        p = house([c * x for x in u], G(rng.nonzero(), rng.rat()))
        L.equal("parallel vectors commute", mul(p, a), mul(a, p))
        w = [-u[1].conj(), u[0].conj()]
        q = house(w, G(rng.nonzero(), rng.rat()))
        L.equal("orthogonal vectors commute", mul(q, a), mul(a, q))
    e, f = [G(ONE), G(ZERO)], [G(Q(3, 5)), G(Q(4, 5))]
    ba = mul(factor(f, HALF, G(ONE)), factor(e, HALF, G(ONE)))
    ab = mul(factor(e, HALF, G(ONE)), factor(f, HALF, G(ONE)))
    L.equal("order witness", [ba[0][1], ab[0][1]], [G(Q(-6, 25)), G(Q(-3, 25))])


# ---------------------------------------------------------------- family 2

E2 = [G(ZERO), G(ONE)]
NORTH, SOUTH = [ZERO, ZERO, ONE], [ZERO, ZERO, -ONE]
PAULI = ([[G(ZERO), G(ONE)], [G(ONE), G(ZERO)]],
         [[G(ZERO), -I], [I, G(ZERO)]],
         [[G(ONE), G(ZERO)], [G(ZERO), G(-ONE)]])


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), ZERO)


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def lin(*terms):
    """Linear combination of vectors, given as coefficient, vector pairs."""
    return [sum((c * v[i] for c, v in terms), ZERO) for i in range(len(terms[0][1]))]


def hopf(w):
    n = w[0].abs2() + w[1].abs2()
    c = w[0].conj() * w[1]
    return [2 * c.re / n, 2 * c.im / n, (w[0].abs2() - w[1].abs2()) / n]


def den(r, z):
    return 1 + r * r + (1 - r * r) * z


def rho(r, z):
    return 2 * r * r / den(r, z)


def sphere_map(r, c, s, p):
    """Action on the sphere; the phase is given by its cosine and sine."""
    k = 2 * r / den(r, p[2])
    return [k * (c * p[0] - s * p[1]), k * (s * p[0] + c * p[1]),
            ((1 + r * r) * p[2] + 1 - r * r) / den(r, p[2])]


def chord(p, q):
    d = lin((ONE, p), (-ONE, q))
    return dot(d, d)


def su2(rng):
    p = rng.sphere(4)
    a, b = G(p[0], p[1]), G(p[2], p[3])
    return [[a, -b.conj()], [b, a.conj()]]


def rot(u):
    ud = dagger(u)
    out = []
    for i in range(3):
        row = []
        for j in range(3):
            m = mul(mul(mul(PAULI[i], u), PAULI[j]), ud)
            row.append((m[0][0] + m[1][1]).re / 2)
        out.append(row)
    return out


def rmul(a, v):
    return [dot(r, v) for r in a]


def sigma(a):
    out = [[G(ZERO), G(ZERO)], [G(ZERO), G(ZERO)]]
    for x, p in zip(a, PAULI):
        out = add(out, scale(x, p))
    return out


def spinor(rng):
    return [G(rng.nonzero(), rng.rat()), G(rng.nonzero(), rng.rat())]


def family_hopf(L, rng):
    for _ in range(12):
        w, lam = spinor(rng), G(rng.nonzero(), rng.rat())
        s = hopf(w)
        L.equal("hopf lands on the sphere", dot(s, s), ONE)
        L.equal("projective invariance", hopf([lam * x for x in w]), s)
        n = inner(w, w).re
        L.equal("Pauli quotients", [inner(w, apply(p, w)) for p in PAULI], [G(n * x) for x in s])
        p = rng.sphere(3)
        L.equal("section", hopf([G(1 + p[2]), G(p[0], p[1])]), p)
        v = spinor(rng)
        if w[0] * v[1] != w[1] * v[0]:
            L.differ("fibres are lines", hopf(v), s)
        u, u2 = su2(rng), su2(rng)
        r = rot(u)
        L.equal("det U = 1", det(u), G(ONE))
        L.equal("equivariance", hopf(apply(u, w)), rmul(r, s))
        L.equal("R R^T = 1", [[dot(a, b) for b in r] for a in r],
                [[ONE if i == j else ZERO for j in range(3)] for i in range(3)])
        L.equal("det R = 1", dot(r[0], cross(r[1], r[2])), ONE)
        r2 = rot(u2)
        cols = [[r2[i][j] for i in range(3)] for j in range(3)]
        L.equal("homomorphism", rot(mul(u, u2)), [[dot(a, b) for b in cols] for a in r])
        L.equal("R(-U) = R(U)", rot(scale(-1, u)), r)
        a, b = rng.sphere(3), rng.sphere(3)
        L.equal("U (a.sigma) U* = (R a).sigma", mul(mul(u, sigma(a)), dagger(u)), sigma(rmul(r, a)))
        L.equal("rotations preserve the cross product", cross(rmul(r, a), rmul(r, b)),
                rmul(r, cross(a, b)))
        half = rng.phase()
        full = half * half
        L.equal("diag(e^{-i phi/2}, e^{i phi/2})", rot([[half.conj(), G(ZERO)], [G(ZERO), half]]),
                [[full.re, -full.im, ZERO], [full.im, full.re, ZERO], [ZERO, ZERO, ONE]])


def family_polar(L, rng):
    for _ in range(14):
        w, r, ph = spinor(rng), rng.radius(), rng.phase()
        s = hopf(w)
        x, y, z = s
        d = den(r, z)
        t = hopf(apply(factor(E2, r, ph), w))
        L.less("denominator is positive", ZERO, d)
        L.equal("height formula", t[2] * d, (1 + r * r) * z + (1 - r * r))
        L.equal("height ignores the phase", hopf(apply(factor(E2, r, rng.phase()), w))[2], t[2])
        L.equal("transverse part", G(t[0], t[1]), 2 * r / d * ph * G(x, y))
        L.equal("sphere map", t, sphere_map(r, ph.re, ph.im, s))
        L.equal("1 - z' = rho (1 - z)", 1 - t[2], rho(r, z) * (1 - z))
        L.equal("1 + z' = (2/D)(1 + z)", 1 + t[2], 2 / d * (1 + z))
        L.less("rho < 1", rho(r, z), ONE)
        L.less("rho > r^2", r * r, rho(r, z))
        big = 1 + rng.radius()
        L.less("rho > 1 for r > 1", ONE, rho(big, z))
        z2 = rng.sphere(3)[2]
        if z2 != z:
            L.less("rho decreases in z", rho(r, max(z, z2)), rho(r, min(z, z2)))
        L.equal("rho at the poles", [rho(r, ONE), rho(r, -ONE)], [r * r, ONE])
        L.less("height increases", z, t[2])
        L.equal("chordal distance to the pole", chord(t, NORTH), 2 * (1 - t[2]))
        z0 = (z - 1) / 2
        L.at_most("cap contraction", chord(t, NORTH), rho(r, z0) * chord(s, NORTH))
        L.equal("cap bound is attained at z = z0", chord(t, NORTH), rho(r, z) * chord(s, NORTH))
        L.less("south pole repels", chord(s, SOUTH), chord(t, SOUTH))
        L.equal("fixed poles", [sphere_map(r, ph.re, ph.im, NORTH), sphere_map(r, ph.re, ph.im, SOUTH)],
                [NORTH, SOUTH])
        p = rng.sphere(3)
        q = sphere_map(r, ph.re, ph.im, p)
        L.equal("conformal identity", chord(t, q),
                (2 * r / d) * (2 * r / den(r, p[2])) * chord(s, p))
        edge = -(1 - r) / (1 + r)
        L.equal("scale is one at the edge", 2 * r / den(r, edge), ONE)
        for h in (rng.sphere(3), rng.sphere(3)):
            image = [sphere_map(r, ph.re, ph.im, a) for a in (h, [-h[0], -h[1], h[2]])]
            before, after = chord(h, [-h[0], -h[1], h[2]]), chord(image[0], image[1])
            if h[2] > edge:
                L.less("pairs above the edge approach", after, before)
            if h[2] < edge:
                L.less("pairs below the edge separate", before, after)
        r2, ph2 = rng.radius(), rng.phase()
        L.equal("composition", sphere_map(r2, ph2.re, ph2.im, t),
                sphere_map(r * r2, (ph * ph2).re, (ph * ph2).im, s))
        L.equal("r = 0 has no image at the south pole", [den(ZERO, -ONE)] + apply(
            factor(E2, ZERO, ph), E2), [ZERO, G(ZERO), G(ZERO)])


# ---------------------------------------------------------------- schemes


def llg(gam, alp, field, s):
    a = cross(s, field)
    b = cross(s, a)
    return lin((-gam, a), (-alp, b))


def cayley_step(gam, alp, field, h, s):
    """Solve s' - s = v x (s' + s) by Cramer's rule, v = (h/2)(gam H + alp s x H)."""
    v = lin((h * gam / 2, field), (h * alp / 2, cross(s, field)))
    rhs = lin((ONE, s), (ONE, cross(v, s)))
    rows = [[ONE, v[2], -v[1]], [-v[2], ONE, v[0]], [v[1], -v[0], ONE]]
    d = dot(rows[0], cross(rows[1], rows[2]))
    out = []
    for k in range(3):
        m = [[rhs[i] if j == k else rows[i][j] for j in range(3)] for i in range(3)]
        out.append(dot(m[0], cross(m[1], m[2])) / d)
    return out


def cayley_pole(x, y):
    return ((1 - x) ** 2 + y * y / 4) / (1 + y * y / 4)


def midpoint_pole(x, y):
    return ((1 - x / 2) ** 2 + y * y / 4) / ((1 + x / 2) ** 2 + y * y / 4)


def decay_bounds(x):
    """Rational enclosure of e^{-2x}."""
    lo, hi = exp_bounds(2 * x)
    return 1 / hi, 1 / lo


def family_schemes(L, rng):
    for _ in range(10):
        gam, alp, b, h = rng.nonzero(), rng.positive(), rng.positive(), rng.positive(4, 5)
        field, s = [ZERO, ZERO, b], rng.sphere(3)
        x, y, z = alp * b * h, gam * b * h, s[2]
        t = cayley_step(gam, alp, field, h, s)
        L.equal("Cayley step preserves the norm", dot(t, t), ONE)
        L.equal("Cayley step, height", (t[2] - z) * (1 + x * x * (1 - z * z) / 4 + y * y / 4),
                x * (1 - z * z) * (1 - x * z / 2))
        if x * z < 2:
            L.less("Cayley step moves up", z, t[2])
        if x * z > 2:
            L.less("Cayley step moves down", t[2], z)
        steep = cayley_step(gam, 3 / (b * h), field, h, [Q(3, 5), ZERO, Q(4, 5)])
        L.less("Cayley step beyond the wall", steep[2], Q(4, 5))
        mid = [rng.rat(), rng.rat(), rng.rat()]
        rate = llg(gam, alp, field, mid)
        p, q = lin((ONE, mid), (-h / 2, rate)), lin((ONE, mid), (h / 2, rate))
        L.equal("midpoint step preserves the norm", dot(p, p), dot(q, q))
        xm = x * mid[2]
        L.equal("midpoint step, transverse factor",
                (q[0] ** 2 + q[1] ** 2) * ((1 + xm / 2) ** 2 + y * y / 4),
                (p[0] ** 2 + p[1] ** 2) * ((1 - xm / 2) ** 2 + y * y / 4))
        L.less("midpoint factor below one", midpoint_pole(x, y), ONE)
        if x < 2:
            L.less("Cayley factor below one", cayley_pole(x, y), ONE)
        if x > 2:
            L.less("Cayley factor above one", ONE, cayley_pole(x, y))
        lo, hi = decay_bounds(x)
        L.less("exact factor below one", hi, ONE)
        for name, pole, top, bottom in (
                ("midpoint", midpoint_pole, (1 - x / 2) ** 2, (1 + x / 2) ** 2),
                ("Cayley", cayley_pole, (1 - x) ** 2, ONE)):
            # the exact factor E is smaller iff y^2/4 > (E * bottom - top) / (1 - E)
            above, below = (hi * bottom - top) / (1 - hi), (lo * bottom - top) / (1 - lo)
            step = isqrt(max(1024 * above, ZERO).__floor__()) + 1  # least step with y^2/4 > above
            L.less("precession above the threshold, " + name, hi, pole(x, Q(step, 16)))
            if step > 1 and Q(step - 2, 16) ** 2 / 4 < below:
                L.less("precession below the threshold, " + name, pole(x, Q(step - 2, 16)), lo)
    for x in (Q(1, 3), ONE, TWO):
        lo, hi = exp_bounds(x)
        for terms in (2, 3, 4, 6):
            coarse_lo, coarse_hi = exp_bounds(x, terms)
            L.less("enclosure of e^x, lower", coarse_lo, lo)
            L.less("enclosure of e^x, upper", hi, coarse_hi)
        dlo, dhi = decay_bounds(x / 2)
        L.equal("enclosure of e^-x", [dlo * hi, dhi * lo], [ONE, ONE])
        L.less("enclosure is not empty", dlo, dhi)
    L.equal("factors at x = 2", [cayley_pole(TWO, ZERO), midpoint_pole(TWO, ZERO)], [ONE, ZERO])
    small = [Q(1, 10), HALF, ONE, Q(6, 5), Q(1278, 1000)]
    middle = [Q(1279, 1000), Q(3, 2), TWO, Q(2399, 1000)]
    large = [Q(12, 5), Q(5, 2), Q(3), Q(5), Q(8)]
    for x in small + middle + large:
        lo, hi = decay_bounds(x)
        if x in large:
            L.less("exact beats midpoint after the crossover", hi, midpoint_pole(x, ZERO))
        else:
            L.less("midpoint beats exact before the crossover", midpoint_pole(x, ZERO), lo)
        if x in small:
            L.less("Cayley beats exact before the crossover", cayley_pole(x, ZERO), lo)
        else:
            L.less("exact beats Cayley after the crossover", hi, cayley_pole(x, ZERO))
    for a, b in zip(large, large[1:]):
        L.less("midpoint factor rebounds", midpoint_pole(a, ZERO), midpoint_pole(b, ZERO))
        L.less("exact factor keeps falling", decay_bounds(b)[1], decay_bounds(a)[0])
    L.less("midpoint factor tends to one", Q(99, 100), midpoint_pole(Q(1000), ZERO))


# ---------------------------------------------------------------- family 3


def spinor_flow(gam, alp, b, w):
    """(e^{(alp - i gam) b t / 2} w_1, e^{-(alp - i gam) b t / 2} w_2) as power series."""
    c, s = cis_series(gam * b / 2)
    grow, fall = exp_series(alp * b / 2), exp_series(-alp * b / 2)
    return [G(grow * c, -(grow * s)) * w[0], G(fall * c, fall * s) * w[1]]


def dir_map(n, r, c, s, p):
    z = dot(p, n)
    k = 2 * r / den(r, z)
    return lin((k * c, lin((ONE, p), (-z, n))), (k * s, cross(n, p)),
               (((1 + r * r) * z + 1 - r * r) / den(r, z), n))


def check_ode(L, label, gam, alp, field, curve):
    rate = llg(gam, alp, field, curve)
    L.equal(label, [c.deriv() for c in curve], [as_s(v).c[:ORDER - 1] for v in rate])


def family_flow(L, rng):
    for _ in range(6):
        gam, alp, b = rng.nonzero(3, 2), rng.nonzero(3, 2), rng.nonzero(3, 2)
        w = spinor(rng)
        ws = spinor_flow(gam, alp, b, w)
        curve = hopf(ws)
        field = [ZERO, ZERO, b]
        check_ode(L, "flow solves the equation", gam, alp, field, curve)
        wrong = llg(-gam, alp, field, curve)
        L.differ("the sign of gamma matters", [c.deriv() for c in curve],
                 [as_s(v).c[:ORDER - 1] for v in wrong])
        wrong = llg(gam, -alp, field, curve)
        L.differ("the sign of alpha matters", [c.deriv() for c in curve],
                 [as_s(v).c[:ORDER - 1] for v in wrong])
        L.equal("unit norm along the flow", dot(curve, curve), as_s(ONE))
        c, s = cis_series(gam * b)
        r = exp_series(-alp * b)
        L.equal("one step is the factor", curve, sphere_map(r, c, s, hopf(w)))
        grow, (ch, sh) = exp_series(alp * b / 2), cis_series(gam * b / 2)
        lead = G(grow * ch, -(grow * sh))
        L.equal("flow = scalar times factor", ws, [lead * w[0], lead * G(r * c, r * s) * w[1]])
        z = curve[2]
        L.equal("height equation", z.deriv(), (alp * b * (1 - z * z)).c[:ORDER - 1])
        L.equal("height ignores precession", hopf(spinor_flow(rng.rat(), alp, b, w))[2], z)
        up, down = exp_series(alp * b), exp_series(-alp * b)
        z0 = hopf(w)[2]
        L.equal("closed form of the height", z * ((up + down) / 2 + z0 * (up - down) / 2),
                z0 * (up + down) / 2 + (up - down) / 2)

        # arbitrary direction, by conjugation
        u = su2(rng)
        n = rmul(rot(u), NORTH)
        down_spinor = apply(u, E2)
        L.equal("eigenspinor", apply(sigma(n), down_spinor), [-x for x in down_spinor])
        rad, ph = rng.radius(), rng.phase()
        h = factor(down_spinor, rad, ph)
        L.equal("conjugated factor", mul(mul(u, factor(E2, rad, ph)), dagger(u)), h)
        L.equal("factor by Pauli matrices", h,
                sub(eye(2), scale(HALF * (ONE - rad * ph), sub(eye(2), sigma(n)))))
        p = hopf(w)
        L.equal("action along n", hopf(apply(h, w)), dir_map(n, rad, ph.re, ph.im, p))
        tilt = [b * x for x in n]
        start = apply(dagger(u), w)
        general = hopf(apply(u, spinor_flow(gam, alp, b, start)))
        check_ode(L, "flow for a tilted field", gam, alp, tilt, general)
        L.equal("step for a tilted field", general, dir_map(n, r, c, s, p))
        height = dot(general, n)
        L.equal("height equation, tilted", height.deriv(),
                (alp * b * (1 - height * height)).c[:ORDER - 1])

        # any field, first order in t
        any_field = [rng.rat(), rng.rat(), rng.rat()]
        gen = scale(G(alp, -gam) * HALF, sigma(any_field))
        L.equal("traceless generator", gen[0][0] + gen[1][1], G(ZERO))
        dw = apply(gen, w)
        jet = [G(S([a.re, d.re]), S([a.im, d.im])) for a, d in zip(w, dw)]
        L.equal("lift for any field", [c.c[1] for c in hopf(jet)], llg(gam, alp, any_field, p))

        # meridians
        side = cross(n, p)
        trapped = dir_map(n, r, S([ONE]), S([ZERO]), p)
        L.equal("no precession: the meridian plane is invariant", dot(side, trapped), as_s(ZERO))
        turned = dir_map(n, rad, ZERO, ONE, p)
        L.less("a quarter turn leaves the meridian plane", ZERO, dot(side, turned))
        across = lin((ONE, p), (-dot(p, n), n))
        L.equal("a quarter turn is orthogonal", dot(across, turned), ZERO)


FAMILIES = (("factors", family_factors), ("compact WY", family_wy), ("Hopf map", family_hopf),
            ("polar map", family_polar), ("schemes", family_schemes), ("flow", family_flow))


def main():
    report = {"arithmetic": "int and fractions.Fraction", "series_order": ORDER, "seeds": {}}
    for seed in SEEDS:
        entry, total = {}, 0
        for k, (name, run) in enumerate(FAMILIES):
            ledger = Ledger()
            run(ledger, Rng(1000 * seed + k))
            count = sum(ledger.counts.values())
            entry[name] = {"checks": count, "by_statement": ledger.counts,
                           "sha256": ledger.digest.hexdigest()}
            total += count
        report["seeds"][str(seed)] = {"checks": total, "families": entry}
    report["result"] = "pass"
    sys.stdout.write(json.dumps(report, indent=1, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailed as failure:
        sys.stderr.write("FAILED: " + str(failure) + "\n")
        sys.exit(1)
