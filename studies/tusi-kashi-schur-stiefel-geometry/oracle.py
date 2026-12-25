#!/usr/bin/env python3
"""Exact rational oracle for the al-Tusi couple, al-Kashi's cubic contraction, Schur determinant
gains and partial isometries.

Standard library only; every number is an int or a fractions.Fraction. Trigonometric polynomials are
stored by their coefficients on exp(i w t), w rational, so identities in t are decided exactly;
points on the unit circle are rational. The values sin 1 and sin 3 degrees are enclosed between
rationals. Failures raise, so `-O` changes nothing.

Usage:  python3 -I -B oracle.py [--seeds 1,2,3]      (prints the certificate as JSON)
"""

import argparse
import hashlib
import itertools
import json
import random
import sys
from fractions import Fraction as F


class VerificationError(Exception):
    """An exact statement failed."""


class Run:
    """One seeded run: random rationals, a digest of everything drawn, and named checks."""

    def __init__(self, seed):
        self.seed = seed
        self._rng = random.Random(seed)
        self._hash = hashlib.sha256()
        self.sections = {}
        self.data = {}

    def integer(self, lo, hi):
        v = self._rng.randint(lo, hi)
        self._hash.update(b"%d;" % v)
        return v

    def rational(self, lo, hi, den=12):
        """A rational in [lo, hi] with denominator dividing `den`."""
        return F(self.integer(lo * den, hi * den), den)

    def between(self, lo, hi, den=997):
        """A rational in the closed interval [lo, hi]."""
        return lo + (hi - lo) * F(self.integer(0, den), den)

    def nonzero(self, lo, hi, den=12):
        while True:
            v = self.rational(lo, hi, den)
            if v != 0:
                return v

    def matrix(self, m, n, bound=4, den=3):
        return [[self.rational(-bound, bound, den) for _ in range(n)] for _ in range(m)]

    def check(self, section, name, ok):
        if ok is not True:
            raise VerificationError(f"seed {self.seed}: {section}: {name}")
        self.sections[section] = self.sections.get(section, 0) + 1

    def digest(self):
        return self._hash.hexdigest()


# ------------------------------------------------------------------ Gaussian rationals

def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def cpow(a, n):
    out = (F(1), F(0))
    for _ in range(n):
        out = cmul(out, a)
    return out


def circle_point(t):
    """The rational point ((1 - t^2)/(1 + t^2), 2t/(1 + t^2)) = (cos, sin)."""
    d = 1 + t * t
    return ((1 - t * t) / d, 2 * t / d)


# ------------------------------------------------------- trigonometric polynomials

class Trig:
    """Finite sum of c_w exp(i w t), with w rational and c_w a Gaussian rational."""

    def __init__(self, terms=()):
        self.c = {}
        for w, z in terms:
            old = self.c.get(w, (F(0), F(0)))
            self.c[w] = (old[0] + z[0], old[1] + z[1])
        self.c = {w: z for w, z in self.c.items() if z != (0, 0)}

    def __add__(self, other):
        return Trig(list(self.c.items()) + list(other.c.items()))

    def scale(self, z):
        return Trig([(w, cmul(z, c)) for w, c in self.c.items()])

    def derivative(self):
        return Trig([(w, cmul((F(0), w), c)) for w, c in self.c.items()])

    def conjugate(self):
        """The function t -> conj(f(t)), t real."""
        return Trig([(-w, (c[0], -c[1])) for w, c in self.c.items()])

    def is_zero(self):
        return not self.c

    def is_real(self):
        return self.c == self.conjugate().c

    def at(self, z):
        """Value where exp(i t) = z lies on the unit circle; integer frequencies only."""
        out = (F(0), F(0))
        for w, c in self.c.items():
            n = int(w)
            if n != w:
                raise VerificationError("non-integer frequency")
            p = cpow(z if n >= 0 else (z[0], -z[1]), abs(n))
            v = cmul(c, p)
            out = (out[0] + v[0], out[1] + v[1])
        return out


def cosine(w):
    return Trig([(w, (F(1, 2), F(0))), (-w, (F(1, 2), F(0)))])


def sine(w):
    return Trig([(w, (F(0), F(-1, 2))), (-w, (F(0), F(1, 2)))])


def couple(R, r, k):
    x = cosine(F(1)).scale((R - r, F(0))) + cosine(k - 1).scale((r, F(0)))
    y = sine(F(1)).scale((R - r, F(0))) + sine(k - 1).scale((-r, F(0)))
    return x, y


def tusi(run):
    sec = "tusi_couple"
    i_unit = (F(0), F(1))
    for w in range(-3, 4):
        z = circle_point(run.nonzero(1, 5))
        run.check(sec, "evaluation of a phase",
                  Trig([(F(w), i_unit)]).at(z) == cmul(i_unit, cpow(z if w > 0 else (z[0], -z[1]), abs(w))))
        run.check(sec, "cosine and sine", (cosine(F(1)).at(z), sine(F(1)).at(z)) == ((z[0], 0), (z[1], 0)))
    for _ in range(12):
        r = run.rational(1, 9)
        x, y = couple(2 * r, r, F(2))
        run.check(sec, "vertical coordinate vanishes", y.is_zero())
        run.check(sec, "horizontal coordinate is 2r cos", x.c == cosine(F(1)).scale((2 * r, F(0))).c)
        run.check(sec, "harmonic motion", (x.derivative().derivative() + x).is_zero())
        run.check(sec, "velocity", x.derivative().c == sine(F(1)).scale((-2 * r, F(0))).c)
        run.check(sec, "diameter endpoints", x.at((1, 0)) == (2 * r, 0) and x.at((-1, 0)) == (-2 * r, 0))
        speeds = [x.derivative().at(z) for z in ((1, 0), (0, 1), (-1, 0))]
        run.check(sec, "speed 0, 2r, 0", [abs(v[0]) for v in speeds] == [0, 2 * r, 0])
        for t in (F(0), F(1), run.nonzero(-5, 5), run.nonzero(-5, 5)):
            z = circle_point(t)
            v = x.derivative().at(z)
            run.check(sec, "speed below 2r away from the centre",
                      v[1] == 0 and (abs(v[0]) < 2 * r) is (z[0] != 0))
            run.check(sec, "a single phase is not real off the axis", (z[1] != 0) is (abs(z[0]) != 1))

    # the converse, on a grid containing both exceptional families and on random triples
    triples = [(R * F(1, 2), F(r0, 2), F(k, 2)) for R in range(1, 9) for r0 in range(1, 5)
               for k in range(-4, 9)]
    for _ in range(60):
        r = run.rational(1, 5)
        triples.append((run.rational(1, 9), r, run.rational(-3, 5, 6)))
        triples.append((2 * r, r, run.rational(-3, 5, 6)))
    straight = 0
    for R, r, k in triples:
        _, y = couple(R, r, k)
        expected = (R == 2 * r and k == 2) or (R == r and k == 1)
        run.check(sec, "y vanishes only for R=2r,k=2 or R=r,k=1", y.is_zero() is expected)
        straight += int(expected)
    run.check(sec, "both outcomes occur", 0 < straight < len(triples))

    # ellipse at k = 2
    for _ in range(12):
        r, R = run.rational(1, 5), run.rational(1, 12)
        if R == 2 * r:
            R += 1
        x, y = couple(R, r, F(2))
        for _ in range(4):
            z = circle_point(run.rational(-5, 5))
            px, py = x.at(z)[0], y.at(z)[0]
            run.check(sec, "coordinates", (px, py) == (R * z[0], (R - 2 * r) * z[1]))
            run.check(sec, "ellipse equation", px ** 2 / R ** 2 + py ** 2 / (R - 2 * r) ** 2 == 1)
            run.check(sec, "within the semi-axes", abs(px) <= R and abs(py) <= abs(R - 2 * r))
        run.check(sec, "semi-axes attained",
                  abs(x.at((1, 0))[0]) == R and abs(y.at((0, 1))[0]) == abs(R - 2 * r) != 0)
        k = F(run.integer(-3, 6))
        x, y = couple(R, r, k)
        phases = Trig([(F(1), (R - r, F(0))), (1 - k, (r, F(0)))])
        run.check(sec, "x + iy is a sum of two phases", (x + y.scale(i_unit)).c == phases.c)

    # counter-rotating pairs a exp(it) + b exp(-it)
    for _ in range(24):
        a = (run.rational(-4, 4), run.nonzero(-4, 4))
        b = (run.rational(-4, 4), a[1])
        outcomes = [Trig([(F(1), a), (F(-1), second)]).is_real() for second in (b, a, (a[0], -a[1]))]
        run.check(sec, "pair is real exactly for conjugate amplitudes", outcomes == [False, False, True])
    run.data[sec] = {"triples_tested": len(triples), "rectilinear": straight}


# ------------------------------------------------------------------ al-Kashi iteration

def kashi_map(c, x):
    return (c + 4 * x ** 3) / 3


def admissible(b):
    return 3 * b - 4 * b ** 3


def arctan_inverse(n, terms):
    """Rational enclosure of arctan(1/n) from the alternating series."""
    s = F(0)
    for j in range(terms):
        s += F((-1) ** j, (2 * j + 1) * n ** (2 * j + 1))
    tail = F(1, (2 * terms + 1) * n ** (2 * terms + 1))
    return s - tail, s + tail


def pi_enclosure(terms=80):
    """Machin: pi = 16 arctan(1/5) - 4 arctan(1/239)."""
    a, b = arctan_inverse(5, terms), arctan_inverse(239, terms)
    return 16 * a[0] - 4 * b[1], 16 * a[1] - 4 * b[0]


def outward(iv, digits):
    if not iv[0] < iv[1]:
        raise VerificationError("enclosure is not an interval")
    s = 10 ** digits
    return F((iv[0] * s).__floor__(), s), F((iv[1] * s).__ceil__(), s)


def sin_enclosure(iv, terms=20):
    """Enclosure of sin on a small interval of [0, 1], where sin is increasing."""
    ends = []
    for x, sign in ((iv[0], -1), (iv[1], 1)):
        term, total = x, F(0)
        for j in range(terms):
            total += term
            term = -term * x * x / ((2 * j + 2) * (2 * j + 3))
        ends.append(total + sign * abs(term))
    return tuple(ends)


def decimals(iv, digits):
    """Common decimal digits of both ends of a positive enclosure."""
    lo, hi = (int(e * 10 ** digits) for e in iv)
    if lo != hi:
        raise VerificationError("enclosure too wide for the requested digits")
    text = str(lo).zfill(digits + 1)
    return text[:-digits] + "." + text[-digits:]


def decay(q, n, start):
    """Error bound after n exact steps."""
    return q ** n * start


def rounded_bound(q, n, start, delta):
    """Error bound after n steps, each perturbed by at most delta."""
    return decay(q, n, start) + delta * sum(q ** i for i in range(n))


def kashi(run):
    sec = "kashi_contraction"
    for _ in range(20):
        c, s = circle_point(run.rational(-6, 6))
        s3 = cpow((c, s), 3)[1]
        run.check(sec, "triple angle", s3 == 3 * s - 4 * s ** 3)
        run.check(sec, "sin a is fixed by T_sin(3a)", kashi_map(s3, s) == s)

    tiny = F(1, 10 ** 9)
    for _ in range(25):
        b = run.between(F(1, 100), F(49, 100))
        top = admissible(b)
        q = 4 * b * b
        run.check(sec, "endpoint values", kashi_map(top, b) == b and kashi_map(F(0), F(0)) == 0)
        run.check(sec, "both parameter limits are sharp",
                  kashi_map(top + tiny, b) == b + tiny / 3 and kashi_map(-tiny, F(0)) == -tiny / 3)
        for c in (F(0), top, run.between(F(0), top)):
            for x, y in ((F(0), b), (b, b), (run.between(F(0), b), run.between(F(0), b))):
                tx, ty = kashi_map(c, x), kashi_map(c, y)
                run.check(sec, "self-mapping", 0 <= tx <= b and 0 <= ty <= b)
                run.check(sec, "factorization", tx - ty == F(4, 3) * (x * x + x * y + y * y) * (x - y))
                run.check(sec, "Lipschitz bound", abs(tx - ty) <= q * abs(x - y))
            near = b * (1 - tiny)
            slope = (kashi_map(c, b) - kashi_map(c, near)) / (b - near)
            run.check(sec, "Lipschitz constant is optimal", 0 < q - slope < 2 * q * tiny)

    for b, q in ((F(1, 50), F(1, 625)), (F(1, 49), F(4, 2401))):
        run.check(sec, "contraction factor", 4 * b * b == q)
        for _ in range(6):
            xs, x = run.between(F(0), b), run.between(F(0), b)
            c = 3 * xs - 4 * xs ** 3
            start = abs(x - xs)
            run.check(sec, "parameter is admissible", 0 <= c <= admissible(b))
            for n in range(1, 5):
                x = kashi_map(c, x)
                run.check(sec, "geometric convergence", abs(x - xs) <= decay(q, n, start))
        # near the right end the bound is nearly attained
        x, start = b * (1 - tiny), b * tiny
        for n in range(1, 5):
            x = kashi_map(admissible(b), x)
            run.check(sec, "geometric rate is attained in the limit",
                      0 < decay(q, n, start) - (b - x) < 2 * tiny * decay(q, n, start))

    # the cubic 4x^3 - 3x + c = (x - xs) g(x), g(x) = 4x^2 + 4 xs x + 4 xs^2 - 3, with g < 0 on [0, b]
    for b in (F(1, 50), F(1, 49), F(1, 3), F(1, 2) - tiny):
        for xs in (b, run.between(F(0), b)):
            c = 3 * xs - 4 * xs ** 3
            g = [4 * xs * xs - 3, 4 * xs, 4]
            product = [-xs * g[0], g[0] - xs * g[1], g[1] - xs * g[2], g[2]]
            run.check(sec, "cubic factorization", product == [c, -3, 0, 4])
            run.check(sec, "no other fixed point in the interval",
                      all(g[0] + g[1] * x + g[2] * x * x < 0 for x in (F(0), b)))
    g_half = 4 * F(1, 4) + 4 * F(1, 4) + 4 * F(1, 4) - 3
    run.check(sec, "uniqueness degenerates at b = 1/2", g_half == 0)

    run.check(sec, "constants at 1/50", admissible(F(1, 50)) == F(7496, 125000) == F(59968, 10 ** 6))
    run.check(sec, "3/50 is not admissible at 1/50",
              kashi_map(F(3, 50), F(1, 50)) - F(1, 50) == F(1, 93750))
    run.check(sec, "3/50 is admissible at 1/49", admissible(F(1, 49)) - F(3, 50) == F(7003, 5882450))
    amp = 1 / (1 - F(1, 625))
    run.check(sec, "amplification", amp == F(625, 624)
              and 1 + F(160, 100000) < amp < 1 + F(161, 100000))

    # rounded iteration in fixed-point arithmetic, with a further admissible random perturbation
    b, q = F(1, 50), F(1, 625)
    for _ in range(12):
        places = run.integer(4, 12)
        unit = F(1, 10 ** places)
        delta = 2 * unit
        xs = run.between(F(1, 400), F(19, 1000))
        c = 3 * xs - 4 * xs ** 3
        run.check(sec, "margins for staying inside", 3 * delta <= c <= admissible(b) - 3 * delta)
        x = run.between(F(0), b)
        start = abs(x - xs)
        for n in range(1, 9):
            exact = kashi_map(c, x)
            x = F((exact / unit).__floor__() + run.integer(-1, 2)) * unit
            run.check(sec, "perturbation size", abs(x - exact) <= delta)
            run.check(sec, "rounded iterate stays inside", 0 <= x <= b)
            run.check(sec, "sharp rounding bound", abs(x - xs) <= rounded_bound(q, n, start, delta))
            run.check(sec, "rounding floor",
                      rounded_bound(q, n, start, delta) - decay(q, n, start)
                      == amp * delta * (1 - q ** n))

    # with the fixed point next to 1/50 and a constant downward push the bound is nearly attained
    xs, delta = b, b * tiny
    x = xs - delta
    for n in range(1, 5):
        x = kashi_map(admissible(b), x) - delta
        bound = rounded_bound(q, n, delta, delta)
        run.check(sec, "rounding bound is nearly attained", 0 < bound - (xs - x) < 3 * tiny * bound)
        run.check(sec, "perturbations are amplified", delta < xs - x)


def kashi_one_degree(run):
    """sin 1 degree from sin 3 degrees, enclosed between rationals."""
    sec = "kashi_one_degree"
    pi = outward(pi_enclosure(), 100)
    run.check(sec, "pi", F(314, 100) < pi[0] and pi[1] < F(315, 100))
    s3 = outward(sin_enclosure((pi[0] / 60, pi[1] / 60)), 90)
    s1 = outward(sin_enclosure((pi[0] / 180, pi[1] / 180)), 90)
    small = F(1, 10 ** 88)
    run.check(sec, "sin 3 degrees is admissible at 1/50", 0 < s3[0] and s3[1] <= admissible(F(1, 50)))
    run.check(sec, "sin 1 degree lies in [0, 1/50]", 0 < s1[0] and s1[1] <= F(1, 50))
    run.check(sec, "triple angle links the two sines", abs(3 * s1[0] - 4 * s1[0] ** 3 - s3[0]) < small)
    iv = (F(0), F(1, 50))
    for n in range(1, 41):
        iv = outward((kashi_map(s3[0], iv[0]), kashi_map(s3[1], iv[1])), 95)
        run.check(sec, "iterates enclose sin 1 degree", iv[0] <= s1[1] and s1[0] <= iv[1])
        run.check(sec, "enclosure width", iv[1] - iv[0] <= decay(F(1, 625), n, F(1, 50)) + small)
    run.check(sec, "limit is sin 1 degree", abs(iv[0] - s1[0]) < small)
    return {"pi": decimals(pi, 50), "sin_3_degrees": decimals(s3, 50), "sin_1_degree": decimals(iv, 50)}


# ------------------------------------------------------------------ matrices

def mul(*ms):
    out = ms[0]
    for b in ms[1:]:
        cols = list(zip(*b))
        out = [[sum(x * y for x, y in zip(r, c, strict=True)) for c in cols] for r in out]
    return out


def tr(a):
    return [list(c) for c in zip(*a)]


def eye(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def add(a, b, s=1):
    return [[x + s * y for x, y in zip(p, q, strict=True)] for p, q in zip(a, b, strict=True)]


def scal(s, a):
    return [[s * x for x in r] for r in a]


def dot(x, y):
    return sum(p * q for p, q in zip(x, y, strict=True))


def apply(a, x):
    return [dot(r, x) for r in a]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def diag_part(a):
    return [[a[i][j] if i == j else F(0) for j in range(len(a))] for i in range(len(a))]


def diag_product(a):
    out = F(1)
    for i in range(len(a)):
        out *= a[i][i]
    return out


def is_zero(a):
    return all(x == 0 for r in a for x in r)


def blocks(a, b, c, d):
    return ([p + q for p, q in zip(a, b, strict=True)]
            + [p + q for p, q in zip(c, d, strict=True)])


def leibniz(a):
    """Determinant as a signed sum over permutations: no division, valid over any ring."""
    n, total = len(a), 0
    for p in itertools.permutations(range(n)):
        inversions = sum(p[i] > p[j] for i in range(n) for j in range(i + 1, n))
        term = -1 if inversions % 2 else 1
        for i in range(n):
            term = term * a[i][p[i]]
        total = total + term
    return total


def eliminate(a):
    """Row echelon form over Q: returns (echelon rows, pivot columns, signed pivot product)."""
    a = [[F(x) for x in r] for r in a]
    pivots, row, product = [], 0, F(1)
    for col in range(len(a[0])):
        p = next((i for i in range(row, len(a)) if a[i][col] != 0), None)
        if p is None:
            continue
        if p != row:
            a[p], a[row] = a[row], a[p]
            product = -product
        product *= a[row][col]
        for i in range(row + 1, len(a)):
            f = a[i][col] / a[row][col]
            a[i] = [x - f * y for x, y in zip(a[i], a[row])]
        pivots.append(col)
        row += 1
        if row == len(a):
            break
    return a, pivots, product


def det(a):
    _, pivots, product = eliminate(a)
    return product if len(pivots) == len(a) else F(0)


def rank(a):
    return len(eliminate(a)[1])


def inverse(a):
    n = len(a)
    m = [[F(x) for x in r] + e for r, e in zip(a, eye(n))]
    for col in range(n):
        p = next((i for i in range(col, n) if m[i][col] != 0), None)
        if p is None:
            raise VerificationError("singular matrix")
        m[col], m[p] = m[p], m[col]
        pivot = m[col][col]
        m[col] = [x / pivot for x in m[col]]
        for i in range(n):
            if i != col and m[i][col] != 0:
                f = m[i][col]
                m[i] = [x - f * y for x, y in zip(m[i], m[col])]
    return [r[n:] for r in m]


def is_psd(a):
    """Positive semidefinite, by the sign of all principal minors."""
    n = len(a)
    return a == tr(a) and all(det([[a[i][j] for j in s] for i in s]) >= 0
                              for k in range(1, n + 1) for s in itertools.combinations(range(n), k))


def is_pd(a):
    """Positive definite, by Sylvester's criterion."""
    return a == tr(a) and all(det([r[:k] for r in a[:k]]) > 0 for k in range(1, len(a) + 1))


def loewner_le(a, b):
    return is_psd(add(b, a, -1))


def loewner_lt(a, b):
    return is_pd(add(b, a, -1))


def definiteness_controls(run):
    """The two definiteness tests must reject what they should."""
    sec = "definiteness_controls"
    cases = [  # matrix, positive semidefinite, positive definite
        ([[1]], True, True), ([[0]], True, False), ([[-1]], False, False),
        ([[0, 0], [0, -1]], False, False), ([[-1, 0], [0, -1]], False, False),
        ([[1, 2], [2, 1]], False, False), ([[0, 1], [1, 0]], False, False),
        ([[1, 1], [1, 1]], True, False), ([[2, 1], [1, 2]], True, True),
        ([[2, 1], [0, 2]], False, False), ([[1, 0, 0], [0, 0, 0], [0, 0, 1]], True, False),
        ([[1, 0, 0], [0, 1, 2], [0, 2, 1]], False, False),
        ([[2, -1, -1], [-1, 2, -1], [-1, -1, 2]], True, False),
        ([[2, -1, 0], [-1, 2, -1], [0, -1, 2]], True, True),
    ]
    for a, semi, strict in cases:
        zero = scal(0, a)
        run.check(sec, "semidefinite test", is_psd(a) is semi and loewner_le(zero, a) is semi)
        run.check(sec, "definite test", is_pd(a) is strict and loewner_lt(zero, a) is strict)
        if semi:
            run.check(sec, "order is directed",
                      loewner_le(a, zero) is is_zero(a) and not loewner_lt(a, zero))


def random_pd(run, n):
    g = run.matrix(n, n, 3, 2)
    return add(mul(tr(g), g), scal(run.rational(1, 3), eye(n)))


# ------------------------------------------------------------------ determinants and gains

def schur(run):
    sec = "schur_determinants"
    for _ in range(12):
        n = run.integer(1, 5)
        a = run.matrix(n, n)
        run.check(sec, "two determinant algorithms agree", det(a) == leibniz(a))

    for m, n in ((1, 1), (1, 4), (2, 3), (3, 2), (4, 1), (3, 5), (5, 2)):
        p, q = run.matrix(m, n), run.matrix(n, m)
        run.check(sec, "Weinstein-Aronszajn over Q",
                  det(add(eye(m), mul(p, q))) == det(add(eye(n), mul(q, p))))

    # rings with zero divisors
    for modulus in (6, 8, 12, 30):
        for m, n in ((1, 3), (2, 3), (3, 2), (4, 2)):
            p = [[run.integer(0, modulus - 1) for _ in range(n)] for _ in range(m)]
            q = [[run.integer(0, modulus - 1) for _ in range(m)] for _ in range(n)]
            one_m = [[int(i == j) for j in range(m)] for i in range(m)]
            one_n = [[int(i == j) for j in range(n)] for i in range(n)]
            left, right = leibniz(add(one_m, mul(p, q))), leibniz(add(one_n, mul(q, p)))
            run.check(sec, "Weinstein-Aronszajn over Z/N", (left - right) % modulus == 0)
            # Schur rule with a unit block: 2 x 2 matrix whose determinant is a unit mod N
            while True:
                e = [run.integer(0, modulus - 1) for _ in range(4)]
                unit = (e[0] * e[3] - e[1] * e[2]) % modulus
                inv = next((u for u in range(modulus) if u * unit % modulus == 1), None)
                if inv is not None:
                    break
            a = [[e[0], e[1]], [e[2], e[3]]]
            a_inv = [[inv * e[3], -inv * e[1]], [-inv * e[2], inv * e[0]]]
            b = [[run.integer(0, modulus - 1) for _ in range(n)] for _ in range(2)]
            c = [[run.integer(0, modulus - 1) for _ in range(2)] for _ in range(n)]
            d = [[run.integer(0, modulus - 1) for _ in range(n)] for _ in range(n)]
            whole = leibniz(blocks(a, b, c, d))
            parts = unit * leibniz(add(d, mul(c, a_inv, b), -1))
            run.check(sec, "Schur rule over Z/N", (whole - parts) % modulus == 0)

    for m, n in ((1, 1), (1, 3), (2, 2), (3, 2), (2, 4)):
        while True:
            a = run.matrix(m, m)
            if det(a) != 0:
                break
        b, c, d = run.matrix(m, n), run.matrix(n, m), run.matrix(n, n)
        comp = det(add(d, mul(c, inverse(a), b), -1))
        run.check(sec, "Schur rule over Q", det(blocks(a, b, c, d)) == det(a) * comp)
        run.check(sec, "whitened ratio", det(blocks(a, b, c, d)) / det(a) == comp)
        run.check(sec, "whitened ratio, signal first", det(blocks(d, c, b, a)) / det(a) == comp)


def precision(v, s):
    return dot(s, apply(inverse(v), s))


def filter_snr(v, s, w):
    return dot(s, w) ** 2 / dot(w, apply(v, w))


def proportional(x, y):
    """Whether two vectors span a space of dimension at most one."""
    return rank([x, y]) <= 1


def loewner(run):
    sec = "loewner_order"
    strict = 0
    for n in (1, 2, 3, 4, 4):
        x = random_pd(run, n)
        g = run.matrix(1 if n > 1 else n, n, 3, 2)
        g[0][run.integer(0, n - 1)] = run.nonzero(1, 3)
        bump = mul(tr(g), g)
        y = add(x, bump)
        run.check(sec, "test matrices", is_pd(x) and is_pd(y) and is_psd(bump) and not is_zero(bump))
        run.check(sec, "determinant strictly increases", det(x) < det(y))
        run.check(sec, "trace comparison", trace(mul(inverse(y), x)) <= n)
        run.check(sec, "inverse reverses the order", loewner_le(inverse(y), inverse(x)))
        run.check(sec, "inverse strictly reverses the strict order",
                  loewner_lt(inverse(add(y, eye(n))), inverse(y)))
        for _ in range(3):
            s = [run.nonzero(-4, 4) for _ in range(n)]
            run.check(sec, "precision decreases", precision(y, s) <= precision(x, s))
            best = apply(inverse(x), s)
            run.check(sec, "whitened filter attains the bound",
                      filter_snr(x, s, scal(run.nonzero(1, 4), [best])[0]) == precision(x, s))
            for w in (s, apply(inverse(diag_part(x)), s), [run.nonzero(-4, 4) for _ in range(n)]):
                value, bound = filter_snr(x, s, w), precision(x, s)
                run.check(sec, "filter bound with its equality case",
                          value <= bound and (value == bound) is proportional(w, best))
                strict += int(value < bound)
            run.check(sec, "isotropic filter is optimal only for eigenvectors",
                      (filter_snr(x, s, s) == precision(x, s)) is proportional(apply(x, s), s))
        off_diagonal = not is_zero(add(x, diag_part(x), -1))
        run.check(sec, "Hadamard with its equality case",
                  det(x) <= diag_product(x) and (det(x) < diag_product(x)) is off_diagonal)
        run.check(sec, "Hadamard equality", det(diag_part(x)) == diag_product(x))
        inv = inverse(x)
        for i in range(n):
            coupled = any(x[i][j] != 0 for j in range(n) if j != i)
            factor = inv[i][i] * x[i][i]
            run.check(sec, "coordinate precision", factor > 1 if coupled else factor == 1)
    run.check(sec, "strict filter losses occur", strict > 0)

    for a, b in ((1, 1), (1, 2), (2, 1), (2, 2), (3, 2)):
        v = random_pd(run, a + b)
        for coupled in (True, False):
            nn = [r[:a] for r in v[:a]]
            ns = [r[a:] if coupled else [F(0)] * b for r in v[:a]]
            ss = [r[a:] for r in v[a:]]
            full = blocks(nn, ns, tr(ns), ss)
            comp = add(ss, mul(tr(ns), inverse(nn), ns), -1)
            linked = not is_zero(ns)
            run.check(sec, "Schur complement is positive definite", is_pd(full) and is_pd(comp))
            run.check(sec, "signal block of the inverse",
                      [r[a:] for r in inverse(full)[a:]] == inverse(comp))
            run.check(sec, "whitening gains precision", loewner_le(inverse(ss), inverse(comp)))
            run.check(sec, "determinant gain exactly when coupled", (det(comp) < det(ss)) is linked)
            run.check(sec, "Fischer with its equality case",
                      det(full) <= det(nn) * det(ss) and (det(full) < det(nn) * det(ss)) is linked)
            run.check(sec, "gain formula", det(ss) / det(comp) == det(nn) * det(ss) / det(full))


def corr_cov(rho):
    return [[1 + rho, rho], [rho, 1 + rho]]


def gain(v):
    return diag_product(v) / det(v)


def gain_family(run):
    sec = "gain_family"
    previous = None
    for rho in sorted({run.rational(0, 40) for _ in range(12)}):
        v = corr_cov(rho)
        run.check(sec, "determinant", det(v) == 1 + 2 * rho)
        run.check(sec, "gain formula", gain(v) == (1 + rho) ** 2 / (1 + 2 * rho))
        run.check(sec, "excess over one", gain(v) - 1 == rho ** 2 / (1 + 2 * rho))
        run.check(sec, "increasing for rho >= 0", previous is None or gain(v) > previous)
        previous = gain(v)
    previous = None
    for rho in sorted({run.between(F(-499, 1000), F(0)) for _ in range(12)}):
        v = corr_cov(rho)
        run.check(sec, "positive definite", is_pd(v))
        run.check(sec, "decreasing for rho <= 0", previous is None or gain(v) < previous)
        run.check(sec, "inverse stays in the family", inverse(v) == corr_cov(-rho / (1 + 2 * rho)))
        previous = gain(v)
    edge = corr_cov(F(-1, 2))
    run.check(sec, "rho = -1/2 is the boundary", is_psd(edge) and not is_pd(edge) and det(edge) == 0)
    for _ in range(8):
        rho, s2 = run.rational(0, 30), run.rational(1, 9)
        a, b = run.nonzero(-5, 5), run.nonzero(-5, 5)
        v = corr_cov(rho)
        run.check(sec, "rescaled family", gain(add(scal(s2, eye(2)), scal(rho, [[1, 1], [1, 1]])))
                  == gain(corr_cov(rho / s2)))
        ratio = precision(v, [a, b]) / precision(diag_part(v), [a, b])
        square = a * a + b * b
        run.check(sec, "precision ratio of a general signal", ratio
                  == (1 + rho) * ((1 + rho) * square - 2 * rho * a * b) / ((1 + 2 * rho) * square))
        run.check(sec, "precision ratio of (1,-1)",
                  precision(v, [1, -1]) / precision(diag_part(v), [1, -1]) == 1 + rho)
        run.check(sec, "covariance grows with rho", loewner_le(v, corr_cov(rho + s2)))


def witness(run):
    """The exact value 1002001/2001."""
    sec = "witness"
    target = F(1002001, 2001)
    v = corr_cov(F(1000))
    run.check(sec, "entries", v == [[1001, 1000], [1000, 1001]])
    run.check(sec, "diagonal product and determinant", diag_product(v) == 1002001 and det(v) == 2001)
    run.check(sec, "gain", gain(v) == target and (target.numerator, target.denominator) == (1002001, 2001))
    run.check(sec, "arithmetic", 1001 ** 2 == 1002001 and 1001 ** 2 - 1000 ** 2 == 2001)
    e, o = [1, 0], [1, -1]
    run.check(sec, "precision ratio of (1,0)", precision(v, e) / precision(diag_part(v), e) == target)
    run.check(sec, "precision ratio of (1,-1)", precision(v, o) / precision(diag_part(v), o) == 1001)
    run.check(sec, "filter ratio of (1,0)", precision(v, e) / filter_snr(v, e, e) == target)
    run.check(sec, "filter ratio of (1,-1)", precision(v, o) == filter_snr(v, o, o))
    comp = v[1][1] - v[1][0] * v[0][1] / v[0][0]
    run.check(sec, "conditional variance", comp == F(2001, 1001) and v[1][1] / comp == target)
    other = corr_cov(F(-1000, 2001))
    run.check(sec, "second parameter", gain(other) == target and other == inverse(v) and is_pd(other))
    # (1+r)^2 2001 - 1002001 (1+2r) = (r - 1000)(2001 r + 1000), compared as polynomials in r
    left = [2001 - 1002001, 2 * 2001 - 2 * 1002001, 2001]
    right = [-1000 * 1000, 1000 - 1000 * 2001, 2001]
    run.check(sec, "exactly two parameters", left == right)
    x, y = corr_cov(F(1)), add(corr_cov(F(1)), eye(2))
    run.check(sec, "gain is not Loewner monotone",
              is_pd(x) and loewner_lt(x, y) and (gain(x), gain(y)) == (F(4, 3), F(9, 8)))
    return {"rho": "1000", "gain": str(gain(v)), "determinant": str(det(v)),
            "diagonal_product": str(diag_product(v)), "conditional_variance": str(comp),
            "second_rho": "-1000/2001", "non_monotone_gains": [str(gain(x)), str(gain(y))]}


# ------------------------------------------------------------------ partial isometries

def random_orthogonal(run, n):
    """Cayley transform (1 - K)(1 + K)^(-1) of a random skew-symmetric K."""
    k = [[F(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i):
            k[i][j] = run.nonzero(-2, 2, 2)
            k[j][i] = -k[i][j]
    q = mul(add(eye(n), k, -1), inverse(add(eye(n), k)))
    if q == eye(n):
        raise VerificationError("orthogonal matrix is trivial")
    return q


def charpoly(a):
    """Coefficients of det(x - a), leading first, by the Faddeev-LeVerrier recursion."""
    n = len(a)
    coeffs, m = [F(1)], eye(n)
    for k in range(1, n + 1):
        am = mul(a, m)
        coeffs.append(-trace(am) / k)
        m = add(am, scal(coeffs[-1], eye(n)))
    return coeffs


def stiefel(run):
    sec = "partial_isometries"
    for hub, inner in ((2, 1), (3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 4)):
        for _ in range(3):
            g = run.matrix(hub, inner)
            gram = mul(g, tr(g))
            run.check(sec, "rank obstruction",
                      rank(gram) <= inner and det(gram) == 0 and gram != eye(hub))
        select = [[F(int(i == j)) for j in range(hub)] for i in range(inner)]
        run.check(sec, "right isometry exists when wide enough", mul(select, tr(select)) == eye(inner))

        q = [r[:inner] for r in random_orthogonal(run, hub)]
        qt = tr(q)
        run.check(sec, "orthonormal columns", mul(qt, q) == eye(inner))
        p = mul(q, qt)
        rest = add(eye(hub), p, -1)
        run.check(sec, "projector", mul(p, p) == p and tr(p) == p and trace(p) == inner)
        run.check(sec, "projector is not the identity", p != eye(hub))
        run.check(sec, "kernel dimension", hub - rank(qt) == hub - inner == rank(rest))
        for _ in range(3):
            x = [run.rational(-4, 4) for _ in range(inner)]
            y = [run.rational(-4, 4) for _ in range(inner)]
            run.check(sec, "inner products preserved", dot(apply(q, x), apply(q, y)) == dot(x, y))
            run.check(sec, "norms preserved", dot(apply(q, x), apply(q, x)) == dot(x, x))
            v = [run.rational(-4, 4) for _ in range(hub)]
            pv, cv = apply(p, v), apply(rest, v)
            run.check(sec, "orthogonal decomposition",
                      [s + t for s, t in zip(pv, cv)] == v and dot(pv, cv) == 0
                      and dot(v, v) == dot(pv, pv) + dot(cv, cv))
            for u in (v, cv, apply(q, x)):
                run.check(sec, "kernels of Q^T and Q Q^T agree",
                          any(apply(qt, u)) is any(apply(p, u)))
            run.check(sec, "complement is annihilated", not any(apply(qt, cv)))

            a, t = run.matrix(inner, inner), run.nonzero(-3, 3)
            lift = mul(q, a, qt)
            big, small = add(eye(hub), scal(t, lift)), add(eye(inner), scal(t, a))
            run.check(sec, "determinant transfer", det(big) == det(small))
            run.check(sec, "identity on the complement", apply(big, cv) == cv)
            run.check(sec, "action on the range", apply(big, apply(q, x)) == apply(q, apply(small, x)))
            run.check(sec, "characteristic polynomial transfer",
                      charpoly(lift) == charpoly(a) + [0] * (hub - inner))
            run.check(sec, "characteristic polynomial against a determinant",
                      sum(c * t ** (inner - i) for i, c in enumerate(charpoly(a)))
                      == leibniz(add(scal(t, eye(inner)), a, -1)))

        # polarization recovers Q^T Q from norms alone, for any matrix
        g = run.matrix(hub, inner)
        gram = mul(tr(g), g)
        cols = tr(g)
        for i in range(inner):
            for j in range(inner):
                s = [u + w for u, w in zip(cols[i], cols[j])]
                run.check(sec, "polarization", 2 * gram[i][j]
                          == dot(s, s) - dot(cols[i], cols[i]) - dot(cols[j], cols[j]))

        # without orthonormal columns the transfer fails: stretch Q by 2 and lift the identity
        stretched = scal(2, q)
        lifted = det(add(eye(hub), mul(stretched, tr(stretched))))
        intrinsic = det(add(eye(inner), eye(inner)))
        run.check(sec, "transfer needs orthonormal columns", (lifted, intrinsic) == (5 ** inner, 2 ** inner))


# ------------------------------------------------------------------ certificate

def certificate(seeds):
    runs, constants = [], None
    for seed in seeds:
        run = Run(seed)
        tusi(run)
        kashi(run)
        one_degree = kashi_one_degree(run)
        schur(run)
        definiteness_controls(run)
        loewner(run)
        gain_family(run)
        exact = witness(run)
        stiefel(run)
        found = {"one_degree": one_degree, "witness": exact}
        if constants is not None and constants != found:
            raise VerificationError("constants depend on the seed")
        constants = found
        runs.append({"seed": seed, "checks": sum(run.sections.values()),
                     "checks_by_section": run.sections, "draws_sha256": run.digest(),
                     "converse_grid": run.data["tusi_couple"]})
    return {"schema": "tusi-kashi-schur-stiefel/1", "status": "PASS",
            "checks": sum(r["checks"] for r in runs), "constants": constants, "runs": runs}


def main(argv):
    parser = argparse.ArgumentParser(description="Exact rational oracle.")
    parser.add_argument("--seeds", default="1,2,3", help="comma-separated integers")
    args = parser.parse_args(argv)
    try:
        seeds = [int(s) for s in args.seeds.split(",")]
    except ValueError:
        parser.error("--seeds must be a comma-separated list of integers")
    try:
        result = certificate(seeds)
    except VerificationError as err:
        print(f"FAIL: {err}", file=sys.stderr)
        return 1
    print(json.dumps(result, indent=1, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
