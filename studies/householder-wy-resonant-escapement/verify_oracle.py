#!/usr/bin/env python3
"""Exact oracle for the Householder-WY, impulse-train and product-sphere theorems.

Standard library only. All arithmetic is int / fractions.Fraction, over Q, Q[i] or a cyclotomic
field Q[x]/Phi_n; there is no floating point and there are no bare assert statements (failures
raise, so `-O` changes nothing). Nothing is read from the Lean sources.

e^{-gamma} is represented by a rational r in (0, 1): every identity tested is algebraic in r.
Norms are compared through their squares.

Usage:  python3 -I -B verify_oracle.py [--json] [--seed N]     (default: seeds 1, 2, 3)
"""

import argparse
import json
import random
import sys
from fractions import Fraction as Q


class VerificationError(Exception):
    """An exact identity failed."""


class Ledger:
    """Counts named checks and stops at the first failure."""

    def __init__(self):
        self.count = 0
        self.sections = {}

    def check(self, section, name, ok):
        if ok is not True:
            raise VerificationError(f"{section}: {name}")
        self.count += 1
        self.sections[section] = self.sections.get(section, 0) + 1


# ---------------------------------------------------------------- Gaussian rationals

class G:
    """a + b i with rational a, b."""

    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re, self.im = Q(re), Q(im)

    def __add__(self, o):
        o = lift(o)
        return G(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        o = lift(o)
        return G(self.re - o.re, self.im - o.im)

    def __mul__(self, o):
        o = lift(o)
        return G(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __radd__, __rmul__ = __add__, __mul__

    def __rsub__(self, o):
        return lift(o) - self

    def __neg__(self):
        return G(-self.re, -self.im)

    def __eq__(self, o):
        o = lift(o)
        return self.re == o.re and self.im == o.im

    __hash__ = None

    def conj(self):
        return G(self.re, -self.im)

    def abs2(self):
        return self.re * self.re + self.im * self.im

    def inv(self):
        n = self.abs2()
        return G(self.re / n, -self.im / n)

    def __pow__(self, n):
        out = G(1)
        for _ in range(n):
            out = out * self
        return out


def lift(x):
    return x if isinstance(x, G) else G(x)


def unit_phase(t):
    """Rational point of the unit circle with parameter t."""
    n = 1 + t * t
    return G((1 - t * t) / n, 2 * t / n)


# ---------------------------------------------------------------- matrices over Q[i]

def mat(rows, cols, f):
    return [[lift(f(i, j)) for j in range(cols)] for i in range(rows)]


def eye(n):
    return mat(n, n, lambda i, j: int(i == j))


def mul(a, b):
    inner, cols = len(b), len(b[0]) if b else 0
    return [[sum((r[k] * b[k][j] for k in range(inner)), G(0)) for j in range(cols)] for r in a]


def add(a, b, s=1):
    return [[x + s * y for x, y in zip(r, t)] for r, t in zip(a, b)]


def ct(a, cols=None):
    """Conjugate transpose; `cols` is needed when `a` has no rows."""
    n = len(a[0]) if a else cols or 0
    return [[r[j].conj() for r in a] for j in range(n)]


def eliminate(a, rhs):
    """Gauss-Jordan over Q[i]. Returns (determinant, solution or None)."""
    n = len(a)
    m = [list(r) + list(s) for r, s in zip(a, rhs)]
    d = G(1)
    for c in range(n):
        p = next((r for r in range(c, n) if not m[r][c] == 0), None)
        if p is None:
            return G(0), None
        if p != c:
            m[p], m[c] = m[c], m[p]
            d = -d
        d = d * m[c][c]
        inv = m[c][c].inv()
        m[c] = [x * inv for x in m[c]]
        for r in range(n):
            if r != c and not m[r][c] == 0:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return d, [r[n:] for r in m]


def det(a):
    return eliminate(a, [[] for _ in a])[0]


def norm2(v):
    return sum((x.abs2() for x in v), Q(0))


def inner(u, w):
    """Conjugate-linear in the first argument."""
    return sum((x.conj() * y for x, y in zip(u, w)), G(0))


def apply(m, v):
    return [sum((x * y for x, y in zip(r, v)), G(0)) for r in m]


def reflector(u, beta):
    n = len(u)
    return mat(n, n, lambda i, j: int(i == j) - beta * u[i] * u[j].conj())


def is_unitary(h):
    n = len(h)
    return mul(ct(h), h) == eye(n), mul(h, ct(h)) == eye(n)


# ---------------------------------------------------------------- random exact data

def rnd_q(rng, size=6, den=5):
    return Q(rng.randint(-size, size), rng.randint(1, den))


def rnd_g(rng):
    return G(rnd_q(rng), rnd_q(rng))


def rnd_vec(rng, n):
    while True:
        v = [rnd_g(rng) for _ in range(n)]
        if norm2(v) != 0:
            return v


def rnd_real_unit(rng, n):
    """Rational point of S^{n-1} by inverse stereographic projection."""
    y = [rnd_q(rng) for _ in range(n - 1)]
    s = sum((t * t for t in y), Q(0))
    v = [2 * t / (1 + s) for t in y] + [(s - 1) / (1 + s)]
    rng.shuffle(v)
    return v


def rnd_unit(rng, n):
    v = rnd_real_unit(rng, 2 * n)
    return [G(v[2 * i], v[2 * i + 1]) for i in range(n)]


def rnd_rate(rng):
    """Rational in (0, 1)."""
    d = rng.randint(2, 40)
    return Q(rng.randint(1, d - 1), d)


# ---------------------------------------------------------------- Part 1

def verify_reflector(led, rng):
    sec = "reflector"
    outcomes = {True: 0, False: 0}
    for n in range(1, 6):
        for trial in range(8):
            u = rnd_vec(rng, n) if trial % 2 else rnd_unit(rng, n)
            s = norm2(u)
            z = unit_phase(rnd_q(rng))
            beta = (1 - z) * (1 / s) if trial % 4 < 2 else rnd_g(rng)
            h = reflector(u, beta)
            scalar = beta + beta.conj() == beta.abs2() * s
            outcomes[scalar] += 1
            left, right = is_unitary(h)
            led.check(sec, "unitary iff scalar condition", left == scalar and right == scalar)
            led.check(sec, "determinant", det(h) == 1 - beta * s)
            for mu in range(n + 1):
                lhs = det(add([[mu * x for x in r] for r in eye(n)], h, -1))
                led.check(sec, "characteristic polynomial",
                          lhs == G(mu - 1) ** (n - 1) * (mu - 1 + beta * s))
            v = rnd_vec(rng, n)
            c = inner(u, v) * (1 / s)
            w = [x - c * y for x, y in zip(v, u)]
            led.check(sec, "eigenvector u", apply(h, u) == [(1 - beta * s) * x for x in u])
            led.check(sec, "orthogonal vector fixed", inner(u, w) == 0 and apply(h, w) == w)
            if s == 1:
                led.check(sec, "unit case", scalar == ((1 - beta).abs2() == 1))
                a, b = unit_phase(rnd_q(rng)), unit_phase(rnd_q(rng))
                led.check(sec, "group law", mul(reflector(u, 1 - a), reflector(u, 1 - b))
                          == reflector(u, 1 - a * b))
                led.check(sec, "determinant is the phase", det(reflector(u, 1 - a)) == a)
    led.check(sec, "both outcomes sampled", min(outcomes.values()) > 5)
    for n in range(1, 6):
        u = [G(x) for x in rnd_real_unit(rng, n)] if n > 1 else [G(1)]
        good = [b for b in (Q(k, 12) for k in range(-60, 61))
                if is_unitary(reflector(u, G(b))) == (True, True)]
        led.check(sec, "real unitary scalars are 0 and 2", good == [0, 2])
        h = reflector(u, G(2))
        led.check(sec, "real reflection has order two and determinant -1",
                  mul(h, h) == eye(n) and h != eye(n) and det(h) == -1)
        plus = det(add(h, eye(n), -1)) == 0
        led.check(sec, "eigenvalue +1 occurs iff the dimension is at least 2", plus == (n >= 2))
        led.check(sec, "zero vector: always unitary",
                  is_unitary(reflector([G(0)] * n, rnd_g(rng))) == (True, True))
    u = [G(Q(3, 5)), G(0, Q(4, 5))]
    h, p, order = reflector(u, 1 - G(0, 1)), eye(2), 0
    while order == 0 or p != eye(2):
        p, order = mul(p, h), order + 1
    led.check(sec, "phase i gives order four", order == 4)


def wy_factor(us, betas):
    """T by the recurrence, last column -beta T U* u."""
    t = []
    for k, (u, b) in enumerate(zip(us, betas)):
        g = [inner(us[j], u) for j in range(k)]
        col = [-b * x for x in apply(t, g)]
        t = [r + [c] for r, c in zip(t, col)] + [[G(0)] * k + [b]]
    return t


def columns(us, n):
    return [[u[i] for u in us] for i in range(n)]


def wy_matrix(us, t, n):
    if not us:
        return eye(n)
    c = columns(us, n)
    return add(eye(n), mul(mul(c, t), ct(c)), -1)


def ordered_product(us, betas, n):
    q = eye(n)
    for u, b in zip(us, betas):
        q = mul(q, reflector(u, b))
    return q


def gram_sides(us, t):
    """(T + T*, T* G T, T G T*)."""
    gram = [[inner(a, b) for b in us] for a in us]
    s = ct(t)
    return add(t, s), mul(mul(s, gram), t), mul(mul(t, gram), s)


def verify_wy(led, rng):
    sec = "compact_wy"
    for n in range(1, 5):
        for r in range(0, 6):
            us = [rnd_vec(rng, n) for _ in range(r)]
            if r >= 3:
                us[2] = [us[0][i] + us[1][i] for i in range(n)]
            betas = [rnd_g(rng) for _ in range(r)]
            if r >= 4:
                us[3] = [G(0)] * n
            t = wy_factor(us, betas)
            led.check(sec, "product equals 1 - U T U*",
                      ordered_product(us, betas, n) == wy_matrix(us, t, n))
            led.check(sec, "upper triangular, diagonal beta", all(
                t[i][j] == 0 for i in range(r) for j in range(i))
                and all(t[i][i] == betas[i] for i in range(r)))
            us = [v if norm2(v) else rnd_vec(rng, n) for v in us]
            betas = [(1 - unit_phase(Q(rng.randint(1, 9), rng.randint(1, 5)))) * (1 / norm2(u))
                     for u in us]
            t, q = wy_factor(us, betas), ordered_product(us, betas, n)
            led.check(sec, "unitary product", q == wy_matrix(us, t, n)
                      and is_unitary(q) == (True, True))
            if r:
                a, b, c = gram_sides(us, t)
                led.check(sec, "T + T* = T* G T = T G T*", a == b and a == c)
                gram = [[inner(x, y) for y in us] for x in us]
                inv = eliminate(t, eye(r))[1]
                led.check(sec, "T^-1 + T^-* = G", add(inv, ct(inv)) == gram)
            if r >= 2:
                cut = rng.randint(1, r - 1)
                t1, t2 = wy_factor(us[:cut], betas[:cut]), wy_factor(us[cut:], betas[cut:])
                cross = [[inner(x, y) for y in us[cut:]] for x in us[:cut]]
                led.check(sec, "block merge", [row[cut:] for row in t[:cut]]
                          == [[-x for x in row] for row in mul(mul(t1, cross), t2)]
                          and [row[cut:] for row in t[cut:]] == t2)
    a, b, _ = gram_sides([[G(0), G(0)]], wy_factor([[G(0), G(0)]], [G(1)]))
    led.check(sec, "identity fails for a zero vector", a == [[G(2)]] and b == [[G(0)]])


class Counter:
    """Runs matrix products loop by loop and counts multiply-adds."""

    def __init__(self):
        self.ops = 0

    def product(self, a, b):
        out = []
        for row in a:
            line = []
            for j in range(len(b[0])):
                acc = G(0)
                for k, x in enumerate(row):
                    acc = acc + x * b[k][j]
                    self.ops += 1
                line.append(acc)
            out.append(line)
        return out


def verify_ket_bra(led, rng):
    sec = "ket_bra"
    tally = {"associative": 0, "tie": 0, "pairwise": 0}
    for d in range(1, 5):
        for m in range(1, 6):
            for n in range(1, 6):
                v, k = ([[G(rng.randint(-3, 3), rng.randint(-3, 3)) for _ in range(d)]
                         for _ in range(n)] for _ in range(2))
                q = [[G(rng.randint(-3, 3), rng.randint(-3, 3)) for _ in range(d)]
                     for _ in range(m)]
                vm, km, qm = columns(v, d), columns(k, d), columns(q, d)
                one, two = Counter(), Counter()
                pair = one.product(vm, one.product(ct(km), qm))
                assoc = two.product(two.product(vm, ct(km)), qm)
                direct = [[sum((inner(k[j], q[i]) * v[j][a] for j in range(n)), G(0))
                           for i in range(m)] for a in range(d)]
                led.check(sec, "same result", pair == assoc and pair == direct)
                led.check(sec, "counts", one.ops == m * n * 2 * d
                          and two.ops == n * d * d + m * d * d)
                led.check(sec, "crossover", (two.ops < one.ops) == (d * (m + n) < 2 * m * n)
                          and (two.ops == one.ops) == (d * (m + n) == 2 * m * n)
                          and (two.ops < one.ops) == (d * m < n * max(0, 2 * m - d)))
                tally["associative" if two.ops < one.ops else
                      "tie" if two.ops == one.ops else "pairwise"] += 1
    led.check(sec, "all three regimes occur", min(tally.values()) > 0)
    return tally


# ---------------------------------------------------------------- Part 2

def simulate(lam, alpha, pulses):
    z, out = G(0), [G(0)]
    for p in pulses:
        z = lam * z + alpha * p
        out.append(z)
    return out


def verify_oscillator(led, rng):
    sec = "oscillator"
    for trial in range(12):
        r, w, alpha = rnd_rate(rng), unit_phase(rnd_q(rng)), rnd_g(rng)
        if trial < 4:
            w = [G(1), G(-1), G(0, 1), G(0, -1)][trial]
        lam = w * r
        pulses = [rng.randint(0, 1) for _ in range(14)]
        for seq in (pulses, [1] * 14, [0] * 14):
            zs = simulate(lam, alpha, seq)
            led.check(sec, "convolution", all(
                zs[t] == alpha * sum((lam ** (t - 1 - s) * seq[s] for s in range(t)), G(0))
                for t in range(15)))
            led.check(sec, "uniform bound", all(
                z.abs2() * (1 - r) ** 2 <= alpha.abs2() for z in zs))
        for period in range(1, 6):
            cycles = 5
            seq = [int(t % period == 0) for t in range(cycles * period + 1)]
            zs = simulate(lam, alpha, seq)
            q = lam ** period
            limit = alpha * (1 - q).inv()
            led.check(sec, "error after impulse m is limit * q^(m+1)", all(
                limit - zs[m * period + 1] == limit * q ** (m + 1) for m in range(cycles + 1)))
            led.check(sec, "contraction", q.abs2() == r ** (2 * period) and q.abs2() < 1)
            led.check(sec, "between impulses", all(
                zs[m * period + 1 + s] == lam ** s * zs[m * period + 1]
                for m in range(cycles) for s in range(period)))
            led.check(sec, "amplitude formula", (1 - q).abs2()
                      == 1 - 2 * r ** period * (w ** period).re + r ** (2 * period))


def poly_mod(a, m):
    """Remainder of a modulo the monic polynomial m (coefficients from low to high)."""
    a, k = list(a), len(m) - 1
    while len(a) > k:
        c = a.pop()
        for i in range(k):
            a[len(a) - k + i] -= c * m[i]
    return a + [Q(0)] * (k - len(a))


def cyclotomic(n):
    """Phi_n by dividing x^n - 1 by Phi_d for the proper divisors d of n."""
    num = [Q(-1)] + [Q(0)] * (n - 1) + [Q(1)]
    for d in range(1, n):
        if n % d == 0:
            den, quo = cyclotomic(d), []
            while len(num) >= len(den):
                c = num[-1]
                quo.append(c)
                for i, x in enumerate(reversed(den)):
                    num[-1 - i] -= c * x
                num.pop()
            num = quo[::-1]
    return num


def amp_denominator(n, phi, r, period):
    """|1 - r^P z^P|^2 in Q(z), z = exp(2 pi i / n), as coefficients modulo Phi_n."""
    a = r ** period
    c = [Q(0)] * n
    c[0] += 1 + a * a
    c[period % n] -= a
    c[-period % n] -= a
    return poly_mod(c, phi)


def cos2(n, k):
    """2 cos(2 pi k / n) for n in {1, 2, 3, 4, 6}, where it is an integer."""
    table = {1: [2], 2: [2, -2], 3: [2, -1, -1], 4: [2, 0, -2, 0], 6: [2, 1, -1, -2, -1, 1]}
    return table[n][k % n]


def verify_selectivity(led, rng):
    sec = "selectivity"
    rates = [Q(1, 10 ** 6), 1 - Q(1, 10 ** 6), Q(1, 2)] + [rnd_rate(rng) for _ in range(5)]
    for r in rates:
        flat = [1 / (1 - r ** p) for p in range(1, 13)]
        led.check(sec, "flat limit strictly decreasing", all(
            a > b for a, b in zip(flat, flat[1:])))
        for sign in (1, -1):
            led.check(sec, "real multiplier: every period above 2 loses to 2", all(
                1 - (sign * r) ** p > 1 - r ** 2 > 0 for p in range(3, 20)))
        led.check(sec, "negative multiplier: 2 beats 1", 1 - r ** 2 < 1 + r)
        for h in range(1, 9):
            n = 2 * h
            phi, x = cyclotomic(n), r ** h
            tail = [Q(0)] * (len(phi) - 2)
            led.check(sec, "in phase", amp_denominator(n, phi, r, n) == [(1 - x * x) ** 2] + tail)
            led.check(sec, "anti-phase", amp_denominator(n, phi, r, h) == [(1 + x) ** 2] + tail)
            up, down = (1 + x) / (1 - x * x), (1 - x) / (1 - x * x)
            led.check(sec, "ratios", up == 1 / (1 - x) > 1 and down == 1 / (1 + x) < 1)
            led.check(sec, "quotient", up / down == (1 + x) / (1 - x))
        for n in (2, 3, 4, 6):
            best = (1 - r ** n) ** 2
            others = [1 - r ** p * cos2(n, p) + r ** (2 * p) for p in range(1, 25) if p != n]
            condition = n <= 4 or best < Q(3, 4)
            led.check(sec, "global maximum under the condition",
                      not condition or all(best < y for y in others))
    led.check(sec, "resonance is not always the global maximum",
              1 - Q(1, 2) + Q(1, 4) < (1 - Q(1, 2) ** 6) ** 2 < (1 + Q(1, 2) ** 3) ** 2)


# ---------------------------------------------------------------- Part 3

def crest2(x):
    """Squared crest factor of a list of blocks."""
    flat = [t for b in x for t in b]
    return max(t * t for t in flat) / (sum((t * t for t in flat), Q(0)) / len(flat))


def verify_crest(led, rng):
    sec = "crest"
    for k in range(1, 7):
        for m in range(1, 6):
            x = [rnd_real_unit(rng, k) if k > 1 else [Q(rng.choice((-1, 1)))] for _ in range(m)]
            flat = [t for b in x for t in b]
            led.check(sec, "unit blocks", all(sum(t * t for t in b) == 1 for b in x))
            led.check(sec, "mean square is 1/k", sum(t * t for t in flat) / (m * k) == Q(1, k))
            vertex = any(sum(t != 0 for t in b) == 1 for b in x)
            led.check(sec, "ceiling, equality iff a block is +-e_j",
                      crest2(x) <= k and (crest2(x) == k) == vertex)
            y = [list(b) for b in x]
            j = rng.randrange(k)
            y[rng.randrange(m)] = [Q(rng.choice((-1, 1)) * int(i == j)) for i in range(k)]
            led.check(sec, "attained", crest2(y) == k)
            free = [[rnd_q(rng) for _ in range(k)] for _ in range(m)]
            free[0][0] = Q(1)
            led.check(sec, "unconstrained ceiling", crest2(free) <= m * k)
            c = rng.randint(2, 9)
            led.check(sec, "scale invariance", crest2([[c * t for t in b] for b in free])
                      == crest2(free))
            one = [[Q(int(a == 0 and i == j)) for i in range(k)] for a in range(m)]
            led.check(sec, "unconstrained ceiling attained, ratio m",
                      crest2(one) == m * k == m * crest2(y))
    led.check(sec, "bracket for sqrt 3", Q(1732, 1000) ** 2 < 3 < Q(1733, 1000) ** 2)


def nearest(L, c):
    """Nearest multiple of 1/L, ties upwards."""
    return Q((2 * L * c + 1) // 2, L)


def error2(L, v):
    return sum(((nearest(L, c) - c) ** 2 for c in v), Q(0))


def near_midpoint_vector(L, rng):
    """Rational unit 3-vector close to a point with all coordinates at grid midpoints."""
    target = 4 * L * L
    size = target - 1 if (target - 1) % 8 == 3 else target + 3
    odd = range(1, 2 * L + 2, 2)
    squares = {o * o: o for o in odd}
    options = [(a, b, squares[size - a * a - b * b]) for a in odd for b in odd
               if size - a * a - b * b in squares]
    a, b, c = rng.choice(options)
    # rational point: stereographic image of a rounded parameter
    scale = 10 ** 12
    y = [Q(round(Q(t * scale, 2 * L - c)), scale) for t in (a, b)]
    s = y[0] ** 2 + y[1] ** 2
    return [2 * y[0] / (1 + s), 2 * y[1] / (1 + s), (s - 1) / (1 + s)]


def verify_grid(led, rng):
    sec = "grid"
    worst = Q(0)
    for L in (1, 2, 3, 10, 127, 128):
        for k in range(1, 7):
            for _ in range(6):
                m = rng.randint(1, 4)
                x = [rnd_real_unit(rng, k) if k > 1 else [Q(1)] for _ in range(m)]
                pts = [nearest(L, c) for b in x for c in b]
                led.check(sec, "grid points in range", all(
                    (p * L).denominator == 1 and abs(p) <= 1 for p in pts))
                led.check(sec, "coordinate error", all(
                    abs(nearest(L, c) - c) <= Q(1, 2 * L) for b in x for c in b))
                errs = [error2(L, b) for b in x]
                led.check(sec, "block error", all(e <= Q(k, 4 * L * L) for e in errs))
                led.check(sec, "relative error", sum(errs) / m <= Q(k, 4 * L * L))
                if k % 4:
                    led.check(sec, "parity gap", all(
                        e <= (k - Q(1, 4 * L + 1)) / (4 * L * L) for e in errs))
        if L % 2:
            led.check(sec, "attained for k = 4", error2(L, [Q(1, 2)] * 4) == Q(4, 4 * L * L))
    for L in range(1, 9):
        sums = {0}
        for k in range(1, 7):
            sums = {s + o * o for s in sums for o in range(1, 2 * L, 2)}
            hit = 4 * L * L in sums
            led.check(sec, "k odd squares sum to 4L^2 only if 4 divides k", not hit or k % 4 == 0)
            led.check(sec, "k = 4: they do iff L is odd", k != 4 or hit == (L % 2 == 1))
    for _ in range(40):
        v = near_midpoint_vector(127, rng)
        e = error2(127, v)
        led.check(sec, "near-midpoint vector", sum(t * t for t in v) == 1
                  and e <= (3 - Q(1, 509)) / 64516 and e < Q(465, 10 ** 7))
        worst = max(worst, e)
    led.check(sec, "near-midpoint vectors almost reach the bound", worst > Q(46, 10 ** 6))
    led.check(sec, "3/(4*127^2) = 3/64516", Q(3, 4 * 127 ** 2) == Q(3, 64516))
    led.check(sec, "3/64516 lies above 4.65e-5 and below 4.6501e-5",
              Q(465, 10 ** 7) < Q(3, 64516) < Q(46501, 10 ** 9))
    led.check(sec, "excess is 3/32258000000", Q(3, 64516) - Q(465, 10 ** 7) == Q(3, 32258000000))
    return worst


# ---------------------------------------------------------------- corrupted inputs

def verify_negative_controls(led):
    """Wrong conventions and perturbed data must be rejected by the same predicates."""
    sec = "negative_controls"
    n, r = 3, 3
    us = [[G(1), G(0, 1), G(2)], [G(0), G(1, 1), G(1)], [G(1), G(1), G(0, -1)]]
    betas = [(1 - unit_phase(Q(k + 1, 2))) * (1 / norm2(u)) for k, u in enumerate(us)]
    t, q = wy_factor(us, betas), ordered_product(us, betas, n)
    led.check(sec, "reversed product order", ordered_product(us[::-1], betas[::-1], n)
              != wy_matrix(us, t, n))
    lower = [[t[j][i] for j in range(r)] for i in range(r)]
    led.check(sec, "transposed T", wy_matrix(us, lower, n) != q)
    flipped = [[x if i == j else -x for j, x in enumerate(row)] for i, row in enumerate(t)]
    led.check(sec, "wrong sign in the last column", wy_matrix(us, flipped, n) != q)
    bad = [row[:] for row in t]
    bad[0][2] = bad[0][2] + Q(1, 1000)
    a, b, _ = gram_sides(us, bad)
    led.check(sec, "perturbed T breaks the identity", a != b)
    a, b, _ = gram_sides(us, wy_factor(us, [G(1)] * 3))
    led.check(sec, "non-unitary factors break the identity", a != b)
    led.check(sec, "beta = 4/|u|^2 is not unitary",
              is_unitary(reflector(us[0], G(4) * (1 / norm2(us[0])))) == (False, False))
    lam = unit_phase(Q(1, 3)) * Q(4, 5)
    zs = simulate(lam, G(1), [1, 0, 1, 1])
    led.check(sec, "shifted exponent", zs[4] != sum(
        (lam ** (4 - s) * [1, 0, 1, 1][s] for s in range(4)), G(0)))
    led.check(sec, "error bound for half the step size",
              error2(1, [Q(3, 5), Q(4, 5), Q(0)]) > Q(3, 4 * 2 ** 2))


def run(seed):
    led, rng = Ledger(), random.Random(seed)
    verify_reflector(led, rng)
    verify_wy(led, rng)
    tally = verify_ket_bra(led, rng)
    verify_oscillator(led, rng)
    verify_selectivity(led, rng)
    verify_crest(led, rng)
    worst = verify_grid(led, rng)
    verify_negative_controls(led)
    return {"seed": seed, "checks": led.count, "checks_by_section": led.sections,
            "crossover_regimes": tally,
            "largest_bloch_error_times_1e12_floor": worst * 10 ** 12 // 1}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--seed", type=int, action="append", help="may be repeated; default 1 2 3")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)
    try:
        runs = [run(s) for s in args.seed or (1, 2, 3)]
    except VerificationError as err:
        print(f"FAIL {err}", file=sys.stderr)
        return 1
    if args.json:
        out = {"schema": "householder-wy-resonant-escapement/1", "runs": runs, "status": "PASS"}
        print(json.dumps(out, indent=1, sort_keys=True))
    else:
        for out in runs:
            for name, k in out["checks_by_section"].items():
                print(f"ok {name}: {k}")
            print(f"PASS {out['checks']} exact checks (seed {out['seed']})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
