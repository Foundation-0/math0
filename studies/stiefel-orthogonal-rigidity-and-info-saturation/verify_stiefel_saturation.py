#!/usr/bin/env python3
"""Exact rational oracle for the Stiefel, Procrustes, Ky Fan and Shannon saturation theorems.

Standard library only. Matrices have int / fractions.Fraction entries. An entropy is a rational
combination of logarithms of positive rationals and is stored by its coefficients on log(prime);
these are linearly independent over Q, so equality is decided coefficientwise, and signs are
decided by comparing integers. There is no floating point and there are no bare assert statements
(failures raise, so `-O` changes nothing).

Usage:  python3 -I -B verify_stiefel_saturation.py [--json] [--seed N]
"""

import argparse
import hashlib
import itertools
import json
import random
import sys
from fractions import Fraction as F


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


# ---------------------------------------------------------------- linear algebra over Q

def mul(*ms):
    out = ms[0]
    for b in ms[1:]:
        cols = list(zip(*b))
        out = [[sum(x * y for x, y in zip(r, c)) for c in cols] for r in out]
    return out


def tr(a):
    return [list(c) for c in zip(*a)]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def diag(v):
    return [[v[i] if i == j else 0 for j in range(len(v))] for i in range(len(v))]


def lin(a, b, s=1):
    return [[x + s * y for x, y in zip(r, t)] for r, t in zip(a, b)]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def frob(a):
    return sum(x * x for r in a for x in r)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def apply(a, x):
    return [dot(r, x) for r in a]


def columns(a, idx):
    return [[r[j] for j in idx] for r in a]


def hstack(a, b):
    return [r + t for r, t in zip(a, b)]


def solve(a, rhs):
    """Gauss-Jordan over Q; returns (rank, det, reduced right-hand side)."""
    a = [[F(x) for x in r] for r in a]
    b = [[F(x) for x in r] for r in rhs]
    rows, cols, rank, det = len(a), len(a[0]), 0, F(1)
    for c in range(cols):
        piv = next((r for r in range(rank, rows) if a[r][c]), None)
        if piv is None:
            det = F(0)
            continue
        if piv != rank:
            a[piv], a[rank], b[piv], b[rank], det = a[rank], a[piv], b[rank], b[piv], -det
        p = a[rank][c]
        det *= p
        a[rank], b[rank] = [x / p for x in a[rank]], [x / p for x in b[rank]]
        for r in range(rows):
            f = a[r][c]
            if r != rank and f:
                a[r] = [x - f * y for x, y in zip(a[r], a[rank])]
                b[r] = [x - f * y for x, y in zip(b[r], b[rank])]
        rank += 1
        if rank == rows:
            break
    return rank, det, b


def rank(a):
    return solve(a, [[] for _ in a])[0]


def inverse(a):
    rk, _, b = solve(a, eye(len(a)))
    if rk != len(a):
        raise VerificationError("singular matrix")
    return b


def charpoly(a):
    """Coefficients of det(x - a), leading first, by Faddeev-LeVerrier."""
    n, m, out = len(a), eye(len(a)), [F(1)]
    for k in range(1, n + 1):
        am = mul(a, m)
        c = -F(trace(am)) / k
        out.append(c)
        m = lin(am, diag([c] * n))
    return out


def poly_from_roots(roots):
    p = [F(1)]
    for r in roots:
        p = [x - r * y for x, y in zip(p + [0], [0] + p)]
    return p


def orthogonal(rng, n, reflect=None):
    """Random rational orthogonal matrix: Cayley transform, optionally times a reflection."""
    s = [[F(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i):
            s[i][j] = F(rng.randint(-3, 3), rng.randint(1, 3))
            s[j][i] = -s[i][j]
    q = mul(lin(eye(n), s, -1), inverse(lin(eye(n), s)))
    if rng.getrandbits(1) if reflect is None else reflect:
        q[0] = [-x for x in q[0]]
    return q


def vector(rng, n):
    return [F(rng.randint(-9, 9), rng.randint(1, 5)) for _ in range(n)]


# ---------------------------------------------------------------- Part 1

def verify_stiefel(led, rng):
    sec, shapes = "stiefel", [(1, 1), (1, 4), (2, 3), (3, 5), (4, 4), (3, 7)]
    for d, big in shapes:
        q = orthogonal(rng, big)[:d]
        led.check(sec, "Q Q^T = 1", mul(q, tr(q)) == eye(d))
        p = mul(tr(q), q)
        led.check(sec, "projector symmetric", tr(p) == p)
        led.check(sec, "projector idempotent", mul(p, p) == p)
        led.check(sec, "projector trace and rank", trace(p) == d and rank(p) == d)
        led.check(sec, "range P = range Q^T", rank(hstack(p, tr(q))) == d)
        for _ in range(4):
            s, t, x = vector(rng, d), vector(rng, d), vector(rng, big)
            qs, qt, px = apply(tr(q), s), apply(tr(q), t), apply(p, x)
            res = [a - b for a, b in zip(x, px)]
            led.check(sec, "right inverse", apply(q, qs) == s)
            led.check(sec, "norm preserved", dot(qs, qs) == dot(s, s))
            led.check(sec, "inner product preserved", dot(qs, qt) == dot(s, t))
            led.check(sec, "range fixed", apply(p, qs) == qs)
            led.check(sec, "residual orthogonal to range", dot(res, qs) == 0)
            led.check(sec, "Pythagoras", dot(res, res) + dot(px, px) == dot(x, x))
    return {"shapes": shapes}


COSINES = [(F(1), F(0)), (F(3, 5), F(4, 5)), (F(5, 13), F(12, 13)), (F(8, 17), F(15, 17)),
           (F(0), F(1)), (F(4, 5), F(3, 5))]


def verify_procrustes(led, rng):
    sec, rows = "procrustes", []
    for k in (1, 2, 3, 4):
        for _ in range(2):
            n = 2 * k + rng.randint(0, 1)
            cs = [rng.choice(COSINES) for _ in range(k)]
            sigma = [c for c, _ in cs]
            w, u, v = orthogonal(rng, n), orthogonal(rng, k), orthogonal(rng, k)
            a0 = [[int(i == j) for j in range(k)] for i in range(n)]
            b0 = [[cs[j][0] if i == j else cs[j][1] if i == j + k else 0 for j in range(k)]
                  for i in range(n)]
            a, b = mul(w, a0, tr(v)), mul(w, b0, tr(u))
            led.check(sec, "A, B orthonormal", mul(tr(a), a) == eye(k) == mul(tr(b), b))
            led.check(sec, "B^T A = U S V^T", mul(tr(b), a) == mul(u, diag(sigma), tr(v)))
            low = 2 * k - 2 * sum(sigma)
            star = mul(u, tr(v))
            trials = [orthogonal(rng, k) for _ in range(8)]
            trials += [mul(u, diag(e), tr(v)) for e in itertools.product((1, -1), repeat=k)]
            for q in trials:
                t = trace(mul(tr(q), tr(b), a))
                dist = frob(lin(a, mul(b, q), -1))
                led.check(sec, "Q orthogonal", mul(tr(q), q) == eye(k))
                led.check(sec, "Frobenius-trace identity", dist == 2 * k - 2 * t)
                led.check(sec, "trace bound", t <= sum(sigma))
                led.check(sec, "distance bound", dist >= low)
            led.check(sec, "U V^T orthogonal", mul(tr(star), star) == eye(k))
            led.check(sec, "U V^T attains trace", trace(mul(tr(star), tr(b), a)) == sum(sigma))
            led.check(sec, "U V^T attains distance", frob(lin(a, mul(b, star), -1)) == low)
            rows.append([n, k, str(low)])
    return {"n_k_minimum": rows}


def verify_spectral(led, rng):
    sec, rows = "spectral", []
    for n, k in ((2, 1), (3, 1), (3, 2), (4, 2), (5, 2), (5, 3)):
        top = sorted((F(rng.randint(4, 9), rng.randint(1, 2)) for _ in range(k)), reverse=True)
        low = sorted((F(rng.randint(-9, 3), rng.randint(1, 2)) for _ in range(n - k)), reverse=True)
        lam, w = top + low, orthogonal(rng, n)
        km = mul(w, diag(lam), tr(w))
        led.check(sec, "K symmetric", km == tr(km))
        led.check(sec, "eigenvalues of K", charpoly(km) == poly_from_roots(lam))
        ceil, gap = sum(lam[:k]), lam[k - 1] - lam[k]
        led.check(sec, "strict gap", gap > 0)

        def value(x, m=km):
            return trace(mul(tr(x), m, x))

        for _ in range(6):
            x = columns(orthogonal(rng, n), range(k))
            y = mul(tr(w), x)
            p = [dot(r, r) for r in y]
            mu = (lam[k - 1] + lam[k]) / 2
            deficit = sum((lam[i] - mu) * (1 - p[i]) if i < k else (mu - lam[i]) * p[i]
                          for i in range(n))
            led.check(sec, "Ky Fan bound", value(x) <= ceil)
            led.check(sec, "deficit formula", ceil - value(x) == deficit)
            led.check(sec, "projector diagonal in [0, 1]",
                      all(0 <= e <= 1 for e in p) and sum(p) == k)
        picks = [sum(lam[i] for i in c) for c in itertools.combinations(range(n), k)]
        led.check(sec, "best eigenvector selection is the top k", max(picks) == ceil)
        led.check(sec, "top selection unique under the gap", picks.count(ceil) == 1)
        frame = columns(w, range(k))
        for _ in range(3):
            u = mul(frame, orthogonal(rng, k))
            v = mul(frame, orthogonal(rng, k))
            q = mul(tr(u), v)
            led.check(sec, "both attain", value(u) == ceil == value(v))
            led.check(sec, "same projector", mul(u, tr(u)) == mul(v, tr(v)))
            led.check(sec, "same column space", rank(hstack(u, v)) == k)
            led.check(sec, "Q = U^T V orthogonal", mul(tr(q), q) == eye(k))
            led.check(sec, "V = U Q", mul(u, q) == v)
        for c, s in COSINES[1:4]:
            tilt = [r[:k - 1] + [c * r[k - 1] + s * r[k]] for r in w]
            led.check(sec, "tilted frame orthonormal", mul(tr(tilt), tilt) == eye(k))
            led.check(sec, "tilting loses sin^2 times gap", ceil - value(tilt) == s * s * gap)
        flat = lam[:k] + [lam[k - 1]] + sorted((min(x, lam[k - 1]) for x in lam[k + 1:]),
                                               reverse=True)
        kf = mul(w, diag(flat), tr(w))
        u, v = frame, columns(w, list(range(k - 1)) + [k])
        led.check(sec, "collapsed gap: both attain", value(u, kf) == sum(flat[:k]) == value(v, kf))
        led.check(sec, "collapsed gap: orthonormal", mul(tr(v), v) == eye(k))
        led.check(sec, "collapsed gap: column spaces differ", rank(hstack(u, v)) == k + 1)
        rows.append([n, k, str(ceil), str(gap)])
    km = diag([2, 1, 1])
    u, v = [[1, 0], [0, 1], [0, 0]], [[1, 0], [0, 0], [0, 1]]
    led.check(sec, "explicit witness: eigenvalues", charpoly(km) == poly_from_roots([2, 1, 1]))
    led.check(sec, "explicit witness: both attain 3",
              trace(mul(tr(u), km, u)) == 3 == trace(mul(tr(v), km, v)))
    led.check(sec, "explicit witness: orthonormal", mul(tr(u), u) == eye(2) == mul(tr(v), v))
    led.check(sec, "explicit witness: V != U U^T V", mul(u, tr(u), v) != v)
    led.check(sec, "explicit witness: column spaces differ", rank(hstack(u, v)) == 3)
    return {"n_k_ceiling_gap": rows}


def gauge(k, s):
    return diag([F(s), 1 / F(s)] + [1] * (k - 2))


def verify_gauge(led, rng):
    sec, norms = "gauge", []
    for k in (2, 3, 4):
        n = k + 1
        u = [vector(rng, k) for _ in range(n)]
        w = [vector(rng, k) for _ in range(n)]
        frame = columns(orthogonal(rng, n), range(k))
        base, group = mul(u, tr(w)), []
        while len(group) < 3:
            g = [vector(rng, k) for _ in range(k)]
            if rank(g) == k:
                group.append(g)
        for g in group + [gauge(k, 7)]:
            led.check(sec, "pairing invariant",
                      mul(mul(u, g), tr(mul(w, tr(inverse(g))))) == base)
        for e in range(1, 6):
            s = 10 ** e
            g = gauge(k, s)
            led.check(sec, "determinant one", solve(g, [[] for _ in g])[1] == 1)
            led.check(sec, "norm formula", frob(g) == F(s) ** 2 + F(1, s) ** 2 + k - 2)
            led.check(sec, "exceeds bound", frob(g) > s ** 2)
            led.check(sec, "orthonormal frame stretched equally", frob(mul(frame, g)) == frob(g))
        for flip in (False, True):
            q = orthogonal(rng, k, flip)
            led.check(sec, "determinant of Q", solve(q, [[] for _ in q])[1] == (-1 if flip else 1))
            led.check(sec, "orthogonal factor preserves norm", frob(mul(u, q)) == frob(u))
        norms.append(str(frob(gauge(k, 10))))
    return {"frobSq_at_s_10": norms}


# ---------------------------------------------------------------- exact logarithms

class Log:
    """An element of the Q-span of {log p : p prime}."""

    def __init__(self, coeffs=None):
        self.c = {p: x for p, x in (coeffs or {}).items() if x}

    @staticmethod
    def of(r):
        r, out = F(r), {}
        if r <= 0:
            raise VerificationError("logarithm of a nonpositive number")
        for m, sign in ((r.numerator, 1), (r.denominator, -1)):
            p = 2
            while m > 1:
                if p * p > m:
                    p = m
                while m % p == 0:
                    out[p] = out.get(p, 0) + sign
                    m //= p
                p += 1
        return Log(out)

    def __add__(self, o):
        return Log({p: self.c.get(p, 0) + o.c.get(p, 0) for p in {**self.c, **o.c}})

    def __sub__(self, o):
        return self + o.scale(-1)

    def scale(self, t):
        return Log({p: t * x for p, x in self.c.items()})

    def __eq__(self, o):
        return self.c == o.c

    __hash__ = None

    def sign(self):
        """Sign of the real number, by comparing two integers."""
        den = 1
        for x in self.c.values():
            den *= F(x).denominator // _gcd(den, F(x).denominator)
        up = down = 1
        for p, x in self.c.items():
            e = int(x * den)
            if e > 0:
                up *= p ** e
            else:
                down *= p ** -e
        return (up > down) - (up < down)

    def __str__(self):
        return " + ".join(f"{x}*log({p})" for p, x in sorted(self.c.items())) or "0"


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


ZERO, LOG2 = Log(), Log.of(2)


def total(terms):
    out = ZERO
    for t in terms:
        out = out + t
    return out


# ---------------------------------------------------------------- Part 2

def law(joint, *coords):
    """Marginal of a tuple of functions of the outcome."""
    out = {}
    for w, p in joint.items():
        key = tuple(c(w) for c in coords)
        out[key] = out.get(key, 0) + p
    return out


def entropy(joint, *xs):
    return total(Log.of(p).scale(-p) for p in law(joint, *xs).values() if p)


def cond_entropy(joint, x, ys):
    """H(X | Y) as the average entropy of the conditional distributions."""
    py, out = law(joint, *ys), ZERO
    for (_, *y), p in law(joint, x, *ys).items():
        if p:
            out = out + Log.of(p / py[tuple(y)]).scale(-p)
    return out


def mi(joint, x, ys):
    return entropy(joint, x) - cond_entropy(joint, x, ys)


def cmi(joint, x, zs, ys):
    return cond_entropy(joint, x, ys) - cond_entropy(joint, x, ys + zs)


def independent(joint, x, zs, ys):
    """X independent of Z given Y on the support of Y, by enumerating all values."""
    pxzy, pxy, pzy, py = (law(joint, x, *zs, *ys), law(joint, x, *ys), law(joint, *zs, *ys),
                          law(joint, *ys))
    m = len(zs)
    return all(pxzy.get(a + zy, 0) / py[zy[m:]] ==
               pxy.get(a + zy[m:], 0) / py[zy[m:]] * (p / py[zy[m:]])
               for a in law(joint, x) for zy, p in pzy.items() if py[zy[m:]])


X, Y, E, Z = (lambda w: w[0]), (lambda w: w[1]), (lambda w: w[2]), (lambda w: w[3])


def normalize(weights):
    s = sum(weights.values())
    return {w: F(p, s) for w, p in weights.items()}


def simplex(rng, m, zeros=True):
    while True:
        v = [rng.choice([0, 1, 1, 2, 3] if zeros else [1, 2, 3]) for _ in range(m)]
        if sum(v):
            return [F(x, sum(v)) for x in v]


def random_joint(rng, sizes):
    cells = list(itertools.product(*map(range, sizes)))
    return dict(zip(cells, simplex(rng, len(cells))))


def markov_joint(rng, sizes):
    """X -> (Y, E) -> Z."""
    a, b, c, d = sizes
    base = random_joint(rng, (a, b, c))
    kernel = {ye: simplex(rng, d) for ye in itertools.product(range(b), range(c))}
    return {w + (z,): p * kernel[w[1:]][z] for w, p in base.items() for z in range(d)}


def saturated_joint(rng, sizes):
    """Z a function of (Y, E), and (Y, E) independent of X given Z: both chains are Markov."""
    a, b, c, d = sizes
    pairs = list(itertools.product(range(b), range(c)))
    zof = {ye: i % d for i, ye in enumerate(pairs)}
    pye, given = dict(zip(pairs, simplex(rng, b * c, False))), [simplex(rng, a) for _ in range(d)]
    return {(x, *ye, zof[ye]): pye[ye] * given[zof[ye]][x] for x in range(a) for ye in pairs}


def verify_saturation(led, rng):
    sec, seen = "saturation", {"markov": 0, "saturated": 0, "strict": 0}
    sizes = [(2, 2, 2, 2), (3, 2, 2, 2), (2, 3, 2, 3), (2, 2, 3, 2)]
    makers = (random_joint, markov_joint, saturated_joint)
    for size, make, _ in itertools.product(sizes, makers, range(3)):
        j = make(rng, size)
        led.check(sec, "distribution", sum(j.values()) == 1 and min(j.values()) >= 0)
        led.check(sec, "chain rule H(X|Y) = H(X,Y) - H(Y)",
                  cond_entropy(j, X, [Y]) == entropy(j, X, Y) - entropy(j, Y))
        gain, delta = cmi(j, X, [E], [Y]), mi(j, X, [Z]) - mi(j, X, [Y])
        back, leak = cmi(j, X, [Y, E], [Z]), cmi(j, X, [Z], [Y, E])
        led.check(sec, "chain identity", gain - delta == back - leak)
        for name, val, args in (("gain", gain, ([E], [Y])), ("back", back, ([Y, E], [Z])),
                                ("leak", leak, ([Z], [Y, E]))):
            led.check(sec, f"{name} nonnegative", val.sign() >= 0)
            led.check(sec, f"{name} zero iff independent", (val == ZERO) == independent(j, X, *args))
        led.check(sec, "symmetry", gain == cmi(j, E, [X], [Y]))
        led.check(sec, "cardinality budget", (Log.of(size[2]) - gain).sign() >= 0)
        led.check(sec, "conditional entropy at most log |X|",
                  (Log.of(size[0]) - cond_entropy(j, X, [Y])).sign() >= 0)
        if make is not random_joint:
            led.check(sec, "Markov by construction", leak == ZERO)
        if leak == ZERO:
            seen["markov"] += 1
            led.check(sec, "conservation law", (gain - delta).sign() >= 0)
            led.check(sec, "exact gap", gain - delta == back)
            led.check(sec, "saturation iff reverse Markov",
                      (gain == delta) == independent(j, X, [Y, E], [Z]))
            seen["saturated" if gain == delta else "strict"] += 1
        if make is saturated_joint:
            led.check(sec, "saturated by construction", gain == delta)
    led.check(sec, "strict cases occur", seen["strict"] > 0)
    return seen


def verify_paradox(led):
    sec = "prefix_omission"
    coins = {w: F(1, 4) for w in itertools.product((0, 1), repeat=2)}
    x, a1, o1, a2 = (lambda w: w[0]), (lambda w: w[1]), (lambda w: w[0] ^ w[1]), (lambda w: w[1])
    vals = {"I(X;O1|A1)": cmi(coins, x, [o1], [a1]), "I(X;A2|A1,O1)": cmi(coins, x, [a2], [a1, o1]),
            "I(X;A2|O1)": cmi(coins, x, [a2], [o1])}
    led.check(sec, "A1 = A2 = S and O1 = X xor S",
              all((a1(w), a2(w), o1(w)) == (s, s, int(c != s)) for w in coins for c, s in [w]))
    led.check(sec, "first step reveals log 2", vals["I(X;O1|A1)"] == LOG2)
    led.check(sec, "full prefix: zero", vals["I(X;A2|A1,O1)"] == ZERO)
    led.check(sec, "omitted prefix: log 2", vals["I(X;A2|O1)"] == LOG2)
    led.check(sec, "log 2 positive", LOG2.sign() == 1)
    led.check(sec, "cardinality budget attained", vals["I(X;O1|A1)"] == Log.of(len({0, 1})))
    return {k: str(v) for k, v in vals.items()}


def verify_fiber(led, rng):
    sec = "fiber"
    for size in ((2, 4), (3, 4), (4, 3)):
        j = random_joint(rng, size)
        for perm in itertools.permutations(range(size[1])):
            def g(w, perm=perm):
                return perm[w[1]]
            led.check(sec, "conditional entropy conserved",
                      cond_entropy(j, X, [g]) == cond_entropy(j, X, [Y]))
            led.check(sec, "mutual information conserved", mi(j, X, [g]) == mi(j, X, [Y]))
    coins = {w: F(1, 4) for w in itertools.product((0, 1), repeat=2)}

    def y(w):
        return (w[1], w[0] ^ w[1])

    def f(p):
        return (p[0], p[0] ^ p[1])
    led.check(sec, "f is an involution", all(f(f(p)) == p for p in coins))
    led.check(sec, "f(Y) = (S, X)", all(f(y(w)) == (w[1], w[0]) for w in coins))
    before, after = mi(coins, X, [y]), mi(coins, X, [lambda w: f(y(w))])
    led.check(sec, "total information log 2", before == LOG2 == after)
    c0 = cond_entropy(coins, X, [lambda w: y(w)[1]])
    c1 = cond_entropy(coins, X, [lambda w: f(y(w))[1]])
    led.check(sec, "second coordinate before: log 2", c0 == LOG2)
    led.check(sec, "second coordinate after: 0", c1 == ZERO)
    return {"total": [str(before), str(after)], "second_coordinate": [str(c0), str(c1)]}


def verify_negative_controls(led, rng):
    """False variants of the theorems must be refuted by the same predicates."""
    sec = "negative_controls"
    q = [[F(1), F(1)]]
    led.check(sec, "non-orthonormal rows are not isometric",
              dot(apply(tr(q), [1]), apply(tr(q), [1])) != 1)
    r = [[F(3, 5), F(-4, 5)], [F(4, 5), F(3, 5)]]
    a, b = eye(2), r
    best = tr(r)
    led.check(sec, "U V^T attains, its transpose does not",
              frob(lin(a, mul(b, best), -1)) == 0 != frob(lin(a, mul(b, tr(best)), -1)))
    led.check(sec, "bound fails for non-orthogonal Q",
              trace(mul(tr(diag([2, 2])), tr(a), a)) > 2)
    led.check(sec, "GL factor can change the norm", frob(mul(eye(2), gauge(2, 3))) != 2)
    j = {w: F(1, 4) for w in ((0, 0, 0, 0), (0, 1, 0, 1), (1, 0, 0, 1), (1, 1, 0, 0))}
    gain, delta = cmi(j, X, [E], [Y]), mi(j, X, [Y, Z]) - mi(j, X, [Y])
    led.check(sec, "conservation law fails without the Markov hypothesis",
              (gain - delta).sign() < 0 and not independent(j, X, [Z], [Y, E]))
    led.check(sec, "non-injective relabelling loses information",
              mi(j, X, [Y, Z]) != mi(j, X, [lambda w: 0]))
    led.check(sec, "exact logarithms separate close values",
              (Log.of(F(10 ** 9 + 1, 10 ** 9))).sign() == 1)
    led.check(sec, "exact logarithms add", Log.of(6) == Log.of(2) + Log.of(3) != Log.of(5))


def run(seed):
    led, rng = Ledger(), random.Random(seed)
    out = {"schema": "stiefel-rigidity-info-saturation/1", "seed": seed}
    out["stiefel"] = verify_stiefel(led, rng)
    out["procrustes"] = verify_procrustes(led, rng)
    out["spectral"] = verify_spectral(led, rng)
    out["gauge"] = verify_gauge(led, rng)
    out["saturation"] = verify_saturation(led, rng)
    out["prefix_omission"] = verify_paradox(led)
    out["fiber"] = verify_fiber(led, rng)
    verify_negative_controls(led, rng)
    out["rng_digest"] = hashlib.sha256(str(rng.getrandbits(256)).encode()).hexdigest()
    out["checks_by_section"] = led.sections
    out["checks"] = led.count
    out["status"] = "PASS"
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--seed", type=int, default=20261225)
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)
    try:
        out = run(args.seed)
    except VerificationError as err:
        print(f"FAIL {err}", file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(out, indent=1, sort_keys=True))
    else:
        for name, k in out["checks_by_section"].items():
            print(f"ok {name}: {k}")
        print(f"PASS {out['checks']} exact checks (seed {args.seed})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
