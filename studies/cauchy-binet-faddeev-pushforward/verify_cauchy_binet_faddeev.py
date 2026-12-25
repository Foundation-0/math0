#!/usr/bin/env python3
"""Exact rational oracle for the weighted Cauchy-Binet, Faddeev-LeVerrier and chirality theorems.

Standard library only. All arithmetic is int / fractions.Fraction; there is no floating point
and there are no bare assert statements (failures raise, so `-O` changes nothing).

Reference values are computed from first principles by a different route than the Lean proofs:
determinants of polynomial matrices by the Leibniz sum, adjugates by cofactors, inverses by
Gauss-Jordan elimination.

Usage:  python3 -I -B verify_cauchy_binet_faddeev.py [--json] [--seed N]
"""

import argparse
import hashlib
import json
import random
import sys
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial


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

def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), Q(0))


def transpose(a):
    return [list(c) for c in zip(*a)]


def matmul(a, b):
    cols = transpose(b)
    return [[dot(r, c) for c in cols] for r in a]


def matvec(a, x):
    return [dot(r, x) for r in a]


def identity(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def lin(a, s, b):
    """a + s b."""
    return [[x + s * y for x, y in zip(r, t)] for r, t in zip(a, b)]


def scale(c, a):
    return [[c * x for x in r] for r in a]


def outer(x, y):
    return [[a * b for b in y] for a in x]


def trace(a):
    return sum((a[i][i] for i in range(len(a))), Q(0))


def is_zero(a):
    return all(x == 0 for r in a for x in r)


def det(a):
    """Gaussian elimination."""
    m = [r[:] for r in a]
    n, out = len(m), Q(1)
    for k in range(n):
        piv = next((i for i in range(k, n) if m[i][k] != 0), None)
        if piv is None:
            return Q(0)
        if piv != k:
            m[k], m[piv] = m[piv], m[k]
            out = -out
        out *= m[k][k]
        for i in range(k + 1, n):
            f = m[i][k] / m[k][k]
            if f:
                m[i] = [x - f * y for x, y in zip(m[i], m[k])]
    return out


def inverse(a):
    """Gauss-Jordan; None if singular."""
    n = len(a)
    m = [r[:] + e for r, e in zip(a, identity(n))]
    for k in range(n):
        piv = next((i for i in range(k, n) if m[i][k] != 0), None)
        if piv is None:
            return None
        m[k], m[piv] = m[piv], m[k]
        p = m[k][k]
        m[k] = [x / p for x in m[k]]
        for i in range(n):
            if i != k and m[i][k]:
                f = m[i][k]
                m[i] = [x - f * y for x, y in zip(m[i], m[k])]
    return [r[n:] for r in m]


def perm_sign(p):
    return -1 if sum(p[i] > p[j] for i, j in combinations(range(len(p)), 2)) % 2 else 1


# ---------------------------------------------------------------- polynomials in lambda

def poly_mul(a, b):
    out = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_add(a, b, s=1):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0) for i in range(n)]


def coeff(p, k):
    return p[k] if k < len(p) else Q(0)


def poly_eval(p, t):
    return sum((c * t ** k for k, c in enumerate(p)), Q(0))


def poly_det(a):
    """Leibniz determinant of a matrix of polynomials."""
    out = [Q(0)]
    for p in permutations(range(len(a))):
        term = [Q(perm_sign(p))]
        for i, j in enumerate(p):
            term = poly_mul(term, a[i][j])
        out = poly_add(out, term)
    return out


def one_plus_lambda(s):
    return [[[Q(i == j), x] for j, x in enumerate(r)] for i, r in enumerate(s)]


def poly_adjugate(a):
    """Transposed cofactor matrix."""
    n = len(a)
    return [[[(-1) ** (i + j) * c for c in poly_det(
        [[a[r][c] for c in range(n) if c != i] for r in range(n) if r != j])]
        for j in range(n)] for i in range(n)]


# ---------------------------------------------------------------- the objects under test

def scatter(w, u):
    d = len(u[0])
    out = [[Q(0)] * d for _ in range(d)]
    for c, x in zip(w, u):
        out = lin(out, c, outer(x, x))
    return out


def gram(points):
    return [[dot(x, y) for y in points] for x in points]


def prod(xs):
    out = Q(1)
    for x in xs:
        out *= x
    return out


def coefficients(s):
    """e_0, ..., e_d of det(1 + lambda S), from the Leibniz determinant."""
    p = poly_det(one_plus_lambda(s))
    return [coeff(p, k) for k in range(len(s) + 1)]


def faddeev_matrices(s, e):
    """B_0, ..., B_d by the recurrence B_m = e_m - S B_{m-1}."""
    d = len(s)
    out = [identity(d)]
    for m in range(1, d + 1):
        out.append(lin(scale(e[m], identity(d)), -1, matmul(s, out[-1])))
    return out


def faddeev_leverrier(s):
    """Determinant-free recursion for (e_m, B_m)."""
    d = len(s)
    e, b = [Q(1)], [identity(d)]
    for m in range(1, d + 1):
        sb = matmul(s, b[-1])
        e.append(trace(sb) / m)
        b.append(lin(scale(e[m], identity(d)), -1, sb))
    return e, b


def quad(x, a):
    return dot(x, matvec(a, x))


# ---------------------------------------------------------------- random exact data

def rational(rng, lo=-4, hi=4):
    return Q(rng.randint(lo, hi), rng.randint(1, 3))


def nonzero(rng):
    return Q(rng.choice((-1, 1)) * rng.randint(1, 4), rng.randint(1, 3))


def vector(rng, d):
    return [rational(rng) for _ in range(d)]


def cloud(rng, n, d):
    return [vector(rng, d) for _ in range(n)]


def rotation(rng, d):
    """Cayley transform (1 - A)(1 + A)^{-1} of a rational skew matrix: orthogonal, det 1."""
    a = [[Q(0)] * d for _ in range(d)]
    for i, j in combinations(range(d), 2):
        a[i][j] = nonzero(rng)
        a[j][i] = -a[i][j]
    return matmul(lin(identity(d), -1, a), inverse(lin(identity(d), 1, a)))


def reflection(rng, d):
    """A rotation composed with a coordinate mirror: orthogonal, det -1."""
    mirror = identity(d)
    mirror[0][0] = Q(-1)
    return matmul(mirror, rotation(rng, d))


def random_square(rng, d):
    return [vector(rng, d) for _ in range(d)]


# ---------------------------------------------------------------- Part 1

SHAPES = [(1, 1), (3, 1), (4, 2), (2, 3), (5, 3), (6, 3), (5, 4)]


def verify_expansion(led, rng, log):
    rows = []
    for n, d in SHAPES:
        w, u = [nonzero(rng) for _ in range(n)], cloud(rng, n, d)
        e = coefficients(scatter(w, u))
        log.append((w, u))
        for p in range(n + 2):
            terms = [prod(w[i] for i in s) * det(gram([u[i] for i in s]))
                     for s in combinations(range(n), p)]
            led.check("weighted_expansion", f"subset sum N={n} d={d} p={p}",
                      sum(terms, Q(0)) == coeff(e, p))
            if p > d:
                led.check("vanishing", f"each subset term is zero N={n} d={d} p={p}",
                          all(t == 0 for t in terms))
        rows.append({"N": n, "d": d, "e": [str(x) for x in e]})
        for p in range(min(n, 4) + 1):
            total, repeated = Q(0), True
            for f in product(range(n), repeat=p):
                g = det(gram([u[i] for i in f]))
                total += prod(w[i] for i in f) * g
                if len(set(f)) < p:
                    repeated = repeated and g == 0
            led.check("ordered_tuples", f"tuple sum = p! e_p N={n} d={d} p={p}",
                      total == factorial(p) * coeff(e, p))
            led.check("ordered_tuples", f"repeated index gives zero N={n} d={d} p={p}", repeated)
            if p > d:
                led.check("vanishing", f"tuple sum N={n} d={d} p={p}", total == 0)
    return rows


def verify_positivity(led, rng):
    for n, d in SHAPES:
        w, u = [Q(rng.randint(0, 4), rng.randint(1, 3)) for _ in range(n)], cloud(rng, n, d)
        for p in range(min(n, d) + 1):
            for s in combinations(range(n), p):
                g = det(gram([u[i] for i in s]))
                squares = sum((det([[u[i][j] for j in t] for i in s]) ** 2
                               for t in combinations(range(d), p)), Q(0))
                led.check("positivity", f"minor is a sum of squares {s} d={d}", g == squares)
                led.check("positivity", f"term non-negative {s} d={d}",
                          prod(w[i] for i in s) * g >= 0)
        led.check("positivity", f"coefficients non-negative N={n} d={d}",
                  all(c >= 0 for c in coefficients(scatter(w, u))))


def verify_cauchy_binet(led, rng):
    for p, n in ((1, 3), (2, 4), (3, 5), (3, 2), (4, 4)):
        a, b = cloud(rng, p, n), cloud(rng, n, p)
        rhs = sum((det([[a[i][j] for j in t] for i in range(p)]) * det([b[j] for j in t])
                   for t in combinations(range(n), p)), Q(0))
        led.check("cauchy_binet", f"p={p} n={n}", det(matmul(a, b)) == rhs)


def verify_counts(led):
    sec = "counts"
    first = {}
    for k in range(0, 40):
        led.check(sec, f"pair threshold K={k}",
                  all((n * k < comb(n, 2)) == (2 * k + 1 < n) for n in range(0, 130)))
    for d in range(0, 7):
        led.check(sec, f"dominance d={d}",
                  all(n * d * d < comb(n, p) for n in range(2 * d * d + 2, 2 * d * d + 25)
                      for p in range(2, n - 1)))
        led.check(sec, f"dominance with recursion cost d={d}",
                  all(n * d * d + d ** 4 < comb(n, p) for n in range(3 * d * d + 2, 3 * d * d + 25)
                      for p in range(2, n - 1)))
        first[str(d)] = next(n for n in range(1, 200) if n * d * d < comb(n, 2))
        led.check(sec, f"first dominant N for pairs d={d}", first[str(d)] == 2 * d * d + 2)
    led.check(sec, "p = N - 1 is not dominant",
              all(comb(n, n - 1) <= n * d * d for n in range(1, 60) for d in range(1, 7)))
    led.check(sec, "tuple threshold",
              all((n * d * d < n ** p) == (d * d < n ** (p - 1))
                  for n in range(1, 30) for d in range(0, 7) for p in range(1, 6)))
    return first


# ---------------------------------------------------------------- Part 2

def square_samples(rng):
    out = []
    for d in range(1, 5):
        out.append(("general", random_square(rng, d)))
        out.append(("scatter", scatter([nonzero(rng) for _ in range(d + 2)], cloud(rng, d + 2, d))))
        x = [nonzero(rng) for _ in range(d)]
        out.append(("rank_one", outer(x, vector(rng, d))))
    out.append(("nilpotent", [[Q(j == i + 1) for j in range(4)] for i in range(4)]))
    out.append(("zero", [[Q(0)] * 3 for _ in range(3)]))
    return out


def verify_faddeev(led, rng):
    sec = "faddeev"
    for kind, s in square_samples(rng):
        d, name = len(s), f"{kind} d={len(s)}"
        e = coefficients(s)
        b = faddeev_matrices(s, e)
        adj = poly_adjugate(one_plus_lambda(s))
        led.check(sec, f"adjugate coefficients {name}", all(
            coeff(adj[i][j], m) == (b[m][i][j] if m < d else 0)
            for i in range(d) for j in range(d) for m in range(d + 2)))
        led.check(sec, f"termination B_d = 0 {name}", is_zero(b[d]))
        led.check(sec, f"S B_(d-1) = det S {name}",
                  matmul(s, b[d - 1]) == scale(det(s), identity(d)))
        partial = [lin(b[m] if m < d else scale(0, s), 1,
                       matmul(s, b[m - 1]) if m else scale(0, s)) for m in range(d + 1)]
        led.check(sec, f"polynomial factorization {name}",
                  all(partial[m] == scale(e[m], identity(d)) for m in range(d + 1)))
        for m in range(1, d + 1):
            led.check(sec, f"m e_m = tr(S B_(m-1)) {name} m={m}",
                      m * e[m] == trace(matmul(s, b[m - 1])))
        led.check(sec, f"determinant-free recursion {name}", faddeev_leverrier(s) == (e, b))
        power, closed = identity(d), [scale(0, s) for _ in range(d + 1)]
        for k in range(d + 1):
            for m in range(k, d + 1):
                closed[m] = lin(closed[m], (-1) ** k * e[m - k], power)
            power = matmul(power, s)
        led.check(sec, f"closed form {name}", closed == b)


def verify_resolvent(led, rng):
    sec = "resolvent"
    singular = 0
    for kind, s in square_samples(rng):
        d, name = len(s), f"{kind} d={len(s)}"
        e = coefficients(s)
        b = faddeev_matrices(s, e)
        x, y, c = [nonzero(rng) for _ in range(d)], vector(rng, d), nonzero(rng)
        forms = [quad(x, b[m]) for m in range(d)]
        for t in (Q(0), Q(1, 2), nonzero(rng), Q(-1)):
            a = lin(identity(d), t, s)
            inv = inverse(a)
            if inv is None:
                singular += 1
            else:
                led.check(sec, f"det * quadratic form {name} t={t}",
                          det(a) * quad(x, inv) == poly_eval(forms, t))
            mu = nonzero(rng)
            led.check(sec, f"rank-one bordering {name} t={t}",
                      det(lin(a, mu, outer(x, x))) == det(a) + mu * poly_eval(forms, t))
        cof = poly_adjugate([[[v] for v in r] for r in s])
        led.check(sec, f"determinant lemma {name}", det(lin(s, 1, outer(x, y))) == det(s) + sum(
            (y[i] * coeff(cof[i][j], 0) * x[j] for i in range(d) for j in range(d)), Q(0)))
        e2 = coefficients(lin(s, c, outer(x, x)))
        led.check(sec, f"update rule {name}",
                  all(e2[p + 1] == e[p + 1] + c * forms[p] for p in range(d)))
        krylov, v = [], x
        for _ in range(d):
            krylov.append(dot(x, v))
            v = matvec(s, v)
        led.check(sec, f"Krylov form {name}", all(
            forms[p] == sum(((-1) ** k * e[p - k] * krylov[k] for k in range(p + 1)), Q(0))
            for p in range(d)))
    a = [[Q(-1), Q(0)], [Q(0), Q(2)]]
    x = [Q(1), Q(1)]
    led.check(sec, "bordering at a singular matrix",
              det(lin(identity(2), 1, a)) == 0 and det(lin(lin(identity(2), 1, a), 1, outer(x, x)))
              == quad(x, faddeev_matrices(a, coefficients(a))[0])
              + quad(x, faddeev_matrices(a, coefficients(a))[1]) == 3)
    for n, d in ((3, 2), (4, 3), (5, 3)):
        w, u, x = [nonzero(rng) for _ in range(n)], cloud(rng, n, d), vector(rng, d)
        s = scatter(w, u)
        b = faddeev_matrices(s, coefficients(s))
        for p in range(d + 1):
            total = sum((prod(w[i] for i in t) * det(gram([x] + [u[i] for i in t]))
                         for t in combinations(range(n), p)), Q(0))
            led.check(sec, f"bordered Gram sum N={n} d={d} p={p}", total == quad(x, b[p]))
    return singular


# ---------------------------------------------------------------- Part 3

def verify_chirality(led, rng):
    sec = "chirality"
    separated = 0
    for d in range(1, 5):
        n = d + 2
        rot, ref = rotation(rng, d), reflection(rng, d)
        for name, q, sign in (("rotation", rot, 1), ("reflection", ref, -1)):
            tag = f"{name} d={d}"
            qt = transpose(q)
            led.check(sec, f"orthogonal {tag}", matmul(qt, q) == identity(d))
            led.check(sec, f"determinant {tag}", det(q) == sign)
            x, f, w = cloud(rng, n, d), cloud(rng, n, d), [nonzero(rng) for _ in range(n)]
            y = matmul(x, qt)
            m_right, m_right2 = (scale(Q(1, n), matmul(transpose(f), z)) for z in (x, y))
            led.check(sec, f"right covariance {tag}", m_right2 == matmul(m_right, qt))
            led.check(sec, f"right determinant {tag}", det(m_right2) == sign * det(m_right))
            m_left, m_left2 = (scale(Q(1, n), matmul(transpose(z), f)) for z in (x, y))
            led.check(sec, f"left covariance {tag}", m_left2 == matmul(q, m_left))
            led.check(sec, f"left determinant {tag}", det(m_left2) == sign * det(m_left))
            led.check(sec, f"Gram matrix unchanged {tag}", gram(y) == gram(x))
            # both factors equivariant: U(X) = X, F(X) = D(X) X with D built from the Gram matrix
            weights = [1 + g[i] for i, g in enumerate(gram(x))]
            weights2 = [1 + g[i] for i, g in enumerate(gram(y))]
            both = matmul(transpose(x), [[c * v for v in r] for c, r in zip(weights, x)])
            both2 = matmul(transpose(y), [[c * v for v in r] for c, r in zip(weights2, y)])
            led.check(sec, f"two-sided conjugation {tag}", both2 == matmul(matmul(q, both), qt))
            led.check(sec, f"two-sided determinant is blind {tag}",
                      det(both2) == det(both) and det(both) != 0)
            s, s2 = scatter(w, x), scatter(w, y)
            e, e2 = coefficients(s), coefficients(s2)
            led.check(sec, f"scatter coefficients unchanged {tag}", e == e2)
            z = vector(rng, d)
            b, b2 = faddeev_matrices(s, e), faddeev_matrices(s2, e2)
            led.check(sec, f"quadratic resolvent unchanged {tag}",
                      all(quad(z, b[m]) == quad(matvec(q, z), b2[m]) for m in range(d + 1)))
            led.check(sec, f"Gram matrix gives det^2 {tag}", det(matmul(transpose(f), x)) ** 2
                      == det(matmul(matmul(transpose(f), gram(x)), f)))
            if sign == -1 and det(m_right) != 0:
                led.check(sec, f"mirror image separated {tag}", det(m_right2) != det(m_right))
                separated += 1
        if d >= 2:
            normal = [nonzero(rng) for _ in range(d)]
            nn = dot(normal, normal)
            flat = [[a - dot(v, normal) / nn * b for a, b in zip(v, normal)]
                    for v in cloud(rng, n, d)]
            house = lin(identity(d), -2 / nn, outer(normal, normal))
            led.check(sec, f"hyperplane cloud fixed by its reflection d={d}",
                      matmul(flat, transpose(house)) == flat and det(house) == -1)
            led.check(sec, f"hyperplane cloud has zero determinant d={d}",
                      det(matmul(transpose(cloud(rng, n, d)), flat)) == 0)
    led.check(sec, "3 is orthogonal modulo 8 and is not +-1", 3 * 3 % 8 == 1 and 3 not in (1, 7))
    led.check(sec, "separation exercised", separated > 0)
    return separated


# ---------------------------------------------------------------- negative controls

def verify_negative_controls(led):
    """Wrong statements must be rejected by the same code."""
    sec = "negative_controls"
    s = [[Q(1), Q(2)], [Q(3), Q(5)]]
    e = coefficients(s)
    b = faddeev_matrices(s, e)
    led.check(sec, "fixed example e = 1, 6, -1", e == [1, 6, -1])
    led.check(sec, "opposite trace sign rejected", 2 * e[2] != -trace(matmul(s, b[1])))
    wrong = lin(scale(e[1], identity(2)), 1, s)
    led.check(sec, "opposite recurrence sign rejected", wrong != b[1] and not is_zero(
        lin(scale(e[2], identity(2)), 1, matmul(s, wrong))))
    u, w = [[Q(1), Q(0)], [Q(1), Q(1)], [Q(0), Q(2)]], [Q(1), Q(2), Q(3)]
    e = coefficients(scatter(w, u))
    subsets = sum((prod(w[i] for i in t) * det(gram([u[i] for i in t]))
                   for t in combinations(range(3), 2)), Q(0))
    unweighted = sum((det(gram([u[i] for i in t])) for t in combinations(range(3), 2)), Q(0))
    led.check(sec, "weights matter", subsets == e[2] and unweighted != e[2])
    led.check(sec, "p! is needed", factorial(2) * e[2] != e[2])
    neg = coefficients(scatter([Q(-1), Q(1), Q(0)], u))
    led.check(sec, "negative weight gives a negative coefficient", neg[2] < 0)
    shear = [[Q(1), Q(1)], [Q(0), Q(1)]]
    led.check(sec, "non-orthogonal map changes the Gram matrix",
              det(shear) == 1 and gram(matmul(u, transpose(shear))) != gram(u))


def run(seed):
    led, rng = Ledger(), random.Random(seed)
    log = []
    out = {"schema": "cauchy-binet-faddeev/1", "seed": seed}
    out["expansions"] = verify_expansion(led, rng, log)
    verify_positivity(led, rng)
    verify_cauchy_binet(led, rng)
    out["first_dominant_N_for_pairs"] = verify_counts(led)
    verify_faddeev(led, rng)
    out["singular_resolvents_skipped"] = verify_resolvent(led, rng)
    out["mirror_pairs_separated"] = verify_chirality(led, rng)
    verify_negative_controls(led)
    out["data_sha256"] = hashlib.sha256(
        repr([[[str(c) for c in w], [[str(c) for c in x] for x in u]] for w, u in log]).encode()
    ).hexdigest()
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
