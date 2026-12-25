#!/usr/bin/env python3
"""Exact rational oracle for the nine-point Laplacian, spherical precession and demodulation theorems.

Standard library only. All arithmetic is int / fractions.Fraction; there is no floating point
and there are no bare assert statements (failures raise, so `-O` changes nothing).

Angles are represented by rational points of the unit circle, hyperbolic angles by a rational
exponential, derivatives by dual numbers, and Taylor parts by polynomial arithmetic, so every
comparison is an identity between rational numbers. Real values of the cosine, needed only for the
remainder bounds, are enclosed between consecutive partial sums of its series.

Usage:  python3 -I -B verify_laplacian_precession.py [--json] [--seed N]
"""

import argparse
import hashlib
import json
import random
import sys
from fractions import Fraction as Q
from itertools import product
from math import factorial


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


# ---------------------------------------------------------------- random exact data

def rat(rng, size=5, den=4):
    return Q(rng.randint(-size, size), rng.randint(1, den))


def nonzero(rng):
    while True:
        x = rat(rng)
        if x != 0:
            return x


def circle(rng):
    """A rational point (cos, sin) of the unit circle, not on an axis."""
    while True:
        m, n = rng.randint(-7, 7), rng.randint(-7, 7)
        if m * n != 0 and abs(m) != abs(n):
            d = m * m + n * n
            return Q(m * m - n * n, d), Q(2 * m * n, d)


# ---------------------------------------------------------------- linear algebra

def rank(rows):
    rows = [list(r) for r in rows]
    rk, col, width = 0, 0, len(rows[0]) if rows else 0
    while rk < len(rows) and col < width:
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] != 0), None)
        if piv is None:
            col += 1
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        p = rows[rk][col]
        rows[rk] = [x / p for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] != 0:
                f = rows[i][col]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[rk])]
        rk += 1
        col += 1
    return rk


# ---------------------------------------------------------------- polynomials in (x, y)

def padd(p, q, s=1):
    out = dict(p)
    for k, v in q.items():
        out[k] = out.get(k, Q(0)) + s * v
    return {k: v for k, v in out.items() if v != 0}


def pmul(p, q):
    out = {}
    for (a, b), v in p.items():
        for (c, d), w in q.items():
            out[a + c, b + d] = out.get((a + c, b + d), Q(0)) + v * w
    return {k: v for k, v in out.items() if v != 0}


def pscale(c, p):
    return {k: c * v for k, v in p.items() if c * v != 0}


def ppow(p, n):
    out = {(0, 0): Q(1)}
    for _ in range(n):
        out = pmul(out, p)
    return out


def part(p, n):
    return {k: v for k, v in p.items() if sum(k) == n}


def peval(p, x, y):
    return sum((v * x ** a * y ** b for (a, b), v in p.items()), Q(0))


def compose(p, c, s):
    """p composed with the rotation (x, y) -> (c x - s y, s x + c y)."""
    u, v = {(1, 0): c, (0, 1): -s}, {(1, 0): s, (0, 1): c}
    out = {}
    for (a, b), w in p.items():
        out = padd(out, pscale(w, pmul(ppow(u, a), ppow(v, b))))
    return out


# ---------------------------------------------------------------- Part 1: stencils

OFFSETS = [(x, y) for x in (-1, 0, 1) for y in (-1, 0, 1)]


def d4():
    """The eight signed permutation matrices (a, b, c, d) : (x, y) -> (a x + b y, c x + d y)."""
    out = []
    for e, f in product((1, -1), repeat=2):
        out += [(e, 0, 0, f), (0, e, f, 0)]
    return out


def act(g, p):
    return g[0] * p[0] + g[1] * p[1], g[2] * p[0] + g[3] * p[1]


def table(c, wo, wd):
    return {(0, 0): c, **{p: wo for p in OFFSETS if abs(p[0]) + abs(p[1]) == 1},
            **{p: wd for p in OFFSETS if abs(p[0]) + abs(p[1]) == 2}}


def lap(wo, wd):
    return table(-4 * wo - 4 * wd, wo, wd)


def apply_op(w, u, p):
    return sum((w[d] * u(p[0] + d[0], p[1] + d[1]) for d in OFFSETS), Q(0))


def claimed_symbol(wo, wd, a, b):
    """The symbol as a function of a = cos xi_1, b = cos xi_2."""
    return 2 * wo * (a + b - 2) + 4 * wd * (a * b - 1)


def verify_stencils(led, rng):
    sec, grp = "stencils", d4()
    led.check(sec, "eight elements", len(set(grp)) == 8)
    ident = (1, 0, 0, 1)
    for g in grp:
        for h in grp:
            gh = act(g, (h[0], h[2])) + act(g, (h[1], h[3]))
            led.check(sec, "closed", (gh[0], gh[2], gh[1], gh[3]) in grp)
    quarter, mirror = (0, -1, 1, 0), (-1, 0, 0, 1)
    led.check(sec, "generators belong to the group", quarter in grp and mirror in grp)
    orbits = {frozenset(act(g, p) for g in grp) for p in OFFSETS}
    led.check(sec, "orbit sizes 1, 4, 4", sorted(map(len, orbits)) == [1, 4, 4])
    idx = {p: i for i, p in enumerate(OFFSETS)}

    def constraints(elements):
        rows = []
        for g in elements:
            for p in OFFSETS:
                r = [Q(0)] * 9
                r[idx[act(g, p)]] += 1
                r[idx[p]] -= 1
                rows.append(r)
        return rows

    led.check(sec, "invariants have dimension 3", 9 - rank(constraints(grp)) == 3)
    led.check(sec, "the two generators suffice",
              9 - rank(constraints([ident, quarter, mirror])) == 3)
    led.check(sec, "zero-sum invariants have dimension 2",
              9 - rank(constraints(grp) + [[Q(1)] * 9]) == 2)
    for _ in range(6):
        w = {p: rat(rng) for p in OFFSETS}
        avg = {p: sum((w[act(g, p)] for g in grp), Q(0)) / 8 for p in OFFSETS}
        led.check(sec, "group average has the three-parameter form",
                  avg == table(avg[0, 0], avg[1, 0], avg[1, 1]))
        c, wo, wd = rat(rng), rat(rng), rat(rng)
        a = rat(rng)
        led.check(sec, "action on constants",
                  apply_op(table(c, wo, wd), lambda x, y: a, (0, 0)) == (c + 4 * wo + 4 * wd) * a)
        field = {}

        def u(x, y):
            return field.setdefault((x, y), rat(rng))

        for g in grp:
            p = (rng.randint(-3, 3), rng.randint(-3, 3))
            led.check(sec, "operator commutes with the group",
                      apply_op(avg, lambda x, y: u(*act(g, (x, y))), p)
                      == apply_op(avg, u, act(g, p)))
    skew = dict(lap(Q(2, 3), Q(1, 6)))
    skew[1, 0] += 1
    led.check(sec, "an uneven table does not commute", any(
        apply_op(skew, lambda x, y: Q(act(g, (x, y)) == (1, 0)), (0, 0))
        != apply_op(skew, lambda x, y: Q((x, y) == (1, 0)), (0, 0)) for g in grp))
    for _ in range(6):
        wo, wd = nonzero(rng), rat(rng)
        if wo + 2 * wd == 0:
            continue
        g0, w = wo + 2 * wd, wd / (wo + 2 * wd)
        unit = lap(1 - 2 * w, w)
        led.check(sec, "normal form", lap(wo, wd) == {p: g0 * v for p, v in unit.items()})


# ---------------------------------------------------------------- Gaussian rationals

def cmul(z, w):
    return z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0]


def cadd(*zs):
    return sum((z[0] for z in zs), Q(0)), sum((z[1] for z in zs), Q(0))


def cscale(a, z):
    return a * z[0], a * z[1]


def csub(z, w):
    return z[0] - w[0], z[1] - w[1]


def conj(z):
    return z[0], -z[1]


def norm2(z):
    return z[0] ** 2 + z[1] ** 2


def cpow(z, n):
    """z^n for |z| = 1 and any integer n."""
    out, base = (Q(1), Q(0)), z if n >= 0 else conj(z)
    for _ in range(abs(n)):
        out = cmul(out, base)
    return out


def verify_symbol(led, rng):
    sec = "symbol"
    for _ in range(12):
        z1, z2 = circle(rng), circle(rng)

        def wave(x, y):
            return cmul(cpow(z1, x), cpow(z2, y))

        c, wo, wd = rat(rng), rat(rng), rat(rng)
        p = (rng.randint(-4, 4), rng.randint(-4, 4))
        for w, sym in ((lap(wo, wd), claimed_symbol(wo, wd, z1[0], z2[0])),
                       (table(c, wo, wd), c + 2 * wo * (z1[0] + z2[0]) + 4 * wd * z1[0] * z2[0])):
            got = cadd(*(cscale(w[d], wave(p[0] + d[0], p[1] + d[1])) for d in OFFSETS))
            led.check(sec, "plane waves are eigenfunctions", got == cscale(sym, wave(*p)))


# ---------------------------------------------------------------- Taylor parts and isotropy

R2 = {(2, 0): Q(1), (0, 2): Q(1)}


def directional(d):
    return {k: v for k, v in {(1, 0): Q(d[0]), (0, 1): Q(d[1])}.items() if v != 0}


def taylor_part(w, k):
    """Degree-k part of sum_d W_d exp(i xi.d), without the factor i^k."""
    out = {}
    for d in OFFSETS:
        out = padd(out, pscale(Q(w[d]) / factorial(k), ppow(directional(d), k)))
    return out


def p2(wo, wd):
    return pscale(-(wo + 2 * wd), R2)


def p4(wo, wd):
    k = (wo + 2 * wd) / 12
    return padd({}, {(4, 0): k, (0, 4): k, (2, 2): wd})


def p6(wo, wd):
    k, m = -(wo + 2 * wd) / 360, -wd / 12
    return padd({}, {(6, 0): k, (0, 6): k, (4, 2): m, (2, 4): m})


ROT = (Q(3, 5), Q(4, 5))  # a rotation of infinite order: invariance under it is SO(2)-invariance


def isotropic(p):
    return compose(p, *ROT) == p


def verify_isotropy(led, rng):
    sec, out = "isotropy", {}
    powers, z = set(), (Q(1), Q(0))
    for _ in range(40):
        z = cmul(z, ROT)
        powers.add(z)
    led.check(sec, "the test rotation has no small order", (Q(1), Q(0)) not in powers)
    pairs = [(Q(a, 2), Q(b, 6)) for a in range(-3, 9) for b in range(-2, 7)] + \
            [(4 * w, w) for w in (Q(1, 6), Q(-1, 3), Q(5, 7))] + \
            [(rat(rng), rat(rng)) for _ in range(20)]
    hits = 0
    for wo, wd in pairs:
        w = lap(wo, wd)
        parts = [taylor_part(w, k) for k in range(7)]
        led.check(sec, "no part of degree 0, 1, 3, 5",
                  parts[0] == {} and parts[1] == {} and parts[3] == {} and parts[5] == {})
        led.check(sec, "degree-two part", pscale(Q(-1), parts[2]) == p2(wo, wd))
        led.check(sec, "degree-four part", parts[4] == p4(wo, wd))
        led.check(sec, "degree-six part", pscale(Q(-1), parts[6]) == p6(wo, wd))
        led.check(sec, "degree two is always isotropic", isotropic(p2(wo, wd)))
        iso = wo == 4 * wd
        hits += iso
        led.check(sec, "degree four is isotropic iff wo = 4 wd", isotropic(p4(wo, wd)) == iso)
        led.check(sec, "equivalent form of the ratio", (wd == (wo + 2 * wd) / 6) == iso)
        led.check(sec, "multiple of the square of |xi|^2 iff wo = 4 wd",
                  (p4(wo, wd) == pscale((wo + 2 * wd) / 12, ppow(R2, 2))) == iso)
        led.check(sec, "degree four and six are never both isotropic",
                  (iso and isotropic(p6(wo, wd))) == (wo == 0 and wd == 0))
        half = Q(1, 2)  # (1, 0) turned by 45 degrees has both squares 1/2
        turned = sum((v * half ** ((a + b) // 2) for (a, b), v in p4(wo, wd).items()), Q(0))
        led.check(sec, "change under a 45 degree turn",
                  turned - peval(p4(wo, wd), Q(1), Q(0)) == (4 * wd - wo) / 24)
    led.check(sec, "both cases occur", 3 <= hits < len(pairs))

    def constraint_rows(kmax):
        rows = []
        for k in range(kmax + 1):
            cols = []
            for d in OFFSETS:
                e = {p: Q(p == d) for p in OFFSETS}
                t = taylor_part(e, k)
                cols.append(padd(compose(t, *ROT), t, -1))
            for m in sorted({m for col in cols for m in col}):
                rows.append([col.get(m, Q(0)) for col in cols])
        return rows

    four, six = constraint_rows(4), constraint_rows(6)
    led.check(sec, "nine free weights, isotropy through degree 4: dimension 2",
              9 - rank(four) == 2)
    led.check(sec, "nine free weights, isotropy through degree 6: dimension 1", 9 - rank(six) == 1)
    nine = lap(Q(2, 3), Q(1, 6))
    vec = [nine[d] for d in OFFSETS]
    led.check(sec, "nine-point weights satisfy the constraints",
              all(sum(a * b for a, b in zip(r, vec)) == 0 for r in four))
    norm = [Q(d[0] ** 2) for d in OFFSETS]
    led.check(sec, "zero sum and normalisation then leave nothing free",
              rank(four + [[Q(1)] * 9, norm]) == 9)
    led.check(sec, "normalisation of the nine-point stencil",
              sum(a * b for a, b in zip(norm, vec)) == 2 and sum(vec) == 0)
    led.check(sec, "integer form [1 4 1; 4 -20 4; 1 4 1] / 6",
              [6 * nine[d] for d in OFFSETS] == [1, 4, 1, 4, -20, 4, 1, 4, 1])
    five = p4(Q(1), Q(0))
    out["five_point_degree_four"] = [str(peval(five, *v)) for v in ((Q(1), Q(0)), ROT)]
    led.check(sec, "five-point values", peval(five, Q(1), Q(0)) == Q(1, 12)
              and peval(five, *ROT) == Q(337, 7500))
    out["nine_point_weights"] = [str(x) for x in (nine[1, 0], nine[1, 1], nine[0, 0])]
    return out


def cos_enclosure(x, terms=24):
    """Rational bounds for cos x from two consecutive partial sums (|x| <= 6)."""
    total, term, prev = Q(0), Q(1), Q(0)
    for k in range(terms):
        prev = total
        total += term
        term = -term * x * x / ((2 * k + 1) * (2 * k + 2))
    return min(prev, total), max(prev, total)


def verify_remainders(led, rng):
    sec = "remainders"
    pts = [(Q(a, 2), Q(b, 2)) for a in range(-4, 5, 2) for b in range(-3, 4, 3)]
    pts += [(rat(rng, 6, 4), rat(rng, 6, 4)) for _ in range(6)]
    for x, y in pts:
        (a0, a1), (b0, b1) = cos_enclosure(x), cos_enclosure(y)
        r2 = x * x + y * y
        for wo, wd in ((Q(2, 3), Q(1, 6)), (Q(1), Q(0)), (Q(-1, 2), Q(3, 4))):
            vals = [claimed_symbol(wo, wd, a, b) for a in (a0, a1) for b in (b0, b1)]
            lo, hi = min(vals), max(vals)
            t4 = peval(p2(wo, wd), x, y) + peval(p4(wo, wd), x, y)
            t6 = t4 + peval(p6(wo, wd), x, y)
            tol = Q(1, 10 ** 12)
            led.check(sec, "enclosure is tight", hi - lo < tol)
            led.check(sec, "fourth-order remainder", max(hi - t4, t4 - lo)
                      <= (abs(wo) + 8 * abs(wd)) / 360 * r2 ** 3 + tol)
            led.check(sec, "sixth-order remainder", max(hi - t6, t6 - lo)
                      <= (abs(wo) + 16 * abs(wd)) / 20160 * r2 ** 4 + tol)
        s = claimed_symbol(Q(2, 3), Q(1, 6), a0, b0)
        led.check(sec, "nine-point expansion",
                  abs(s - (-r2 + r2 ** 2 / 12)) <= r2 ** 3 / 180 + Q(1, 10 ** 12))


# ---------------------------------------------------------------- dissipation

def verify_dissipation(led, rng):
    sec, out = "dissipation", {}
    grid = [Q(k, 4) for k in range(-4, 5)]
    for wo, wd in [(Q(a, 3), Q(b, 6)) for a in range(-2, 4) for b in range(-6, 5)]:
        vals = {(a, b): claimed_symbol(wo, wd, a, b) for a in grid for b in grid}
        led.check(sec, "sign condition wo >= 0 and wo + 2 wd >= 0",
                  (max(vals.values()) <= 0) == (wo >= 0 and wo + 2 * wd >= 0))
        if wo > 0 and wo + 2 * wd > 0:
            led.check(sec, "only zero is cos = cos = 1",
                      [p for p, v in vals.items() if v == 0] == [(1, 1)])
    led.check(sec, "checkerboard is undamped for wo = 0",
              claimed_symbol(Q(0), Q(1), Q(-1), Q(-1)) == 0)
    nine = [claimed_symbol(Q(2, 3), Q(1, 6), a, b) for a in grid for b in grid]
    led.check(sec, "range of the nine-point symbol", (min(nine), max(nine)) == (Q(-16, 3), 0))
    for tau in (Q(-1, 100), Q(0), Q(1, 8), Q(3, 8), Q(3, 8) + Q(1, 1000)):
        led.check(sec, "explicit Euler bound 3/8",
                  all(abs(1 + tau * v) <= 1 for v in nine) == (0 <= tau <= Q(3, 8)))
    for n in (1, 2, 3, 4, 5):
        cells = list(product(range(n), repeat=2))

        def apply_periodic(w, u, p):
            return apply_op(w, lambda x, y: u[x % n, y % n], p)

        for _ in range(3):
            wo, wd = abs(nonzero(rng)), abs(rat(rng))
            u = {p: rat(rng) for p in cells}
            w = {p: rat(rng) for p in OFFSETS}
            w[0, 0] -= sum(w.values())
            for weights in (w, lap(wo, wd)):
                lhs = sum((u[p] * apply_periodic(weights, u, p) for p in cells), Q(0))
                rhs = -Q(1, 2) * sum(
                    (weights[d] * (u[(p[0] + d[0]) % n, (p[1] + d[1]) % n] - u[p]) ** 2
                     for d in OFFSETS for p in cells), Q(0))
                led.check(sec, "summation by parts", lhs == rhs)
            constant = len(set(u.values())) == 1
            led.check(sec, "energy is negative unless constant", lhs < 0 or (constant and lhs == 0))
        if n in (3, 4):
            def kernel(w):
                rows = []
                for q in cells:
                    e = {p: Q(p == q) for p in cells}
                    rows.append([apply_periodic(w, e, p) for p in cells])
                return n * n - rank(rows)

            dims = [kernel(lap(Q(2, 3), Q(1, 6))), kernel(lap(Q(0), Q(1)))]
            led.check(sec, "kernel dimensions", dims == [1, 2 if n % 2 == 0 else 1])
            out[str(n)] = dims
    return out


# ---------------------------------------------------------------- Part 2: vectors

def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Q(0))


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def lin(*terms):
    """Linear combination of (coefficient, vector) pairs."""
    return [sum((c * v[i] for c, v in terms), Q(0)) for i in range(3)]


def llg(g, a, s, h):
    sh = cross(s, h)
    return lin((-g, sh), (-a, cross(s, sh)))


def llg_lin(g, a, s, h, w):
    """Linearisation of llg at s, by the quotient of its exact quadratic Taylor expansion."""
    plus = llg(g, a, lin((1, s), (1, w)), h)
    minus = llg(g, a, lin((1, s), (-1, w)), h)
    return [(x - y) / 2 for x, y in zip(plus, minus)]


def vec(rng):
    return [rat(rng) for _ in range(3)]


def unit(rng):
    """A rational unit vector off the coordinate planes, by stereographic projection."""
    a, b = nonzero(rng), nonzero(rng)
    d = 1 + a * a + b * b
    return [2 * a / d, 2 * b / d, (d - 2) / d]


def det3(a, b, c):
    return dot(a, cross(b, c))


def frame(rng):
    """A rational right-handed orthonormal frame (k, e1, e2), from a unit quaternion."""
    while True:
        q = [rng.randint(-4, 4) for _ in range(4)]
        n = sum(x * x for x in q)
        if n:
            break
    a, b, c, d = q
    e1 = [Q(a * a + b * b - c * c - d * d, n), Q(2 * (b * c + a * d), n), Q(2 * (b * d - a * c), n)]
    e2 = [Q(2 * (b * c - a * d), n), Q(a * a - b * b + c * c - d * d, n), Q(2 * (c * d + a * b), n)]
    return cross(e1, e2), e1, e2


def verify_llg_algebra(led, rng, log):
    sec = "llg_identities"
    for _ in range(30):
        s, h, u, v = vec(rng), vec(rng), vec(rng), vec(rng)
        g, a = nonzero(rng), rat(rng)
        log.append((s, h))
        f, sh = llg(g, a, s, h), cross(s, h)
        led.check(sec, "tangent to the sphere", dot(s, f) == 0)
        led.check(sec, "alignment rate", dot(h, f) == a * dot(sh, sh))
        led.check(sec, "Lagrange identity", dot(sh, sh) == dot(s, s) * dot(h, h) - dot(s, h) ** 2)
        led.check(sec, "field without precession",
                  llg(0, a, s, h) == lin((a * dot(s, s), h), (-a * dot(s, h), s)))
        led.check(sec, "field without precession is in the plane",
                  det3(s, h, llg(0, a, s, h)) == 0)
        led.check(sec, "transverse velocity", dot(sh, f) == -g * dot(sh, sh))
        led.check(sec, "field with precession leaves the plane",
                  (det3(s, h, f) != 0) == (sh != [0, 0, 0]))
        rate = det3(llg(g, 0, s, h), u, v) + det3(s, llg(g, 0, u, h), v) + \
            det3(s, u, llg(g, 0, v, h))
        led.check(sec, "area form is preserved by precession", rate == 0)
        if dot(s, s) != 0:
            tu, tv = cross(s, u), cross(s, v)
            lu, lv = llg_lin(g, a, s, h, tu), llg_lin(g, a, s, h, tv)
            rate = det3(f, tu, tv) + det3(s, lu, tv) + det3(s, tu, lv)
            led.check(sec, "area rate with damping",
                      rate == -2 * a * dot(s, h) * det3(s, tu, tv))


def verify_trapping(led, rng):
    sec, zero = "meridian_trap", [Q(0)] * 3
    for _ in range(10):
        s0, h = vec(rng), vec(rng)
        n = cross(s0, h)
        s, moved = s0, s0
        for _ in range(4):
            c, d, a = Q(rng.randint(1, 3)), Q(rng.randint(-3, 3), 2), Q(rng.randint(-2, 2))
            s = lin((c, s), (d, llg(0, a, s, h)))
            led.check(sec, "discrete iteration stays in the plane", dot(n, s) == 0)
        mid = lin((1, s0), (Q(1, 4), llg(0, 1, s0, h)))
        led.check(sec, "explicit midpoint stays in the plane",
                  dot(n, lin((1, s0), (Q(1, 2), llg(0, 1, mid, h)))) == 0)
        moved = lin((1, s0), (Q(1, 2), llg(1, 1, s0, h)))
        led.check(sec, "one Euler step with precession leaves the plane",
                  (dot(n, moved) != 0) == (n != zero))
        m, a, step = vec(rng), nonzero(rng), nonzero(rng)
        half = lin((step / 2, llg(0, a, m, h)))
        start, end = lin((1, m), (-1, half)), lin((1, m), (1, half))
        reg = 1 + step * a / 2 * dot(m, h)
        led.check(sec, "implicit midpoint: start and end are related through H",
                  lin((2 - reg, m), (step * a / 2 * dot(m, m), h)) == end
                  and lin((reg, m), (-step * a / 2 * dot(m, m), h)) == start)
        if reg != 0:
            led.check(sec, "implicit midpoint stays in the plane", det3(start, h, end) == 0)
    s, t, h = [Q(0), Q(0), Q(-1)], [Q(1), Q(0), Q(0)], [Q(0), Q(0), Q(1)]
    mid = lin((Q(1, 2), s), (Q(1, 2), t))
    led.check(sec, "implicit midpoint can jump off the axis",
              lin((1, s), (4, llg(0, 1, mid, h))) == t and 1 + 2 * dot(mid, h) == 0)
    s, h0, h1 = [Q(1), Q(0), Q(0)], [Q(0), Q(0), Q(1)], [Q(0), Q(1), Q(0)]
    n = cross(s, h0)
    s1 = lin((1, s), (1, llg(0, 1, s, h0)))
    s2 = lin((1, s1), (1, llg(0, 1, s1, h1)))
    led.check(sec, "a field that changes direction breaks the trap",
              dot(n, s1) == 0 and dot(n, s2) != 0)
    for _ in range(6):
        s = unit(rng)
        w = cross(s, vec(rng))
        led.check(sec, "any tangent velocity is reached with a moving field", llg(0, 1, s, w) == w)


# ---------------------------------------------------------------- dual numbers

class Dual:
    """a + b e with e^2 = 0."""

    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = Q(a), Q(b)

    def __add__(self, o):
        o = o if isinstance(o, Dual) else Dual(o)
        return Dual(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __mul__(self, o):
        o = o if isinstance(o, Dual) else Dual(o)
        return Dual(self.a * o.a, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def inverse(self):
        return Dual(1 / self.a, -self.b / self.a ** 2)


def dual_circle(cs, rate):
    """(cos, sin) at an angle moving with the given rate."""
    c, s = cs
    return Dual(c, -s * rate), Dual(s, c * rate)


def dual_lin(*terms):
    out = [Dual(0)] * 3
    for c, v in terms:
        out = [x + c * y for x, y in zip(out, v)]
    return out


def value(v):
    return [x.a for x in v]


def deriv(v):
    return [x.b for x in v]


def rodrigues(k, cs, s0):
    c, s = cs
    return dual_lin((c, s0), (s, cross(k, s0)), (1 + -1 * c, [dot(k, s0) * x for x in k]))


def verify_flows(led, rng):
    sec = "exact_flows"
    for _ in range(12):
        k, e1, e2 = frame(rng)
        led.check(sec, "orthonormal frame", [dot(x, y) for x in (k, e1, e2) for y in (k, e1, e2)]
                  == [1, 0, 0, 0, 1, 0, 0, 0, 1] and cross(k, e1) == e2)
        g, a, eta = nonzero(rng), rat(rng), abs(nonzero(rng))
        h = [eta * x for x in k]
        s0, cs, ds = vec(rng), circle(rng), circle(rng)
        r = rodrigues(k, dual_circle(cs, g * eta), s0)
        led.check(sec, "Rodrigues formula solves the precession equation",
                  deriv(r) == lin((-g, cross(value(r), h))))
        led.check(sec, "length and axial component are preserved",
                  dot(value(r), value(r)) == dot(s0, s0) and dot(value(r), h) == dot(s0, h))
        led.check(sec, "azimuth turns by the angle",
                  (dot(e1, value(r)), dot(e2, value(r))) == cmul(cs, (dot(e1, s0), dot(e2, s0))))
        both = rodrigues(k, tuple(map(Dual, cmul(cs, ds))), s0)
        twice = rodrigues(k, tuple(map(Dual, ds)), value(r))
        led.check(sec, "angles add", value(both) == value(twice))
        x = abs(nonzero(rng))  # exp(tau), moving with rate alpha eta
        ex = Dual(x, x * a * eta)
        ch, sh = Q(1, 2) * (ex + ex.inverse()), Q(1, 2) * (ex + -1 * ex.inverse())
        pc, ps = dual_circle(cs, g * eta)
        inv = ch.inverse()
        s = dual_lin((inv * sh, k), (inv * pc, e1), (inv * ps, e2))
        led.check(sec, "damped closed form is on the sphere", dot(value(s), value(s)) == 1)
        led.check(sec, "damped closed form solves the full equation",
                  deriv(s) == llg(g, a, value(s), h))
        led.check(sec, "alignment rate does not see precession",
                  dot(h, deriv(s)) == a * (eta ** 2 - dot(value(s), h) ** 2)
                  and dot(h, llg(g + 1, a, value(s), h)) == dot(h, deriv(s)))
        still = dual_lin((inv * sh, k), (inv * cs[0], e1), (inv * cs[1], e2))
        led.check(sec, "without precession the azimuth stands still",
                  deriv(still) == llg(0, a, value(still), h))


# ---------------------------------------------------------------- Part 3: demodulation

def verify_demodulation(led, rng):
    sec = "demodulation"
    for _ in range(8):
        q, times = circle(rng), range(-5, 9)
        psi = {t: (rat(rng), rat(rng)) for t in times}

        def demod(f, z=q):
            return {t: cmul(cpow(z, t), v) for t, v in f.items()}

        env = demod(psi)
        led.check(sec, "inverse", demod(env, conj(q)) == psi)
        led.check(sec, "modulus", all(norm2(env[t]) == norm2(psi[t]) for t in times))
        one_minus = csub((Q(1), Q(0)), q)

        def delta(f):
            return {t: csub(f[t + 1], f[t]) for t in f if t + 1 in f}

        def gauge(f):
            d = delta(f)
            return {t: cadd(d[t], cmul(one_minus, f[t])) for t in d}

        left, right = psi, env
        for m in range(5):
            led.check(sec, "gauge law of order m", all(
                cmul(cpow(q, t + m), left[t]) == right[t] for t in left) and len(left) == 14 - m)
            left, right = delta(left), gauge(right)
        c, s = q
        for t in range(-4, 8):
            d2 = cadd(psi[t + 1], cscale(-2, psi[t]), psi[t - 1])
            e2 = cadd(env[t + 1], cscale(-2, env[t]), env[t - 1])
            drift = cmul((Q(0), -s), csub(env[t + 1], env[t - 1]))
            shift = cscale(-(2 - 2 * c), env[t])  # 4 sin^2(w/2) = 2 - 2 cos w
            led.check(sec, "second difference",
                      cmul(cpow(q, t), d2) == cadd(cscale(c, e2), drift, shift))
        amp = (nonzero(rng), rat(rng))
        pure = {t: cmul(cpow(q, -t), amp) for t in times}
        led.check(sec, "pure carrier has constant envelope", set(demod(pure).values()) == {amp})
        led.check(sec, "pure carrier is an eigenfunction", all(
            cadd(pure[t + 1], cscale(-2, pure[t]), pure[t - 1]) == cscale(2 * c - 2, pure[t])
            for t in range(-4, 8)))
        a = {t: (rat(rng), rat(rng)) for t in times}
        f = {t: (rat(rng), rat(rng)) for t in times}
        x = {0: amp}
        for t in range(5):
            x[t + 1] = cadd(cmul(a[t], x[t]), f[t])
        y, src = demod(x), demod(f)
        led.check(sec, "envelope recurrence", all(
            y[t + 1] == cmul(q, cadd(cmul(a[t], y[t]), src[t])) for t in range(5)))


# ---------------------------------------------------------------- statements that must fail

def verify_negative_controls(led):
    sec = "negative_controls"
    led.check(sec, "8:1 is isotropic at degree 6 but not at degree 4",
              isotropic(p6(Q(8), Q(1))) and not isotropic(p4(Q(8), Q(1))))
    led.check(sec, "the quarter turn does not detect anisotropy",
              compose(p4(Q(1), Q(0)), Q(0), Q(1)) == p4(Q(1), Q(0)))
    led.check(sec, "wrong ratio 2:1 rejected", not isotropic(p4(Q(2), Q(1))))
    s, h = [Q(1), Q(0), Q(0)], [Q(0), Q(0), Q(1)]
    led.check(sec, "opposite sign of the transverse velocity rejected",
              dot(cross(s, h), llg(1, 0, s, h)) != 1)
    led.check(sec, "damping does change the area form",
              det3(llg(0, 1, h, h), s, [Q(0), Q(1), Q(0)])
              + det3(h, llg_lin(0, 1, h, h, s), [Q(0), Q(1), Q(0)])
              + det3(h, s, llg_lin(0, 1, h, h, [Q(0), Q(1), Q(0)])) == -2)
    q = (Q(3, 5), Q(4, 5))
    psi = {0: (Q(1), Q(0)), 1: (Q(2), Q(1))}
    env = {t: cmul(cpow(q, t), v) for t, v in psi.items()}
    lhs = cmul(q, csub(psi[1], psi[0]))
    led.check(sec, "gauge term is needed", lhs != csub(env[1], env[0]))
    led.check(sec, "opposite sign of the gauge term rejected",
              lhs != cadd(csub(env[1], env[0]), cmul(csub(q, (Q(1), Q(0))), env[0])))


def run(seed):
    led, rng, log = Ledger(), random.Random(seed), []
    out = {"schema": "laplacian-precession/1", "seed": seed}
    verify_stencils(led, rng)
    verify_symbol(led, rng)
    out.update(verify_isotropy(led, rng))
    verify_remainders(led, rng)
    out["periodic_kernel_dimensions"] = verify_dissipation(led, rng)
    verify_llg_algebra(led, rng, log)
    verify_trapping(led, rng)
    verify_flows(led, rng)
    verify_demodulation(led, rng)
    verify_negative_controls(led)
    out["data_sha256"] = hashlib.sha256(
        repr([[[str(x) for x in v] for v in pair] for pair in log]).encode()).hexdigest()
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
