#!/usr/bin/env python3
"""Exact certificates: equilibrium, equidistance, and the staircase obstruction.

Rational arithmetic only (plus Q(sqrt 2) and Q(sqrt 5) as exact pairs). Every irrational
number is handled by a rational bracket. A failed check prints its label and exits 1.
Run: python3 -I -B verify_equilibrium_equidistance.py
"""
from fractions import Fraction as Q
from math import isqrt
import hashlib
import json

COUNTS = {}
SECTION = ["init"]


def check(condition, label):
    if not condition:
        print("FAILED", SECTION[0], label)
        raise SystemExit(1)
    COUNTS[SECTION[0]] = COUNTS.get(SECTION[0], 0) + 1


def sign(x):
    return (x > 0) - (x < 0)


def sqrt_bracket(x, den=10**15):
    """Rational lo <= sqrt(x) < lo + 1/den for rational x >= 0."""
    x = Q(x)
    lo = isqrt(x.numerator * den * den // x.denominator)
    check(Q(lo, den) ** 2 <= x < Q(lo + 1, den) ** 2, "sqrt bracket")
    return Q(lo, den), Q(lo + 1, den)


# ---------------------------------------------------------------- Pillar 1
class Jet:
    """Second-order Taylor jet (f, f', f'') over Q: derivatives without closed forms."""

    def __init__(self, a, b=0, c=0):
        self.v = (Q(a), Q(b), Q(c))

    def __add__(self, o):
        return Jet(*(x + y for x, y in zip(self.v, o.v)))

    def __sub__(self, o):
        return Jet(*(x - y for x, y in zip(self.v, o.v)))

    def __mul__(self, o):
        a, b, c = self.v
        p, q, r = o.v
        return Jet(a * p, b * p + a * q, c * p + 2 * b * q + a * r)

    def inv(self):
        a, b, c = self.v
        return Jet(1 / a, -b / a**2, 2 * b * b / a**3 - c / a**2)


def well(a, b, r):
    x = Jet(r, 1)
    return (Jet(a) * (x * x).inv() - Jet(b) * x.inv()).v


def pillar1():
    SECTION[0] = "P1_equilibrium_sign_reversal"
    rows = []
    factors = [Q(1, 100), Q(1, 2), Q(99, 100), Q(101, 100), Q(3, 2), Q(100)]
    for a in (Q(1, 3), Q(1), Q(5, 2), Q(7)):
        for b in (Q(1, 4), Q(1), Q(4), Q(9, 5)):
            r0 = 2 * a / b
            v0, d0, dd0 = well(a, b, r0)
            check(d0 == 0 and dd0 == b**4 / (8 * a**3) > 0, "V'=0, V''=b^4/8a^3")
            check(v0 == -b * b / (4 * a), "well depth")
            for f in factors:
                r = r0 * f
                v, d, _ = well(a, b, r)
                check(-d == (2 * a - b * r) / r**3, "force closed form")
                check(sign(-d) == sign(r0 - r) != 0, "force points back to r*")
                check(v - v0 == (b * r - 2 * a) ** 2 / (4 * a * r * r) > 0, "square gap")
            check(well(a, b, a / b)[1] != 0, "mutant r*=a/b must fail")
            # Same-sign coefficients: the force never changes sign, so no shell.
            for s in (1, -1):
                signs = {sign(well(s * a, -s * b, r0 * f)[1]) for f in factors}
                check(len(signs) == 1 and 0 not in signs, "no competition, no shell")
            # Hessian of V(|x|) in the plane at rational points of the shell.
            for p, q, h in ((3, 4, 5), (5, 12, 13), (-8, 15, 17)):
                x, y = r0 * Q(p, h), r0 * Q(q, h)
                s = x * x + y * y
                check(s == r0 * r0, "point on shell")
                g1 = -a / s**2 + b / (2 * r0**3)
                g2 = 2 * a / s**3 - 3 * b / (4 * r0**5)
                hxx, hxy, hyy = 4*x*x*g2 + 2*g1, 4*x*y*g2, 4*y*y*g2 + 2*g1
                check(hxx * hyy == hxy**2 and hxx + hyy == dd0, "rank one, trace V''")
                check(-hxx * y + hxy * x == 0 == -hxy * y + hyy * x, "tangent zero mode")
            rows.append([a, b, r0, dd0])
    # V'' > 0 is not necessary; V' = 0 is not sufficient.
    for power, stable in ((4, True), (3, False)):
        def f(r, n=power):
            x = Jet(r, 1) - Jet(1)
            y = Jet(1)
            for _ in range(n):
                y = y * x
            return y.v
        check(f(1)[1] == 0 == f(1)[2], "flat second derivative")
        flips = sign(-f(Q(9, 10))[1]) == 1 and sign(-f(Q(11, 10))[1]) == -1
        check(flips == stable, "stability equals sign reversal")
    return dict(cases=len(rows), sample_a_b_r_curvature=rows[5])


# ---------------------------------------------------------------- circle data
def cmul(u, v):
    return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def cpow(u, n):
    out = (Q(1), Q(0))
    for _ in range(n):
        out = cmul(out, u)
    return out


def unit(t):
    t = Q(t)
    return ((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))


def archimedes(n):
    """Exactly rational inscribed / circumscribed perimeters of the unit circle.

    Vertices are squares u(k/n)^2 of rational unit points, so with delta the angle between
    consecutive u's each side is 2 sin(delta) and each tangent side 2 tan(delta): rational.
    """
    us = [unit(Q(k, n)) for k in range(n + 1)]
    inner = outer = Q(0)
    apothem = Q(1)
    for u, v in zip(us, us[1:]):
        c, s = u[0] * v[0] + u[1] * v[1], u[0] * v[1] - u[1] * v[0]
        p, q = cmul(u, u), cmul(v, v)
        check(c * c + s * s == 1 and s > 0, "unit step")
        check((p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2 == (2 * s) ** 2, "rational chord")
        inner += 4 * s  # two half circles
        if c > 0:
            outer += 4 * s / c
        apothem = min(apothem, c)
    return inner, (outer if apothem > 0 else None), apothem


def two_pi_bracket(n=1024, den=10**30):
    """Same polygons with every side rounded outwards to 1/den: a rigorous tight bracket."""
    us = [unit(Q(k, n)) for k in range(n + 1)]
    lo = hi = 0
    for u, v in zip(us, us[1:]):
        c, s = u[0] * v[0] + u[1] * v[1], u[0] * v[1] - u[1] * v[0]
        check(c > 0 and s > 0, "short step")
        lo += (4 * s * den).__floor__()
        hi += (4 * s / c * den).__ceil__()
    return Q(lo, den), Q(hi, den)


# ---------------------------------------------------------------- Pillar 2
def pillar2(two_pi):
    SECTION[0] = "P2_norm_balls_and_wulff"
    lo, hi = two_pi
    l1 = lambda p: abs(p[0]) + abs(p[1])
    linf = lambda p: max(abs(p[0]), abs(p[1]))
    hexn = lambda p: max(abs(p[0]), abs(p[1]), abs(p[0] + p[1]))
    balls = {
        "l1": (l1, [(1, 0), (0, 1), (-1, 0), (0, -1)]),
        "linf": (linf, [(1, 1), (-1, 1), (-1, -1), (1, -1)]),
        "hex": (hexn, [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]),
    }
    self_perimeter = {}
    for name, (norm, pts) in balls.items():
        edges = [(q[0] - p[0], q[1] - p[1]) for p, q in zip(pts, pts[1:] + pts[:1])]
        for p, e in zip(pts, edges):
            for j in range(5):
                check(norm((p[0] + Q(j, 4) * e[0], p[1] + Q(j, 4) * e[1])) == 1,
                      "whole straight edge is equidistant")
        self_perimeter[name] = sum(map(norm, edges))
    check(self_perimeter == {"l1": 8, "linf": 8, "hex": 6}, "self perimeters")
    check(6 < lo and hi < 8, "Euclidean value strictly between 6 and 8")
    d_lo, d_hi = sqrt_bracket(32)  # (4 sqrt 2)^2 = 32: Euclidean length of the l1 diamond
    check(d_hi < lo and hi < 8, "4 sqrt2 < 2 pi < 8")

    # l2 keeps its value under every rational rotation; l1 and linf do not.
    moved = 0
    for m in range(1, 13):
        for n in range(1, 13):
            u = unit(Q(m, n))
            p = cmul(u, (Q(2, 7), Q(-5, 3)))
            check(p[0] ** 2 + p[1] ** 2 == Q(2, 7) ** 2 + Q(5, 3) ** 2, "l2 invariant")
            if m != n:
                check(l1(u) > 1 > linf(u), "l1 and linf both move")
                moved += 1
    check(l1(unit(Q(1, 2))) == Q(7, 5) and linf(unit(Q(1, 2))) == Q(4, 5), "3-4-5 witness")

    # Lattice crystals: least bond perimeter over ALL polyominoes with n cells.
    shapes, table = {frozenset([(0, 0)])}, []
    for n in range(1, 9):
        per = [sum((x + dx, y + dy) not in s for x, y in s
                   for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1))) for s in shapes]
        r = isqrt(4 * n)
        check(min(per) == 2 * (r + (r * r < 4 * n)), "min perimeter 2 ceil(2 sqrt n)")
        table.append([n, len(shapes), min(per)])
        if n in (1, 4):
            best = [s for s, q in zip(shapes, per) if q == min(per)]
            check(len(best) == 1, "square is the unique optimum")
        nxt = set()
        for s in shapes:
            for x, y in s:
                for c in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)):
                    if c not in s:
                        t = s | {c}
                        mx, my = min(p[0] for p in t), min(p[1] for p in t)
                        nxt.add(frozenset((p[0] - mx, p[1] - my) for p in t))
        shapes = nxt
    # Wrong-shape penalties: lattice circle/square and Euclidean square/circle, squared.
    # (8R)^2/(16 pi R^2) = 4/pi = (16 pi R^2)/(2 pi R)^2; both exceed 1 iff pi < 4.
    for pi in (lo / 2, hi / 2, Q(22, 7)):
        check(Q(64) / (16 * pi) == 4 / pi == 16 * pi / (2 * pi) ** 2 > 1, "mixed-area symmetry")

    # Roundness comes from adding bond DIRECTIONS: the centrally symmetric 2n-gon with edge
    # vectors c_j is the Wulff shape of (1/4) sum |n.c_j|, and its inradius tends to 1.
    rounding = []
    for n in (2, 4, 8, 16, 32):
        half = [cmul(u, u) for u in (unit(Q(k, n)) for k in range(n))]
        pts = half + [(-x, -y) for x, y in half]
        edges = [(q[0] - p[0], q[1] - p[1]) for p, q in zip(pts, pts[1:] + pts[:1])]
        for d in ((1, 0), (0, 1), (3, 4), (-5, 12), (7, -1)):
            support = max(d[0] * x + d[1] * y for x, y in pts)
            check(4 * support == sum(abs(d[0] * x + d[1] * y) for x, y in edges),
                  "support = quarter sum of bond projections")
        rounding.append([2 * n, archimedes(n)[2]])
    check(all(a[1] < b[1] < 1 for a, b in zip(rounding, rounding[1:])), "inradius grows")
    return dict(self_perimeter=self_perimeter, l1_diamond_length=[d_lo, d_hi],
                rotations_moving_l1=moved, polyomino_cells_count_minperimeter=table,
                directions_vs_inradius=rounding)


# ---------------------------------------------------------------- Pillar 3a
def lattice_points(n):
    out = []
    for x in range(-isqrt(n), isqrt(n) + 1):
        y = isqrt(n - x * x)
        if x * x + y * y == n:
            out += [(x, y), (x, -y)] if y else [(x, 0)]
    return out


def jacobi(n):
    return 4 * sum((d % 4 == 1) - (d % 4 == 3) for d in range(1, n + 1) if n % d == 0)


def gaussian_circle(z, k):
    """All i^m z^j conj(z)^(k-j)."""
    zs, cs = [(1, 0)], [(1, 0)]
    for _ in range(k):
        zs.append(cmul(zs[-1], z))
        cs.append(cmul(cs[-1], (z[0], -z[1])))
    pts = set()
    for j in range(k + 1):
        p = cmul(zs[j], cs[k - j])
        for _ in range(4):
            pts.add(p)
            p = (-p[1], p[0])
    return sorted(pts)


def max_gap_sq(pts, r2):
    """Largest squared chord between neighbours, as a fraction of R^2. First quadrant is
    enough by the quarter-turn symmetry; there, larger y means larger angle."""
    quad = sorted((y, x) for x, y in pts if x >= 0 and y >= 0)
    first = min((y, x) for x, y in pts if x > 0 and y >= 0)
    quad.append((first[1], -first[0]))  # first point after a quarter turn: (-y, x)
    return max(Q((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2, r2) for a, b in zip(quad, quad[1:]))


def pillar3a():
    SECTION[0] = "P3a_lattice_circles"
    zero = []
    for n in range(1, 201):
        c = len(lattice_points(n))
        check(c == jacobi(n), "r2 = 4(d1-d3)")
        check(c == 0 or n % 4 != 3, "3 mod 4 is empty")
        if c == 0:
            zero.append(n)
    check({3, 7, 15} <= set(zero), "3,7,15 empty")
    check(21 in zero and 21 % 4 == 1, "converse fails: 21 = 1 mod 4 is empty too")
    five, gaps = [], []
    for k in range(0, 33):
        pts = gaussian_circle((2, 1), k)
        check(len(pts) == 4 * (k + 1), "r2(5^k) = 4(k+1)")
        check(all(x * x + y * y == 5**k for x, y in pts), "equidistant")
        if k <= 7:
            check(pts == sorted(lattice_points(5**k)), "complete list")
        if k in (2, 8, 16, 32):
            gaps.append([k, len(pts), max_gap_sq(pts, 5**k)])
        five.append(len(pts))
    check(all(a[2] > b[2] for a, b in zip(gaps, gaps[1:])), "largest gap shrinks")
    # Exact Weyl sums of the normalised points at 5^(2k): |S|^2 |1-q|^2 <= 4.
    weyl = []
    for k in (2, 8, 16, 32):
        r = 5 ** (k // 2)
        pts = [(Q(x, r), Q(y, r)) for x, y in gaussian_circle((2, 1), k)]
        for m in range(1, 9):
            w = [cpow(p, m) for p in pts]
            s = (sum(p[0] for p in w), sum(p[1] for p in w))
            norm = s[0] ** 2 + s[1] ** 2
            if m % 4:
                check(norm == 0, "symmetry kills m not divisible by 4")
            else:
                q = cpow((Q(3, 5), Q(4, 5)), m)
                gap = (1 - q[0]) ** 2 + q[1] ** 2
                check(gap > 0 and norm * gap <= 64, "geometric-sum bound")
                if m == 4:
                    weyl.append([k, norm / len(pts) ** 2])
                    check(norm / len(pts) ** 2 <= 4 / (gap * (k + 1) ** 2), "Weyl decay")
    # (3+4i)^n is 3+4i mod 5 for n >= 1: never real, so the turn never closes up.
    z = (1, 0)
    for n in range(1, 201):
        z = cmul(z, (3, 4))
        check((z[0] % 5, z[1] % 5) == (3, 4) and z[0] ** 2 + z[1] ** 2 == 25**n, "mod 5")
    step = cmul((Q(3, 5), Q(4, 5)), (Q(1), Q(0)))
    check((step[0] - 1) ** 2 + step[1] ** 2 == Q(4, 5), "constant step length 2/sqrt5")
    # Growing radius alone is not enough.
    for k in range(0, 9):
        r = 2**k
        check(sorted(lattice_points(r * r)) == sorted([(r, 0), (-r, 0), (0, r), (0, -r)]),
              "radius 2^k: four diamond corners only")
        check(sorted(lattice_points(2 * r * r)) ==
              sorted((s * r, t * r) for s in (1, -1) for t in (1, -1)), "four square corners")
    # Many points need not spread either: 36 points hugging the four axes.
    p = 400**2 + 1
    check(all(p % d for d in range(2, isqrt(p) + 1)), "160001 prime")
    pts = gaussian_circle((400, 1), 8)
    check(len(pts) == 36, "r2(p^8) = 36")
    check(all(Q(min(abs(x), abs(y)) ** 2, p**8) <= Q(8, 400) ** 2 for x, y in pts),
          "all within 1/50 of an axis")
    return dict(empty_N_le_200=len(zero), r2_5k=five[:9], gap_sq_k_count_gap=gaps,
                weyl4_k_value=weyl, clustered_points=len(pts))


# ---------------------------------------------------------------- Pillar 3b
def pmul(a, b):
    c = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def pval(p, t):
    out = Q(0)
    for c in reversed(p):
        out = out * t + c
    return out


def legendre_coefficients(p):
    basis = [[Q(1)], [Q(0), Q(1)]]
    while len(basis) < len(p):
        k = len(basis)
        a = pmul([Q(0), Q(2 * k - 1, k)], basis[-1])
        for i, c in enumerate(basis[-2]):
            a[i] -= Q(k - 1, k) * c
        basis.append(a)
    p, out = list(p), []
    for k in range(len(p) - 1, -1, -1):
        c = p[k] / basis[k][k]
        for i, b in enumerate(basis[k]):
            p[i] -= c * b
        out.append(c)
    check(all(x == 0 for x in p), "Legendre expansion complete")
    return out[::-1], basis


def certificate(n, g, energy):
    """Inverse-square energy f(t) = 1/(2-2t) on S^2 with t the cosine between two points.

    g >= 0 on [-1,1] is (t+1)^e times a square. h := (g(1)-g(t)) / (2 g(1)(1-t)) is a
    polynomial and f - h = g/(2 g(1)(1-t)) >= 0. If h has nonnegative Legendre
    coefficients then EVERY n-point configuration has energy >= (n^2 h0 - n h(1))/2.
    """
    g1 = pval(g, 1)
    num = [-c for c in g]
    num[0] += g1
    quot = [Q(0)] * (len(num) - 1)  # num / (1 - t)
    carry = Q(0)
    for i in range(len(quot)):
        carry += num[i]
        quot[i] = carry
    check(carry + num[-1] == 0, "division exact")
    h = [c / (2 * g1) for c in quot]
    lhs = pmul(h, [2 * g1, -2 * g1])
    check(all((lhs[i] if i < len(lhs) else 0) == num[i] for i in range(len(num))), "f-h identity")
    coef, _ = legendre_coefficients(h)
    check(all(c > 0 for c in coef), "positive Legendre coefficients")
    bound = (n * n * coef[0] - n * pval(h, 1)) / 2
    check(bound == energy, "bound attained")
    return dict(n=n, energy=energy, legendre=coef)


class Quad:
    """x + y sqrt(d), exact, with a decidable sign."""

    def __init__(self, x, y=0, d=5):
        self.x, self.y, self.d = Q(x), Q(y), d

    def __add__(self, o):
        return Quad(self.x + o.x, self.y + o.y, self.d)

    def __sub__(self, o):
        return Quad(self.x - o.x, self.y - o.y, self.d)

    def __mul__(self, o):
        return Quad(self.x * o.x + self.d * self.y * o.y, self.x * o.y + self.y * o.x, self.d)

    def inv(self):
        n = self.x**2 - self.d * self.y**2
        return Quad(self.x / n, -self.y / n, self.d)

    def key(self):
        return (self.x, self.y)

    def sign(self):
        a, b = sign(self.x), sign(self.y)
        if a * b >= 0:
            return a or b
        return a * sign(self.x**2 - self.d * self.y**2)


def rational_energy(pts):
    total = Q(0)
    for i, p in enumerate(pts):
        check(sum(c * c for c in p) == 1, "on sphere")
        for q in pts[:i]:
            total += Q(1) / sum((a - b) ** 2 for a, b in zip(p, q))
    check(isinstance(total, Q), "exact rational energy")
    return total


def pillar3b():
    SECTION[0] = "P3b_repelling_points"
    one = [Q(1), Q(1)]
    sq = lambda p: pmul(p, p)
    certs = [certificate(4, sq([Q(1, 3), Q(1)]), Q(9, 4)),
             certificate(6, pmul(one, sq([Q(0), Q(1)])), Q(27, 4)),
             certificate(12, pmul(one, sq([-Q(1, 5), Q(0), Q(1)])), Q(39))]
    # Configurations attaining the bounds.
    tet = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    d2 = {sum((a - b) ** 2 for a, b in zip(p, q)) for p in tet for q in tet if p != q}
    check(d2 == {8} and 6 * Q(3, 8) == Q(9, 4), "tetrahedron: six pairs at d^2 = 8/3")
    octa = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
    check(rational_energy(octa) == Q(27, 4), "octahedron energy 27/4")
    phi, zero = Quad(Q(1, 2), Q(1, 2)), Quad(0)
    check((phi * phi - phi - Quad(1)).key() == (0, 0), "phi^2 = phi + 1")
    ico = []
    for s in (1, -1):
        for t in (1, -1):
            a, b = Quad(s), phi * Quad(t)
            ico += [(zero, a, b), (a, b, zero), (b, zero, a)]
    r2 = (Quad(1) + phi * phi).key()
    hist, energy, moment = {}, Quad(0), [Quad(0), Quad(0)]
    for i, p in enumerate(ico):
        check((p[0]*p[0] + p[1]*p[1] + p[2]*p[2]).key() == r2, "icosahedron equidistant")
        for q in ico[:i]:
            dd = zero
            for a, b in zip(p, q):
                dd = dd + (a - b) * (a - b)
            dd = dd * Quad(*r2).inv()
            hist[dd.key()] = hist.get(dd.key(), 0) + 1
            energy = energy + dd.inv()
        for q in ico:
            t = (p[0]*q[0] + p[1]*q[1] + p[2]*q[2]) * Quad(*r2).inv()
            t2 = t * t
            moment = [moment[0] + t2, moment[1] + t2 * t2]
    check(hist == {(2, -Q(2, 5)): 30, (2, Q(2, 5)): 30, (Q(4), Q(0)): 6}, "distances 2-2/sqrt5,...")
    check(energy.key() == (39, 0), "icosahedron energy 39, sqrt5 cancels")
    check(moment[0].key() == (48, 0) and moment[1].key() == (Q(144, 5), 0),
          "design moments n^2/3, n^2/5")
    # Coulomb N=6 in Q(sqrt2): 1 - d h(d) = (d-s)^2 (2-d) (A(d^2 + (2+2s)d) + 1/4).
    S = lambda x, y=0: Quad(x, y, 2)
    s, half = S(0, 1), S(Q(1, 2))
    def qmul(a, b):
        c = [S(0)] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i + j] = c[i + j] + x * y
        return c
    t = [S(1), S(0), S(-Q(1, 2))]
    c0, c1, c2 = s * half, s * S(Q(1, 4)), (S(2) - s) * S(Q(1, 4))
    h = [c2 * x for x in qmul(t, t)]
    h[0], h[2] = h[0] + c0 + c1 * t[0], h[2] + c1 * t[2]
    left = [S(1)] + [S(0) - x for x in h]
    A = (S(2) - s) * S(Q(1, 16))
    right = qmul(qmul(qmul([S(0) - s, S(1)], [S(0) - s, S(1)]), [S(2), S(-1)]),
                 [S(Q(1, 4)), A * (S(2) + S(2) * s), A])
    check(len(left) == len(right) and all(x.key() == y.key() for x, y in zip(left, right)),
          "Coulomb factorisation")
    check(min(c.sign() for c in (c0, c1, c2, A)) == 1, "positive in Q(sqrt2)")
    bound = (S(36) * (c0 + c2 * S(Q(1, 3))) - S(6) * (c0 + c1 + c2)) * half
    check(bound.key() == (Q(3, 2), 6), "Coulomb minimum 6 sqrt2 + 3/2")
    # Controls: moved octahedra and prisms all cost strictly more.
    worse, least = 0, None
    for tt in (Q(1, 1000), Q(1, 50), Q(1, 7), Q(1, 3), Q(1, 2), Q(4, 5)):
        c, d = unit(tt)
        for pts in ([(c, d, 0)] + octa[1:], [(c, d, 0), (-c, -d, 0)] + octa[2:],
                    [(c, d, 0), (-c, d, 0)] + octa[2:], [(c, 0, d), (-1, 0, 0), (0, c, d)] + octa[3:]):
            e = rational_energy(pts)
            check(e > Q(27, 4), "distorted octahedron costs more")
            worse += 1
            least = e if least is None else min(least, e)
    for k in range(1, 40):
        z2 = Q(k, 40)
        rho = 1 - z2
        prism = 2 / rho + 3 / (4 * z2) + 6 / (3 * rho + 4 * z2)
        anti = 2 / rho + 6 / (rho + 4 * z2) + Q(3, 4)
        check(prism > Q(27, 4) and anti > Q(27, 4), "prism and antiprism families")
        worse += 2
    check(2 / Q(2, 3) + 6 / (Q(2, 3) + Q(4, 3)) + Q(3, 4) == Q(27, 4), "antiprism at z^2=1/3")
    # Balanced and most symmetric is still not lowest: the cube loses for N=8.
    cube = Q(12) / Q(4, 3) + Q(12) / Q(8, 3) + Q(4) / 4
    check(cube == Q(29, 2), "cube energy")
    c, d = Q(20, 29), Q(21, 29)
    best = None
    for k in range(5, 25):
        z2 = Q(k, 60)
        rho = 1 - z2
        e = 2 * (4 / (2 * rho) + 2 / (4 * rho))
        for cosine in (c, -c, d, -d):
            e += 4 / (2 * rho * (1 - cosine) + 4 * z2)
        best = e if best is None else min(best, e)
    check(best < cube, "twisted cube beats cube")
    return dict(certificates=certs, icosahedron_pairs=sorted(hist.items()),
                distorted_controls=worse, closest_control=least, cube=cube, twisted_cube=best)


# ---------------------------------------------------------------- Pillar 4
def closed_from_quadrant(quad):
    """Quarter path (1,0)->(0,1) extended to the full loop by quarter turns."""
    loop = []
    for _ in range(4):
        loop += quad[:-1]
        quad = [(-y, x) for x, y in quad]
    return loop


def edges_of(loop):
    return [(q[0] - p[0], q[1] - p[1]) for p, q in zip(loop, loop[1:] + loop[:1])]


def area(loop):
    return abs(sum(p[0] * q[1] - p[1] * q[0] for p, q in zip(loop, loop[1:] + loop[:1]))) / 2


def axis_length(edges):
    check(all((dx == 0) != (dy == 0) for dx, dy in edges), "axis-parallel steps")
    return sum(abs(dx) + abs(dy) for dx, dy in edges)


def pixel_perimeter(n, outer):
    """Boundary edges of the unit cells meeting (outer) or inside (inner) radius n."""
    cells = set()
    for i in range(n):
        for j in range(n):
            a, b = (i, j) if outer else (i + 1, j + 1)
            r = a * a + b * b
            if r < n * n or (not outer and r == n * n):
                cells |= {(i, j), (-i - 1, j), (i, -j - 1), (-i - 1, -j - 1)}
    return sum((x + dx, y + dy) not in cells for x, y in cells
               for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)))


def pillar4(two_pi, brackets):
    SECTION[0] = "P4_staircase_obstruction"
    lo, hi = two_pi
    rows, previous = [], None
    for n in (1, 2, 4, 8, 16, 32, 64):
        dots = [unit(Q(k, n)) for k in range(n + 1)]
        check(dots[0] == (1, 0) and dots[-1] == (0, 1), "passes through the poles")
        stair = [dots[0]]
        for p, q in zip(dots, dots[1:]):
            check(q[0] < p[0] and q[1] > p[1], "monotone")
            corner = (p[0], q[1])
            check(corner[0] ** 2 + corner[1] ** 2 > 1, "corner strictly outside")
            stair += [corner, q]
        mesh = max(max(p[0] - q[0], q[1] - p[1]) for p, q in zip(dots, dots[1:]))
        check(mesh <= Q(2, n), "two-way distance to the circle at most 2/n")
        s_loop, c_loop = closed_from_quadrant(stair), closed_from_quadrant(dots)
        s_edges, c_edges = edges_of(s_loop), edges_of(c_loop)
        length = axis_length(s_edges)
        check(length == 8, "staircase length exactly 8")
        check(8 - hi > Q(17, 10), "gap to the circle stays above 1.7")
        # Same dots, two rulers.
        check(sum(abs(x) + abs(y) for x, y in c_edges) == 8, "l1 length of chords is also 8")
        br = [sqrt_bracket(x * x + y * y) for x, y in c_edges[:n]]
        c_lo, c_hi = 4 * sum(b[0] for b in br), 4 * sum(b[1] for b in br)
        check(c_hi < lo < hi < 8, "l2 length of chords below 2 pi")
        # Turning, counted in exact quarter turns for the staircase.
        cross = lambda e, f: e[0] * f[1] - e[1] * f[0]
        turns = [sign(cross(e, f)) for e, f in zip(s_edges, s_edges[1:] + s_edges[:1])]
        check(sum(turns) == 4 and sum(map(abs, turns)) == 8 * n - 4, "signed 4, absolute 8n-4")
        check(all(cross(e, f) > 0 for e, f in zip(c_edges, c_edges[1:] + c_edges[:1])),
              "chords only turn left")
        gap = area(s_loop) - area(c_loop)
        check(gap == 2 * sum((p[0]-q[0]) * (q[1]-p[1]) for p, q in zip(dots, dots[1:])),
              "area gap")
        check(0 < gap <= 2 * mesh, "area gap vanishes with the mesh")
        if previous:
            check(gap < previous[0] and c_lo > previous[1], "area gap falls, chords rise")
        previous = (gap, c_hi)
        out, inn = pixel_perimeter(n, True), pixel_perimeter(n, False)
        check(out == 8 * n, "pixel disk meeting the poles: exactly 8R")
        check(inn == 8 * (n - 1), "pixels strictly inside: 8R - 8h, not 8R")
        inner, outer, _ = brackets[n]
        rows.append(dict(n=n, stair=length, inscribed=inner, circumscribed=outer,
                         mesh=mesh, area_gap=gap, abs_quarter_turns=8 * n - 4))
    # A path that backtracks is longer: monotonicity is what fixes the length.
    bad = closed_from_quadrant([(1, 0), (1, Q(1, 2)), (Q(3, 4), Q(1, 2)), (Q(3, 4), Q(1, 4)),
                                (Q(1, 2), Q(1, 4)), (Q(1, 2), 1), (0, 1)])
    check(axis_length(edges_of(bad)) == 10, "backtracking control")
    return rows


def main():
    SECTION[0] = "P0_two_pi_bracket"
    ns = (1, 2, 4, 8, 16, 32, 64)
    br = {n: archimedes(n) for n in ns}
    for a, b in zip(ns, ns[1:]):
        check(br[a][0] < br[b][0] < 8, "inscribed perimeter rises, stays below 8")
        if br[a][1] is not None:
            check(br[a][1] > br[b][1] > br[b][0], "circumscribed perimeter falls")
    two_pi = two_pi_bracket()
    check(br[64][0] < two_pi[0] < two_pi[1] < br[64][1], "nested brackets")
    check(Q(628317, 10**5) < two_pi[0] < two_pi[1] < Q(6283195, 10**6) < Q(44, 7) < 8, "2 pi")
    result = dict(
        two_pi=two_pi, P1=pillar1(), P2=pillar2(two_pi), P3a=pillar3a(), P3b=pillar3b(),
        P4=pillar4(two_pi, br))
    show = lambda x: f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator)
    def compact(x):
        check(isinstance(x, (Q, int, str, dict, list, tuple, type(None))), "no inexact output")
        if isinstance(x, Q):
            text = show(x)
            if len(text) <= 60:
                return text
            scaled = x.numerator * 10**12 // x.denominator
            return dict(floor_1e12=scaled, exact_sha256=hashlib.sha256(text.encode()).hexdigest())
        if isinstance(x, dict):
            return {str(k): compact(v) for k, v in x.items()}
        if isinstance(x, (list, tuple)):
            return [compact(v) for v in x]
        return x
    body = compact(result)
    text = json.dumps(body, sort_keys=True, separators=(",", ":"))
    print(json.dumps(dict(certificate="equilibrium_equidistance", status="PASS", checks=COUNTS,
                          total_checks=sum(COUNTS.values()),
                          payload_sha256=hashlib.sha256(text.encode()).hexdigest(),
                          results=body), indent=1, sort_keys=True))


if __name__ == "__main__":
    main()
