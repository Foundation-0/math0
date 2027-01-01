#!/usr/bin/env python3
"""Exact checks for THEOREM.md. Standard library only; no floating point is used.

Every pass/fail decision is made on Fractions or on rational intervals that
are rounded outwards. Any failed check raises SystemExit, also under -O.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt
import random

CHECKS = 0


def need(ok, msg):
    global CHECKS
    CHECKS += 1
    if not ok:
        raise SystemExit("FAIL: " + msg)


# ---------------------------------------------------------------- intervals
Q = 1 << 120


def down(x):
    return F((x * Q).__floor__(), Q)


def up(x):
    return F((x * Q).__ceil__(), Q)


class I:
    """Closed interval with rational endpoints, rounded outwards."""

    def __init__(self, lo, hi=None):
        hi = lo if hi is None else hi
        self.lo, self.hi = down(F(lo)), up(F(hi))
        if self.lo > self.hi:
            raise SystemExit("FAIL: inverted interval")

    def __add__(self, o):
        o = iv(o)
        return I(self.lo + o.lo, self.hi + o.hi)

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, o):
        return self + (-iv(o))

    def __mul__(self, o):
        o = iv(o)
        p = [a * b for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        return I(min(p), max(p))

    def inv(self):
        if self.lo <= 0 <= self.hi:
            raise SystemExit("FAIL: division by an interval containing 0")
        return I(1 / self.hi, 1 / self.lo)

    def __truediv__(self, o):
        return self * iv(o).inv()


def iv(x):
    return x if isinstance(x, I) else I(x)


def imin(a, b):
    return I(min(a.lo, b.lo), min(a.hi, b.hi))


def imax(a, b):
    return I(max(a.lo, b.lo), max(a.hi, b.hi))


def sqrt(x):
    if x.lo < 0:
        raise SystemExit("FAIL: square root of a possibly negative interval")

    def fl(y):  # floor of sqrt(y) on the grid 1/Q
        return F(isqrt((y * Q * Q).__floor__()), Q)

    return I(fl(x.lo), fl(x.hi) + F(1, Q))


def atan_point(x):
    """Enclosure of atan(x) for a rational x with 0 <= x <= 1/4."""
    s, term, n = F(0), x, 0
    while True:
        t = term / (2 * n + 1)
        if t < F(1, Q):
            break
        s += t if n % 2 == 0 else -t
        s, term, n = down(s), up(term * x * x), n + 1
    slack = F(4 * n + 8, Q)  # 2n+2 roundings of size at most 1/Q, plus the tail
    return I(s - slack, s + slack)


def atan(x):
    """Enclosure of atan on a nonnegative interval, by repeated halving."""
    k = 0
    while x.hi > F(1, 4):
        x = x / (I(1) + sqrt(I(1) + x * x))
        k += 1
    return I(atan_point(max(x.lo, F(0))).lo, atan_point(x.hi).hi) * (1 << k)


def acos(x):
    need(-1 < x.lo and x.hi < 1, "arccos argument lies strictly inside (-1,1)")
    return atan(sqrt((I(1) - x) / (I(1) + x))) * 2


PI = atan(I(1)) * 4


# ------------------------------------------------- boundary length of 3 disks
def d2(p, q):
    return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2


def boundary(P, R, w, kind):
    """Enclosure of sum_i w_i * (length of the exposed part of circle i).

    On circle i the disks j and k cut out the arcs [-a,a] and [A-b,A+b], where
    A in (0,pi) is the angle at p_i. The union exposes the complement of both
    arcs and the intersection exposes their common part.
    """
    tot = I(0)
    for i in range(3):
        j, k = [n for n in range(3) if n != i]
        half = []
        for n in (j, k):
            D = d2(P[i], P[n])
            need((R[i] - R[n]) ** 2 < D < (R[i] + R[n]) ** 2, "the circles cross")
            half.append(acos(I(D + R[i] ** 2 - R[n] ** 2) / (sqrt(I(D)) * 2 * R[i])))
        a, b = half
        Dj, Dk, Djk = d2(P[i], P[j]), d2(P[i], P[k]), d2(P[j], P[k])
        A = acos(I(Dj + Dk - Djk) / (sqrt(I(Dj)) * sqrt(I(Dk)) * 2))
        common = I(0)
        for s in (-1, 0, 1):
            t = PI * 2 * s
            common = common + imax(I(0), imin(a, A + b + t) - imax(-a, A - b + t))
        ang = PI * 2 - a * 2 - b * 2 + common if kind == "union" else common
        tot = tot + ang * R[i] * w[i]
    return tot


# ------------------------------------------ first-order data, from definitions
class Dual:
    """x + y*eps with eps^2 = 0, over the rationals."""

    def __init__(self, x, y=0):
        self.x, self.y = F(x), F(y)

    def __add__(self, o):
        o = du(o)
        return Dual(self.x + o.x, self.y + o.y)

    __radd__ = __add__

    def __sub__(self, o):
        o = du(o)
        return Dual(self.x - o.x, self.y - o.y)

    def __mul__(self, o):
        o = du(o)
        return Dual(self.x * o.x, self.x * o.y + self.y * o.x)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = du(o)
        return Dual(self.x / o.x, (self.y * o.x - self.x * o.y) / (o.x * o.x))


def du(x):
    return x if isinstance(x, Dual) else Dual(x)


def line(c2, c3, q2, q3, x):
    return (c2 * (q3 - x) + c3 * (x - q2)) / (q3 - q2)


def rational_rotation(rng):
    t = F(rng.randint(1, 40), 41)
    return (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)


def check_wall(rng, rounds):
    """Section 3: dz0/du = (c1 - Lambda(m))/H and d(rho^2)/du = 2*Lambda(0)."""
    for _ in range(rounds):
        q = [F(rng.choice([-1, 1]) * rng.randint(1, 30), rng.randint(1, 9)) for _ in range(3)]
        c = [F(rng.randint(-30, 30), rng.randint(1, 9)) for _ in range(3)]
        h2 = F(rng.randint(1, 50), rng.randint(1, 9))
        if q[1] == q[2]:
            continue
        cs, sn = rational_rotation(rng)
        p1, p2, p3 = (q[0] * cs, -abs(q[0]) * sn), (q[1], F(0)), (q[2], F(0))
        R = [Dual(h2 + q[i] ** 2, 2 * c[i]) for i in range(3)]
        # foot of the radical line of balls 2 and 3 on the x-axis
        x = (R[1] - R[2] + p3[0] ** 2 - p2[0] ** 2) / (2 * (p3[0] - p2[0]))
        rho2 = R[1] - (x - p2[0]) * (x - p2[0])
        # height z0 at which power_1 = power_2 on the vertical line through x
        z0 = (R[0] - R[1] + d2(p2, (0, 0)) - d2(p1, (0, 0))
              - 2 * (p2[0] - p1[0]) * x) / (2 * (p2[1] - p1[1]))
        H = -p1[1]
        need(x.x == 0 and z0.x == 0 and rho2.x == h2, "the radical centre is the origin")
        need(z0.y == (c[0] - line(c[1], c[2], q[1], q[2], p1[0])) / H, "derivative of z0")
        need(rho2.y == 2 * line(c[1], c[2], q[1], q[2], F(0)), "derivative of rho^2")


def check_selection():
    """Section 4: both signs of Lambda(q1) - c1 occur unless c is constant."""
    vals = [F(n) for n in (-2, 0, 1, 3)]
    for e in product([F(1), F(2), F(5, 2)], repeat=3):  # |q_i|, a function of r_i
        for c in product(vals, repeat=3):
            if len(set(c)) == 1:
                continue
            signs = set()
            for sg in product([-1, 1], repeat=3):
                q = [s * x for s, x in zip(sg, e)]
                for i, j, k in ((0, 1, 2), (1, 0, 2), (2, 0, 1)):
                    if q[j] != q[k]:
                        v = line(c[j], c[k], q[j], q[k], q[i]) - c[i]
                        signs.add((v > 0) - (v < 0))
            need({-1, 1} <= signs, "selection lemma for %s %s" % (e, c))


WITNESSES = [
    # kind, radii, centres before, centres after
    ("union", (2, 5, 5), ((0, 0), (4, 0), (-4, 1)), ((0, 0), (5, 0), (-2, 4))),
    ("intersection", (2, 4, 4), ((0, 0), (3, 0), (-1, 3)), ((0, 0), (3, 0), (-3, 1))),
]


def dec(x, n=6):
    """Enclosure printed with outward rounding to n decimals."""
    k = 10 ** n
    lo, hi = (x.lo * k).__floor__(), (x.hi * k).__ceil__()
    f = lambda v: "%s%d.%0*d" % ("-" if v < 0 else "", abs(v) // k, n, abs(v) % k)
    return "[%s, %s]" % (f(lo), f(hi))


def check_witnesses():
    for kind, R, P, Pn in WITNESSES:
        old = [d2(P[i], P[j]) for i, j in ((0, 1), (0, 2), (1, 2))]
        new = [d2(Pn[i], Pn[j]) for i, j in ((0, 1), (0, 2), (1, 2))]
        need(all(a <= b for a, b in zip(old, new)) and old != new, "the move is an expansion")
        one, inv = (1, 1, 1), tuple(F(1, r) for r in R)
        a, b = boundary(P, R, one, kind), boundary(Pn, R, one, kind)
        wa, wb = boundary(P, R, inv, kind), boundary(Pn, R, inv, kind)
        print("%s, radii %s: squared distances %s -> %s" % (kind, R, old, new))
        print("   perimeter          %s -> %s" % (dec(a), dec(b)))
        print("   1/r-weighted       %s -> %s" % (dec(wa), dec(wb)))
        if kind == "union":
            need(b.hi < a.lo, "union perimeter strictly decreases")
            need(wb.lo > wa.hi, "control: the 1/r-weighted union perimeter increases")
        else:
            need(b.lo > a.hi, "intersection perimeter strictly increases")
            need(wb.hi < wa.lo, "control: the 1/r-weighted intersection perimeter decreases")
    # control: on congruent disks the same union move must not lose perimeter
    kind, _, P, Pn = WITNESSES[0]
    a, b = boundary(P, (5, 5, 5), (1, 1, 1), kind), boundary(Pn, (5, 5, 5), (1, 1, 1), kind)
    need(b.lo > a.hi, "control: congruent disks gain union perimeter")


def main():
    need(PI.lo < PI.hi and F(314159265358979, 10 ** 14) < PI.lo
         and PI.hi < F(314159265358980, 10 ** 14), "enclosure of pi")
    check_wall(random.Random(20270101), 2000)
    check_selection()
    check_witnesses()
    print("PASS: %d exact checks" % CHECKS)


if __name__ == "__main__":
    main()
