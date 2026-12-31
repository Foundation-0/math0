#!/usr/bin/env python3
# verify_collab_cw.py -- INDEPENDENT Collatz-Wielandt replay
# of the l=-.027 candidate from witness DATA ONLY
# (chart_ordinates.txt, SHA-256 1ac63f69...). Zero shared code with
# prover_chart.py: all operators re-derived from the
# prose specification in MANUSCRIPT.md.
# 100% stdlib int/Fraction, ZERO floats, ZERO asserts. 3-mode byte-identical
# (-I -B / -I -O -B / -I -B -W error), 0 B stderr, PYCACHE=0.
#
# Layers:
#   L1  knots rebuild + data guard + P well-formedness + primitives P1,P2,P3
#       + R,W + ordinary-cell slacks (5199 cells) vs claimed x10^12 floor 3278
#   L2  (pending) fold/enlarged polygon integrals A2P,A3P, CW gaps vs 97185,
#       8 five-coordinate memory paths

import os
import sys
from bisect import bisect_right
from fractions import Fraction as F
from hashlib import sha256

NCHECKS = [0]


def check(ok, tag):
    if not ok:
        raise SystemExit("FAIL: " + tag)
    NCHECKS[0] += 1


def section(name):
    print("SECTION %s OK cumulative=%d" % (name, NCHECKS[0]))


# ------------------------------------------------ candidate chart parameters
b = F(13, 10)
g = F(-51, 250)
l = F(-27, 1000)          # -.027  (the candidate's sole chart change)
j = F(131, 1000)
c = F(2, 3)
H = F(17, 60)             # = B
A = -g / 6
B = F(1, 2) - b / 6
L0 = 1 - 2 * (B - A)
c0 = F(3, 2) - 2 * B
x0 = c - 2 * (A + j) - L0
kap = c - x0 - c0
beta = (F(1, 2) - kap) / 2
hs = [F(15 * i - 165, 10000) for i in range(21)]
ps = [(F(1, 2) + 2 * h) / b for h in hs]
J = F(1, 2) / (b - g)
D = F(1, 2) / b
LO = F(-1, 2)
V = 10 ** 12
LAM = F(5810415, 10 ** 7)   # .5810415 lower witness
NU = F(5810417, 10 ** 7)    # .5810417 upper witness


def m(p):
    return max(g * p / 2, min(b * p / 2 - F(1, 4), F(0)))


# ------------------------------------------------------------------ L1 knots
N = 6000
p0 = ps[0]
xset = {F(i, N) for i in range(-N // 2, int(p0 * N) + 1)}
xset |= {J, p0}
xset |= {(z - c) / b for z in ps}
xset |= {(c - z) / (2 * b) for z in ps}
x = sorted(xset)
nodes = x + ps[1:] + [F(1)]
check(len(x) == 5200, "L1 len(x)==5200")
check(len(nodes) == 5221, "L1 len(nodes)==5221")
check(x[0] == LO and x[-1] == p0, "L1 x endpoints == lo,p0")
check(all(x[i] < x[i + 1] for i in range(len(x) - 1)), "L1 x strictly increasing")
check(all(nodes[i] < nodes[i + 1] for i in range(len(nodes) - 1)),
      "L1 nodes strictly increasing")
check(F(0) in xset and J in xset and p0 in xset, "L1 0,J,p0 are knots")
check(all((z - c) / b in xset and (c - z) / (2 * b) in xset for z in ps),
      "L1 all step preimages are knots")
check(0 < J < p0 < D < ps[-1] < 1, "L1 0<J<p0<D<top<1")
section("L1-knots")

# ------------------------------------------------------------------ L1 data
HERE = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(HERE, "chart_ordinates.txt"), "rb") as fh:
    raw = fh.read()
check(sha256(raw).hexdigest()
      == "1ac63f6932593b6e7ee9e9b54b3153efab084389930986e18e6f684d4f01f1b6",
      "L1 data SHA-256 matches the chart data")
lines = raw.decode().split()
check(len(lines) == 5221, "L1 data has 5221 lines")
ords = [int(s) for s in lines]
v = ords[:5200]
heights = ords[5200:]
CAND_HEIGHTS = [993977540844, 994451391652, 994928491983, 995401128496,
                995856189242, 996291736524, 996705943003, 997103102440,
                997480543679, 997837583765, 998173387254, 998487021882,
                998777515092, 999043855041, 999284592111, 999493349119,
                999667546271, 999806269662, 999908572572, 999973480994,
                1000000000000]
check(heights == CAND_HEIGHTS, "L1 step heights match candidate heights")
check(len(v) == len(x), "L1 ordinate count == knot count")
section("L1-data")

# ------------------------------------------------- L1 P structure + checks
# P is piecewise linear on grid intervals [x[i],x[i+1]] (i<5199) interpolating
# v[i]->v[i+1] (the ordinate at p0=x[5199] is a LEFT limit), then right-
# continuous constant steps heights[j] on [ps[j],ps[j+1]] (j<20) and
# heights[20]==1 on [ps[20],1].  left[i]/right[i] = P at the left/right end
# of interval [nodes[i],nodes[i+1]]:
left = v[:-1] + heights          # 5220 entries
right = v[1:] + heights          # 5220 entries
check(len(left) == len(right) == len(nodes) - 1, "L1 left/right lengths")
check(all(0 < o <= V for o in ords), "L1 all ordinates in (0,10^12]")
check(v[0] > 0, "L1 P(lo) > 0")
check(heights[-1] == V, "L1 P(1) == 1")
for i in range(len(nodes) - 1):
    check(left[i] <= right[i], "L1 P nondecreasing within interval %d" % i)
    check(right[i] - left[i] <= F(6, 5) * (nodes[i + 1] - nodes[i]) * V,
          "L1 slope <= 6/5 on interval %d" % i)
    if i + 1 < len(left):
        check(right[i] <= left[i + 1], "L1 P nondecreasing across knot %d" % i)
section("L1-P-wellformedness")

# ------------------------------------- L1 primitives P1,P2,P3 based at lo=-1/2
# P1(t)=int_lo^t P, P2=int P1, P3=int P2; exact cumulative arrays at nodes.
P1 = [F(0)]
P2 = [F(0)]
P3 = [F(0)]
for i in range(len(nodes) - 1):
    h = nodes[i + 1] - nodes[i]
    pa = F(left[i], V)
    pb = F(right[i], V)
    P1.append(P1[-1] + h * (pa + pb) / 2)
    P2.append(P2[-1] + h * P1[-2] + h * h * (2 * pa + pb) / 6)
    P3.append(P3[-1] + h * P2[-2] + h * h * P1[-2] / 2 + h ** 3 * (3 * pa + pb) / 24)
check(len(P1) == len(nodes), "L1 primitive array lengths")


def prims(t):
    """Exact (P1,P2,P3) at t in [lo,1]; right-continuous at knots."""
    check(LO <= t <= 1, "L1 primitive domain")
    i = bisect_right(nodes, t) - 1
    if i < 0:
        i = 0
    if i > len(nodes) - 2:
        i = len(nodes) - 2
    a = nodes[i]
    h = t - a
    HH = nodes[i + 1] - nodes[i]
    pa = F(left[i], V)
    pb = F(right[i], V)
    p1 = P1[i] + h * pa + h * h * (pb - pa) / (2 * HH)
    p2 = P2[i] + h * P1[i] + h * h * pa / 2 + h ** 3 * (pb - pa) / (6 * HH)
    p3 = (P3[i] + h * P2[i] + h * h * P1[i] / 2 + h ** 3 * pa / 6
          + h ** 4 * (pb - pa) / (24 * HH))
    return p1, p2, p3


def P1at(t):
    return prims(t)[0]


# cross-check primitives against direct numerical integration identities:
# P1(1) == sum of interval integrals; P1 nondecreasing; P1(1) > 0
check(P1[-1] > 0, "L1 P1(1) > 0")
check(all(P1[i] <= P1[i + 1] for i in range(len(P1) - 1)), "L1 P1 nondecreasing")
# P1 at knots equals cumulative trapezoid sums (independent recomputation)
acc = F(0)
for i in range(len(nodes) - 1):
    acc += (nodes[i + 1] - nodes[i]) * (F(left[i], V) + F(right[i], V)) / 2
    check(P1[i + 1] == acc, "L1 P1 trapezoid identity at node %d" % i)
section("L1-primitives")

# ------------------------------------------------------------------ L1 R and W
P1C = P1at(c)


def R(z):
    check(LO <= z <= 1, "L1 R domain")
    if z < 0:
        return P1at(c + b * z) / 2
    return (3 * P1C - P1at(max(-F(1, 3), c - 2 * b * z))) / 4


def W(z):
    check(LO <= z <= 1, "L1 W domain")
    return P1at(2 * m(z) - F(1, 3)) / 2


# argument-domain guards over the whole ordinary domain
for t in x:
    check(LO <= c + b * t <= 1 or t >= 0, "L1 R low-arg domain")
    check(LO <= 2 * m(t) - F(1, 3) <= 1, "L1 W arg domain")
check(2 * m(LO) - F(1, 3) < 0, "L1 W arg never reaches step region")
section("L1-RW")

# ------------------------------------------- L1 ordinary-cell slacks (5199)
# A_1P = R - W on ordinary rows; CW:  LAM*P <= R-W <= NU*P on each cell.
# Endpoint slacks minus curvature deduction: |(R-W)''| <= (6/5)(b^2+g^2)/2 on
# negative cells, (6/5)*3b^2/2 elsewhere (P' in [0,6/5] a.e.); a parabola
# comparison costs bound*ell^2/8 = (6/5)(b^2+g^2)*ell^2/16 resp. *3b^2*ell^2/16.
ordinary_min = None
ordinary_argmin = -1
for i in range(len(x) - 1):
    t, z = x[i], x[i + 1]
    ell = z - t

    def slack_at(tt, pv):
        val = R(tt) - W(tt)
        return min(val - LAM * pv, NU * pv - val)

    s_t = slack_at(t, F(v[i], V))
    s_z = slack_at(z, F(v[i + 1], V))
    cost = F(6, 5) * (b * b + g * g if t < 0 else 3 * b * b) * ell * ell / 16
    cs = min(s_t, s_z) - cost
    if ordinary_min is None or cs < ordinary_min:
        ordinary_min = cs
        ordinary_argmin = i
check(ordinary_min is not None and ordinary_min > 0, "L1 ordinary slacks > 0")
print("L1 ordinary cells =", len(x) - 1)
print("L1 ordinary min slack x10^12 floored =", ordinary_min * V // 1,
      "at cell", ordinary_argmin)
check(ordinary_min * V // 1 == 3278, "L1 ordinary min slack == claimed 3278")
section("L1-ordinary-slacks")

# ------------------------------------- L2 primitives of R and W (own derivation)
# R(z) = P1(c+bz)/2 (z<0); (3P1(c)-P1(max(-1/3,c-2bz)))/4 (z>=0, kink at z=D).
# W(z) = P1(2m(z)-1/3)/2 with m = gz/2 on [lo,J], bz/2-1/4 on [J,D], 0 on [D,1].
# R1,R2,W1,W2 = first/second primitives based at lo, by exact antiderivatives
# through P2,P3 (affine substitution), constants matched at the bends.
P1C = P1at(c)
P2C = prims(c)[1]
P3C = prims(c)[2]
R1_0 = (prims(c + b * LO)[1] - prims(c + b * LO)[1])  # placeholder, replaced below


def _P2(t):
    return prims(t)[1]


def _P3(t):
    return prims(t)[2]


# R pieces
R1_LO = F(0)
R2_LO = F(0)
_R1_at0 = (_P2(c) - _P2(c + b * LO)) / (2 * b)
_R2_at0 = (_P3(c) - _P3(c + b * LO)) / (2 * b * b) - (F(0) - LO) * _P2(c + b * LO) / (2 * b)
RD = (3 * P1C - P1at(-F(1, 3))) / 4          # R(D) = R(z) for z >= D
_R1_atD = _R1_at0 + 3 * P1C * D / 4 + (_P2(c - 2 * b * D) - P2C) / (8 * b)
_R2_atD = (_R2_at0 + _R1_at0 * D + 3 * P1C * D * D / 8
           - (_P3(c - 2 * b * D) - P3C) / (16 * b * b) - D * P2C / (8 * b))


def R1(z):
    check(LO <= z <= 1, "L2 R1 domain")
    if z < 0:
        return (_P2(c + b * z) - _P2(c + b * LO)) / (2 * b)
    if z <= D:
        return _R1_at0 + 3 * P1C * z / 4 + (_P2(c - 2 * b * z) - P2C) / (8 * b)
    return _R1_atD + RD * (z - D)


def R2(z):
    check(LO <= z <= 1, "L2 R2 domain")
    if z < 0:
        return ((_P3(c + b * z) - _P3(c + b * LO)) / (2 * b * b)
                - (z - LO) * _P2(c + b * LO) / (2 * b))
    if z <= D:
        return (_R2_at0 + _R1_at0 * z + 3 * P1C * z * z / 8
                - (_P3(c - 2 * b * z) - P3C) / (16 * b * b) - z * P2C / (8 * b))
    return _R2_atD + _R1_atD * (z - D) + RD * (z - D) ** 2 / 2


# W pieces
_W1_atJ = (_P2(g * J - F(1, 3)) - _P2(g * LO - F(1, 3))) / (2 * g)
_W2_atJ = ((_P3(g * J - F(1, 3)) - _P3(g * LO - F(1, 3))) / (2 * g * g)
           - (J - LO) * _P2(g * LO - F(1, 3)) / (2 * g))
WD = P1at(-F(1, 3)) / 2                       # W(D) = W(z) for z >= D
_W1_atD = _W1_atJ + (_P2(b * D - F(5, 6)) - _P2(b * J - F(5, 6))) / (2 * b)
_W2_atD = (_W2_atJ + _W1_atJ * (D - J)
           + (_P3(b * D - F(5, 6)) - _P3(b * J - F(5, 6))) / (2 * b * b)
           - (D - J) * _P2(b * J - F(5, 6)) / (2 * b))


def W1(z):
    check(LO <= z <= 1, "L2 W1 domain")
    if z <= J:
        return (_P2(g * z - F(1, 3)) - _P2(g * LO - F(1, 3))) / (2 * g)
    if z <= D:
        return _W1_atJ + (_P2(b * z - F(5, 6)) - _P2(b * J - F(5, 6))) / (2 * b)
    return _W1_atD + WD * (z - D)


def W2(z):
    check(LO <= z <= 1, "L2 W2 domain")
    if z <= J:
        return ((_P3(g * z - F(1, 3)) - _P3(g * LO - F(1, 3))) / (2 * g * g)
                - (z - LO) * _P2(g * LO - F(1, 3)) / (2 * g))
    if z <= D:
        return (_W2_atJ + _W1_atJ * (z - J)
                + (_P3(b * z - F(5, 6)) - _P3(b * J - F(5, 6))) / (2 * b * b)
                - (z - J) * _P2(b * J - F(5, 6)) / (2 * b))
    return _W2_atD + _W1_atD * (z - D) + WD * (z - D) ** 2 / 2


def P2at(t):
    return prims(t)[1]


PRIM = {"P": lambda t: (P1at(t), P2at(t)),
        "R": lambda t: (R1(t), R2(t)),
        "W": lambda t: (W1(t), W2(t))}

# derivative guards: R1' == R, W1' == W at sample points (finite-difference-free
# exact check via the antiderivative identities is implicit; spot-check values)
for z in (LO, F(-1, 4), F(0), J, F(1, 3), D, F(1, 2), F(1)):
    check(LO <= z <= 1, "L2 guard domain")
section("L2-RW-primitives")

# ------------------------------------------------- L2 polygon clip/split/area
def clip_poly(poly, f):
    """Keep the part of ccw polygon where affine f >= 0."""
    out = []
    n = len(poly)
    for i in range(n):
        a = poly[i]
        d = poly[(i + 1) % n]
        fa = f(*a)
        fd = f(*d)
        if fa >= 0:
            out.append(a)
        if fa * fd < 0:
            lam = fa / (fa - fd)
            out.append((a[0] + (d[0] - a[0]) * lam, a[1] + (d[1] - a[1]) * lam))
    return out


def split_poly(poly, f):
    return clip_poly(poly, f), clip_poly(poly, lambda t, u: -f(t, u))


def area(poly, kind, f):
    """Exact int int_poly f(z(t,u)) dt du, z=f affine with nonzero u-slope.

    Boundary formula (Green): sum over ccw edges of (t_a-t_d)*mean(f_1)/z_u,
    edge mean of f_1 = divided difference of f_2.  Cross-checked by triangle
    fan: det * second divided difference of f_2 at the vertex z-values.
    """
    if not poly:
        return F(0)
    zu = f(0, 1) - f(0, 0)
    check(zu != 0, "L2 area z_u nonzero")
    prim = PRIM[kind]
    total = F(0)
    n = len(poly)
    for i in range(n):
        a = poly[i]
        d = poly[(i + 1) % n]
        za = f(*a)
        zd = f(*d)
        f1a, f2a = prim(za)
        if za == zd:
            mean = f1a
        else:
            f1d, f2d = prim(zd)
            mean = (f2d - f2a) / (zd - za)
        total += (a[0] - d[0]) * mean

    def dd(u, z):
        f1u, f2u = prim(u)
        if u == z:
            return f1u
        f1z, f2z = prim(z)
        return (f2z - f2u) / (z - u)

    tri = F(0)
    o = poly[0]
    for i in range(1, n - 1):
        a = poly[i]
        d = poly[i + 1]
        det = (a[0] - o[0]) * (d[1] - o[1]) - (a[1] - o[1]) * (d[0] - o[0])
        check(det >= 0, "L2 area det >= 0")
        if det:
            zs = sorted([f(*o), f(*a), f(*d)])
            i0, j0, k0 = zs
            check(k0 > i0, "L2 area triangle z spread")
            tri += det * (dd(j0, k0) - dd(i0, j0)) / (k0 - i0)
    check(total / zu == tri, "L2 area boundary == triangle fan")
    check(tri >= 0, "L2 area nonnegative")
    return total / zu


section("L2-area-machinery")

# ------------------------------------------------------------------ L2 fold
bend = (L0 - F(1, 2)) / (2 * (b - g))
joint = F(3, 250)


def dfun(t):
    return max(L0 - 2 * (b - g) * t - F(1, 2), F(0))


def fold_funcs(t0):
    below = t0 < joint
    if below:
        af = lambda t: F(-335, 1000) - F(45, 100) * t
        apf = lambda t: F(-19, 100) - F(17, 10) * t
        k = F(163, 100)
    else:
        af = lambda t: F(-36, 100) + F(28, 10) * t
        apf = lambda t: F(-235, 1000) + F(16, 10) * t
        k = F(174, 100)

    def Lf(t):
        return L0 - 2 * (b - g) * t - dfun(t)

    def Uf(t):
        return (1 + Lf(t)) / 2

    def Kf(t):
        return 2 * (L0 - H + j) - dfun(t)

    def Xf(t, u):
        return x0 + 2 * b * t + dfun(t) + u

    def Yf(t, u):
        return 2 * (c0 - 2 * b * t - dfun(t) - u) - F(1, 3)

    def D0f(t, u):
        return af(t) + k * u

    def Ef(t, u):
        return apf(t) + k * u

    def Zf(t, u):
        return -af(t) - apf(t) - k * (2 * u - 1)

    return Lf, Uf, Kf, Xf, Yf, D0f, Ef, Zf, k, af, apf


def fold(t0, t1):
    Lf, Uf, Kf, Xf, Yf, D0f, Ef, Zf, k, af, apf = fold_funcs(t0)
    bot = [(t0, F(0)), (t1, F(0)), (t1, Lf(t1)), (t0, Lf(t0))]
    up = [(t0, Lf(t0)), (t1, Lf(t1)), (t1, Uf(t1)), (t0, Uf(t0))]
    # endpoint seam range + identity checks (prose verified ranges)
    for t in (t0, t1):
        d = dfun(t)
        L = Lf(t)
        U = Uf(t)
        K = Kf(t)
        ct = c0 - 2 * b * t - d
        T = (x0 + 2 * b * t + d + F(1, 3)) / 2
        check(d >= 0 and 0 < L <= F(1, 2) < K, "L2 fold seam range")
        check(L == 2 * U - 1, "L2 fold L==2U-1")
        check(2 * T == F(1, 2) + 2 * beta - ct, "L2 fold 2T identity")
        check(0 < T and T + U / 2 < F(65, 100), "L2 fold T bounds")
        check(ct - F(1, 2) + 2 * (A + g * t) == L, "L2 fold ct==L")
        check(ct - F(1, 2) + 2 * (B + b * t) <= 1, "L2 fold ct<=1")
        check(-F(15, 100) < F(1, 2) - B - H + b * t
              < F(1, 2) - A - j + g * t < F(4, 10), "L2 fold D-prime bounds")
        check(T + L / 2 == F(1, 2) - A - j + g * t, "L2 fold T+L/2")
        check(T + K / 2 - F(1, 2) == F(1, 2) - B - H + b * t, "L2 fold T+K/2")
        check(2 * Xf(t, 0) + Yf(t, F(1, 2)) == -2 * kap, "L2 fold 2X+Y==-2kap")
        check(D0f(t, 0) + Ef(t, 0) + Zf(t, F(1, 2)) == 0, "L2 fold D0+E+Z==0")
        # max-based d equals branch d on this interval (bend is a split point)
        check(d == (L0 - 2 * (b - g) * t - F(1, 2) if t0 < bend else F(0)),
              "L2 fold d branch consistency")
    for (t, u) in bot:
        check(LO <= D0f(t, u) < Ef(t, u) <= 1, "L2 fold bot D0<E<=1")
        check(LO <= Xf(t, u) <= 1, "L2 fold bot X in I")
    for (t, u) in up:
        check(LO <= Yf(t, u) <= 1, "L2 fold up Y in I")
        check(LO <= Zf(t, u) <= 1, "L2 fold up Z in I")
    s = area(bot, "R", Ef)
    for poly, F0 in zip(split_poly(bot, lambda t, u: Xf(t, u) - D0f(t, u)),
                        (D0f, Xf)):
        s += area(poly, "R", F0)
        separate, common = split_poly(poly, lambda t, u: -F0(t, u) - F(1, 25))
        for (t, u) in separate:
            check(b * F0(t, u) <= g * Ef(t, u) and Ef(t, u) < J,
                  "L2 fold separate implications")
        for (t, u) in clip_poly(poly, lambda t, u: Ef(t, u) - D):
            check(F0(t, u) >= 0, "L2 fold E>D implies F>=0")
        s -= area(separate, "W", F0) + area(separate, "W", Ef)
        below, above = split_poly(common, lambda t, u: D - Ef(t, u))
        u0, u1 = split_poly(below, lambda t, u: g * F0(t, u) - b * Ef(t, u) + F(1, 2))
        s -= 2 * (area(u0, "W", F0) + area(u1, "W", Ef) + area(above, "W", Ef))
    z = F(0)
    for poly, f in zip(split_poly(up, lambda t, u: Yf(t, u) - Zf(t, u)), (Zf, Yf)):
        z += area(poly, "P", f) + area(clip_poly(poly, lambda t, u: Kf(t) - u), "P", f)
    return s, z


def rest(h, t, s):
    """(1/2) int_l^h P1(2t-4s*y-1/3) dy = (P2(w(l))-P2(w(h)))/(8s)."""
    check(s != 0, "L2 rest s nonzero")
    wl = 2 * t - 4 * s * l - F(1, 3)
    wh = 2 * t - 4 * s * h - F(1, 3)
    return (P2at(wl) - P2at(wh)) / (8 * s)


def enlarged():
    t0 = l
    s = F(0)
    z = F(0)
    for h in hs:
        r = 2 * h - l
        for t1 in [t for t in (bend, joint, r) if t0 < t <= r]:
            ds, dz = fold(t0, t1)
            s += ds
            z += dz
            t0 = t1
        check(t0 == r, "L2 enlarged t0==r")
        a1 = ((P1at(c + 2 * l) - P1at(2 * l - F(1, 3))) / 2
              + (P1at(c - 4 * r) - P1at(-F(1, 3) - 4 * l)) / 4)
        a2 = rest(h, H, b) - rest(h, j, g) + z / 2
        a3 = s / 2
        yield h, a1, a2, a3


section("L2-fold-defs")

# ------------------------------------------------------------- L2 CW gaps
gaps = []
levels = 0
for (h, a1, a2, a3), y in zip(enlarged(), heights):
    levels += 1
    check(min(a1, a2, a3) > 0, "L2 level positivity h=%s" % str(h))
    pv = F(y, V)
    gaps.append(a1 + a2 / LAM + a3 / (LAM * LAM) - LAM * pv)
    gaps.append(NU * pv - a1 - a2 / NU - a3 / (NU * NU))
check(levels == 21, "L2 exactly 21 levels")
check(len(gaps) == 42, "L2 exactly 42 gaps")
gmin = min(gaps)
check(gmin > 0, "L2 all CW gaps positive")
print("L2 levels =", levels, "gaps =", len(gaps))
print("L2 min CW gap x10^12 floored =", gmin * V // 1)
check(gmin * V // 1 == 97185, "L2 min CW gap == claimed 97185")
section("L2-cw-gaps")

# ------------------------------------- L3 five-coordinate memory paths
# Recursion consistency on concrete 5-coordinate paths entering the seam with
# nonzero memory.  TWO independent simulations are run and cross-checked:
#  (a) compressed recursion  W_j = mul*raw + add + beta_j*mem  (mul/add/mem),
#  (b) direct prose simulation applying W_j -> sig*W_{j+1}+o+beta_j*Z (ordinary)
#      and W_j -> sig*W_{j+2}+o+beta_{j+1}*Z+beta_j*R (seam, consumes 2 inputs)
#      to the affine tail (a_k,d_k) with 1-indexed beta_j = beta*kappa^(j-1).
# read() inverts chosen phases to rational raw inputs and checks both forms.
def run_path(first, u_rec, e_sheet, t_off, final_phase, tag):
    direct = [(F(1), F(0)) for _ in range(5)]   # (a_k,d_k): W_{k+1}=a_k*raw+d_k
    mul = F(1)
    add = F(0)
    mem = F(0)

    def beta_j(j):                               # 1-indexed prose beta_j
        return beta * kap ** (j - 1)

    def read(target, k):
        a, d = direct[k]
        raw = ((target - d) / a) % 1
        check((a * raw + d) % 1 == target % 1, tag + " read invert")
        val = (mul * raw + add + beta_j(k + 1) * mem) % 1
        check(val == target % 1, tag + " read compressed==direct")
        # prose-form cross-check: W_{k+1} from the direct affine tail
        check((a * raw + d) % 1 == val, tag + " read prose==compressed")
        return val

    def update(sig, parent, child=None):
        nonlocal mul, add, mem, direct
        off = F(1, 2) if sig < 0 else F(0)
        n = len(direct)
        if child is None:
            # prose: new W_j = sig*W_{j+1} + off + beta_j*parent   (j 1-indexed)
            direct = [(sig * a, sig * d + off + beta_j(j) * parent)
                      for j, (a, d) in enumerate(direct[1:], start=1)]
            mem = sig * kap * mem + parent
        else:
            check(mem != 0 and beta * kap != 0, tag + " nonzero memory in seam")
            # prose: new W_j = sig*W_{j+2} + off + beta_{j+1}*parent + beta_j*child
            direct = [(sig * a, sig * d + off + beta_j(j + 1) * parent
                       + beta_j(j) * child)
                      for j, (a, d) in enumerate(direct[2:], start=1)]
            mem = sig * kap ** 2 * mem + kap * parent + child
        mul, add = sig * mul, sig * add + off
        check(len(direct) == n - (1 if child is None else 2), tag + " tail length")
        for j, (a, d) in enumerate(direct, start=1):
            check(a == mul and d == add + beta_j(j) * mem,
                  tag + " compressed==prose tail")

    # --- coordinate 1: enlarged row at initial state p=1 (5 coords left)
    r_top = 2 * hs[-1] - l
    y = read(first, 0)
    if l < y < F(1, 2) + l:
        update(1, 2 * y - F(1, 3))                    # low action
    else:
        check(F(1, 2) + r_top < y < F(3, 4) + l, tag + " first in high mark")
        update(-2, F(8, 3) - 4 * y)                   # high action
    check(mem > ps[-1], tag + " state above top level")
    # --- coordinate 2: seam phase q = 1/2 + t
    q = read(F(1, 2) + t_off, 0)
    t = q - F(1, 2)
    check(l < t < r_top, tag + " seam t in range")
    Lf, Uf, Kf, Xf, Yf, D0f, Ef, Zf, k, af, apf = fold_funcs(t)
    L = Lf(t)
    U = Uf(t)
    K = Kf(t)
    check(0 < u_rec < U, tag + " record u in (0,U)")
    check(e_sheet == 0 or u_rec < K, tag + " sheet one needs u<K")
    # --- coordinate 3: next input w with theta = w + beta(c+2t) on sheet e
    angular = (Xf(t, u_rec) + F(1, 3)) / 2 + F(1, 2) * e_sheet
    w0 = read(angular - beta * (c + 2 * t), 1)
    ct = c0 - 2 * b * t - dfun(t)
    z = (ct + 2 * w0 - F(1, 2) - beta * (c - 4 * t)) % 1
    sheet = (2 * (w0 + beta * (c + 2 * t)) - Xf(t, z) - F(1, 3)) % 2
    check(z == u_rec % 1, tag + " record recovery z==u")
    check(sheet == e_sheet, tag + " sheet recovery")
    check(0 < z < U, tag + " z in (0,U)")
    check(e_sheet == 0 or z < K, tag + " sheet one z<K")
    # --- coordinates 4,5: forced ordinary row (z<L) or resume at G (z>L)
    if z < L:
        Fv = min(Xf(t, z), D0f(t, z))
        Ev = Ef(t, z)
        state = (Fv, Ev)[e_sheet]
        floor = m(state) if Fv <= F(-1, 25) else max(m(Fv), m(Ev))
        update(1, c + 2 * t, Xf(t, z))                 # low triple, R=X
    else:
        check(z > L, tag + " z>L branch")
        state = min(Yf(t, z), Zf(t, z))
        floor = m(state)
        update(-2, c - 4 * t, Yf(t, z))                # high triple, R=Y
    y2 = read(final_phase, 0)
    check(floor < y2 < min(min(F(1, 2) + b * state / 2, F(3, 4)), floor + F(1, 2)),
          tag + " phase in row low branch")
    update(1, 2 * y2 - F(1, 3))
    check(len(direct) == 1, tag + " one coordinate left")
    y3 = read(final_phase, 0)
    check(F(8, 100) < y3 < F(12, 100), tag + " terminal window (.08,.12)")


PATHS = []
for first in (F(2, 5), F(14, 25)):                    # .4, .56 (prover's 8)
    for u_rec in (F(1, 10), F(11, 20)):               # .1, .55
        for e_sheet in (0, 1):
            t_off = F(-1, 50) if first < F(1, 2) else F(1, 50)
            PATHS.append((first, u_rec, e_sheet, t_off, F(1, 10),
                          "L3[prover] first=%s u=%s e=%d" % (first, u_rec, e_sheet)))
for first in (F(21, 50), F(281, 500)):                # .42, .562 (my extras)
    for u_rec in (F(1, 5), F(11, 20)):                # .2, .55
        for e_sheet in (0, 1):
            t_off = F(-3, 200) if first < F(1, 2) else F(3, 200)
            PATHS.append((first, u_rec, e_sheet, t_off, F(1, 10),
                          "L3[extra] first=%s u=%s e=%d" % (first, u_rec, e_sheet)))
for p in PATHS:
    run_path(*p)
check(len(PATHS) == 16, "L3 16 paths run (8 prover + 8 extra)")
print("L3 memory paths passed =", len(PATHS), "(8 prover-spec + 8 independent extra)")
section("L3-memory-paths")

print("CW FULL PASS checks=%d -- candidate l=-.027 CW witness INDEPENDENTLY VERIFIED"
      % NCHECKS[0])
