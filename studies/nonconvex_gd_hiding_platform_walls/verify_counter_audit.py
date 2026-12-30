#!/usr/bin/env python3
"""Exact checks for the counter-audit. Standard library, int/Fraction only, no removable tests.

Notation: n=d-1, B=n-1, p=1/(1+beta), base-S logarithms.  A chain is a list of incoming platforms
(x,a,l): block duration x, short semiaxis a, B long semiaxes l, volume a+B*l.  F(x)=g-p(1-x) is the
well width at depth S^x (bounded width once F=0)."""
import ast
import sys
from fractions import Fraction as Q
from pathlib import Path

HALF = Q(1, 2)
COUNT = [0]
KILLED = []


class Reject(Exception):
    pass


def need(ok, why):
    COUNT[0] += 1
    if not ok:
        raise Reject(why)


def mutant(name, why, fn, *a, **k):
    try:
        fn(*a, **k)
    except Reject as e:
        need(str(e) == why, "mutant %s died for %r, wanted %r" % (name, str(e), why))
        KILLED.append(name)
        return
    raise Reject("SURVIVED " + name)


def expo(g):
    return 1 / (1 - Q(g))


# ------------------------------------------------------------------ linear certificates
def certify(rows, weights, target):
    """sum weights*rows == target coefficientwise (rows are slack>=0; key 1 is the constant)."""
    need(len(rows) == len(weights), "certificate shape")
    tot = {}
    for r, w in zip(rows, weights):
        need(w >= 0, "negative multiplier")
        for k, c in r.items():
            tot[k] = tot.get(k, 0) + w * c
    need({k: v for k, v in tot.items() if v} == {k: v for k, v in target.items() if v}, "certificate identity")


def lin(*terms):
    out = {}
    for c, k in terms:
        out[k] = out.get(k, 0) + Q(c)
    return out


def wall_row(kind, i, n, p):
    B = n - 1
    F = [(1, "g")] if i == 1 else [(1, "g"), (-p, 1), (p, "x%d" % (i - 1))]
    if kind == "conn":
        return lin((1, "A%d" % i), (-1, "a%d" % i), *[(-n * c, k) for c, k in F])
    if kind == "fit":
        return lin((1, "a%d" % i), *[(-c, k) for c, k in F])
    if kind == "last":
        return lin((B, "x%d" % i), (-1, "A%d" % i))
    if kind == "stage":
        return lin((1, "A%d" % (i - 1)), (-1, "x%d" % (i - 1)), (-1, "A%d" % i))
    if kind == "lasta":
        return lin((1, "a%d" % (i - 1)), (B - 1, "x%d" % i), (-1, "A%d" % i))
    raise Reject("unknown row")


def two_step_wall(n, p, drop=None, bump=0):
    """g <= (n-1)/(n+1+1/p), i.e. alpha <= (d+1+beta)/(3+beta)."""
    p = Q(p)
    B = n - 1
    need((n + 1) * p >= B - 1, "two-step regime")
    w = Q(1)
    v = w * ((n + 1) * p + 1) / B            # x1 coefficient: B v - w - (n+1) p w = 0
    u = v - w                                # A1 coefficient  u + w - v = 0
    rows = [wall_row("conn", 1, n, p), wall_row("fit", 1, n, p), wall_row("last", 1, n, p),
            wall_row("conn", 2, n, p), wall_row("fit", 2, n, p), wall_row("stage", 2, n, p)]
    wt = [u, u, v, w, w, w]
    if drop is not None:
        wt[drop] = Q(0)
    s = (n + 1) * (u + w)
    wt = [z / s for z in wt]
    bound = Q(n - 1) / (n + 1 + 1 / p) + bump
    certify(rows, wt, {1: bound, "g": Q(-1)})
    beta = 1 / p - 1
    need(expo(bound) == (n + 2 + beta) / (3 + beta), "closed form")
    return bound


D6W = dict([(("conn", 1), 38), (("last", 1), 919), (("conn", 2), 1118), (("last", 2), 199),
            (("stage", 2), 881), (("lasta", 2), 38), (("conn", 3), 364), (("lasta", 3), 1118),
            (("conn", 4), 1040), (("stage", 4), 754), (("lasta", 4), 364), (("conn", 5), 338),
            (("fit", 5), 338), (("stage", 5), 78), (("lasta", 5), 1040), (("conn", 6), 780),
            (("fit", 6), 780), (("stage", 6), 780)])


def d6_wall(omit=None, target=Q(9659, 19508), flip=None):
    keys = list(D6W)
    wt = [Q(0) if k == omit else Q(-D6W[k] if k == flip else D6W[k], 19508) for k in keys]
    certify([wall_row(k, i, 5, HALF) for k, i in keys], wt, {1: target, "g": Q(-1)})
    return target


# ------------------------------------------------------------------ chains of platforms
def width(g, p, x):
    return g - p * (1 - x)


def chain(n, p, g, plats, straight=False, strict=True, margin=0, last_equal=False):
    """All sufficient rows.  strict=False checks the closed optimum."""
    B = n - 1

    def lt(u, v, why):
        need(u + margin < v if strict else u <= v, why)

    need(0 < g < p and HALF <= p < 1, "budget")
    prev = None
    for k, (x, a, l) in enumerate(plats):
        X = Q(1) if prev is None else prev[0]
        f = g if prev is None else width(g, p, X)
        h = width(g, p, x)
        A = a + B * l
        lt(x, Q(1) if prev is None else prev[2], "nesting")
        lt(a, l, "axis order")
        lt(l, x, "speed")
        lt(f, a, "fit")
        lt(n * f, B * l, "leg1")
        if last_equal:
            need(A == B * x, "endpoint volume")
        else:
            lt(A, B * x, "last")
        if prev is not None:
            y, a0, l0 = prev
            lt(a, a0, "short nesting")
            if straight:
                lt(x, a0, "straight speed")
            lt(n * f, a0 + (B - 1) * l, "leg2")
            lt(X + A, a0 + B * l0, "stage")
            lt(A, a0 + (B - 1) * x, "last-short")
        if last_equal:
            need(x == A, "endpoint wait")
        else:
            lt(x + n * h, A, "wait")
        lt(2 * l, X + h, "rounding")
        prev = (x, a, l)
    need(width(g, p, prev[0]) == 0, "terminal width")


def critical_half(use_last_short=False):
    """d=6, beta=1, g=1/2: a self-similar chain meets every wall row except last-short (all scaled by x_i)."""
    n, x, A, a, nx = 5, Q(1), Q(4), Q(2, 3), Q(3, 4)
    A1, a1, f = A * nx, a * nx, x / 2
    need(n * f == A1 - a1 and f == a1 and A == 4 * x and A1 == A - x, "critical equalities")
    need(A1 - (a + 3 * nx) == Q(1, 12) and nx > a, "critical defect")
    if use_last_short:
        need(A1 <= a + 3 * nx, "last-short")


def grid(q, G):
    return Q(round(q * G), G)


def build_levels(cur, nxt, eps, G, straight):
    """Finite level list (t, r1, r2) for one block.  cur=(x,a,l), nxt=(x',.,.)"""
    (x, a, l), D = cur, nxt[0]
    e2 = D - eps
    e1 = e2 if straight else min(a, D) - eps
    lam, kap = Q(1), (l - e2) / (x - D)
    need(0 < kap < 1, "level contraction")
    out = []
    while lam * (x - D) >= eps / 2:
        out.append(tuple(grid(z, G) for z in (D + lam * (x - D), e1 + lam * (a - e1), e2 + lam * (l - e2))))
        lam *= kap
        need(len(out) < 200, "level count")
    out.append((grid(D + lam * (x - D), G), grid(e1, G), grid(e2, G)))
    return out


def block(n, levels, nxt, f, h, straight, terminal=False):
    """Every per-level row of one block; f,h are widths at this and the next block depth."""
    B = n - 1
    D, a1, l1 = nxt
    V = a1 + B * l1
    for i, (t, r, s) in enumerate(levels):
        end = i + 1 == len(levels)
        need(t + V < r + B * s, "future stage")
        need(t + n * f < r + B * s, "future well")
        if not end:
            t1, r1, s1 = levels[i + 1]
            need(t > t1 > max(r, s), "speed/room")
            need(r > r1 and s > s1, "excursion")
            need(t1 + n * f < r1 + B * s1, "interior wait")
            need(t1 + n * f < s + r1 + (B - 1) * s1, "interior departure")
        else:
            need(t > D > max(r, s), "speed/room")
            need(terminal or (r > a1 and s > l1), "excursion")
            if terminal:
                continue
            need(D + V < r + B * s, "incoming platform")
            need(D + n * h < V, "exit wait")
            if straight:
                need(r == s, "straight parametrisation")
                need(D + n * f < r + B * l1, "straight departure")
            else:
                need(D + n * f < s + B * l1, "leg1 departure")
                need(D + n * f < r + s + (B - 1) * l1, "leg2 departure")
            need(f < a1 <= l1 < D, "well on plateau")
            need(2 * l1 - levels[0][0] < h, "rounding rate")


def realise(n, p, g, plats, G, straight=False, eps=None):
    """Turn a strict chain into explicit finite trees and test every level."""
    if eps is None:
        eps = Q(1, 8000 * n)
    B = n - 1
    counts = []
    x1, a1, l1 = plats[0]
    rho = grid((max(x1, (1 + a1 + B * l1) / n) + 1) / 2, G)
    cur = (Q(1), rho, rho)
    f = g
    for k, nx in enumerate(plats):
        h = width(g, p, nx[0])
        st = straight or k == 0
        lv = build_levels(cur, nx, eps, G, st)
        block(n, lv, nx, f, h, st)
        counts.append(len(lv))
        cur, f = nx, h
    need(f == 0, "terminal width")
    xs = grid(cur[1] / 2, G)
    lv = build_levels(cur, (xs, 0, 0), eps, G, False)
    block(n, lv, (xs, Q(0), Q(0)), Q(0), Q(0), False, terminal=True)
    # afterwards R=T^(13/20), D=T^(4/5) for ever
    need(n * Q(13, 20) > 1 and Q(13, 20) < Q(4, 5) < 1 and Q(13, 20) * xs < lv[-1][1], "terminal tree")
    counts.append(len(lv))
    return counts


def unpack(H, z):
    g = Q(z[0], H)
    return g, [tuple(Q(v, H) for v in z[i:i + 3]) for i in range(1, len(z), 3)]


WIT = {
    "d4": (3, False, 10000, [3300, 6655, 3336, 4968, 3400, 1664, 2459]),
    "d5": (4, False, 100000, [42700, 71370, 42904, 57001, 49817, 28589, 37915, 31876, 17812, 24775, 14600, 8841, 11585]),
    "d5-straight": (4, True, 100000, [42600, 73150, 48838, 56835, 48731, 29281, 38935, 29175, 17072, 23449, 14800, 7294, 12333]),
    "d6": (5, False, 990000, [490000, 754018, 565434, 612580, 565434, 401054, 465090, 426722, 292000, 347226, 320727,
           211738, 260531, 240465, 155682, 194284, 178890, 115551, 144120, 132531, 90282, 105636, 96671, 70826, 77287,
           70826, 53040, 57487, 53040, 38955, 43222, 38955, 21838, 33416, 23015, 17858, 18177, 10000, 6826, 8214]),
    "d6-straight": (5, True, 983000, [483000, 743249, 557589, 603801, 557386, 413514, 453956, 413311, 301872, 337792,
           301669, 215491, 247745, 215288, 149072, 177969, 148868, 99347, 123981, 99144, 66498, 82468, 66294, 49873,
           53775, 49670, 37405, 40268, 37202, 29558, 29761, 29355, 17203, 21588, 17000, 9494, 14576]),
}
OPT = {
    "d4": (3, False, 12, [4, 8, 4, 6, 4, 2, 3], Q(3, 2)),
    "d5": (4, False, 420, [180, 300, 180, 240, 210, 120, 160, 132, 75, 103, 60, 36, 48], Q(7, 4)),
    "d5-straight": (4, True, 246, [105, 180, 120, 140, 120, 72, 96, 72, 42, 58, 36, 18, 30], Q(82, 47)),
    "d6": (5, False, 719142912, [356069376, 547799040, 410849280, 445086720, 410849280, 291409920, 337996800, 310118400,
           212152320, 252403200, 233164800, 153861120, 189446400, 174873600, 113080320, 141350400, 130176000, 83934720,
           104918400, 96499200, 65502720, 76982400, 70476800, 51614080, 56329760, 51614080, 38710560, 41936440, 38710560,
           23779800, 32765610, 23779800, 15853200, 19816500, 12607488, 8387820, 10484775, 7004160, 2801664, 6303744],
           Q(19508, 9849)),
    "d6-straight": (5, True, 185515008, [91180544, 140277760, 105208320, 113975680, 105208320, 78023680, 85702400, 78023680,
           56958720, 63784000, 56958720, 40660480, 46793600, 40660480, 28129920, 33628000, 28129920, 18753280, 23441600,
           18753280, 12573120, 15610000, 12573120, 9429840, 10215660, 9429840, 7072380, 7661745, 7072380, 5511380, 5694535,
           4956160, 3153920, 3153920, 3153920, 901120, 2478080], Q(51762, 26321)),
}
FLOOR = {"d4": Q(100, 67), "d5": Q(1000, 573), "d5-straight": Q(500, 287), "d6": Q(99, 50), "d6-straight": Q(983, 500)}


HOLDER = [
    (3, Q(2, 3), 11, [4, 8, 4, 6, 5, 2, 3], 1250000, [450000, 907692, 455128, 677564, 575000, 226923, 335256]),
    (3, Q(3, 5), 34, [12, 24, 12, 18, 14, 6, 9], 144500000, [50490000, 101832787, 51058525, 76019262, 60350000,
     25458197, 37618770]),
    (4, Q(2, 3), 39, [18, 30, 18, 24, 21, 12, 16, 12, 6, 10], 845000000, [386100000, 648781250, 391381250,
     516560417, 450450000, 260568750, 342143750, 265850000, 128347917, 219546528]),
    (4, Q(3, 5), 4000, [1800, 3000, 1800, 2400, 2100, 1200, 1600, 1230, 660, 1000, 1000, 138, 615], 800000000,
     [356400000, 598800000, 361200000, 476800000, 415800000, 240480000, 315840000, 286645161, 130680000,
     212240000, 206000000, 53187097, 140922581]),
    (5, Q(2, 3), 3240, [1728, 2592, 1728, 2160, 2016, 1296, 1620, 1392, 912, 1140, 1140, 496, 771, 648, 328,
     528], 15625000, [8250000, 12473684, 8381579, 10345395, 9635965, 6280702, 7719298, 6826389, 4388889,
     5559850, 4388889, 2515838, 3727035, 3250000, 890838, 2128655]),
    (5, Q(3, 5), 53820, [28080, 42120, 28080, 35100, 32760, 21060, 26325, 24180, 16380, 19305, 17680, 10296,
     14781, 12180, 6396, 8310, 7020, 3096, 6090], 66125000, [34155000, 51633708, 34689944, 42827486, 39892079,
     25995169, 31959017, 29314663, 20793034, 23152795, 21098839, 13677493, 17469278, 13677493, 7674247,
     11625196, 9200000, 6036331, 6571275]),
]


def holder_theorem(n, p, H, z, G, y):
    """beta<1: closed optimum equals the two-step wall and strict realisable chains approach it."""
    g, ch = unpack(H, z)
    chain(n, p, g, ch, strict=False)
    need(g == two_step_wall(n, p), "optimum meets wall")
    g1, c1 = unpack(G, y)
    chain(n, p, g1, c1)
    need(g1 == Q(99, 100) * g and len(ch) == len(c1), "near optimum")
    realise(n, p, g1, c1, G * 10**8)
    beta = 1 / p - 1
    need(expo(g) == (n + 2 + beta) / (3 + beta) < 1 / (1 - p), "below descent rate")
    return "d%d beta=%s: %s" % (n + 1, beta, expo(g))


def new_theorem(tag):
    n, st, H, z = WIT[tag]
    g, ch = unpack(H, z)
    chain(n, HALF, g, ch, st)
    counts = realise(n, HALF, g, ch, H * 10**8, st)
    need(expo(g) == FLOOR[tag], "headline exponent")
    m, st2, H2, z2, top = OPT[tag]
    g2, ch2 = unpack(H2, z2)
    chain(m, HALF, g2, ch2, st2, strict=False)
    need(expo(g2) == top and m == n and st == st2 and len(ch) == len(ch2), "closed optimum")
    # a convex combination close to the optimum is strict and realisable
    lam = Q(1, 50)
    mix = [tuple((1 - lam) * u + lam * v for u, v in zip(r, s)) for r, s in zip(ch2, ch)]
    gm = (1 - lam) * g2 + lam * g
    chain(n, HALF, gm, mix, st)
    need(g < gm < g2, "monotone approach")
    print("%-12s strict alpha=%s levels=%s | supremum %s | mixture alpha>%s" %
          (tag, FLOOR[tag], "/".join(map(str, counts)), top, Q(int(expo(gm) * 10**6), 10**6)))


# ------------------------------------------------------------------ dimension three, one transition
def dim3(p, g=None, l=None, inner=None):
    p = Q(p)
    top = p / (1 + 3 * p)
    g = top - p / 1000 if g is None else g
    x = 1 - g / p
    l = 2 * g + (x - 3 * g) / 2 if l is None else l
    a = x - l
    chain(2, p, g, [(x, a, l)], last_equal=True)
    need(x + 2 * g < x + l, "straight departure")
    # root levels T=D Y -> R=D Y^(5/8), T'=D Y^(3/4); a+l=x makes price Y^(1-5/4)
    need(1 - 2 * Q(5, 8) < 0 and Q(5, 8) < Q(3, 4) < 1 and 2 * Q(5, 8) * Q(3, 4) > Q(3, 4), "upper levels")
    # first level inside D: displacement (a,l), next duration tau, then strict power slack
    e = min(a, (x - l)) / 8 if inner is None else inner
    tau = (l + x - 2 * e) / 2
    need(l < tau < x, "speed/room")
    lev = [(tau, a - e, l - e)]
    need(lev[0][0] < lev[0][1] + lev[0][2], "terminal slack")
    beta = 1 / p - 1
    need(expo(top) == (4 + beta) / (3 + beta) and expo(top) > (4 * p + 1) / (3 * p + 1), "d3 closed form")
    need(two_step_wall(2, p) == top, "d3 wall")
    return expo(g)


# ------------------------------------------------------------------ audit of Draft B
def params(n, ell):
    B = n - 1
    y = Q(n - 2, B)
    u = y if ell else Q(B, n)
    v = (B - u) / B
    T = B * v / n
    return y, u, v, T, T * y


def b_schedule(n, D, i, j, root, lam, rnd):
    B = n - 1
    if root:
        i = j = (1 + B * D) / n + lam
    lv = [(Q(1), i, j)]
    t = j + (1 - j) / 8
    while t - D >= lam * D / 2:
        s = D + (t - D) / B
        lv.append((t, s if rnd else D + (i - D) * (t - D) / 2, s))
        t = D + 3 * (t - D) / (2 * B)
        need(len(lv) < 100, "level count")
    e = D - lam * D / (4 * n)
    return lv + [(t, e, e)]


def b_two_depth(n, ell, p, e=Q(1, 10000), dg=0):
    y, u, v, T, b = params(n, ell)
    if ell:
        u -= e
    else:
        u = v = u - e / n
    x, a = p / (p + T - b), b - 4 * e
    g = T * x - 5 * e + dg
    D = y - 2 * e
    need(width(g, p, x) < a * x and Q(1, 6) < a < g < p, "profile branch")
    lv = b_schedule(n, x, u, v, True, e, not ell)
    block(n, lv, (x, x * u, x * v), g, a * x, True)
    lw = b_schedule(n, D, u, v, False, e, not ell)
    block(n, lw, (D, D * u, D * v), a, a * D, True)
    return g, len(lv), len(lw)


def b_extra(n, p, dg=0, dv=0):
    """Draft B (1): four block specifications."""
    p = Q(p)
    B = n - 1
    y, _, v, T, b = params(n, True)
    e = (p - b) / (16 * n * n)
    lam = e / 20
    x = p / (p + T - b)
    g = T * x + e / (4 * n) + dg
    F = b + e / (4 * n * x)
    a = b - (2 * n + 2) * e
    r, z, d0 = y - e, y - (2 * n + 1) * e, y - 2 * e
    u1, u2 = y - 9 * e / 10, y - 2 * n * e
    v1, v2 = (B - lam - u1) / B + dv, (B - lam - u2) / B
    need(b < p, "regime")
    if dg == 0:
        need(width(g, p, x) == x * F, "profile root")
    need(F - p * (1 - r) < a * r and Q(1, 6) < a < F < g < p, "profile branch")
    for own, D, nx, w, f in ((None, x, (u1, v1), g, x * F), ((u1, v1), r, (u2, v2), F, r * a),
                             ((u2, v2), z, (r, v), a, z * a), ((r, v), d0, (r, v), a, d0 * a)):
        lv = b_schedule(n, D, own and own[0], own and own[1], own is None, lam, False)
        block(n, lv, (D, D * nx[0], D * nx[1]), w, f, True)
    need(expo(g) == 1 / (1 - p * T / (p + T - b) - (p - b) / (64 * n**3)), "formula (1)")
    return expo(g)


def b_duals(n):
    B, h = n - 1, Q(1, n)
    c = B * h
    rows = [lin((1, "l"), (B, "v"), (-n, "g"), (-1, "t")), lin((1, "t"), (-1, "l")), lin((1, "m"), (-1, "v")),
            lin((n, "r"), (-n, "m"), (-1, 1)), lin((1, "o"), (-1, "r")), lin((n, "j"), (-n, "o"), (-1, "k")),
            lin((1, "k"), (-1, 1)), lin((1, 1), (-1, "j"))]
    certify(rows, [h, h, c, c * h, c, c * h, c * h, c], {1: c * (1 - 2 * h), "g": Q(-1)})
    y, _, _, T, b0 = params(n, False)
    for p in (HALF, Q(3, 5), Q(9, 10)):
        if p < b0:
            continue
        rows = [lin((B, "v"), (1, "l"), (-n, "g"), (-1, "t")), lin((1, "t"), (-1, "l")), lin((B, "t"), (-n, "v")),
                lin((B, "z"), (1, "k"), (-n, "f"), (-1, "j")), lin((1, "j"), (-1, "k")), lin((n, "v"), (-1, "t"), (-n, "z")),
                lin((1, "f"), (-1, "g"), (p, 1), (-p, "t"))]
        u = (p - b0) / (p + T - b0)
        e = 1 - u
        certify(rows, [u * h, u * h, c * h, e * h, e * h, e * c * h, e], {1: p * T / (p + T - b0), "g": Q(-1)})
    if n < 3:
        return
    # potential identity (8)
    y, _, _, _, b = params(n, True)
    m = 1 - y / B

    def phi(x, H, z, s):
        return lin((s * m * (B - 1), x), (-s * m, H), (s * y * B, z), (-s * y, H))
    left = {}
    for part in (lin((n * b, "x0"), (-n, "f")), phi("x1", "A2", "x2", 1), phi("x0", "A1", "x1", -1)):
        for k, q in part.items():
            left[k] = left.get(k, 0) + q
    certify([lin((1, "A1"), (-1, "a"), (-n, "f")), lin((1, "a"), (B - 1, "x2"), (-1, "A2")),
             lin((1, "A1"), (-1, "x1"), (-1, "A2"))], [Q(1), Q(1), y * y], left)
    need(n * b == B - 1 - y * y, "ellipsoid threshold")


def b_prefix(n, g):
    B = n - 1
    y, _, _, _, b = params(n, True)
    need(Q(n * n, B) * (HALF - b) * g <= 32 * n * (HALF - g) + 2 * B * B * y**32, "prefix")


def draft_a(n, g, cut, K=9, s=Q(1, 10000), mu=Q(1, 10000000)):
    """E1-E6 for Draft A's schedule; cut=1/2 is E6, cut=1/3 is E6'."""
    om = 1 - Q(2, n) - s
    xs, rh = [Q(1)], []
    for _ in range(K):
        rh.append(om + xs[-1] / n + mu)
        xs.append(rh[-1] + mu)
    t, nu = xs[-1], rh[0] * xs[-1]
    need(all(rh[m] < xs[m + 1] < xs[m] for m in range(K)) and nu <= om, "E1")
    need(all(xs[m] < n * (rh[m] - om) for m in range(K)), "E2")
    need(g < nu, "E3")
    need(t + g - rh[-1] + (n - 1) * (g - nu) < 0 and t + n * (g * t - nu) < 0, "E4")
    need(2 * g < om + t * g, "E5")
    need(g >= cut or om > g + (1 - t) * (cut - g), "E6")


def paper(n):
    k = 3 * n - 4
    b, eta = 1 - Q(3, k), Q(1, k**3)
    al = Q(n, 3)
    g, D = 1 - 1 / al, b + eta
    need(2 * g - b * D - g * D <= -Q(12, n * k * k) and D < 1, "paper Hessian")
    need(1 + n * (b * D - b) == -Q(3 * n - 16, k * k) + n * b * eta < -eta, "paper stage")
    need(D + (g - b) + (n - 1) * (g - b * D) <= -Q(3 * n - 1, k * k) < -eta, "paper connection")
    need(g * D - b * D <= b * D - b, "paper wait")
    need(al >= 2, "paper alpha")


# ------------------------------------------------------------------ analytic constants
def polynomial(order=6, speed=63, guard=24, eq=Q(1, 1000), slope_cap=Q(1, 32)):
    s = [0, 0, 0, 10, -15, 6]
    prod = [0] * 6
    for i, a in enumerate((1, -3, 3, -1)):
        for j, b in enumerate((1, 3, 6)):
            prod[i + j] += a * b
    need(prod == [1] + [-c for c in s[1:]], "quintic deficit")
    need(10 * 4**4 < 5**5, "quintic square bound")
    need(Q(1, order) < HALF, "cutoff flatness")
    need(1 + speed**2 <= 64**2 and 27 <= speed and 9 * 7 <= speed, "channel speed")
    need(5 * Q(22, 7) * eq < slope_cap and slope_cap < HALF, "front slope")
    # |dt Pi| / |grad_z Pi| <= 3*sqrt2*(33/32) and sqrt257*(33/32)
    need(18 * (1 + slope_cap)**2 < guard**2 and 257 * (1 + slope_cap)**2 < guard**2, "front ratio")
    need(Q(guard) * Q(4, 3) * Q(1, 256) < Q(1, 3), "front contradiction")
    need(2 - Q(5, 4) / Q(3, 4) == Q(1, 3), "rise bound")
    need(17 * 512**2 < 4096**2, "exterior slope")
    # U=A h(r), h=3r-3r^2+r^3: h'=3(1-r)^2, h-rh'=r^2(3-2r)
    h = [0, 3, -3, 1]
    need([i * h[i] for i in (1, 2, 3)] == [3, -6, 3] and [c * (1 - i) for i, c in enumerate(h)] == [0, 0, 3, -2], "cubic")


def l_connection(speed_legs=(27, 63), separated=True, order=(1, 2), shape=(2, 3, 4, 6)):
    """Exhaustive lattice test of the two-leg path in three transverse coordinates.
    Child exit offset (a,l,l) known up to those scales; parent draw (R1,R2,R2) fresh; fixed arrival."""
    need(max(speed_legs) <= 63, "channel speed")
    need(separated, "legs overlap")
    a, l, R1, R2 = shape
    first, second = order
    need(first == 1, "short axis must be left first")
    hits = {}
    total = 0
    T = 2 * (R1 + R2) + 2
    for v1 in range(a):
        for v2 in range(l):
            for u1 in range(R1, 2 * R1):
                for u2 in range(R2, 2 * R2):
                    L1, L2 = u1 - v1, u2 - v2
                    need(L1 + L2 < T, "room")
                    path = []
                    for t in range(T):
                        left = T - 1 - t                         # remaining longitudinal length
                        th2 = max(0, L2 - left)
                        th1 = max(0, L1 - max(0, left - L2))
                        need(th2 == 0 or th1 == L1, "legs overlap")
                        if th1 or th2:
                            path.append((t, v1 + th1, v2 + th2, Q(th2, L2)))
                    for v3 in range(l):
                        for u3 in range(0, R2, 2):
                            total += 1
                            for t, c1, c2, fr in path:
                                key = (t, c1, c2, int(v3 + fr * (u3 - v3)))
                                hits[key] = hits.get(key, 0) + 1
    peak = Q(max(hits.values()), total)
    model = max(Q(1, R2 * l * l), Q(1, R1 * R2 * l))
    need(peak <= 6 * model, "two-leg small ball")
    need(peak * total >= 1, "nonempty")
    return peak / model


def ragged(leak=False, bias=False, short_jump=False, test_ancestor=False, late_leg=False):
    """Dates and jumps on ragged trees: tests use only draws later than the pointer, misses only earlier ones."""
    need(not bias, "conditioning on reaching the pointer")
    seen = 0
    for spec in ([[0, 0], [0, [0, 0], 0]], [[0], [[0, 0], 0], 0], [0, [0, 0, 0]], [[[0, 0], 0], [0, 0]]):
        nodes, leaves = [], []

        def lay(s, start):
            me = {"a": start, "kids": [], "first": len(leaves)}
            nodes.append(me)
            now = start + 2
            if s == 0:
                leaves.append(start)
            else:
                for c in s:
                    kid = lay(c, now)
                    me["kids"].append(kid)
                    now = kid["b"] + 2
            me["b"], me["last"] = now, len(leaves) - 1
            return me
        lay(spec, 0)
        for j in nodes:
            K = j["kids"]
            starts = [c["a"] for c in K] + [j["b"]]             # date of draw u_{k+1}
            for i, c in enumerate(K):
                for m in range(c["first"], c["last"] + 1):
                    now = leaves[m]
                    need(j["a"] <= now and c["a"] <= now, "known entrances")
                    for k in range(i, len(K)):
                        seen += 1
                        fresh = [K[k]["b"], starts[k + 1]] + ([K[k]["a"]] if k > i else [])
                        if leak or late_leg:                    # e.g. leg order chosen from the next entrance
                            fresh.append(now)
                        need(min(fresh) > now, "freshness")
                        used = [j["a"]] + ([K[i]["a"]] if k == i else [])
                        need(max(used) <= now, "miss reply")
                        need(not test_ancestor, "known ancestor counted")
                        stop = (j["last"] if k > i else c["last"]) - (1 if short_jump else 0)
                        for tgt in range(m + 1, len(leaves)):
                            if leaves[tgt] < starts[k + 1]:
                                need(stop >= tgt, "jump covers target")
    return seen


def success(skip=Q(1, 8), scans=Q(1, 16), caps=2):
    need(caps * (skip + scans) < HALF, "success probability")


def manifold(d, beta, slope=2, south=-1):
    beta = Q(beta)
    E = (1 + beta) / beta
    N = E * d / (d + 1 + beta)
    need(N == E - N * (1 + beta) / d and N < E, "net balance")
    # exponents of the glued cap: M0/R^beta <= c L and curvature term
    for g in (Q(1, 5), Q(2, 5), Q(49, 99)):
        if g <= 1 / (1 + beta):
            need((1 + beta) * g - 1 + (1 - g - beta) == beta * (g - 1) < 0, "cap budget")
    need(slope * south == -2 and 2 * Q(22, 7) * 80 > 20 + 1, "south offset")
    need(Q(43, 50)**2 * 4 < 3 and Q(43, 50) * Q(99, 100) / 512 > Q(1, 650) > Q(1, 4096), "annulus")
    need((1 - Q(1, 6))**2 >= 1 - Q(1, 3) and 2 * Q(10, 57) + Q(10, 57)**2 < Q(2, 5), "metric comparison")


def source():
    for node in ast.walk(ast.parse(Path(__file__).read_text(encoding="utf8"))):
        need(not isinstance(node, ast.Assert), "bare assertion")
        if isinstance(node, ast.Constant):
            need(node.value is None or type(node.value) in (int, str, bool), "inexact literal")
        if isinstance(node, ast.Name):
            need(node.id not in ("fl" + "oat", "ev" + "al", "ex" + "ec"), "unsafe name")


def audit():
    source()
    for n in range(6, 81):
        paper(n)
    for n in range(2, 31):
        b_duals(n)
    draft_a(3, Q(1, 6), Q(1, 3))
    draft_a(3, Q(22, 100), Q(1, 3))
    draft_a(4, Q(37, 100), Q(1, 2))
    draft_a(5, Q(1187, 2487), Q(1, 2))
    print("Draft A rows, its 8-row dual, round dual, ellipsoid potential identity: exact")
    for n, want in ((3, Q(6000, 4003)), (4, None), (5, None)):
        for ell in (False, True):
            g, k, m = b_two_depth(n, ell, HALF)
            if ell and want:
                need(expo(g) == want, "table entry")
    need(b_extra(4, HALF) == Q(921600, 534503) > Q(50, 29), "table entry")
    need(b_extra(5, HALF) == Q(33920000, 17279947) > Q(53, 27), "table entry")
    for n in range(4, 13):
        b = params(n, True)[4]
        for p in (b + Q(1, 10**6), (1 + b) / 2, Q(999, 1000)):
            if p >= HALF:
                b_extra(n, p)
    print("Draft B schedules: 6000/4003, 921600/534503, 33920000/17279947 reproduced; formula (1) sampled n=4..12")
    table = {(4, Q(3, 5)): Q(52715520, 29488483), (4, Q(2, 3)): Q(2285568, 1253221),
             (5, Q(3, 5)): Q(39040000, 19071451), (5, Q(2, 3)): Q(382080000, 182391443),
             (6, Q(3, 5)): Q(12787200, 5529563), (6, Q(2, 3)): Q(15681600, 6609479),
             (7, Q(2, 3)): Q(1100848896, 414890213)}
    for (n, p), want in table.items():
        need(b_extra(n, p) == want, "Holder table entry")
    need(params(7, True)[4] > Q(3, 5) and params(6, False)[4] < Q(39, 70) < params(6, True)[4], "thresholds")
    b_prefix(4, HALF - Q(1, 4))
    polynomial()
    print("two-leg lattice small-ball ratios %s %s" % (l_connection(), l_connection(shape=(2, 4, 5, 8))))
    print("ragged-tree date/jump cases %d" % ragged())
    success()
    for d in range(2, 12):
        for beta in (1, Q(2, 3), Q(1, 2)):
            manifold(d, beta)


def frontier():
    for n in range(2, 41):
        for p in (HALF, Q(3, 5), Q(2, 3), Q(9, 10)):
            if (n + 1) * p >= n - 2:
                two_step_wall(n, p)
    need([expo(two_step_wall(n, HALF)) for n in (2, 3, 4, 5)] == [Q(5, 4), Q(3, 2), Q(7, 4), 2], "beta=1 walls")
    d6_wall()
    critical_half()
    print("walls at beta=1: d3 5/4, d4 3/2, d5 7/4, d6 %s" % expo(Q(9659, 19508)))
    for p in (HALF, Q(3, 5), Q(2, 3), Q(9, 10), Q(99, 100)):
        dim3(p)
    print("d3           strict alpha=%s | supremum 5/4" % dim3(HALF, Q(249, 1249)))
    for tag in WIT:
        new_theorem(tag)
    print("Holder suprema " + ", ".join(holder_theorem(*row) for row in HOLDER))
    need(FLOOR["d6"] > FLOOR["d6-straight"] > Q(33920000, 17279947), "beats Draft B d6")
    need(FLOOR["d5"] > FLOOR["d5-straight"] > Q(921600, 534503), "beats Draft B d5")
    need(Q(9659, 19508) < Q(2499, 5000), "sharper than Draft B prefix")


def broken(tag, pos, delta, **k):
    n, st, H, z = WIT[tag]
    z = list(z)
    z[pos] += delta
    g, ch = unpack(H, z)
    chain(n, HALF, g, ch, st, **k)


def mutants():
    for key in sorted(D6W):
        mutant("d6 wall omit %s%d" % key, "certificate identity", d6_wall, key)
    mutant("d6 wall negative price", "negative multiplier", d6_wall, None, Q(9659, 19508), ("conn", 1))
    mutant("d6 wall claims 2", "certificate identity", d6_wall, None, HALF)
    mutant("d6 wall too strong", "certificate identity", d6_wall, None, Q(99, 200))
    for i in range(6):
        mutant("two-step omit %d" % i, "certificate identity", two_step_wall, 4, HALF, i)
    mutant("two-step sharper", "certificate identity", two_step_wall, 4, HALF, None, -Q(1, 100))
    mutant("two-step wrong regime", "two-step regime", two_step_wall, 9, HALF)
    mutant("d6 self-similar alpha=2", "last-short", critical_half, True)
    mutant("d6 alpha=2", "budget", broken, "d6", 0, 5000)
    mutant("d6 short axis too thin", "fit", broken, "d6", 2, -80000)
    mutant("d6 long axis too thin", "leg1", broken, "d6", 6, -20000)
    mutant("d5 parent short axis ignored", "last-short", broken, "d5", 4, -2000)
    mutant("d5 stage overfull", "stage", broken, "d5", 5, 500)
    mutant("d5 exit wait", "wait", broken, "d5", 1, 10000)
    mutant("d4 volume over B*x", "last", broken, "d4", 1, -200)
    mutant("d6 coarse rounding", "rounding", broken, "d6", 0, -99000)
    mutant("d5 straight thin axis", "straight speed", broken, "d5-straight", 2, -500)
    mutant("d6 slow child", "speed", broken, "d6", 4, -110000)
    mutant("d6 nesting", "nesting", broken, "d6", 4, 50000)
    mutant("d6 terminal width", "terminal width", broken, "d6", 37, 10)
    mutant("L witness sold as straight", "straight speed", lambda: chain(5, HALF, *unpack(*WIT["d6"][2:]), straight=True))
    mutant("closed optimum sold as strict", "axis order", lambda: chain(3, HALF, Q(1, 3), [(Q(2, 3), HALF, HALF)]))
    mutant("optimum has no slack", "fit", lambda: chain(3, HALF, *unpack(12, OPT["d4"][3])))
    mutant("d3 above wall", "fit", lambda: dim3(HALF, Q(21, 100), Q(43, 100), Q(1, 10)))
    mutant("d3 thin axis", "fit", dim3, HALF, Q(199, 1000), Q(45, 100))
    mutant("d3 thin long axis", "leg1", dim3, HALF, Q(19, 100), Q(37, 100))
    n, p, H, z, G, y = HOLDER[0]
    mutant("Holder optimum sold as strict", "fit", lambda: chain(n, p, *unpack(H, z)))
    mutant("Draft B d6 inflated", "profile branch", b_extra, 5, HALF, Q(1, 100))
    mutant("Draft B d6 stage leak", "future stage", b_extra, 5, HALF, 0, Q(1, 100))
    mutant("Draft B two-depth inflated", "profile branch", b_two_depth, 5, True, HALF, Q(1, 10000), Q(8, 10000))
    mutant("Draft B prefix at 1/2", "prefix", b_prefix, 5, HALF)
    mutant("Draft A E6 at 6/5", "E6", draft_a, 3, Q(1, 6), HALF)
    mutant("Draft A above 9/7", "E4", draft_a, 3, Q(23, 100), Q(1, 3))
    mutant("paper at d=6", "paper stage", paper, 5)
    mutant("flat cutoff too rough", "cutoff flatness", polynomial, 2)
    mutant("fast channel", "channel speed", polynomial, 6, 64)
    mutant("weak guard", "front ratio", polynomial, 6, 63, 16)
    mutant("steep front", "front slope", polynomial, 6, 63, 24, Q(1, 100))
    mutant("L path too fast", "channel speed", l_connection, (81, 63))
    mutant("long axis first", "short axis must be left first", l_connection, (27, 63), True, (2, 1))
    mutant("merged legs", "legs overlap", l_connection, (27, 63), False)
    for key, why in (("leak", "freshness"), ("bias", "conditioning on reaching the pointer"),
                     ("short_jump", "jump covers target"), ("test_ancestor", "known ancestor counted"),
                     ("late_leg", "freshness")):
        mutant("tree " + key, why, ragged, **{key: True})
    mutant("two caps too likely", "success probability", success, Q(1, 4), Q(1, 8))
    mutant("equal poles", "south offset", manifold, 6, 1, 2, 1)
    print("mutations rejected: %d/%d" % (len(KILLED), len(KILLED)))
    need(len(KILLED) >= 30 and len(set(KILLED)) == len(KILLED), "mutation count")


def main():
    audit()
    frontier()
    mutants()
    print("PASS %d exact checks (algebra, finite schedules and finite models only)" % COUNT[0])
    return 0


if __name__ == "__main__":
    sys.exit(main())
