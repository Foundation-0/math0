"""Exact finite-dimensional witnesses for the bare operators of Families 388-391.

Everything is int / Fraction arithmetic (Gaussian rationals are pairs of Fractions).
No floats, no assert statements, no third-party modules, no files written.

SCOPE.  These are source examples and independently derived finite models.
They do not verify any PDE, N-body or arithmetic theorem of the release.
A CONTROL tests a failed implication, boundary or removed hypothesis.

  A  retracing with loss (388) against retracing without loss (391 null)
  B  feedback-stabilised cascade (388-IV, 388-V, 390-IV, 390-V)
  C  measured reversible transport, flux exponents, decoding (391)
  D  lattice modifications, section counts, trace rigidity (389)
  E  similitude test: positive forms and transpose duality
  GR formation and concealment (390-VI)
  F  reversible control (integer model)
"""

import sys
from fractions import Fraction as Q
from itertools import permutations, product
from math import gcd


class CheckFailed(Exception):
    pass


COUNT = {"total": 0, "control": 0}


def check(label, ok, control=False):
    if ok is not True:
        raise CheckFailed(label)
    COUNT["total"] += 1
    if control:
        COUNT["control"] += 1
    print(("  CONTROL ok  " if control else "  ok          ") + label)


def head(text):
    print("\n" + text)


# ---------------------------------------------------------------- linear algebra

def mat(rows):
    return [[Q(x) for x in r] for r in rows]


def eye(n):
    return [[Q(int(i == j)) for j in range(n)] for i in range(n)]


def mul(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), Q(0))
             for j in range(len(b[0]))] for i in range(len(a))]


def chain(*ms):
    out = ms[0]
    for m in ms[1:]:
        out = mul(out, m)
    return out


def tr(a):
    return [list(r) for r in zip(*a)]


def add(a, b, s=1):
    return [[x + s * y for x, y in zip(r, t)] for r, t in zip(a, b)]


def scale(c, a):
    return [[c * x for x in r] for r in a]


def app(a, v):
    return [sum((x * y for x, y in zip(r, v)), Q(0)) for r in a]


def nsq(v):
    return sum((x * x for x in v), Q(0))


def inv(a):
    n = len(a)
    m = [r + e for r, e in zip(mat(a), eye(n))]
    for c in range(n):
        p = next((r for r in range(c, n) if m[r][c] != 0), None)
        if p is None:
            raise ZeroDivisionError("singular matrix")
        m[c], m[p] = m[p], m[c]
        d = m[c][c]
        m[c] = [x / d for x in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return [r[n:] for r in m]


def charpoly(a):
    """Coefficients of det(xI - a), leading first (Faddeev-LeVerrier)."""
    n = len(a)
    c, m = [Q(1)], eye(n)
    for k in range(1, n + 1):
        am = mul(a, m)
        c.append(-sum((am[i][i] for i in range(n)), Q(0)) / k)
        m = add(am, scale(c[-1], eye(n)))
    return c


def det(a):
    return charpoly(a)[-1] * (-1) ** len(a)


def dot(u, v):
    return sum((x * y for x, y in zip(u, v)), Q(0))


# ---------------------------------------------------------------- A. retracing

def gain_exceeds_one(r):
    """2x2 test: largest singular value > 1, for |det r| <= 1."""
    d = det(r)
    if d * d > 1:
        raise ValueError("test needs |det| <= 1")
    return det(add(eye(2), mul(tr(r), r), -1)) < 0


def symplectic_j(n):
    j = [[Q(0)] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        j[i][n + i], j[n + i][i] = Q(1), Q(-1)
    return j


def shear_q(s):
    """Block [[1,S],[0,1]] with S symmetric 2x2."""
    m = eye(4)
    for i in range(2):
        for k in range(2):
            m[i][2 + k] = Q(s[i][k])
    return m


def section_a():
    head("A. RETRACING: loss leaves a defect, lossless retracing leaves none")

    u, d = mat([[1, 3], [0, 1]]), mat([["3/5", 0], [0, "1/5"]])
    r = chain(inv(u), d, u)
    check("A1 U^-1 D U = [[3/5, 6/5],[0, 1/5]]", r == mat([["3/5", "6/5"], [0, "1/5"]]))
    v = [Q(1), Q(2)]
    check("A1 amplification: |Rv|^2 / |v|^2 = 229/125 > 1 at v = (1,2)",
          nsq(app(r, v)) / nsq(v) == Q(229, 125))
    check("A1 D itself is a strict contraction and det R = det D = 3/25 < 1",
          max(d[0][0], d[1][1]) < 1 and det(r) == det(d) == Q(3, 25))
    check("A1 gain test det(I - R^T R) < 0", gain_exceeds_one(r))
    check("A1 defect identity R - I = U^-1 (D - I) U",
          add(r, eye(2), -1) == chain(inv(u), add(d, eye(2), -1), u))
    weak = mat([[1, 1], [0, 1]])
    check("A2 weak shear s=1 with the same D: no gain although [D,U] != 0",
          mul(d, weak) != mul(weak, d) and mul(d, mul(weak, tr(weak))) != chain(weak, tr(weak), d)
          and not gain_exceeds_one(chain(inv(weak), d, weak)), True)
    rot = mat([["3/5", "4/5"], ["-4/5", "3/5"]])
    check("A2 rotation: no gain", not gain_exceeds_one(chain(inv(rot), d, rot)), True)
    sc = scale(Q(1, 2), eye(2))
    check("A2 scalar damping commutes: R = D", chain(inv(u), sc, u) == sc, True)
    check("A2 D = I: exact cancellation R = I", chain(inv(u), eye(2), u) == eye(2), True)
    edge = mat([[1, "24/7"], [0, 1]])
    unit_edge = chain(inv(edge), mat([["3/5", 0], [0, "5/13"]]), edge)
    check("A2 shear 24/7 with unequal strict damping: norm exactly one",
          det(add(eye(2), mul(tr(unit_edge), unit_edge), -1)) == 0
          and not gain_exceeds_one(unit_edge) and det(unit_edge) == Q(3, 13), True)

    # Signed-area analogue of 388-I/main.tex:155-190: seed s, fast oscillation w, mean impulse z.
    # N s = K w,  N w = alpha z,  N z = 0.  Then N^2 s = K alpha z (area term).
    def n_exp(k, al, sgn):
        n = mat([[0, 0, 0], [k, 0, 0], [0, al, 0]])
        return add(add(eye(3), scale(Q(sgn), n)), scale(Q(1, 2), mul(n, n)))

    for k, al in ((Q(7), Q(3)), (Q(1000), Q(1, 250))):
        out, back = n_exp(k, al, 1), n_exp(k, al, -1)
        s = [Q(1), Q(0), Q(0)]
        check(f"A3 K={k}, alpha={al}: maps are inverse, both signs give impulse +K*alpha/2",
              mul(back, out) == eye(3) and app(out, s)[2] == app(back, s)[2] == k * al / 2)
        good = True
        for dl in (Q(0), Q(1, 4), Q(1, 2), Q(1)):
            pause = mat([[1, 0, 0], [0, dl, 0], [0, 0, 1]])
            good = good and app(chain(back, pause, out), s) == [
                Q(1), -(1 - dl) * k, (1 - dl) * k * al]
        check("A3 after a pause keeping fraction delta of w: impulse = (1-delta)*K*alpha", good)
        check("A3 delta = 1 (no loss): the entire gain cancels",
              app(chain(back, eye(3), out), s) == s, True)

    j = symplectic_j(2)
    a1 = shear_q([[2, "1/3"], ["1/3", 5]])
    a2 = tr(shear_q([["1/2", 1], [1, -3]]))
    words = [a1, a2, mul(a1, a2), chain(a2, a1, j, a1), chain(j, a1, a1, a2, j)]
    check("A4 five words in Sp(4,Q): S^T J S = J and det S = 1",
          all(chain(tr(w), j, w) == j and det(w) == 1 for w in words))
    check("A4 lossless retracing S^-1 I S = I on every word",
          all(chain(inv(w), eye(4), w) == eye(4) for w in words))
    check("A4 characteristic polynomials are palindromic (roots pair as l, 1/l)",
          all(charpoly(w) == charpoly(w)[::-1] for w in words))
    e = [Q(0), Q(0), Q(1), Q(0)]
    check("A5 warning: a single symplectic pass can also have norm > 1 (det still 1)",
          nsq(app(a1, e)) > nsq(e) and det(a1) == 1, True)
    # A6-A7: Euclidean tests derived in the companion report.
    # Compare polynomial coefficients, with coordinate projections as limits.
    populations = [0, 0, 0, 0]
    identities = corners = True
    one, x, y = {(0, 0): 1}, {(1, 0): 1}, {(0, 1): 1}
    x2, y2 = poly_mul(x, x), poly_mul(y, y)
    diff = poly_add(x, y, -1)
    base = poly_mul(poly_add(one, poly_mul(x2, x2), -1),
                    poly_add(one, poly_mul(y2, y2), -1))
    for a, b, c, d0 in product(range(-2, 3), repeat=4):
        delta = a * d0 - b * c
        if delta == 0:
            continue
        frame = mat([[a, b], [c, d0]])
        first = chain(inv(frame), mat([[1, 0], [0, 0]]), frame)
        second = add(eye(2), first, -1)
        g = Q(b * c, delta)
        left = Q(a ** 2 * (c ** 2 + d0 ** 2), delta ** 2)
        right = Q(d0 ** 2 * (a ** 2 + b ** 2), delta ** 2)
        laws = (a * c + b * d0 == 0, max(left, right) <= 1, -2 <= g <= 0)
        for i, holds in enumerate((True,) + laws):
            populations[i] += int(holds)
        # Rank-one squared norm equals squared Frobenius norm.
        observed = (nsq(first[0] + first[1]) <= 1 and nsq(second[0] + second[1]) <= 1,
                    max(nsq(tr(first)[0]), nsq(tr(second)[1])) <= 1,
                    max(abs(first[0][0]), abs(second[1][1])) <= 1)
        corners &= (observed == laws and nsq(tr(first)[0]) == left
                    and nsq(tr(second)[1]) == right and (1 + g) ** 2 <= min(left, right))
        # M = (r P + t(I-P)) diag(r,t)
        entries = [poly_mul({(1, 0): first[i][j0], (0, 1): second[i][j0]}, (x, y)[j0])
                   for i, j0 in product(range(2), repeat=2)]
        aa, ab, ba, bb = entries
        dm = poly_add(poly_mul(aa, bb), poly_mul(ab, ba), -1)
        gram = poly_add(one, poly_mul(dm, dm))
        for entry in entries:
            gram = poly_add(gram, poly_mul(entry, entry), -1)
        coeff = {(2, 0): left - 1, (1, 1): 2 * g, (0, 2): right - 1}
        identities &= (dm == poly_mul(x2, y2)
                       and poly_add(aa, bb) == poly_add(poly_add(x2, y2), poly_mul(diff, diff), g)
                       and gram == poly_add(base, poly_mul(poly_mul(diff, diff), coeff), -1))
    check("A6 all 496 frames: polynomial trace and Gram tests for M = U^-1 D U D", identities)
    check("A6 uniform no gain: 80 one-pass norm, 248 two-pass norm, 456 two-pass spectral",
          corners and populations == [496, 80, 248, 456])
    spd = mat([[2, 1], [1, 1]])
    rr = chain(inv(spd), mat([["3/4", 0], [0, "1/4"]]), spd)
    check("A7 symmetric positive transport can amplify the first direction",
          spd == tr(spd) and det(spd) == 1 and spd[0][0] > 0 and nsq(tr(rr)[0]) == Q(41, 16), True)
    shears = [mat([["3/5", Q(2 * h, 5)], [0, "1/5"]]) for h in (1, 2, 3)]
    check("A7 same spectrum and integral Smith pair (1,3) for 5R, opposite Euclidean tests",
          all(charpoly(scale(5, z)) == [1, -4, 3] and 5 * z[1][1] == 1
              and all((5 * v0).denominator == 1 for row in z for v0 in row) for z in shears)
          and [gain_exceeds_one(z) for z in shears] == [False, True, True], True)
    h = inv(mul(u, tr(u)))
    check("A7 I-R^T R = U^T(H-DHD)U, but the U-induced metric is contractive",
          add(eye(2), mul(tr(r), r), -1) == chain(tr(u), add(h, chain(d, h, d), -1), u)
          and chain(tr(r), tr(u), u, r) == chain(tr(u), d, d, u))
    check("A7 alternating U and U^-T gives R^T R with spectral gain, fixed frame R^2 decays",
          chain(inv(tr(inv(u))), d, tr(inv(u)), r) == mul(tr(r), r)
          and det(add(eye(2), mul(tr(r), r), -1)) < 0 and mul(r, r) == chain(inv(u), d, d, u))


# ---------------------------------------------------------------- B. feedback cascade

def poly_mul(p, q):
    out = {}
    for (a, b), x in p.items():
        for (c, d), y in q.items():
            out[(a + c, b + d)] = out.get((a + c, b + d), 0) + x * y
    return {k: v for k, v in out.items() if v}


def poly_add(p, q, s=1):
    out = dict(p)
    for k, v in q.items():
        out[k] = out.get(k, 0) + s * v
    return {k: v for k, v in out.items() if v}


def poly_d(p, i):
    out = {}
    for k, v in p.items():
        if k[i]:
            t = list(k)
            t[i] -= 1
            out[tuple(t)] = out.get(tuple(t), 0) + v * k[i]
    return out


def laurent_mul(p, q):
    """Laurent polynomials in several phases, integer coefficients."""
    out = {}
    for a, x in p.items():
        for b, y in q.items():
            k = tuple(i + j for i, j in zip(a, b))
            out[k] = out.get(k, 0) + x * y
    return {k: v for k, v in out.items() if v}


def jacobian2(fn, x, y):
    """Jacobian of a map quadratic in (x,y); central differences are exact in that case."""
    h = Q(1)
    dx = [(p - q) / (2 * h) for p, q in zip(fn(x + h, y), fn(x - h, y))]
    dy = [(p - q) / (2 * h) for p, q in zip(fn(x, y + h), fn(x, y - h))]
    return [[a, b] for a, b in zip(dx, dy)]


def section_b():
    head("B. FEEDBACK-STABILISED CASCADE")

    # B1: 388-IV/main.tex:387-401 two-delay predictor  x+ = A x + b + f,  y_i = x_{i-1},  b_i = -A(A y_i + b_{i-1})
    gain = Q(9)
    f = [Q((7 * i * i + 3 * i) % 11 - 5, 13) for i in range(40)]

    def run(model, steer=True):
        xs, bs = [f[0]], [Q(0)]
        xs.append(gain * xs[0] + bs[0] + f[1])
        for i in range(1, 39):
            b = -model * (model * xs[i - 1] + bs[i - 1]) if steer else Q(0)
            bs.append(b)
            xs.append(gain * xs[i] + b + f[i + 1])
        return xs

    xs = run(gain)
    check("B1 closed loop: x_{i+1} = A f_i + f_{i+1} exactly, for i = 1..38, A = 9",
          all(xs[i + 1] == gain * f[i] + f[i + 1] for i in range(1, 39)))
    fm = max(abs(z) for z in f)
    check("B1 bound (A+1) max|f| is independent of the number of transfers",
          all(abs(z) <= (gain + 1) * fm for z in xs))
    check("B1 no steering: |x_39| > 9^36 max|f|", abs(run(gain, False)[-1]) > 9 ** 36 * fm, True)

    def loop(model):
        # state (x_i, x_{i-1}, b_{i-1})
        return mat([[gain, -model * model, -model], [1, 0, 0], [0, -model * model, -model]])

    ok = True
    for eps in (Q(0), Q(1, 100), Q(1, 10), Q(-1, 9), Q(1, 2), Q(-3)):
        m = gain + eps
        ok = ok and charpoly(loop(m)) == [1, eps, m * eps, 0]
    check("B2 model gain A' = A + eps: characteristic polynomial z(z^2 + eps z + A' eps)", ok)

    def jury(eps):
        c = (gain + eps) * eps
        return abs(c) < 1 and abs(eps) < 1 + c

    check("B2 exact stability window is |A' eps| < 1 and |eps| < 1 + A' eps: eps = 1/10 in, 1/9 out",
          jury(Q(1, 10)) and not jury(Q(1, 9)))
    p = loop(gain + Q(1, 10))
    big = eye(3)
    for _ in range(400):
        big = mul(big, p)
    check("B2 eps = 1/10: 400th power has all entries below 1/100",
          max(abs(z) for row in big for z in row) < Q(1, 100))

    # General delay d: y_i = x_{i-d}, b_i = -A' * (prediction of x_i from y_i and the last d corrections)
    def delayed(model, d):
        # state (x_i, ..., x_{i-d}, b_{i-1}, ..., b_{i-d})
        n = 2 * d + 1
        law = [Q(0)] * n
        law[d] = -model ** (d + 1)
        for k in range(1, d + 1):
            law[d + k] = -model ** k
        rows = [[Q(0)] * n for _ in range(n)]
        rows[0] = list(law)
        rows[0][0] += gain
        for i in range(1, d + 1):
            rows[i][i - 1] = Q(1)
        if d:
            rows[d + 1] = list(law)
        for i in range(d + 2, n):
            rows[i][i - 1] = Q(1)
        return rows

    ok = True
    for d, eps in product(range(5), (Q(0), Q(1, 50), Q(-2), Q(-9), Q(1, 3))):
        m = gain + eps
        ok = ok and charpoly(delayed(m, d)) == [Q(1)] + [eps * m ** k for k in range(d + 1)] + [Q(0)] * d
    check("B2 delay d = 0..4: polynomial z^d (z^(d+1) + eps (z^d + A' z^(d-1) + ... + A'^d))", ok)
    d, eps = 3, Q(1, 1000)
    m = gain + eps
    check("B2 delay 3, A = 9: eps = 1/1000 meets the sufficient test, eps = 1/700 breaks |eps A'^d| < 1",
          eps * sum(m ** k for k in range(d + 1)) < 1 < Q(1, 700) * (gain + Q(1, 700)) ** d)

    boundary = mat([["7/3", -4, -2], [1, 0, 0], [0, -4, -2]])
    check("B2 product bound alone misses a unit root for A=7/3, model 2",
          abs(Q(-1, 3) * 2) < 1 and sum(charpoly(boundary)) == 0, True)

    # B3: 390-IV/main.tex:571-592 full-past system x+ = T(x + B u), y = C x + sum D_{j-i} u_i
    t = mat([[3, 1], [0, 2]])
    b = mat([[1, 0, 1], [0, 1, 1]])
    c = mat([[1, 0], [1, 1], [0, 2]])
    bi = mul(tr(b), inv(mul(b, tr(b))))
    ci = mul(inv(mul(tr(c), c)), tr(c))
    check("B3 B right-invertible and C left-invertible", mul(b, bi) == eye(2) and mul(ci, c) == eye(2))
    dk = mat([[1, 2, 0], [0, 1, 1], [1, 0, 1]])

    def closed(steer, subtract=True):
        x, us, hist = [Q(1), Q(-2)], [], []
        for jn in range(6):
            tail = [Q(0)] * 3
            for i, ui in enumerate(us):
                w = app(dk, ui)
                tail = [p0 + z / 2 ** (jn - i) for p0, z in zip(tail, w)]
            y = [p0 + z for p0, z in zip(app(c, x), tail)]
            un = [Q(0)] * 3
            if steer:
                un = [-z for z in app(bi, app(ci, [p0 - z for p0, z in zip(y, tail if subtract else [0] * 3)]))]
            us.append(un)
            x = app(t, [p0 + z for p0, z in zip(x, app(b, un))])
            hist.append(x)
        return hist

    check("B3 u = -B^- C^- (y - sum D u) sends both growing modes to 0 in one period",
          chain(t, add(eye(2), chain(b, bi, ci, c), -1)) == scale(0, eye(2))
          and all(z == [0, 0] for z in closed(True)))
    check("B3 ignoring old emissions recreates error after one exact cancellation",
          closed(True, False)[0] == [0, 0] and nsq(closed(True, False)[1]) > 0, True)
    check("B3 no emission: state grows by more than 3^5", nsq(closed(False)[-1]) > 3 ** 10 * nsq([1, -2]), True)
    tt, cb = mat([[3, 0], [0, 2]]), mat([[0, 1]])
    seen = all(det(add(add(tt, scale(Q(1), mul(mat([[g1], [g2]]), cb))), scale(Q(3), eye(2)), -1)) == 0
               for g1 in range(-4, 5) for g2 in range(-4, 5))
    check("B3 growing mode invisible to the reading: eigenvalue 3 survives 81 gain choices", seen, True)

    # The 388-IV scalar law is the 390-IV law at T = A, B = 1, C = 1/A, D_1 = -1, D_k = 0 (k > 1).
    ok = True
    for a0, xp, bp in product((Q(9), Q(-5, 2), Q(100)), (Q(3, 7), Q(-2), Q(0)), (Q(1), Q(-4, 5), Q(11))):
        x, up = a0 * xp + bp, bp / a0                 # noise-free history; b = A u
        reading = x / a0 - up                         # y = C x + D_1 u_prev
        u = -a0 * (reading + up)                      # u = -B^- C^- (y - D_1 u_prev)
        b0 = -a0 * (a0 * xp + bp)                     # 388-IV rule with y_i = x_{i-1}
        ok = ok and reading == xp and a0 * u == b0 and a0 * (x + u) == a0 * x + b0 == 0
    check("B3 noise-free scalar schematic equals the full-past law at (T,B,C,D1) = (A,1,1/A,-1): same reading, same correction", ok)

    # B4: nonlinear renormalisation map with an open invariant box
    # e+ = 3e - (25/8)e + es/2 + s^2/4,  s+ = s/2 + e^2/2,  l+ = (l/4)(1 + e/2)
    kg = Q(25, 8)

    def step(e, s, l, k=kg):
        return (3 * e - k * e + e * s / 2 + s * s / 4, s / 2 + e * e / 2, l / 4 * (1 + e / 2))

    r = Q(1, 4)
    corners = [jacobian2(lambda e, s: step(e, s, Q(1))[:2], e, s) for e in (-r, r) for s in (-r, r)]
    q = max(abs(row[0]) + abs(row[1]) for jm in corners for row in jm)
    check("B4 Jacobian sup-row-sum on the box |e|,|s| <= 1/4 is 3/4 (convex in (e,s): corners suffice)",
          q == Q(3, 4) and step(Q(0), Q(0), Q(1))[:2] == (0, 0))
    check("B4 hence the open box maps into itself and every orbit in it contracts by 3/4 per return",
          q * r < r)
    lo, hi = (1 - r / 2) / 4, (1 + r / 2) / 4
    check("B4 scale factor lies in [7/32, 9/32]: amplitude 1/l grows by at least 32/9 per return",
          (lo, hi) == (Q(7, 32), Q(9, 32)))
    tmax = 1 / (1 - hi * hi)
    ok = True
    for e0, s0 in product([Q(n, 20) for n in range(-5, 6)], repeat=2):
        e, s, l, tt0, m = e0, s0, Q(1), Q(0), max(abs(e0), abs(s0))
        for i in range(6):
            tt0 += l * l
            e, s, l2 = step(e, s, l)
            ok = ok and max(abs(e), abs(s)) <= q ** (i + 1) * m and lo <= l2 / l <= hi
            l = l2
        ok = ok and tt0 < tmax
    check("B4 121 starting points: six steps bounded, infinite sum l^2 <= 1024/943", ok and tmax == Q(1024, 943))
    e, s, l, n = Q(1, 1000), Q(0), Q(1), 0
    while n < 7 and max(abs(e), abs(s)) <= r:
        e, s, l = step(e, s, l, Q(0))
        n += 1
    check(f"B4 steering off: the 1/1000 perturbation leaves the box after {n} returns", n == 6, True)
    off = Q(1, 64)
    e, s = Q(0), Q(0)
    for _ in range(12):
        e, s, _l = step(e, s, Q(1))
        e += off
    check("B4 biased contraction has a nonzero fixed point in the invariant box",
          q * r + off < r and step(Q(0), Q(0), Q(1))[0] + off != 0
          and Q(1, 128) < e < r, True)

    # B5: rank count (388-V/main.tex:265-290), real positive multipliers
    sg = Q(4)
    good = [sg ** 2] + [sg] * 3 + [Q(1)] * 4 + [Q(1, 3), Q(1, 5)]
    bad = good + [Q(6, 5)]

    def ranks(spec, pose=4):
        npl, nn = sum(z > 1 for z in spec), sum(z >= 1 for z in spec)
        return npl, nn, npl - 4, nn - 4 - pose

    check("B5 stable class: N+ = 4, N = 8, p = q = 0", ranks(good) == (4, 8, 0, 0))
    check("B5 one further growing mode: q = 1 in the count", ranks(bad)[3] == 1, True)
    check("B5 one neutral transverse mode also gives q = 1 even at p = 0",
          ranks(good + [Q(1)]) == (4, 9, 0, 1), True)
    dt, ok = Q(1, 1000), True
    for i in range(8):
        l2 = sg ** (-2 * i)
        wrong, right = l2 / (l2 + dt), l2 / l2
        ok = ok and (1 / wrong - 1) == dt * sg ** (2 * i) and right == 1
    check("B5 blow-up 1/(T-t): relative clock error dT/(T-t) grows by 16 per return, re-centring removes it", ok)

    # B6: 390-IV/main.tex:119-139,404-419,507-569 and 390-V/main.tex:260-269,466-507
    ok = all(m ** 4 * Q(1, m) ** 4 == 1 and Q(1, m) ** 2 == Q(1, m ** 2)
             for m in (2, 10, 1000))
    check("B6 a = K^(-1/4): response K a^4 = 1 while power a^2 = K^(-1/2) -> 0", ok)
    check("B6 three foci, two near misses: 3*(8/3) - 2*4 = 0; one focus fewer gives 4/3 > 0",
          3 * Q(8, 3) - 8 == 0 and 2 * Q(8, 3) - 4 == Q(4, 3))
    ok = True
    for kp in (Q(1, 10), Q(1, 7), Q(2, 5)):
        nu = 4 / (2 - kp)
        ok = ok and nu > 2 and (nu - 1) / (nu - 2) == Q(1, 2) + 1 / kp
    check("B6 nu = 4/(2-kappa): (nu-1)/(nu-2) = 1/2 + 1/kappa", ok)
    # 390-V/main.tex:27314-27340. Work with the exponent, never exponentiate.
    check("B6 at kappa = 2/9 the exponent changes sign through zero at order 5",
          [1 - (j - Q(1, 2)) * Q(2, 9) for j in (4, 5, 6)] == [Q(2, 9), 0, Q(-2, 9)])
    check("B6 z -> z^2 conj(z): radial derivative 3, tangential derivative 1 at 1",
          poly_d(poly_mul({(1, 0): 1}, {(2, 0): 1, (0, 2): 1}), 0) == {(2, 0): 3, (0, 2): 1}
          and poly_d(poly_mul({(0, 1): 1}, {(2, 0): 1, (0, 2): 1}), 1) == {(2, 0): 1, (0, 2): 3})
    rho = {(2, 0): 1, (0, 2): 1}
    num1 = poly_add({(0, 2): 1}, {(2, 0): 1}, -1)       # d1^2 log|b| = (b2^2-b1^2)/rho^2
    # d2 (N/rho^k) = (N' rho - k N rho')/rho^(k+1)
    def qd(nm, k):
        return poly_add(poly_mul(poly_d(nm, 1), rho),
                        poly_mul({(0, 0): k}, poly_mul(nm, poly_d(rho, 1))), -1), k + 1
    n2, k2 = qd(*qd(num1, 2))
    check("B6 d1^2 d2^2 log|b| = 6(b1^4 - 6 b1^2 b2^2 + b2^4)/|b|^8 = 6 cos(4 phi)/|b|^4 (as polynomials)",
          k2 == 4 and n2 == {(4, 0): 6, (2, 2): -36, (0, 4): 6})
    kern = lambda x, y: x ** 4 - 6 * x * x * y * y + y ** 4
    check("B6 rotating the direction by pi/4 flips cos(4 phi): axes vs diagonal",
          kern(1, 0) == 1 and Q(kern(1, 1), 4) == -1)
    g = lambda x, y: ((2 * x - 1) * y, x * (1 - x) - (2 + 2 * x) * y + 10 * y * y)
    sinks = [jacobian2(g, Q(0), Q(0)), jacobian2(g, Q(1), Q(0))]
    check("B6 two-sink example: zeros (0,0),(1,0); det = 1,1; traces = -2,-4",
          g(0, 0) == g(1, 0) == (0, 0) and [det(m) for m in sinks] == [1, 1]
          and [m[0][0] + m[1][1] for m in sinks] == [-2, -4])
    check("B6 no third zero: on 2u = 1 the discriminant is 9 - 10 < 0", 9 - 4 * 10 * Q(1, 4) == -1)
    # 390-IV/main.tex:309-339. Compose (u,v) -> (u+uv,v) modulo degree 3.
    u0, v0 = {(1, 0): 1}, {(0, 1): 1}
    image = u0
    jets = []
    for periods in range(1, 9):
        image = {ij: a0 for ij, a0 in poly_add(image, poly_mul(image, v0)).items()
                 if sum(ij) <= 2}
        jets.append(image == {(1, 0): 1, (1, 1): periods})
    check("B6 neutral axes pass separately but their sum fails at every tested period",
          all(jets), True)

    # B7: 388-II/main.tex:130-139 2cos(a)cos(a+z+p) = cos(z+p) + cos(2a+z+p); phases (a, z, p)
    cos2 = lambda k: {tuple(k): 1, tuple(-i for i in k): 1}          # = 2 cos
    lhs = laurent_mul(cos2((1, 0, 0)), cos2((1, 1, 1)))
    rhs = dict(cos2((0, 1, 1)))
    rhs.update(cos2((2, 1, 1)))
    check("B7 2 cos(a) cos(a+z+p) has a slow part cos(z+p) (388-II)", lhs == rhs)
    slow = {k: v for k, v in lhs.items() if k[0] == 0}
    flip = {k: v * (-1) ** (k[2] % 2) for k, v in slow.items()}
    check("B7 shifting p by pi reverses the slow part", flip == {k: -v for k, v in slow.items()})
    check("B7 one fast cosine has zero phase average",
          all(k[0] != 0 for k in cos2((1, 0, 0))), True)

    # B8 checks only scaling and the scalar majorant in the follow-up report.
    # One possible fixed block length factor is rho = 1/16.
    rho0, decay = Q(1, 16), Q(1, 2) ** 9
    check("B8 buoyancy fourth-power zoom exponent 12-3=9, half-window cost exponent 2+1/4",
          rho0 ** (12 - 3) == decay ** 4 and 2 + Q(1, 4) == Q(9, 4))
    actual, ok = Q(1, 8), True
    for n in range(20):
        # Compare with the exact geometric convolution starting at e_0=1/8.
        q0 = Q(1, 4)
        exact = q0 ** n / 8 + (q0 ** n - decay ** n) / (q0 - decay) / 16
        ok &= actual == exact and actual <= Q(1, 8) * Q(3, 4) ** n
        actual = q0 * actual + decay ** n / 16
    check("B8 sample summable forcing: recurrence matches geometric convolution", ok)


# ---------------------------------------------------------------- C. measured reversible transport

def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def cadd(a, b, s=1):
    return (a[0] + s * b[0], a[1] + s * b[1])


def cinv(a):
    n = a[0] * a[0] + a[1] * a[1]
    return (a[0] / n, -a[1] / n)


def cpow(a, k):
    out = (Q(1), Q(0))
    for _ in range(k):
        out = cmul(out, a)
    return out


def word(n):
    return bin(n + 1)[3:]


def val2(n):
    if n <= 0:
        raise ValueError("positive band index required")
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


def decode(z):
    a = abs(z)
    if a < 4:
        return ""
    jn = 1
    while a >= 2 ** (2 ** (jn + 1)):
        jn += 1
    return word(val2(jn))


def section_c():
    head("C. MEASURED REVERSIBLE TRANSPORT (391)")

    # C1. 391-I/main.tex:1374-1445,1474-1479,2269-2284. Ordinary transfer
    # patches at fixed centered integrals. L=V^p, r=L/V^2, duration L/V^3.
    def capacity(n, d):
        q = d * (d - 1) // 2
        f = d * (n - 1) - 1 - q
        k = d * (n - 4) - q + 1
        return k, f  # flux ~ L^k / V^f = r^k / V^(f-2k)

    pairs = [(5, 2), (5, 3), (6, 3)]
    coeff = [capacity(*nd) for nd in pairs]
    check("C1 prescribed angular momentum and energy: flux powers (r,V) for 5 planar, 5 and 6 spatial",
          [(k, 2 * k - f) for k, f in coeff] == [(2, -2), (1, -6), (4, -3)])
    critical = [Q(f, k) for k, f in coeff]
    speed = [1 / (p - 2) for p in critical]
    check("C1 zero surplus at p = 3, 8, 11/4; speed exponents in r are 1, 1/6, 4/3",
          critical == [3, 8, Q(11, 4)] and speed == [1, Q(1, 6), Q(4, 3)])
    check("C1 geometric V: p < 3 gives summable flights, p > f/k gives surplus; overlap only for 6 spatial here",
          [p < 3 for p in critical] == [False, False, True])
    check("C1 for 6 planar and 7 spatial bodies f = 2k: every p > 2 gives surplus",
          [capacity(6, 2), capacity(7, 3)] == [(4, 8), (7, 14)])
    check("C1 finite spatial boundary powers 6/5, 3 are zero-surplus limits",
          [abs(1 / (1 - u)) for u in speed[1:]] == [Q(6, 5), 3]
          and all(k * p == f for (k, f), p in zip(coeff, critical)), True)

    def exponents(n, p):
        k, f = capacity(n, 3)
        return p - 2, k * p - f, p - 3, (p - 2) / abs(p - 3)

    check("C1 L = V^(14/5): r ~ V^(4/5), flux ~ V^(1/5), time ~ V^(-1/5), explosive power 4",
          exponents(6, Q(14, 5)) == (Q(4, 5), Q(1, 5), Q(-1, 5), 4))
    check("C1 L = V^11: r ~ V^9, flux ~ V^3, time ~ V^8, complete power 9/8",
          exponents(5, Q(11)) == (9, 3, 8, Q(9, 8)))
    # A single exact Newtonian similarity (391-I/main.tex:872-883) scales
    # both lengths together. It cannot grow diameter while shortening time.
    check("C1 similarity samples: shrinking durations and growing diameters never coincide, L stays fixed",
          all((a ** 3 < 1) == (a ** 2 < 1) and a ** 2 * (1 / a) ** 2 == 1
              for a in [Q(1, 2), Q(1), Q(2)]), True)

    # C2. 391-III/main.tex:382-421. Pi X = X_1 - i X_2, E = exp(i theta).
    # Expand (1 - rho(z E + conjugate(z)/E) + c rho^2)^(-1/2).
    zero = (Q(0), Q(0))
    one = (Q(1), Q(0))

    def top_harmonics(z, c, order):
        w = {(1, 1): z, (1, -1): (z[0], -z[1]), (2, 0): (-c, Q(0))}
        total, power, coef = {(0, 0): one}, {(0, 0): one}, Q(1)
        for k in range(1, order + 1):
            coef = coef * (2 * k - 1) / (2 * k)
            nxt = {}
            for (m, j1), v in power.items():
                for (m2, j2), v2 in w.items():
                    if m + m2 <= order:
                        key = (m + m2, j1 + j2)
                        nxt[key] = cadd(nxt.get(key, zero), cmul(v, v2))
            power = nxt
            for key, v in power.items():
                total[key] = cadd(total.get(key, zero), cmul((coef, Q(0)), v))
        return total

    z, c0 = (Q(3, 20), Q(-1, 5)), Q(1, 4)
    th = top_harmonics(z, c0, 6)
    binom = Q(1)
    ok = True
    for m in range(1, 7):
        binom = binom * (2 * m - 1) / (2 * m)          # C(2m,m)/4^m
        target = cmul((binom, Q(0)), cpow(z, m))
        ok = ok and th[m, m] == target and th[m, -m] == (target[0], -target[1])
    check("C2 complex frequency m at order rho^m is C(2m,m)/4^m * z^m per unit weight, m = 1..6",
          ok and all(abs(j) <= m for m, j in th))
    changed = top_harmonics(z, c0 + 1, 2)
    check("C2 varying inverse squared distance changes frequency zero but leaves the top coefficient fixed",
          cadd(th[2, 0], changed[2, 0], -1) == (Q(1, 2), Q(0)) and th[2, 2] == changed[2, 2], True)

    # Two planar sites. H = V diag(w_i b_i^2) V^T (391-III/main.tex:436-466).
    src = [((Q(3), Q(4)), Q(2)), ((Q(-12), Q(5)), Q(7))]
    size = [Q(5), Q(13)]
    nodes = [(p[0] / s ** 2, -p[1] / s ** 2) for (p, _m), s in zip(src, size)]
    wts = [m / s for (_p, m), s in zip(src, size)]

    def moment(k):
        out = zero
        for bn, w in zip(nodes, wts):
            out = cadd(out, cmul((w, Q(0)), cpow(bn, k)))
        return out

    mm = {k: moment(k) for k in range(2, 6)}
    dd = cadd(cmul(mm[2], mm[4]), cmul(mm[3], mm[3]), -1)
    b0, b1 = nodes
    check("C2 det H = w0 w1 (b0 b1 (b1-b0))^2 is nonzero",
          dd != zero and dd == cmul((wts[0] * wts[1], Q(0)), cpow(cmul(cmul(b0, b1), cadd(b1, b0, -1)), 2)))
    neg = lambda z: (-z[0], -z[1])
    q0 = cmul(cinv(dd), cadd(cmul(neg(mm[4]), mm[4]), cmul(mm[3], mm[5])))
    q1 = cmul(cinv(dd), cadd(cmul(mm[2], neg(mm[5])), cmul(mm[3], mm[4])))
    check("C2 Hankel system from moments of order 2..5 recovers the node polynomial",
          all(cadd(cadd(cmul(bn, bn), cmul(q1, bn)), q0) == zero for bn in nodes)
          and q1 == neg(cadd(nodes[0], nodes[1])) and q0 == cmul(b0, b1))
    w1 = cmul(cadd(mm[3], cmul(b0, mm[2]), -1), cinv(cmul(cmul(b1, b1), cadd(b1, b0, -1))))
    w0 = cmul(cadd(mm[2], cmul(w1, cmul(b1, b1)), -1), cinv(cmul(b0, b0)))
    positions = [(u / nsq((u, v)), -v / nsq((u, v))) for u, v in nodes]
    back = [w0[0] * size[0], w1[0] * size[1]]
    check("C2 planar inverse reproduces both positions and positive masses 2 and 7",
          w0[1] == w1[1] == 0 and all(nsq(p) == s ** 2 for p, s in zip(positions, size))
          and list(zip(positions, back)) == src)

    # Derived integral specialization of the same H, not an arithmetic claim
    # of Paper III. In rank two d1 = gcd(entries), d1*d2 = |det H|.
    def hankel(x, y, u, v):
        return [[u * x ** (i+j+2) + v * y ** (i+j+2) for j in range(2)] for i in range(2)]

    def v3(n):
        if n <= 0:
            raise ValueError("positive invariant required")
        k = 0
        while n % 3 == 0:
            n //= 3
            k += 1
        return k

    def smith3(h):
        g = gcd(*h[0], *h[1])
        disc = abs(h[0][0] * h[1][1] - h[0][1] ** 2)
        return v3(g), v3(disc // g)

    check("C2 a zero or repeated node kills the two-site determinant",
          all(det(hankel(1, b, 2, 7)) == 0 for b in (0, 1)), True)
    close, heavy = hankel(1, 10, 1, 1), hankel(1, 2, 9, 9)
    check("C2 equal determinant valuation 4 at 3 splits into Smith exponents (0,4) and (2,2)",
          smith3(close) == (0, 4) and smith3(heavy) == (2, 2))
    check("C2 exhaustive kernels modulo 9 have different sizes despite equal determinant valuation",
          [sum(all(dot(row, v) % 9 == 0 for row in h) for v in product(range(9), repeat=2))
           for h in (close, heavy)] == [9, 81], True)
    # Keep the nodes and the unit status of both weights fixed.
    matched = []
    for p0, k0 in product((3, 5, 7, 11), (1, 2, 3)):
        scale0 = p0 ** k0
        for weight, divisor in ((1, 1), (scale0 - 1, scale0)):
            h0 = hankel(1, 1 + scale0, 1, weight)
            disc = det(h0)
            matched.append(disc == weight * (1 + scale0) ** 2 * scale0 ** 2
                           and disc % (p0 * scale0 ** 2) != 0
                           and gcd(p0 * scale0, *h0[0], *h0[1]) == divisor)
    check("C2 fixed nodes and unit weights still split Smith exponents (0,2k) vs (k,k)",
          len(matched) == 24 and all(matched), True)

    # Spatial motion (391-III/main.tex:436-446,482-534). These are the five
    # parameters of the whole straight-path moment function, not samples.
    def site(x, t, mass, radius):
        r = nsq(x)
        if r != radius ** 2:
            raise ValueError("wrong radius")
        project = lambda u: (u[0] / r, -u[1] / r)
        return project(x), project(t), mass / radius, dot(x, t) / r, nsq(t) / r

    x1, x2 = [Q(3), Q(0), Q(4)], [Q(25, 3), Q(0), Q(0)]
    radial1 = site(x1, x1, Q(2), Q(5))
    radial2 = site(x2, x2, Q(10, 3), Q(25, 3))
    check("C2 distinct radial sites and masses share the entire family of top harmonics",
          radial1 == radial2 and nsq(x1) != nsq(x2) and radial1[-1] == radial1[-2] ** 2, True)
    # Transverse T along the second coordinate. G is diagonal here.
    t = [Q(0), Q(5), Q(0)]
    b, v, w, a, dstar = site(x1, t, Q(2), Q(5))
    gram = (nsq(b), nsq(v) / (dstar - a ** 2))
    check("C2 transverse motion restores squared distance via the projected Gram matrix, up to reflection",
          a == dot(b, v) == 0 and dstar > 0 and 1 / max(gram) == nsq(x1)
          and site([x1[0], x1[1], -x1[2]], t, Q(2), Q(5)) == (b, v, w, a, dstar))

    # C3. Ideal bit-controlled permutation of 391-III/main.tex:110-146.
    # Only the ideal action leaves the base and offsets exactly unchanged.
    base, cells = list(range(6)), list(range(8))
    bit = lambda bb: int(back[bb % 2] > 4)
    fwd = lambda s: (s[0], s[1] ^ (4 * bit(s[0])))
    states = list(product(base, cells))
    check("C3 controlled permutation is a bijection and its own inverse on 48 states",
          sorted(map(fwd, states)) == states and all(fwd(fwd(s)) == s for s in states))
    check("C3 exactly the three heavy-source fibers exchange their two halves",
          all((fwd(s) != s) == (s[0] % 2 == 1) for s in states))
    check("C3 deadbeat reset k -> 0 merges 48 states into 6", len({(s[0], 0) for s in states}) == 6, True)
    check("C3 forgetting the measured bit can merge two branches even when both permute cells",
          len({(b // 2, fwd((b, k))[1]) for b, k in states}) == 24, True)

    # C4-C5 are independent finite analogues of information export.
    def can_reset(nx, na):
        """Exists a bijection of X x A sending X x {0} into {0} x A?"""
        cellsx = list(product(range(nx), range(na)))
        src_ix = [cellsx.index((xx, 0)) for xx in range(nx)]
        return any(all(cellsx[p[i]][0] == 0 for i in src_ix) for p in permutations(range(len(cellsx))))

    check("C4 search over bijections: (|X|,|A|) = (3,2),(2,1) cannot be reset; (2,2),(2,3) can",
          not can_reset(3, 2) and not can_reset(2, 1) and can_reset(2, 2) and can_reset(2, 3))
    swap = lambda pair: (pair[1], pair[0])
    check("C4 swap attains |A| = |X| for sizes 3,4,5 with blank ancilla",
          all(all(swap(swap(u)) == u for u in product(range(n), repeat=2))
              and all(swap((x, 0)) == (0, x) for x in range(n)) for n in (3, 4, 5)))
    c, s = Q(3, 5), Q(4, 5)
    bs = mat([[c, s, 0, 0], [-s, c, 0, 0], [0, 0, c, s], [0, 0, -s, c]])
    js = symplectic_j(2)
    check("C5 lossless coupling in Sp(4,Q) preserves the full squared norm",
          chain(tr(bs), js, bs) == js and det(bs) == 1 and mul(tr(bs), bs) == eye(4))
    check("C5 with blank second pair the first scales by 3/5 and the second receives -4/5",
          app(bs, [1, 0, 0, 0]) == [c, -s, 0, 0] and app(bs, [0, 0, 1, 0]) == [0, 0, c, -s])
    check("C5 contraction fails for a nonblank input pair",
          app(bs, [1, 1, 0, 0])[0] == Q(7, 5), True)

    # C6. 391-I/main.tex:434-459, counting measure.
    def losses(outputs):
        return 10 - len(outputs), 12 - len(set(outputs))

    e_i, e_o = losses(range(1, 9))
    check("C6 counted flux: e_o = Phi_o - Phi_i + e_i", e_o == 12 - 10 + e_i == 4)
    lost_i, lost_o = losses([1, 1, 2, 3, 4, 5, 6, 7])
    check("C6 one collision of images adds one unaccounted unit of lost output",
          lost_i == e_i and lost_o == e_o + 1, True)

    # C7. 391-IV/main.tex:128-159,188-204,1445-1470.
    bands = ["", "0", "", "1", "", "0", "", "00"]
    check("C7 decoder: both signs at and just below each boundary j = 1..8, empty word counts as success",
          all(decode(sign * (2 ** (2 ** j) - i)) == (bands[j-1] if not i else ([""] + bands)[j-1])
              for j in range(1, 9) for sign in (-1, 1) for i in (0, 1)) and decode(0) == "")
    prog = {"0": "", "10": "0", "110": "", "1110": "1"}
    pre = all(not q2.startswith(p2) for p2 in prog for q2 in prog if p2 != q2)
    law = {}
    for p2, w in prog.items():
        law[w] = law.get(w, 0) + Q(1, 2 ** len(p2))
    flips = {}
    for bits in product("01", repeat=4):
        st = "".join(bits)
        w = next((o for p2, o in prog.items() if st.startswith(p2)), None)
        flips[w] = flips.get(w, 0) + Q(1, 16)
    check("C7 finite prefix-free law: fair-bit mass 15/16, empty output 5/8, absent output 1/16",
          pre and {k: v for k, v in flips.items() if k is not None} == law
          and sum(law.values()) == Q(15, 16) and flips[""] == Q(5, 8) and flips[None] == Q(1, 16))

    # A single word and finite stages. The running supremum matters even
    # when the stagewise deficit inequality holds.
    ms = [Q(0), Q(1, 4), Q(1, 2), Q(3, 4)]
    good = [Q(0), Q(1, 4), Q(1, 4), Q(3, 8)]
    early = [Q(0), Q(3, 8), Q(3, 8), Q(3, 8)]
    c, h = Q(1, 4), Q(1, 8)

    def tail_bound(ps):
        return all(ps[-1] - p >= c * (ms[-1] - m) for p, m in zip(ps, ms))

    def residual(ps):
        return [p - h * m for p, m in zip(ps, ms)]

    rr = residual(good)
    check("C7 residual supremum equals final residual despite a decreasing intermediate step",
          tail_bound(good) and h < min(c, 1 - good[-1]) and rr[1] > rr[2] and max(rr) == rr[-1] == Q(9, 32))
    check("C7 same final masses with early counting: pointwise domination allows residual overshoot",
          early[-1] == good[-1] >= c * ms[-1] and not tail_bound(early)
          and max(residual(early)) > rr[-1], True)

    # C8. Finite tightness example inspired by 391-V/main.tex:125-155,220-266.
    # Probability s at (0,0), 1-s at (n,n). No quantum dynamics are modeled.
    survival = Q(15, 16)
    detect = lambda n, r: survival + (1 - survival) * int(n < r)
    check("C8 escaping atom: at fixed radii only finite mass remains once n >= r",
          all(detect(n, r) == survival for r in range(1, 9) for n in range(r, 10)))
    check("C8 at every fixed n a sufficiently large detector still collects probability one",
          all(detect(n, n + 1) == 1 for n in range(1, 10)), True)


# ---------------------------------------------------------------- D. lattice modifications and traces

def det_int(m):
    return det(mat(m))


def slot(a, i, n, vec):
    """Apply matrix a to tensor slot i of a dict tensor."""
    d, out = len(a), {}
    for idx, v in vec.items():
        for r in range(d):
            if a[r][idx[i]]:
                k = idx[:i] + (r,) + idx[i + 1:]
                out[k] = out.get(k, 0) + a[r][idx[i]] * v
    return {k: v for k, v in out.items() if v}


def tadd(x, y, s=1):
    out = dict(x)
    for k, v in y.items():
        out[k] = out.get(k, 0) + s * v
    return {k: v for k, v in out.items() if v}


def tscale(c, x):
    return {k: c * v for k, v in x.items() if c * v}


def volume(n):
    out = {}
    for p in permutations(range(n)):
        sg = 1
        for i in range(n):
            for k in range(i + 1, n):
                if p[i] > p[k]:
                    sg = -sg
        out[p] = Q(sg)
    return out


def curve_points(p, extension):
    """Count y^2 = x^3 - x, including infinity, over F_p or F_p[sqrt(nr)] for odd p."""
    if not extension:
        return 1 + sum((y * y - x ** 3 + x) % p == 0 for x in range(p) for y in range(p))
    nr = next(z for z in range(2, p) if pow(z, (p - 1) // 2, p) == p - 1)
    m = lambda a, b: ((a[0] * b[0] + nr * a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)
    els = list(product(range(p), repeat=2))
    sq = {}
    for y in els:
        k = m(y, y)
        sq[k] = sq.get(k, 0) + 1
    total = 1
    for x in els:
        x3 = m(m(x, x), x)
        total += sq.get(((x3[0] - x[0]) % p, (x3[1] - x[1]) % p), 0)
    return total


def section_d():
    head("D. LATTICE MODIFICATIONS, SECTION COUNTS, TRACE RIGIDITY (389)")

    p = 3
    # D1 flags (389-VII.A/paper.tex:145-157). The P^1 section examples
    # and D2 are elementary models, not the paper's arithmetic sections.
    lines = [(1, z) for z in range(p)] + [(0, 1)]
    reps = [v for v in product(range(p), repeat=3) if next((x for x in v if x), 0) == 1]
    flags = [(v, normal) for v in reps for normal in reps if dot(v, normal) % p == 0]
    check("D1 one step M > N > pM is a line in F_3^2: 4 choices; full flags in F_3^3: 52",
          len(lines) == p + 1 and len(flags) == (p + 1) * (p * p + p + 1) == 52)

    def h0(a, b, cond):
        cnt = 0
        for s in product(range(p), repeat=max(a + 1, 0)):
            for t in product(range(p), repeat=max(b + 1, 0)):
                if all(test(s, t) for test in cond):
                    cnt += 1
        k = 0
        while p ** k < cnt:
            k += 1
        if p ** k != cnt:
            raise CheckFailed("section space is not a vector space")
        return k

    ev = lambda s, x: sum(c * x ** i for i, c in enumerate(s)) % p
    at = lambda x, ln: (lambda s, t: (ev(s, x) * ln[1] - ev(t, x) * ln[0]) % p == 0)
    drops = {(a, b): [h0(a, b, []) - h0(a, b, [at(0, ln)]) for ln in lines]
             for a, b in ((2, 1), (0, 0), (1, -1))}
    check("D1 globally generated O(2)+O(1), O+O: every line drops h0 by exactly 1",
          drops[(2, 1)] == drops[(0, 0)] == [1] * 4)
    check("D1 O(1)+O(-1): the drop is 0 on the line (1,0), 1 on the other three",
          drops[(1, -1)] == [0 if ln == (1, 0) else 1 for ln in lines], True)
    chi = lambda a, b: a + b + 2
    h1 = lambda a, b: max(-a - 1, 0) + max(-b - 1, 0)
    check("D1 Riemann-Roch h0 - h1 = degree + rank on eight split bundles",
          all(h0(a, b, []) - h1(a, b) == chi(a, b) for a in (-3, -1, 0, 2) for b in (-2, 1)))
    l0, l1 = lines[1], lines[2]
    check("D1 modifications at two points: h0 drops by 2, in either order",
          h0(2, 1, [at(0, l0), at(1, l1)]) == h0(2, 1, [at(1, l1), at(0, l0)]) == h0(2, 1, []) - 2)

    pr = 5
    check("D2 lines (1,0),(1,5) in Z^2: independent over Q, equal mod 5, span has index 5",
          det_int([[1, 0], [1, pr]]) == pr and (1 % pr, pr % pr) == (1, 0))
    # 389-VII.A/paper.tex:401-414. A tensor of two finite cyclic groups
    # has order gcd of the two orders. Compare with integrated depth profiles.
    def profile(lengths, depth):
        return sum(x > depth for x in lengths)

    def tensor_order(lengths, other):
        size = 1
        for i, j in product(lengths, other):
            size *= gcd(pr ** i, pr ** j)
        return size

    examples = ((1, 3), (2, 2), (2,))
    check("D2 profiles multiply at each depth for cyclic summands over the same prime",
          all(sum(gcd(pr ** i, pr ** j) > pr ** t for i, j in product(a, b)) == profile(a, t) * profile(b, t)
              for a, b, t in product(examples, examples, range(4))))
    check("D2 two length-4 modules tensor a length-2 module to different lengths 3 and 4",
          [tensor_order(x, (2,)) for x in examples[:2]] == [pr ** 3, pr ** 4], True)

    # D3 389-VII.A/paper.tex:7331-7346. Scalar model with x = exp(s),
    # x f(x) periodic in s. Include the join at x = p as a jump.
    cuts = [Q(1), Q(3, 2), Q(7, 3), Q(5)]
    vals = [Q(2), Q(-1), Q(4)]

    def prim(x, twisted=True):
        """Integral of f over [1, x], where f(px) = f(x)/p if twisted and f(px) = f(x) if not."""
        k, wt, out = Q(1), Q(1), Q(0)
        cell = sum(v * (cuts[i + 1] - cuts[i]) for i, v in enumerate(vals))
        while x > pr * k:
            out += wt * cell
            k *= pr
            wt = Q(1) if twisted else k
        z = x / k
        for i, v in enumerate(vals):
            out += wt * v * (min(max(z, cuts[i]), cuts[i + 1]) - cuts[i])
        return out

    per = [prim(pr * u) - prim(u) for u in (Q(1), Q(5, 4), Q(2), Q(3), Q(9, 2))]
    jumps = sum(cut * (left - right) for cut, left, right in
                zip(cuts[1:], vals, vals[1:] + [vals[0] / pr]))
    check("D3 twisted period integrals agree at five cuts and equal the weighted jump sum",
          len(set(per)) == 1 and per[0] == jumps == Q(1) - Q(5, 6) + Q(32, 3))
    check("D3 without the Frobenius factor 1/p the integral depends on the start",
          len({prim(pr * u, False) - prim(u, False) for u in (Q(1), Q(5, 4), Q(3, 2))}) == 3, True)

    # D4 monomial restrictions on P^1 x P^1. Compare 389-VII.A/paper.tex:298-321,386-388.
    def monomials(a, b, m):
        return set(product(range(a * m + 1), range(b * m + 1)))

    def diagonal(basis):
        return {i + j for i, j in basis}

    left, right = monomials(2, 3, 4), monomials(1, 4, 4)
    lead = [Q((2 * m + 1) * (3 * m + 1), m * m) - 6 for m in (10, 100)]
    check("D4 (2,3) and (1,4) on independent factors give 117 and 85 monomials at m=4",
          (len(left), len(right)) == (117, 85) and lead == [Q(51, 100), Q(501, 10000)])
    check("D4 diagonal restriction loses bidegree: both images have the same 21 monomials",
          diagonal(left) == diagonal(right) == set(range(21)), True)

    # D5 volume tensor model for 389-VII/paper.tex:870-893.
    a = [[2, 1, 0], [3, -1, 4], [1, 1, 5]]
    v = volume(3)
    lhs = {}
    for i in range(3):
        lhs = tadd(lhs, slot(a, i, 3, v))
    check("D5 sum_i R_i(A) vol = tr(A) vol", lhs == tscale(Q(6), v))
    ok = True
    for u in (Q(1), Q(-2), Q(1, 3)):
        m = [[(1 if r == c else 0) + u * a[r][c] for c in range(3)] for r in range(3)]
        w = v
        for i in range(3):
            w = slot(m, i, 3, w)
        ok = ok and w == tscale(det_int(m), v)
    check("D5 prod_i (1 + u R_i(A)) vol = det(1 + uA) vol at u = 1, -2, 1/3", ok)
    d2 = [[2, 0], [0, 7]]
    rep = {(0, 0): Q(1)}
    # (R-2)(R-7) = R^2 - 9R + 14 on each slot
    single = [tadd(tadd(slot(d2, i, 2, slot(d2, i, 2, rep)), tscale(Q(9), slot(d2, i, 2, rep)), -1),
                   tscale(Q(14), rep)) for i in (0, 1)]
    tot = tadd(slot(d2, 0, 2, rep), slot(d2, 1, 2, rep))
    check("D5 the single-slot equation (R-2)(R-7)=0 also admits root 2 twice; the trace equation rejects it",
          single == [{}, {}] and tot == tscale(Q(4), rep) and tot != tscale(Q(d2[0][0] + d2[1][1]), rep), True)
    d3 = mat([[1, 0, 0], [0, 2, 0], [0, 0, 3]])
    repeated = {(1, 1, 1): Q(1)}
    total, joint = {}, repeated
    for i in range(3):
        total = tadd(total, slot(d3, i, 3, repeated))
        joint = slot(d3, i, 3, joint)
    check("D5 even trace 6 admits (2,2,2) for roots 1,2,3; the determinant coefficient rejects it",
          total == tscale(Q(6), repeated) and joint == tscale(Q(8), repeated)
          and joint != tscale(det(d3), repeated), True)

    # D6 last sign step only, 389-I/paper.tex:17939-17956,18288.
    def falling(m, k):
        out = Q(1)
        for i in range(k):
            out *= m - i
        return out

    check("D6 mass 3/2 on three copies: (3/2)(1/2)(-1/2) = -3/8 < 0", falling(Q(3, 2), 3) == Q(-3, 8))
    fr = {Q(n, d) for d in range(2, 9) for n in range(1, 40) if n % d}
    check(f"D6 each of {len(fr)} non-integral masses is negative at k = floor(m)+2; integers never are",
          all(falling(m, m.numerator // m.denominator + 2) < 0 for m in fr)
          and all(falling(Q(n), k) >= 0 for n in range(8) for k in range(12)))
    check("D6 real type at frequency zero uses half-mass: odd masses 1..15 fail despite ordinary integrality",
          all(falling(Q(m), m // 2 + 2) >= 0 > falling(Q(m, 2), m // 2 + 2)
              for m in range(1, 16, 2)), True)

    # D7 finite-field analogue only, using the auxiliary curve of 389-II/paper.tex:146.
    for pp, expected in ((5, -2), (13, 6)):
        t1 = pp + 1 - curve_points(pp, False)
        fm = mat([[0, -pp], [1, t1]])
        jm = symplectic_j(1)
        f2 = mul(fm, fm)
        check(f"D7 p={pp}: F^T J F = p J, trace {t1}, and #E(F_p^2) = {curve_points(pp, True)} is predicted by tr F^2",
              t1 == expected and chain(tr(fm), jm, fm) == scale(Q(pp), jm)
              and curve_points(pp, True) == pp * pp + 1 - (f2[0][0] + f2[1][1]))
        check(f"D7 p={pp}: height form m^2 + t m n + p n^2 is positive (t^2 < 4p), so both roots have modulus^2 = p",
              t1 * t1 < 4 * pp and all(m * m + t1 * m * n + pp * n * n > 0
                                       for m in range(-9, 10) for n in range(-9, 10) if (m, n) != (0, 0)))
    bad = mat([[0, -5], [1, 5]])
    check("D7 positivity is a separate input: trace 5, p = 5 keeps F^T J F = pJ but m^2+5mn+5n^2 = -1 at (-2,1)",
          chain(tr(bad), symplectic_j(1), bad) == scale(Q(5), symplectic_j(1))
          and (-2) ** 2 + 5 * (-2) * 1 + 5 * 1 ** 2 == -1, True)
    # Newton: n power sums determine a rank-n spectrum
    def elem(ps):
        e = [Q(1)]
        for k in range(1, len(ps) + 1):
            e.append(sum((-1) ** (i - 1) * e[k - i] * ps[i - 1] for i in range(1, k + 1)) / k)
        return e

    sp = [Q(2), Q(2), Q(-1, 3)]
    ps = [sum(z ** k for z in sp) for k in (1, 2, 3)]
    e = elem(ps)
    check("D8 three traces fix a rank-3 spectrum with multiplicity (roots 2, 2, -1/3)",
          e[1:] == [Q(11, 3), Q(8, 3), Q(-4, 3)]
          and all(z ** 3 - e[1] * z * z + e[2] * z - e[3] == 0 for z in sp))
    spectra = ((Q(-1), Q(0), Q(1)), (Q(-8, 7), Q(3, 7), Q(5, 7)))
    first, second = [elem([sum(z ** k for z in roots) for k in (1, 2, 3)]) for roots in spectra]
    check("D8 two rational triples agree on the first two traces but have different determinants",
          first[:3] == second[:3] == [1, 0, -1] and first[3] == 0 and second[3] == Q(-120, 343), True)

    # D9 389-guide/guide.tex:1303-1309,2049-2061.
    x, y = Q(25, 4), Q(75, 8)
    lam = (3 * x * x - 25) / (2 * y)
    check("D9 (25/4, 75/8) lies on y^2 = x^3 - 25x and doubles to x = 1681/144 = (41/12)^2",
          y * y == x ** 3 - 25 * x and lam * lam - 2 * x == Q(1681, 144) == Q(41, 12) ** 2)
    pm = lambda a0, b0: tuple(sum(a0[i] * b0[k - i] for i in range(k + 1)) % 3 for k in range(3))
    check("D9 in F_3[u]/u^3: (1+u)^3 = 1 and (1+u)^-1 = 1 - u + u^2",
          pm((1, 1, 0), pm((1, 1, 0), (1, 1, 0))) == (1, 0, 0) and pm((1, 1, 0), (1, 2, 1)) == (1, 0, 0))
    orbit = {(1, 0, 0), (1, 1, 0), pm((1, 1, 0), (1, 1, 0))}
    check("D9 setting u=0 identifies three distinct translations",
          len(orbit) == 3 and {x[0] for x in orbit} == {1}, True)

    # D10 389-V/paper.tex:24192-24211,24276-24282,24337-24358.
    # Power traces alone do not detect Jordan blocks.
    jordan = mat([[3, 1], [0, 3]])
    power = eye(2)
    tests = []
    for k in range(1, 9):
        power = mul(power, jordan)
        tests.append(power[0][0] + power[1][1] == 2 * 3 ** k
                     and power[0][1] == k * 3 ** (k - 1) != 0)
    check("D10 scalar and Jordan matrices at 3 agree on traces 1..8 but differ off diagonal",
          all(tests), True)

    # P = X^2 - bX + 3. The finer Smith comparison below is derived here.
    def order3(n):
        if not n:
            raise ValueError("valuation at zero")
        k = 0
        while n % 3 == 0:
            k += 1
            n //= 3
        return k

    def v3(x):
        return order3(x.numerator) - order3(x.denominator)

    def least_order(values):
        return min(v3(x) for x in values if x)

    records, windows = {}, {}
    for b in (0, 1):
        r = [0, 1]
        for _ in range(8):
            r.append(b * r[-1] - 3 * r[-2])
        h = mat([[0, -3], [1, b]])
        predicted = mat([[0, 1], [1, b]])
        for j in range(7):
            hankel = mat([r[j:j+2], r[j+1:j+3]])
            rhs = [-r[j+2], -r[j+3]]
            if (hankel != predicted or det(hankel) != -(3 ** j)
                    or app(hankel, [3, -b]) != rhs):
                raise CheckFailed("D10 Hankel recurrence or determinant")
            predicted = mul(predicted, h)
            low = least_order(x for row in hankel for x in row)
            high = v3(det(hankel)) - low
            # Change only the last of the four readings, leaving M_J fixed.
            noisy = app(inv(hankel), [rhs[0], rhs[1] - 3 ** 8])
            precision = least_order([noisy[0] - 3, noisy[1] + b])
            records[b, j] = (low, high, precision)
            if j == 4:
                windows[b] = r[j:j+4]
    check("D10 M_J = M_0 H^J, det = -3^J; balanced Smith exponents at b=0 for J=0..6",
          all(records[0, j][:2] == (j // 2, (j + 1) // 2) for j in range(7)))
    check("D10 equal determinant valuations need not mean equal precision: J=4 has (2,2) vs (0,4)",
          records[0, 4] == (2, 2, 6) and records[1, 4] == (0, 4, 4)
          and all(records[1, j][:2] == (0, j) for j in range(7)), True)
    check("D10 perturbing the last reading by 3^8 attains the largest Smith loss in all 14 systems",
          all(precision == 8 - high for _, high, precision in records.values()))

    def from_window(w):
        return mat([w[:2], w[1:3]])

    stable = []
    for b, window in windows.items():
        high = records[b, 4][1]
        for signs in product((-1, 0, 1), repeat=4):
            w = [x + sign * 3 ** (high + 1) for x, sign in zip(window, signs)]
            m = from_window(w)
            coeff = app(inv(m), [-w[2], -w[3]])
            stable.append(v3(det(m)) == 4 and all(x == 0 or v3(x) >= 1
                                                  for x in (coeff[0] - 3, coeff[1] + b)))
    check("D10 one digit above the largest Smith exponent protects a digit in all 162 perturbed windows",
          len(stable) == 162 and all(stable))
    edge = windows[0].copy()
    edge[1] -= 3 ** records[0, 4][1]
    check("D10 at the largest Smith exponent a shared off-diagonal reading can make M_4 singular",
          det(from_window(edge)) == 0, True)

    # D11 389-XXV/paper.tex:42787-42807,42847-42875. Finite truncations
    # only. For B_L with common parity, take x_L and (x_i-x_L)/2,
    # 2 <= i < L, as independent cyclic coordinates.
    def dual(orders, s):
        q = 2 ** s
        return product(*([x for x in range(q) if d * x % q == 0] for d in orders))

    comparisons = []
    for length in range(2, 6):
        orders = [2 ** length] + [2 ** (i - 1) for i in range(2, length)]
        for s in (1, 2):
            for step in range(1, length + 1):
                q = 2 ** s
                reductions = {tuple(x % q for x in f) for f in dual(orders, s + step)}
                kills = {f for f in dual(orders, s)
                         if all(x * (d // gcd(d, 2 ** step)) % q == 0 for d, x in zip(orders, f))}
                comparisons.append(reductions == kills)
    check("D11 finite dual lift images equal the annihilators of B_L[2^r] (L=2..5, s=1,2, r=1..L)",
          len(comparisons) == 28 and all(comparisons))
    # At order L the last projection lifts the common parity. At L+1
    # every lift on B_L would take only even values. Enlarging L changes B_L.
    projections = []
    for length in range(2, 6):
        tuples = product(*(range(2 ** i) for i in range(1, length + 1)))
        common = [x for x in tuples if all(y % 2 == x[0] for y in x)]
        orders = [2 ** length] + [2 ** (i - 1) for i in range(2, length)]
        parity = (1,) + (0,) * (len(orders) - 1)
        at_order, above_order = [
            {tuple(y % 2 for y in f) for f in dual(orders, k)}
            for k in (length, length + 1)
        ]
        projections.append(len(common) == 2 ** (length + (length-1)*(length-2)//2)
                           and {x[-1] for x in common} == set(range(2 ** length))
                           and all(x[-1] % 2 == x[0] for x in common)
                           and at_order == {parity, (0,) * len(orders)}
                           and above_order == {(0,) * len(orders)})
    check("D11 common parity lifts through order L but fails at L+1 on each fixed B_L", all(projections))
    e2 = (0, 2, 0)  # A torsion element also in the infinite product after padding with zeros.
    check("D11 second projection cannot lift to order 3 although third projection lifts parity",
          e2[1] % 2 == e2[2] % 2 and e2[1] != e2[2] % 4
          and 2 * e2[1] % 4 == 0 and all(y % 4 != e2[1] for y, in dual([2], 3)), True)

    # D12: origin cancellation in 389-XI/paper.tex:406-446. Compare the
    # invertible case with one nonunit Smith factor in a derived example.
    modulus = 27
    vectors = list(product(range(modulus), repeat=2))
    truth = (17, 8)
    ref = (4, 7)

    def read(row, vec, origin):
        return (origin - sum(a * b for a, b in zip(row, vec))) % modulus

    def fiber(factor):
        # Differences have matrix [[1,1],[0,factor]]. A single unknown
        # offset is shared by the reference and both readings.
        rows = [(ref[0] + 1, ref[1] + 1), (ref[0], ref[1] + factor)]

        def delta(vec, origin):
            return tuple((read(ref, vec, origin) - read(row, vec, origin)) % modulus
                         for row in rows)

        images = {delta(truth, y) for y in range(modulus)}
        return [v for v in vectors if delta(v, 0) in images] if len(images) == 1 else []

    check("D12 varying the origin over all 27 residues leaves a unique solution for unit differences",
          fiber(1) == [truth])
    ambiguous = fiber(9)
    check("D12 a nonunit difference leaves 9 solutions with only one guaranteed ternary digit",
          len(ambiguous) == 9 and {y % 3 for _, y in ambiguous} == {truth[1] % 3}
          and len({y % 9 for _, y in ambiguous}) == 3, True)
    # With z=(x+y,y), target a*x+b*y has second coefficient b-a.
    check("D12 all 729 linear targets: uniqueness iff 9 divides the second Smith-coordinate coefficient",
          all((len({(a*x+b*y) % modulus for x, y in ambiguous}) == 1) == ((b-a) % 9 == 0)
              for a, b in vectors))


# ---------------------------------------------------------------- GR. visibility

def section_gr():
    head("GR. FORMATION AND CONCEALMENT (390-VI, finite models only)")

    # GR1: 390-VI/main.tex:648-691. In the leading quartic at xi = 0 use a = b-B-v^2.
    # Four times the arrival potential is z^4 - 2*a*z^2. Stationary values
    # at +/-sqrt(a) bifurcate only for a > 0. At a = 0 the minimum is unique.
    potential = {(4, 0): 1, (2, 1): -2}
    factor = {(2, 0): 1, (0, 1): -1}
    check("GR1 quartic: 4V + a^2 = (z^2 - a)^2 and d(4V)/dz = 4z(z^2 - a)",
          poly_add(potential, {(0, 2): 1}) == poly_mul(factor, factor)
          and poly_d(potential, 0) == poly_mul({(1, 0): 4}, factor))
    check("GR1 before splitting (a < 0) the Hessian 12z^2 - 4a is strictly positive",
          poly_d(poly_d(potential, 0), 0) == {(2, 0): 12, (0, 1): -4}, True)
    # At lambda = 1, v = 3/5, the minimizing z values are opposite.
    # dV/dxi = -z so the slope jump has magnitude 8/5.
    def potential_value(z, v):
        return sum(c * z ** i * (1 - v ** 2) ** k for (i, k), c in potential.items())

    v, z = Q(3, 5), Q(4, 5)
    check("GR1 split minimum: opposite slopes, jump squared = 4(lambda - v^2)",
          potential_value(z, v) == potential_value(-z, v) == -(1 - v ** 2) ** 2
          < potential_value(0, v) and (z - (-z)) ** 2 == 4 * (1 - v ** 2))
    check("GR1 at the arc endpoints a = 0 the two branches coincide",
          {k: c for k, c in potential.items() if k[1] == 0} == {(4, 0): 1}
          and all(potential_value(z, end) > potential_value(0, end) for end in (-1, 1)), True)

    # GR2: 390-VI/main.tex:166-191,238-257. Tabulate black interior, completeness,
    # hidden tails from the sign tests. C-b models only the sign of the gap.
    cases = [(-1, (False, False, False)), (0, (False, False, False)),
             (Q(1, 2), (True, False, False)), (1, (True, True, False)),
             (2, (True, True, True))]
    def phase(b, birth, contact):
        gap = contact - b
        return b > birth, gap <= 0, gap < 0

    check("GR2 five regimes with both equalities in two increasing affine charts",
          all(phase(birth + t * (contact - birth), birth, contact) == row
              for birth, contact in ((Q(-3), Q(4)), (Q(2), Q(201, 100)))
              for t, row in cases))
    # Neither the black region nor completeness distinguishes b = C from b > C.
    rows = [phase(t, Q(0), Q(1)) for t, _ in cases]
    check("GR2 no truth table on black interior and completeness detects hidden tails",
          not any(all(rule[2 * black + complete] == hidden for black, complete, hidden in rows)
                  for rule in product((False, True), repeat=4)), True)

    # GR3: 390-VI/main.tex:27250-27289. Finite analogue of a curved fixed-observation
    # slice. Five time bins, T = first bin, D = sum, I = squared norm. Use
    # an unobserved contrast as threshold parameter, not a spacetime model.
    def bins(t):
        u, w = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)
        return [Q(1), u, -u, w, -w]

    arc = [bins(Q(i, 6)) for i in range(-5, 6)]
    readings = {(n[0], sum(n), nsq(n)) for n in arc}
    states = {phase(n[3], Q(-3, 5), Q(3, 5)) for n in arc}
    check("GR3 one fixed (linear reading, memory, energy) gives all four distinct phase triples",
          readings == {(1, 1, 3)} and states == set(rows)
          and {n[3] for n in arc} >= {Q(-3, 5), Q(3, 5)})
    pairs = [(x, y) for i, x in enumerate(arc) for y in arc[:i]]
    check("GR3 every nontrivial chord midpoint loses energy by a quarter of squared distance",
          all(nsq([(a + b) / 2 for a, b in zip(x, y)]) ==
              3 - nsq([a - b for a, b in zip(x, y)]) / 4 < 3 for x, y in pairs), True)


# ---------------------------------------------------------------- E. similitudes

def section_e():
    head("E. SIMILITUDE TEST: phi^* omega = c omega, and what separates the families")
    j = symplectic_j(1)
    s = Q(3)                       # length factor sigma = s^4
    newt = mat([[s ** 4, 0], [0, s ** -2]])           # x -> sigma x, v -> sigma^(-1/2) v
    check("E1 Newtonian similarity: omega scales by sigma^(1/2), time by sigma^(3/2) (Kepler)",
          chain(tr(newt), j, newt) == scale(s ** 2, j) and (s ** 6) ** 2 == (s ** 4) ** 3)
    unit = scale(1 / s, newt)
    check("E1 normalised to determinant 1 it is diag(s^3, s^-3): hyperbolic, real exponents +3/4 and -3/4",
          unit == mat([[s ** 3, 0], [0, s ** -3]]) and det(unit) == 1)
    defect = lambda f0: add(chain(tr(unit), f0, unit), f0, -1)
    da, db, dd0 = (defect(mat(b0)) for b0 in ([[1, 0], [0, 0]], [[0, 1], [1, 0]], [[0, 0], [0, 1]]))
    check("E1 for one pair, invariant symmetric forms are multiples of x*v only (indefinite), so no positive form is preserved",
          da[0][0] != 0 and dd0[1][1] != 0 and da[1][1] == dd0[0][0] == 0 and db == mat([[0, 0], [0, 0]]))
    rot = mat([["3/5", "4/5"], ["-4/5", "3/5"]])
    tens = scale(Q(2), rot)        # model of pullback: e^(x/2) times a unitary, e^x = 4
    check("E2 curve-type similitude: scales omega and a positive form by the same factor 4",
          chain(tr(tens), j, tens) == scale(Q(4), j) and mul(tr(tens), tens) == scale(Q(4), eye(2)))
    cp = charpoly(scale(Q(1, 2), tens))
    check("E2 normalised it is orthogonal: eigenvalues on the unit circle (trace^2 < 4, det 1)",
          cp[2] == 1 and cp[1] ** 2 < 4)
    # E3: 390-IV/main.tex:12096-12106 (contact) vs 390-IV/main.tex:1771-1810
    # (same-chamber formal transpose N = c G^-1 M^T G on paired blocks).
    j4 = symplectic_j(2)
    w = mul(shear_q([[1, 2], [2, -1]]), tr(shear_q([[0, 1], [1, 3]])))
    m = scale(Q(1, 2), w)
    c = charpoly(m)
    mult = Q(1, 4)
    check("E3 conformal pairing in dimension 4: roots pair to product 1/4",
          chain(tr(m), j4, m) == scale(mult, j4)
          and c[4] == mult ** 2 * c[0] and c[3] == mult * c[1])
    g = mat([[2, 1], [1, 3]])
    msh = mat([[5, 1], [0, 2]])
    nex = scale(mult, chain(inv(g), tr(msh), g))
    ok = all(dot(app(tr(g), u), app(nex, v)) == mult * dot(app(tr(g), app(msh, u)), v)
             for u in ([Q(1), Q(0)], [Q(0), Q(1)]) for v in ([Q(1), Q(0)], [Q(0), Q(1)]))
    cs, cx = charpoly(msh), charpoly(nex)
    check("E3 Green identity on paired blocks gives spec N = c spec M for c = 1/4",
          ok and cx[1] == mult * cs[1] and cx[2] == mult ** 2 * cs[2])
    check("E3 inverse transpose fails the same-chamber Green identity",
          mul(g, scale(mult, chain(inv(g), tr(inv(msh)), g))) != scale(mult, mul(tr(msh), g)), True)
    con = scale(Q(1, 2), mat([["3/5", "4/5"], ["-4/5", "3/5"]]))
    check("E4 loophole: a conformally symplectic return with c = 1/4 contracts every direction (det = 1/4)",
          chain(tr(con), j, con) == scale(Q(1, 4), j) and mul(tr(con), con) == scale(Q(1, 4), eye(2))
          and det(con) == Q(1, 4))
    check("E4 an unrescaled symplectic return cannot: product of its roots is 1",
          det(scale(Q(2), con)) == 1, True)
    dd = mat([["1/2", 0, 0], [0, "1/3", 0], [0, 0, "1/5"]])
    basis = [mat([[0, 1, 0], [-1, 0, 0], [0, 0, 0]]), mat([[0, 0, 1], [0, 0, 0], [-1, 0, 0]]),
             mat([[0, 0, 0], [0, 0, 1], [0, -1, 0]])]
    facs = {next(z / y for a0, b0 in zip(chain(tr(dd), b, dd), b) for z, y in zip(a0, b0) if y) for b in basis}
    check("E5 unequal damping scales three coordinate two-forms differently",
          facs == {Q(1, 6), Q(1, 10), Q(1, 15)} and
          all(any(chain(tr(dd), form, dd) == scale(c0, form) for c0 in facs) for form in basis), True)
    damp4 = mat([["1/2", 0, 0, 0], [0, "1/3", 0, 0], [0, 0, "1/6", 0], [0, 0, 0, "1/4"]])
    check("E5 strict damping can preserve a symplectic form up to scale",
          chain(tr(damp4), j4, damp4) == scale(Q(1, 12), j4), True)


# ----------------------------------------------------- Reversible delayed control

def section_cost():
    head("F. REVERSIBLE DELAYED CONTROL (integer model)")

    # x_0 is the first digit. After d warm-up steps, every step exports
    # the dropped digit, sensed as the residue of a delayed plant state.
    for a, d in product((2, 3), range(3)):
        e = a ** (d + 1)
        records, final, outputs = set(), set(), set()
        valid = True
        n = d + 3
        for digits in product(range(a), repeat=n + 1):
            states, archive = [digits[0]], []
            for i, f in enumerate(digits[1:]):
                drop = states[i - d] % a if i >= d else 0
                if i >= d:
                    archive.append(drop)
                x = a * states[i] - e * drop + f
                valid = valid and 0 <= x < e
                states.append(x)
            suffix = tuple((states[-1] // a ** k) % a for k in range(d, -1, -1))
            valid = valid and tuple(archive) + suffix == digits
            records.add(tuple(archive))
            final.add(states[-1])
            outputs.add((tuple(archive), states[-1]))
        check(f"F1 gain {a}, delay {d}: exact reconstruction and sharp archive bound",
              valid and len(records) == a ** (n - d) and len(final) == e
              and len(outputs) == e * len(records) == a ** (n + 1))
        check(f"F1 gain {a}, delay {d}: erasing the archive destroys injectivity",
              len(final) < len(outputs), True)

    # For sorted distinct states, consecutive shifted intervals of fresh
    # disturbances add at least A points each if m >= A. Test all nonempty
    # subsets, including holes and negative states. A common command translates.
    def surplus(a, m, states):
        return len({a * x + f for x in states for f in range(m)}) - a * len(states)

    parts = [[i - 3 for i in range(7) if mask & (1 << i)] for mask in range(1, 128)]
    check("F2 for m >= A the minimum cardinality surplus is m-A on all subsets tested",
          all(min(surplus(a, m, part) for part in parts) == m - a
              for a in (2, 3, 4) for m in range(a, a + 4)))
    check("F2 below m = A the bound fails for adjacent states",
          all(surplus(a, a - 1, [0, 1]) < -1 for a in (2, 3, 4)), True)


def main():
    COUNT.update(total=0, control=0)
    print("Exact finite witnesses for the December 31 operator families")
    print("Exact integer and rational arithmetic. Scope limited to finite witnesses.")
    for sec in (section_a, section_b, section_c, section_d, section_gr, section_e, section_cost):
        sec()
    print(f"\nALL CHECKS PASSED: {COUNT['total']} total, {COUNT['control']} negative controls")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailed as exc:
        print(f"FAILED: {exc}")
        sys.exit(1)
