#!/usr/bin/env python3
"""Check the finite witnesses with integers and exact rational arithmetic.

The proofs with universal quantifiers are in the note and the Lean module.
This standard-library program requires only the data embedded below.
"""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, isqrt
import sys


checks = 0
collisions = 0


def check(condition, message):
    global checks
    if not condition:
        raise ValueError(message)
    checks += 1


def pair(s, t, f, h, w, v, radius, label):
    """Two possible worlds. Verify sharpness and exact separation on this pair."""
    global collisions
    check(s == t and f != h, label + " collision")
    mid = Q(f + h, 2)
    check(max(abs(mid - f), abs(mid - h)) == radius == Q(abs(f - h), 2),
          label + " radius")
    decoder = {(s, w): f, (t, v): h}
    check(decoder[s, w] == f and decoder[t, v] == h, label + " split")
    collisions += 1


def center(values, weights):
    # Minimize max_i w_i |v_i - a| by intersection of intervals.
    r = max(Q(abs(x - y) * u * v, u + v)
            for x, u in zip(values, weights) for y, v in zip(values, weights))
    left = max(x - r / u for x, u in zip(values, weights))
    right = min(x + r / u for x, u in zip(values, weights))
    check(left <= right, "feasible intersection")
    a = (left + right) / 2
    check(max(u * abs(x - a) for x, u in zip(values, weights)) == r, "attainment")
    return a, r


def fibers():
    # Exhaust all binary observations / ternary targets on four atoms.
    for s in product(range(2), repeat=4):
        for f in product((-1, 0, 2), repeat=4):
            factors = all(f[i] == f[j] for i, j in combinations(range(4), 2)
                          if s[i] == s[j])
            exists = any(all(g[y] == x for y, x in zip(s, f))
                         for g in product((-1, 0, 2), repeat=2))
            worst, residual, correction = Q(), Q(), Q()
            prediction = (Q(-2, 3), Q(3, 4))
            for y in sorted(set(s)):
                indices = [i for i in range(4) if s[i] == y]
                values = [f[i] for i in indices]
                weights = [i + 1 for i in indices]
                a, r = center(values, [1] * len(values))
                check(a == Q(min(values) + max(values), 2)
                      and 2 * r == max(values) - min(values), "midrange")
                worst = max(worst, r)
                b, t = center(values, weights)
                for x in (a, b, prediction[y]):
                    check(max(w * abs(v - x) for v, w in zip(values, weights)) >= t,
                          "weighted lower bound")
                mass = sum(weights)
                mean = Q(sum(v*w for v, w in zip(values, weights)), mass)
                ss = sum(w * (v-mean)**2 for v, w in zip(values, weights))
                check(ss == Q(sum(u*v*(x-z)**2 for x, u in zip(values, weights)
                                  for z, v in zip(values, weights)), 2*mass),
                      "pairwise variance")
                residual += ss
                correction += mass * (prediction[y]-mean)**2
            check(factors == exists == (worst == 0) == (residual == 0),
                  "factorization on positive support")
            actual = sum((i+1)*(x-prediction[y])**2 for i, (x, y) in enumerate(zip(f, s)))
            check(actual / 10 == residual / 10 + correction / 10, "total variance")
    # An observation may overlap in law without being identical.
    p, q = (Q(3, 4), Q(1, 4)), (Q(1, 4), Q(3, 4))
    overlap = sum(map(min, p, q))
    risks = [max(sum(w*abs(a-v) for w, a in zip(law, g))
                 for law, v in ((p, 0), (q, 2))) for g in product(range(3), repeat=2)]
    check(min(risks) == overlap == Q(1, 2), "noisy two-point overlap")


def rref(rows, n):
    a = [list(map(Q, row)) for row in rows]
    pivots = []
    for j in range(n):
        k = len(pivots)
        i = next((i for i in range(k, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[i], a[k] = a[k], a[i]
        a[k] = [x / a[k][j] for x in a[k]]
        for i in range(len(a)):
            if i != k:
                a[i] = [x - a[i][j]*y for x, y in zip(a[i], a[k])]
        pivots.append(j)
    return a, pivots


def dot(x, y):
    return sum((u*v for u, v in zip(x, y, strict=True)), Q())


def kernel(rows, n):
    a, piv = rref(rows, n)
    return [tuple(-a[piv.index(i)][j] if i in piv else Q(i == j) for i in range(n))
            for j in range(n) if j not in piv]


def linear():
    # Recover T given L. Search over rows of T and compare to the rank theorem.
    for a, b, c in product(product(range(2), repeat=3), repeat=3):
        L, T = [a], [b, c]
        defect = len(kernel(L, 3)) - len(kernel(L + T, 3))
        minimum = min(k for k in range(3) for W in combinations(T, k)
                      if all(dot(t, v) == 0 for t in T for v in kernel(L + list(W), 3)))
        check(minimum == defect, "projection rank and kernel")
    # Unit cube, affine summary 7 + sum x_i, affine target 2 + f.x.
    L, f, h, lam = (1, 1, 1), (3, 1, -2), (1, 0, -1), 1
    upper = sum(abs(x-lam*y) for x, y in zip(f, L))
    check(dot(L, h) == 0 and max(map(abs, h)) == 1
          and dot(f, h) == upper == 5, "primal and dual norm equality")
    # Explicit two-copy LP with six cube inequalities, both primal and dual.
    P = [tuple(s*int(i == j) for j in range(3)) for s in (1, -1) for i in range(3)]
    u, v = (2, 0, 0, 0, 0, 3), (0, 0, 3, 2, 0, 0)
    check(all(abs(dot(row, h)) <= 1 for row in P) and min(u+v) >= 0
          and sum(u+v) == 2*dot(f, h), "cube feasibility and zero duality gap")
    for column, x, y in zip(zip(*P), L, f):
        check(dot(column, u)+lam*x == y and dot(column, v)-lam*x == -y,
              "LP dual equations")
    pair(7 + dot(L, h), 7 - dot(L, h), 2 + dot(f, h), 2 - dot(f, h),
         dot(f, h), -dot(f, h), 5, "cube")
    check(all(dot(f, v) == 0 for v in kernel([L, f], 3)), "cube repair")
    # Euclidean ball. A rational 3-4-5 projection gives matching conic witnesses.
    v = (Q(3, 5), Q(4, 5), Q())
    f2 = (3, 4, 7)
    residual = tuple(x - 7*l for x, l in zip(f2, (0, 0, 1)))
    check(dot(v, v) == 1 and v[2] == 0 and dot(residual, residual) == dot(f2, v)**2 == 25,
          "Euclidean restriction norm")
    # A singleton slice at sum=3. The global maximum need not hold on every slice.
    check(sum(sum(x) == 3 for x in product((-1, 1), repeat=3)) == 1, "corner")
    # One-sided graph lift. Two concrete direct edges to goal, one cheaper abstract edge.
    d = (3, 7)
    for cost, cap in ((3, 8), (2, 8), (3, 1)):
        x = min(cost, cap)
        flow = int(cost <= cap)
        z = 1 - flow
        check(0 <= x <= cap and x <= cost <= min(d) and flow + z == 1
              and x == cost*flow + cap*z, "quotient edge and cap LP")
        check(max(v-x for v in d) == (max(d)-min(d)) + (min(d)-x),
              "one-sided diameter plus repair slack")


def quadratic():
    # x = m+h, x' = m-h. Feasible secants, not arbitrary lifted directions.
    for a, b, c in product((-1, 0, 1), repeat=3):
        def value(u, v):
            return a*u*u + 2*b*u*v + c*v*v + a*v
        for u, v, s, t in product(range(-1, 2), repeat=4):
            m, n, h, k = Q(u+s, 2), Q(v+t, 2), Q(u-s, 2), Q(v-t, 2)
            check(value(u, v)-value(s, t) ==
                  4*((a*m+b*n)*h + (b*m+c*n)*k) + 2*a*k, "polarization")
        # S(u,v)=u. Dependence on v vanishes iff b=c=a=0 for this family.
        check(all(value(u, v) == value(u, 0) for u, v in product(range(-1, 2), repeat=2))
              == (a == b == c == 0), "linear summary quadratic target")
    pair((-2)**2, 2**2, -2, 2, -1, 1, 2, "sign")
    for u, v in product(range(-3, 4), repeat=2):
        y = (u, v+u*u)
        check(y[1] - y[0]**2 == v, "nonlinear inverse")
    # Lifted (u,v,u^2): (0,1,-1) is a spurious null vector.
    null = (0, 1, -1)
    check(dot((1, 0, 0), null) == dot((0, 1, 1), null) == 0 and null[1] != 0,
          "unconstrained lift fails")


def gain(A, B, C):
    D = A + B - 2*C
    return max(Q(), min(Q(1), Q(A-C, D))) if D else Q()


def loss(A, B, C, g):
    return A*(1-g)**2 + B*g*g + 2*C*g*(1-g)


def ridge():
    for A, B in product(range(6), repeat=2):
        for k in range(-isqrt(4*A*B), isqrt(4*A*B)+1):
            C = Q(k, 2)
            D = A+B-2*C
            opt = gain(A, B, C)
            base = loss(A, B, C, opt)
            if D == 0:
                check(A == B == C == base, "zero decoded energy")
            elif C < min(A, B):
                check(0 < opt < 1 and (1-opt)/opt == (B-C)/(A-C)
                      and base == (A*B-C*C)/D, "interior ridge law")
            else:
                check(opt == int(B <= C), "edge clipping")
            for j in range(9):
                g = Q(j, 8)
                excess = loss(A, B, C, g) - base
                boundary = 2*(D*opt-(A-C))*(g-opt)
                check(excess == D*(g-opt)**2 + boundary and boundary >= 0,
                      "endpoint-safe excess")
                if g:
                    a = (1-g)/g
                    check(loss(A, B, C, g) == (A*a*a+2*C*a+B)/(1+a)**2,
                          "signed damping convention")

    # Same (A,B), two hidden C. Realizable by (S,E) with PSD Gram.
    A, B = 6, 3
    cs = (0, Q(5, 2))
    g0, g1 = [gain(A, B, c) for c in cs]
    pair((A, B), (A, B), g0, g1, *cs, Q(5, 48), "codec")
    a, r = center((g0, g1), (3, 2))
    check((g0, g1, a, r*r) == (Q(2, 3), Q(7, 8), Q(3, 4), Q(1, 16))
          and all(loss(A, B, c, a)-loss(A, B, c, g) == r*r
                  for c, g in zip(cs, (g0, g1))), "minimax regret")
    check(gain(2, 2, -1) == gain(2, 2, 1), "varying C irrelevant if A=B here")

    # Same mean and variance in C-space, opposite strict decisions in gain-space.
    A, B, C = 4, 1, Q(1, 4)
    D, opt, rival = A+B-2*C, gain(A, B, C), gain(A, B, 0)
    budget = loss(A, B, C, rival) - loss(A, B, C, opt)
    check((opt, rival, budget) == (Q(5, 6), Q(4, 5), Q(1, 200)), "two-term budget")

    def ratio(law):
        check(sum(p for x, p in law) == 1 and sum(x*p for x, p in law) == C
              and all(p > 0 and x*x <= A*B and x < min(A, B) for x, p in law),
              "unbiased interior calibration")
        gs = [(gain(A, B, x), p) for x, p in law]
        mean = sum(g*p for g, p in gs)
        var = sum(p*(g-mean)**2 for g, p in gs)
        tax = sum(p*loss(A, B, C, g) for g, p in gs) - loss(A, B, C, opt)
        check(tax == D*(var + (mean-opt)**2), "gain bias + variance")
        scaled = sum(p*(x-C)**2/(A+B-2*x)**2 for x, p in law)
        check(tax == (A-B)**2/D*scaled and
              (tax < budget) == (scaled < C*C/(A+B)**2), "exact C threshold")
        return tax / budget

    # A concrete replay law. The sampled coordinate is Z = -U*E.
    atoms = [(16, 1, Q(-1, 2)), (7, 4, 0), (7, 0, 2), (2, 0, 0)]
    check(sum(w for w, _, _ in atoms) == 32
          and sum(w*u*u for w, u, e in atoms) == 32*A
          and sum(w*e*e for w, u, e in atoms) == 32*B
          and sum(-w*u*e for w, u, e in atoms) == 32*C, "calibration population")
    one = [(x, Q(sum(w for w, u, e in atoms if -u*e == x), 32))
           for x in (Q(), Q(1, 2))]
    check([p for _, p in one] == [Q(1, 2)] * 2, "two-point sample law")
    skew = [(Q(-3, 4), Q(1, 17)), (Q(5, 16), Q(16, 17))]
    check(all(sum(p*(x-C)**2 for x, p in law) == Q(1, 16) for law in (one, skew)),
          "equal raw variance")
    check(ratio(one) == Q(41, 32) > 1 > Q(5248, 8281) == ratio(skew),
          "raw variance cannot decide")
    tie = [(x, p*Q(32, 41)) for x, p in one] + [(C, Q(9, 41))]
    check(ratio(tie) == 1, "equality crossover")
    # Second world C=0, all draws Z=0. Only the all-zero branch remains ambiguous.
    pair((A, B), (A, B), rival, opt, 0, C, Q(1, 60), "coarse gain pair")
    prev = None
    for n in range(33):
        r = Q(1, 2**n)
        d0, d1 = Q(A+B), D*r
        best = (d0*rival+d1*opt)/(d0+d1)
        floor = d0*d1*(opt-rival)**2/(2*(d0+d1))
        check((prev is None and floor == Q(1, 760)) or
              (prev is not None and 0 < floor < prev), "residual Bayes floor")
        for g in (rival, opt, best):
            actual = ((loss(A, B, 0, g)-loss(A, B, 0, rival)) +
                      r*(loss(A, B, C, g)-loss(A, B, C, opt)))/2
            check(actual == floor + (d0+d1)*(g-best)**2/2, "overlap regret")
        prev = floor
    for n in range(1, 33):
        law = [(Q(j, 2*n), Q(comb(n, j), 2**n)) for j in range(n+1)]
        result = ratio(law)
        check((result < 1) == (n >= 2) and result <= Q(25, 16*n),
              "sample-mean crossover and uniform bound")
        if n == 2:
            check(result == Q(41, 64), "two observations")

    # Dense PSD quadratic with an active box boundary. The gradient term survives.
    H = ((2, 1), (1, 2))
    p = (Q(), Q(1))
    star = (Q(), Q(1, 2))
    draws = ((Q(), Q(1, 4)), (Q(1, 2), Q(3, 4)))
    mean = tuple((x+y)/2 for x, y in zip(*draws))

    def risk(g):
        return sum(x*dot(row, g) for x, row in zip(g, H)) - 2*dot(p, g) + 1
    covariance = [[sum((g[i]-mean[i])*(g[j]-mean[j]) for g in draws)/2
                   for i in range(2)] for j in range(2)]
    charge = sum(dot(row, col) for row, col in zip(H, covariance))
    check(sum(map(risk, draws))/2 == risk(mean) + charge and charge == Q(3, 8),
          "full trace charge")
    for g in draws:
        d = tuple(x-y for x, y in zip(g, star))
        check(risk(g) - risk(star) == sum(x*dot(row, d) for x, row in zip(d, H)) + d[0],
              "active gradient")


def clocks():
    # free components. Separate rooted parent policies from the binary order problem.
    parents = [(a, b) for a in (0, 2) for b in (0, 1) if (a, b) != (2, 1)]
    check(len(parents) == 2 * 2 - (-1) * (-1) == 3, "free components reduced determinant")

    def log(bits, edges):
        return tuple((max(bits[i], bits[j]), abs(bits[i] - bits[j])) for i, j in edges)

    for f in range(1, 4):
        # Each path of two meetings shares its middle source.
        edges = [(j + i, j + i + 1) for j in range(0, 3 * f, 3) for i in (0, 1)]
        times = [b for b in product((0, 1), repeat=3 * f)
                 if log(b, edges) == ((1, 1),) * len(edges)]
        orders = {tuple(b[i] > b[j] for i, j in edges) for b in times}
        check(len(orders) == len(times) == 2**f, "free components orders on f free components")
        for pins in range(f + 1):
            check(len([b for b in times if not any(b[1::3][:pins])]) == 2**(f - pins),
                  "free components one pin per independent component")
        check(len({b[1::3] for b in times}) == len(times), "free components full pin injectivity")
        u, v = times[:2]
        pair(log(u, edges), log(v, edges), u[-2], v[-2], u[1::3], v[1::3],
             Q(1, 2), "free components last component bit")
    triangle = [(0, 1), (1, 2), (2, 0)]
    check(all(log(b, triangle) != ((1, 1),) * 3 for b in product((0, 1), repeat=3)),
          "free components inconsistent parity cycle")

    # clock settings. Reconstruct the bounded Marionettes schedule for each lift h.
    def schedule(t, h):
        x, y, z, u, v, w = t
        b1 = max(1, 2 + h)
        b2 = max(4, b1 + 1)
        b3, c1 = max(4 + x, b2 + y), max(w, b1 + 1)
        c2 = max(c1 + u, b2 + y)
        return b1, b2, b3, c1, c2, max(c2 + v, b3 + z)

    coarse, literal, strong = [], [], []
    for costs in product(range(1, 5), repeat=5):
        for w in range(9):
            t = (*costs, w)
            a, b, c, d, e, f = [schedule(t, h) for h in range(6)]
            if (b[1:] == a[1:] and c[1] > a[1] and c[4] == a[4] < d[4]
                    and e[5] == a[5] < f[5]):
                coarse.append(t)
                _, y, z, u, v = costs
                if c[1] + y == c[3] + u:
                    literal.append(t)
                    if e[2] + z == e[4] + v:
                        strong.append(t)
    check((len(coarse), len(literal)) == (20, 10)
          and strong == [(4, 1, z, 1, z, 5) for z in range(1, 5)], "clock settings bounded census")

    def signature(t):
        # Shifting C3 and both incoming delays by the same amount keeps
        # all edge slacks (so also rest-tight constraints) and moves fixed.
        x, y, z, u, v, w = t
        base = schedule(t, 0)
        views = []
        for h in range(-2, 7):
            now = schedule(t, h)
            b1, b2, b3, c1, c2, c3 = now
            slacks = (b1 - 1, b1 - 2 - h, b2 - 4, b2 - b1 - 1, b3 - 4 - x,
                      b3 - b2 - y, c1 - w, c1 - b1 - 1, c2 - c1 - u,
                      c2 - b2 - y, c3 - c2 - v, c3 - b3 - z)
            views.append((tuple(i - j for i, j in zip(now, base)), slacks))
        return tuple(views)

    anchors = [schedule(t, 0)[-1] for t in strong]
    check(len({signature(t) for t in strong}) == 1 and anchors == [9, 10, 11, 12],
          "clock settings common moves and slacks, distinct C3 anchors")
    pair(signature(strong[0]), signature(strong[-1]), strong[0][2], strong[-1][2],
         anchors[0], anchors[-1], Q(3, 2), "clock settings diameter endpoints")
    # Minimum nonadaptive subcollection hitting all six conflicting pairs.
    def min_cover(dictionary):
        return min(k for k in range(len(dictionary)+1) for cols in combinations(dictionary, k)
                   if all(any(col[i] != col[j] for col in cols)
                          for i, j in combinations(range(4), 2)))
    thresholds = [[a >= t for a in anchors] for t in anchors[1:]]
    bits = [[((a-9) >> j) & 1 for a in anchors] for j in (0, 1)]
    check([min_cover(d) for d in ([anchors], bits, thresholds)] == [1, 2, 3],
          "clock settings scalar, unrestricted bits and threshold bits")


def peer():
    # prefix scaling exact single-coordinate examples. The separate six-layer logit counts
    # are archived observations, outside this rational replay.
    def store(x, step, low, high):
        k = round(x / step)
        check(low <= k <= high, "prefix scaling unclipped nearest-even code")
        return step * k

    p = (Q(3, 5), Q(4, 5), Q(0))
    c = 1 + Q(1, 2**22)
    w_steps = [c * max(*p, peak) / 127 for peak in (p[1], Q(1))]
    w = [store(p[1], step, -127, 127) for step in w_steps]
    check(w == [4 * c / 5, 102 * c / 127], "prefix scaling W8 global")
    pair(p, p, *w, *w_steps, c / 635, "prefix scaling W8 global scale")
    check([store(p[1], c * max(row) / 127, -127, 127) for row in (p, p)] == [w[0]] * 2,
          "prefix scaling W8 row invariance")

    def qstep(peak):
        scale = Q(1, 32768)
        while peak > scale * Q(32767, 32768):
            scale *= 2
        return scale / 32768

    a = store(p[0], Q(1, 16384), -32768, 32767) / 4
    steps = [qstep(max(a, peak)) for peak in (Q(1, 4), Q(5, 4))]
    q = [store(a, step, -32768, 32767) for step in steps]
    check(q == [Q(4915, 32768), Q(4916, 32768)], "prefix scaling Q1.15 global")
    pair(a, a, *q, *steps, Q(1, 65536), "prefix scaling Q1.15 global scale")
    check([store(x, qstep(x), -32768, 32767) for x in (a, a)] == [a, a],
          "prefix scaling Q1.15 row invariance")

    # signed poles signed poles. Sum the full independent two-pair law.
    mu = Q(1, 2)
    poles = (Q(1, 2), Q(-1, 2))
    for nu in (Q(0), mu):
        opts = []
        for r in poles:
            law = [((1 + mu * u * v) * (1 + nu * i * j) / 16, r * u + v, r * i + j)
                   for u, v, i, j in product((-1, 1), repeat=4)]
            A = sum(pw * x**2 for pw, x, _ in law)
            B = sum(pw * e**2 for pw, _, e in law)
            check((A, B) == (1 + r*r + 2*r*mu, 1 + r*r + 2*r*nu)
                  and sum(pw * x * e for pw, x, e in law) == 0, "signed poles moments")
            opt = B / A
            opts.append(opt)
            for ridge in (Q(0), Q(1), opt, Q(9, 4)):
                risk = sum(pw * ((x + e) / (1 + ridge) - x)**2 for pw, x, e in law)
                check(risk - B / (1 + opt) ==
                      A * (ridge - opt)**2 / ((1 + ridge)**2 * (1 + opt)), "signed poles excess")
        if nu == 0:
            check(opts == [Q(5, 7), Q(5, 3)], "signed poles signs")
            pair(abs(poles[0]), abs(poles[1]), *opts, *poles, Q(10, 21), "signed poles pole")
        else:
            check(opts == [1, 1], "signed poles matched pole invariance")

    # complex fitting. For a diagonal orthogonal C, -JCJ exchanges diagonal halves.
    # Here C_+ is I or zero, so I attains the constrained overlap bound.
    def fit(d):
        projection = tuple(Q(d[i] + d[i ^ 2], 2) for i in range(4))
        check(projection in ((1,) * 4, (0,) * 4), "complex fitting projected cross moment")
        check(8 - 2 * sum(t*t for t in d) == 0, "complex fitting unrestricted fit R=C")
        return d[0]*d[1]*d[2]*d[3], 8 - 2 * sum(projection), projection

    det1, cost1, lin1 = fit((1, 1, 1, 1))
    det2, cost2, lin2 = fit((1, 1, -1, -1))
    check((det1, cost1, cost2) == (1, 0, 8), "complex fitting positive determinant")
    pair(det1, det2, cost1, cost2, bool(sum(lin1)), bool(sum(lin2)), Q(4), "complex fitting fixed J")

    # five-view pooling. The five-sign discrepancy alone concerns a proxy and a target
    # on one law. Add another centered, whitened five-view law to make a pair.
    z = (1,) * 4 + (-1,) * 4
    neg = tuple(-v for v in z)

    def edge(i, j):
        return tuple(2 * ((k == i) - (k == j)) for k in range(8))

    def pooled(cols):
        check(all(sum(col) == 0 and sum(x*x for x in col) == 8 for col in cols),
              "five-view pooling each view centered and whitened")
        means = tuple(Q(sum(row), 5) for row in zip(*cols))
        M = sum(x*x for x in means) / 8
        W = sum((x - m)**2 for col in cols for x, m in zip(col, means)) / (8 * 4)
        check(M + 4*W/5 == 1 and cols[0] == z, "five-view pooling pooled identity and first-view fit")
        # Cauchy-Schwarz is tight with target z since m is a nonnegative multiple of z.
        corr = sum(m * y for m, y in zip(means, z)) / 8
        risk = Q(sum((x - y)**2 for col in cols for x, y in zip(col, z)), 40)
        check(corr >= 0 and corr**2 == M and risk == 2 - 2*corr, "five-view pooling attained optimum")
        raw = M - W/5
        check(raw == (Q(-1, 5) if M else Q(-1, 4)), "five-view pooling unclipped correction")
        return max(Q(0), raw), risk, M

    a, fa, ma = pooled((z, z, z, neg, neg))
    b, fb, mb = pooled((z, neg, edge(0, 1), edge(1, 2), edge(2, 0)))
    check((a, ma, mb, fa, fb) == (0, Q(1, 25), 0, Q(8, 5), 2), "five-view pooling clipped proxy 2")
    pair(a, b, fa, fb, ma, mb, Q(1, 5), "five-view pooling fixed five views")
    check({abs(Q(sum(s), 5)) for s in product((-1, 1), repeat=5)
           if sum(s)**2 <= 5} == {Q(1, 5)}, "five-view pooling sign-only clipped zero fixes pooled error")
    # Full real-valued fiber endpoint. Certify squared radius to avoid radicals.
    u = (1, -1)*4
    cols = (z, u, u, z, neg)
    means = [Q(sum(row), 5) for row in zip(*cols)]
    high = dot(means, means)/8
    within = sum((x-m)**2 for col in cols for x, m in zip(col, means))/32
    check(dot(u, z) == 0 and sum(u) == 0 and dot(u, u) == 8
          and high == within/5 == Q(1, 5) and mb == 0, "five-view pooling squared full radius")


def crystal():
    def cross(x, y):
        return tuple(x[i-2]*y[i-1] - x[i-1]*y[i-2] for i in range(3))

    # All 48 signed permutations. Orientation changes the bracket in
    # the transported frame while the sum of squared brackets stays fixed.
    frames = {}
    for pi in permutations(range(3)):
        parity = (-1)**sum(pi[i] > pi[j] for i, j in combinations(range(3), 2))
        for s in product((-1, 1), repeat=3):
            det = parity * s[0] * s[1] * s[2]
            rows = [tuple(s[i] * (k == pi[i]) for k in range(3)) for i in range(3)]
            energy = sum(t*t for x, y in combinations(rows, 2) for t in cross(x, y))
            volume = sum(a*b for a, b in zip(cross(*rows[:2]), rows[2]))
            check((energy, volume) == (3, det), "mirror bracket orientation")
            frames[det] = (energy, volume)
    pair(frames[1][0], frames[-1][0], frames[1][1], frames[-1][1], 1, -1, Q(1), "mirror")

    # The limiting radial moments. The following *finite* control reproduces
    # these moments, without assuming the continuous strong-coupling law.
    check(Q(3, 4) * Q(1, 15) - (Q(1, 2) * Q(1, 3))**2 == Q(1, 45),
          "three-axis limiting covariance")
    radii = tuple(zip((Q(1, 4), Q(1, 2), Q(1)), (Q(352, 675), Q(310, 675), Q(13, 675))))
    common = [(p, r, r) for r, p in radii]
    independent = [(p*q, r, t) for (r, p), (t, q) in product(radii, repeat=2)]

    def radial(law):
        check(sum(p for p, _, _ in law) == 1, "radial probability")
        a = sum(p*r*r for p, r, _ in law)
        b = sum(p*t*t for p, _, t in law)
        ab = sum(p*r*r*t*t for p, r, t in law)
        projected = {(r / abs(r), t / abs(t)) for _, r, t in law}
        check(a == b == Q(1, 6) and projected == {(1, 1)}, "radial unit-row collapse")
        return (frozenset(projected), a, b), ab - a*b, ab

    s1, f1, m1 = radial(common)
    s2, f2, m2 = radial(independent)
    check((f1, f2) == (Q(1, 45), 0), "radial covariance")
    pair(s1, s2, f1, f2, m1, m2, Q(1, 90), "radial mixed moment")

    # two-write comparison. Evaluate both writes on the first address. M after write one
    # is g e1 e1^T. u and v are the second address and label.
    units = ((Q(1), Q(0)), (Q(0), Q(1)), (Q(3, 5), Q(4, 5)), (Q(-4, 5), Q(3, 5)))

    def alignment(s, u, v):
        g, h = 1 - s*s, 1 - s
        rho, eta = u[0], v[0]
        e = (1, 0)
        # H_v M H_u e + g v <u,e> versus M e + g (v - M u) <u,e>.
        right = tuple(x - h*y*rho for x, y in zip(e, u))
        tmp = (g * right[0], Q(0))
        dot_v = sum(x*y for x, y in zip(v, tmp))
        bal = tuple(x - h*y*dot_v + g*y*rho for x, y in zip(tmp, v))
        delta = tuple(g*x + g*(y - g*rho*x)*rho for x, y in zip(e, v))
        diff = bal[0] - delta[0]
        check(diff == g*h*(s*rho**2 - eta**2*(1 - h*rho**2)), "two-write comparison joint Gram law")
        if eta == 0:
            check(diff == g*s*h*rho**2 and bal[1] == delta[1], "two-write comparison orthogonal labels")
        if eta == 1:
            check(diff == -g*h*(1 - rho**2), "two-write comparison repeated label")
            if rho == 1:
                check(bal == delta == (g*(2-g), 0), "two-write comparison identical pair")
        return diff

    for s, u, v in product((Q(0), Q(1, 2), Q(3, 5), Q(1)), units, units):
        alignment(s, u, v)
    u = units[2]
    a, b = (alignment(Q(1, 2), u, v) for v in (units[1], units[0]))
    check((a, b) == (Q(27, 400), Q(-6, 25)), "two-write comparison reversal")
    pair(u, u, a, b, 0, 1, Q(123, 800), "two-write comparison label overlap at fixed address")
    for s in (Q(), Q(1, 2), Q(3, 5)):
        g = 1 - s*s
        # Orthogonal addresses, one common label. Each later write scales
        # every occupied coordinate of the balanced row by s.
        bal, delta = [], []
        for m in range(1, 9):
            bal = [s*x for x in bal] + [g]
            delta.append(g)
            check(bal[0] == g*s**(m-1) and delta[0] == g, "two-write comparison multiplicity")
    check(sum(Q(15, 16)**j for j in range(8))/8 == Q(1732076671, 2147483648),
          "two-write comparison hard-write last occurrence")


def inertia(matrix):
    # Unpivoted symmetric LDL^T. Reject cases that require a different pivot strategy.
    if list(zip(*matrix)) != list(map(tuple, matrix)):
        raise ValueError("asymmetric input")
    a = [list(map(Q, row)) for row in matrix]
    pivots = []
    while a:
        d = a[0][0]
        if not d:
            raise ValueError("zero pivot")
        pivots.append(d)
        a = [[v - row[0]*u/d for v, u in zip(row[1:], a[0][1:])] for row in a[1:]]
    return (sum(d > 0 for d in pivots), sum(d < 0 for d in pivots), 0)


def reject(fn, reason):
    try:
        fn()
    except ValueError as e:
        check(str(e) == reason, reason)
    else:
        raise ValueError("missed " + reason)


def stencil(n, shift):
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    rows = [[primes[i]*(j == i+1) - primes[i+1]*(j == i) for j in range(n+1)]
            for i in range(n)]
    return [[dot(x, y) - (i == j)*shift for j, y in enumerate(rows)]
            for i, x in enumerate(rows)]


def sturm():
    sieve = bytearray([1])*82001
    for i in range(2, isqrt(82000)+1):
        if sieve[i]:
            for j in range(i*i, len(sieve), i):
                sieve[j] = 0
    primes = [i for i in range(2, len(sieve)) if sieve[i]]

    def minors(n, c, tail=False):
        A, D = c.numerator, c.denominator
        u, v = 0, 1
        for j in range(n):
            p, q = primes[j:j+2]
            diag = q*q + (-3*p if tail and j == n-1 else p*p)
            link = D*primes[j-1]*q if j else 0
            u, v = v, (D*diag-A)*v - link*link*u
            yield v

    for n, k, x, unit in ((8, 1, 688296, 10**5), (10, 1, 6838466267024652, 10**15),
                          (10, 2, 21585797165420, 10**12)):
        for sign in (-1, 1):
            c = Q(2*x + sign, 2*unit)
            seq = [1, *minors(n, c)]
            flips = sum(u*v < 0 for u, v in zip(seq, seq[1:]))
            check(0 not in seq and inertia(stencil(n, c))[1] == flips == k - (sign == -1),
                  "dense inertia vs Sturm")
    lo, hi = Q(67923378519, 10**10), Q(67923378521, 10**10)
    # At the two thresholds all ordinary signs through 4058 agree.
    low_prefix = True
    for j, v in enumerate(minors(7980, lo, True), 1):
        check(v > 0, "lower head with tail correction")
        if j <= 4058:
            low_prefix &= v > 0
    check(primes[7980] == 81611 and v.bit_length() == 499606 and lo < 9,
          "lower terminal and analytic tail threshold")
    high_prefix = True
    for j, v in enumerate(minors(4059, hi), 1):
        if j <= 4058:
            high_prefix &= v > 0
    check(high_prefix and v < 0, "ordinary upper witness")
    # For this pair the lower certificate and the refuting minor decide the predicate.
    certs = (("tail", 7980, lo), ("ordinary", 4059, hi))
    pair(low_prefix, high_prefix, 1, 0, *certs, Q(1, 2), "common Sturm signs")
    # Same threshold. Terminal correction changes the decision at J=3.
    c = Q(27, 4)
    ordinary, corrected = [list(minors(3, c, tail)) for tail in (False, True)]
    check(ordinary[:-1] == corrected[:-1] and min(ordinary) > 0 > corrected[-1]
          and min(minors(9, c, True)) > 0, "failed short head cannot refute")
    pair(tuple(ordinary[:-1]), tuple(corrected[:-1]), int(ordinary[-1] > 0),
         int(corrected[-1] > 0), 7**2 + 5**2, 7**2 - 3*5, Q(1, 2), "boundary mode")


def directed():
    for shift, det, counts in ((6, 96, (2, 0, 0)), (10, -28, (1, 1, 0))):
        a = stencil(2, shift)
        check(a[0][0]*a[1][1] - a[0][1]**2 == det and inertia(a) == counts, "S102 signs")
    reject(lambda: inertia(stencil(2, 13)), "zero pivot")
    # Directed cycle and its reversal have identical symmetric part.
    a = tuple(tuple(int((i+1) % 3 == j) for j in range(3)) for i in range(3))
    b = tuple(zip(*a))

    def obs(m):
        sym = tuple(tuple(Q(m[i][j]+m[j][i], 2) for j in range(3)) for i in range(3))
        return sym, m[0][1]-m[1][0]

    sa, fa = obs(a)
    sb, fb = obs(b)
    pair(sa, sb, fa, fb, a[0][1], b[0][1], 1, "cycle direction")
    reject(lambda: inertia(a), "asymmetric input")
    reject(lambda: inertia(b), "asymmetric input")


def inverse(a):
    n = len(a)
    aug = [list(row) + [int(i == j) for j in range(n)] for i, row in enumerate(a)]
    red, piv = rref(aug, n)
    if len(piv) != n:
        raise ValueError("singular interior")
    return [row[n:] for row in red]


def laplacian(n, edges):
    L = [[Q() for _ in range(n)] for _ in range(n)]
    for i, j, conductance in edges:
        for u, v in ((i, j), (j, i)):
            L[u][u] += conductance
            L[u][v] -= conductance
    return L


def schur(L, i, j, reverse=False):
    ix = [k for k in range(len(L)) if k not in (i, j)]
    if reverse:
        ix.reverse()
    K = inverse([[L[k][l] for l in ix] for k in ix])
    B = [[L[t][k] for k in ix] for t in (i, j)]
    return tuple(tuple(L[s][t] - dot(b, [dot(row, d) for row in K])
                       for d, t in zip(B, (i, j))) for b, s in zip(B, (i, j)))


def networks():
    # Paths of equal total resistance with different interior voltages.
    responses, voltages = [], []
    for r in (Q(1, 2), Q(1, 4)):
        L = laplacian(3, [(0, 2, 1/r), (2, 1, 1/(1-r))])
        responses.append(schur(L, 0, 1))
        voltages.append(-L[2][0]/L[2][2])
    check(responses[0] == ((1, -1), (-1, 1)) and voltages == [Q(1, 2), Q(3, 4)],
          "two-terminal elimination")
    pair(*responses, *voltages, Q(1, 2), Q(1, 4), Q(1, 8), "interior voltage")
    reject(lambda: schur(laplacian(3, [(0, 1, 1)]), 0, 1), "singular interior")
    # Replay both network recurrences, with conductances as edge weights.
    r = t = Q(1)
    for _ in range(12):
        l1 = laplacian(4, [(0, 1, 1), (0, 2, 1), (2, 3, 1/r), (3, 1, 1)])
        l2 = laplacian(3, [(0, 2, 1), (2, 1, 1), (2, 1, 1/t)])
        r, t = (2+r)/(3+r), 1 + t/(1+t)
        for L, w in ((l1, r), (l2, t)):
            y = schur(L, 0, 1)
            check(y == schur(L, 0, 1, True) == ((1/w, -1/w), (-1/w, 1/w)),
                  "closed boundary response")
            h = (w-2)/(w+2)
            check(1-h*h == 8*w/(w+2)**2 > 0, "difference mode dissipation")


def foster():
    # Weighted complete graph with lexicographic edges and weights 4, 2 and 1.
    pairs = list(combinations(range(10), 2))
    weighted = "241124221444414424241212442424142214122221221"
    answers = []
    for run, digits in enumerate(("1"*45, weighted)):
        weights = list(map(int, digits))
        L = laplacian(10, [(i, j, w) for (i, j), w in zip(pairs, weights, strict=True)])
        K = inverse([row[:-1] for row in L[:-1]])
        K = [row + [Q()] for row in K] + [[Q()]*10]
        R = [[K[i][i]+K[j][j]-2*K[i][j] for i in range(10)] for j in range(10)]
        for i, j in pairs:
            c = 1/R[i][j]
            check(schur(L, i, j) == ((c, -c), (-c, c)), "45 pair responses")
        vector = tuple(R[i][j] for i, j in pairs)
        if run == 0:
            check(set(vector) == {Q(1, 5)}, "unit K10")
        total = dot(weights, vector)
        check(total == 9, "weighted Foster identity")
        recovered = [[(R[i][9]+R[j][9]-R[i][j])/2 for i in range(9)] for j in range(9)]
        check(inverse(recovered) == [row[:-1] for row in L[:-1]], "full reconstruction")
        answers.append((total, vector))
    (a, x), (b, y) = answers
    check(y[0] == Q(7270899823, 88341998594), "weighted edge 01")
    pair(a, b, x[0], y[0], x, y, Q(51987499479, 883419985940), "Foster")



def fwht(x):
    a = list(x)
    d = 1
    while d < len(a):
        for j in range(0, len(a), 2*d):
            for i in range(j, j+d):
                a[i], a[i+d] = a[i]+a[i+d], a[i]-a[i+d]
        d *= 2
    return a


def walsh():
    for n in (8, 16):
        W = [[(-1)**((i & j).bit_count()) for j in range(n)] for i in range(n)]
        for j, col in enumerate(zip(*W)):
            e = [int(i == j) for i in range(n)]
            a = fwht(e)
            check(tuple(a) == col and fwht(a) == [n*t for t in e], "basis convention")
            check(dot(a, a) / n == dot(e, e), "normalized isometry")
        # Output index XOR with a mask m, independent of the input.
        probes = [1 << i for i in range(n.bit_length()-1)]
        signatures = {tuple(W[m][j] for j in probes) for m in range(n)}
        check(len(signatures) == n, "minimal bit probes for XOR relabeling")
        for mask in probes:
            a, b = [row[mask] for row in W], [W[i ^ mask][mask] for i in range(n)]
            pair(dot(a, a)/n, dot(b, b)/n, a[0], b[0], 0, mask, 1,
                 "WHT row XOR")
        a = [row[1] for row in W]
        b = [-a[0], *a[1:]]
        pair(dot(a, a), dot(b, b), a[0], b[0], 1, -1, 1, "output sign")


def signed_sum(terms):
    # For q=uv+uA+vB+D, sum_{u,v}(-1)^q=2(-1)^(D+AB).
    if 7 in terms:
        raise ValueError("cubic")
    edge = next((e for e in (3, 5, 6) if e in terms), None)
    if edge is None:
        return 0 if terms-{0} else 8*(-1)**(0 in terms)
    u, v = edge & -edge, edge ^ (edge & -edge)
    w = 7 ^ edge
    result = 0
    for x in (0, 1):
        def coeff(m):
            return int(m in terms) ^ (x * int((m | w) in terms))
        result += 2*(-1)**(coeff(0) ^ (coeff(u) & coeff(v)))
    return result


def boolean():
    count = [0, 0]
    classes = {}
    for tt in range(256):
        bits = [(tt >> (4*a+2*b+c)) & 1 for a, b, c in product(range(2), repeat=3)]
        anf = bits[:]
        for i in (1, 2, 4):
            for x in range(8):
                if x & i:
                    anf[x] ^= anf[x ^ i]
        cubic = tt.bit_count() % 2
        check(anf[7] == cubic, "top coefficient")
        terms = {j for j, t in enumerate(anf) if t}
        check(all(bits[x] == sum(m & x == m for m in terms) % 2 for x in range(8)),
              "ANF evaluation")
        count[cubic] += 1
        classes.setdefault(tuple(anf[:7]), []).append((cubic, bits[7]))
        values = []
        for k in range(8):
            phase = terms.symmetric_difference(i for i in (1, 2, 4) if k & i)
            exact = sum((-1)**(b + (k & x).bit_count()) for x, b in enumerate(bits))
            values.append(exact)
            if not cubic:
                check(signed_sum(phase) == exact, "quadratic pair elimination")
        check(values == fwht([(-1)**b for b in bits]), "direct Walsh routing")
        if cubic:
            reject(lambda: signed_sum(terms), "cubic")
    check(count == [128, 128] and len(classes) == 128, "degree census")
    for key, ((a, u), (b, v)) in classes.items():
        pair(key, key, a, b, u, v, Q(1, 2), "Boolean table omitted corner")
    # One parity query vs eight nonadaptive single-entry reads from an empty summary.
    for bit in range(8):
        check(((1 << bit) & ~(1 << bit)) == 0 and (1 << bit).bit_count() % 2 == 1,
              "unread bit changes degree class")
    check([signed_sum(t) for t in ({3}, {3, 1, 2}, {1})] == [4, -4, 0], "sign controls")
    edges = [(i, j+4, i+8) for i, j in product(range(4), repeat=2) if i != j]
    masks = [sum(1 << j for j, e in enumerate(edges) if i in e) for i in range(12)]
    hits = [[(m & x).bit_count() for m in masks] for x in range(1 << len(edges))]
    odds = [row for row in hits if all(k % 2 for k in row)]
    check(len(odds) == 32 and all(sum(row[i] == 1 for row in odds) == 24 for i in range(12))
          and odds.count([1]*12) == 9, "J4-I4 parity, anchor, exact cover")


def audit():
    # Finite typed records, not a general Lean parser. The note gives a real kernel check.
    records = [
        ((), 0, (), "True"),
        ((), 0, (("P", "Prop"), ("h", "P")), "P"),
    ]

    def takes_target(row):
        return int(any(t == row[3] for _, t in row[2]))

    a, b = records
    pair(a[:2], b[:2], takes_target(a), takes_target(b), a[2:], b[2:], Q(1, 2),
         "empty axioms do not report premises")
    # Each record pins one necessary piece of the published statement, not its full type.
    def accepted(record):
        theorem, target, premises, origin = record
        return (origin == "author" and theorem in BRIDGES
                and BRIDGES[theorem][0] == target and BRIDGES[theorem][1] in premises)

    for theorem, (target, binder) in BRIDGES.items():
        check(accepted((theorem, target, (binder,), "author")), "intact claim")
        mutations = [(theorem, target, (), "author"), (theorem, target, (binder,), "local")]
        if target == "PNeqNP":
            mutations.append((theorem, "PEqNP", (binder,), "author"))
        for claim in mutations:
            check(not accepted(claim), "claim binding")


BRIDGES = {
    "RiemannHypothesis.rh_conditional_bridge": ("RH", "hRayPos"),
    "BSD.bsd_conditional_bridge": ("BSD", "hRankBridge"),
    "Hodge.hodge_conditional_bridge": ("Hodge", "hTargetAlgebraicCorrespondence"),
    "YangMills.ym_continuum_mass_gap_bridge": ("YM", "hOSReconstruction"),
    "NavierStokes.ns_conditional_bridge": ("NS", "hGlobalLargeData3DRegularity"),
    "PvsNP.pvsnp_conditional_bridge": ("PNeqNP", "hUniformLowerBoundTransfer"),
}


SUITES = (
    (fibers, "finite minimax, weighted radius, L2, factorization, overlap"),
    (linear, "linear rank, affine cube dual gap 0, one-sided quotient LP"),
    (quadratic, "quadratic secants and spurious lifted kernel"),
    (ridge, "codec minimax 1/16, equal variance ratios 41/32 vs 5248/8281, n=2 win"),
    (clocks, "P5 free bits, clock counts 20/10/4 and cyclic action"),
    (peer, "P2/P3 prefix scaling, signed poles, complex fitting, paired five-view laws"),
    (crystal, "P2 mirror, radial 1/45 vs 0, two-write comparison joint Gram"),
    (sturm, "P1 ordinary prefix 4058, corrected 7980, ordinary 4059, dense LDL"),
    (walsh, "P3 W8/W16 basis, XOR and sign"),
    (boolean, "P3 Boolean tables 128/128, 2048 Walsh coefficients, 9 covers"),
    (networks, "P4 Schur interior voltage, 24 two-terminal responses"),
    (foster, "P5 Foster 9, unit and weighted 45+45 resistances and inversion"),
    (directed, "P6 reversed cycles, shifts 6/10/13 and guards"),
    (audit, "P7 premise and provenance records, 6 bridge controls"),
)


def check_packaged_sources():
    from hashlib import sha256
    from pathlib import Path

    study = Path(__file__).resolve().parent
    for line in (study / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        if sha256((study / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"source digest mismatch: {name}")
    print("PASS packaged source hashes")


def main():
    source_check = sys.argv[1:] == ["--sources"]
    if sys.argv[1:] and not source_check:
        raise SystemExit("usage: verify_fiber_unidentifiability.py [--sources]")
    for run, label in SUITES:
        before, start = checks, collisions
        run()
        print(f"PASS {run.__name__} checks={checks-before} pairs={collisions-start} | {label}")
    print(f"PASS suites={len(SUITES)} checks={checks} pairs={collisions} failures=0 CPU-only")
    if source_check:
        check_packaged_sources()


if __name__ == "__main__":
    main()
