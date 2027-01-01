#!/usr/bin/env python3
"""independent_recheck.py -- blind re-check of CLAIMS_SPEC.md (KP599, Kneser-Poulsen #599).

Written only from CLAIMS_SPEC.md; shares no code with verify_kp599.py.
Different algorithms on purpose:
  * rank: fraction-free Bareiss elimination on integer-scaled rows;
  * inertia: characteristic polynomial (Faddeev-LeVerrier) + Descartes' rule of signs
    (exact for real-rooted polynomials, i.e. symmetric matrices);
  * polynomial identities: evaluation on the grid {0,1,2,3}^6, which determines any polynomial
    of degree <= 3 in each variable (so the identity check is a proof, not a sample);
  * radical centre: barycentric unknowns solved by Cramer's rule.
Exact arithmetic only; no floats, no '/' operator, no assert.
"""
import sys
import ast
from fractions import Fraction as Q

RESULTS = []


def claim(tag, cond):
    if type(cond) is not bool:
        cond = False
    RESULTS.append(cond)
    print("[%s] %s" % ("ok" if cond else "XX", tag))


def recip(x):
    x = Q(x)
    return Q(x.denominator, x.numerator)


def lcm(a, b):
    x, y = a, b
    while y:
        x, y = y, x % y
    return (a * b) * recip(x) if x else 0


def integral(x):
    if x.denominator != 1:
        raise ArithmeticError("nonintegral scaling")
    return x.numerator


def bareiss_rank(rows):
    M = []
    for r in rows:
        L = 1
        for v in r:
            L = integral(lcm(L, Q(v).denominator))
        M.append([integral(Q(v) * L) for v in r])
    if not M:
        return 0
    m, n = len(M), len(M[0])
    rk = 0
    prev = 1
    col = 0
    while rk < m and col < n:
        p = next((i for i in range(rk, m) if M[i][col] != 0), None)
        if p is None:
            col += 1
            continue
        M[rk], M[p] = M[p], M[rk]
        for i in range(rk + 1, m):
            for j in range(col + 1, n):
                num = M[i][j] * M[rk][col] - M[i][col] * M[rk][j]
                qq, rr = divmod(num, prev)
                if rr:
                    raise ArithmeticError("non-exact Bareiss step")
                M[i][j] = qq
            M[i][col] = 0
        prev = M[rk][col]
        rk += 1
        col += 1
    return rk


def aff_rank(points):
    return bareiss_rank([list(p) + [1] for p in points]) - 1


def joint_rank(P, Pp, S):
    return bareiss_rank([list(P[i]) + list(Pp[i]) + [1] for i in S]) - 1


def charpoly(A):
    """Faddeev-LeVerrier: returns coefficients c[0..n] of det(xI - A) = sum c[k] x^k."""
    n = len(A)
    I = [[Q(int(i == j)) for j in range(n)] for i in range(n)]
    Mk = [row[:] for row in I]
    c = [Q(0)] * (n + 1)
    c[n] = Q(1)
    for k in range(1, n + 1):
        AM = [[sum((A[i][t] * Mk[t][j] for t in range(n)), Q(0)) for j in range(n)] for i in range(n)]
        tr = sum((AM[i][i] for i in range(n)), Q(0))
        ck = -tr * recip(k)
        c[n - k] = ck
        Mk = [[AM[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return c


def sign_changes(seq):
    s = [x for x in seq if x != 0]
    return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0))


def inertia_desc(A):
    c = charpoly(A)
    n = len(A)
    z = next(k for k in range(n + 1) if c[k] != 0)
    pos = sign_changes(c[z:])
    neg = sign_changes([c[k] * (-1) ** k for k in range(z, n + 1)])
    return pos, neg, z


def sq(u, v):
    return sum(((a - b) * (a - b) for a, b in zip(u, v)), Q(0))


def gram_c(P):
    n = len(P)
    m = [sum((p[t] for p in P), Q(0)) * Q(1, n) for t in range(len(P[0]))]
    X = [[p[t] - m[t] for t in range(len(m))] for p in P]
    return [[sum((a * b for a, b in zip(X[i], X[j])), Q(0)) for j in range(n)] for i in range(n)]


def Phi(Dij, Dil, Djl, Ri, Rj, Rl):
    return 2 * Dij * (Rl - Ri - Dil) - (Dij + Ri - Rj) * (Djl - Dil - Dij)


def gen(state):
    return (1103515245 * state + 12345) % 2147483648


def pts(L):
    return [tuple(Q(x) for x in p) for p in L]


# ------------------------------------------------------------ data straight from CLAIMS_SPEC.md
def E1():
    P = pts([(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1),
             (2, 0, 0), (3, 0, 0), (0, 2, 0), (0, 3, 0), (0, 0, 2), (0, 0, 3),
             (4, 0, 0), (0, 4, 0), (0, 0, 4)])
    Pp = [tuple(2 * x for x in p) for p in P[:13]] + pts([(8, Q(1, 2), 0), (0, 8, Q(1, 2)), (Q(1, 2), 0, 8)])
    return P, Pp, [Q(1)] * 16


def E3(nph):
    P = pts([(2, 0, 0), (0, 2, 0), (0, 0, 2), (0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)])
    X = [list(p) for p in P]
    good = True
    for a in range(nph):
        for k in range(7):
            if k != a and (X[a][a] - X[k][a]) < 0:
                good = False
        X[a][a] = X[a][a] + 1
    return P, [tuple(r) for r in X], good


def E4():
    t = Q(1, 5)
    h = Q(1, 100)
    P = pts([(-1, 0, 0), (1, 0, 0), (0, t, 0), (0, 0, t), (t, t, 0), (0, t, t), (t, 0, t)])
    w = pts([(h, 0, 0), (0, h, 0), (0, 0, h), (h, -h, 0), (0, 0, 0)])
    Pp = pts([(Q(-6, 5), 0, 0), (Q(6, 5), 0, 0)])
    for k in range(5):
        Pp.append(tuple(Q(11, 10) * a + b for a, b in zip(P[2 + k], w[k])))
    return P, Pp, [Q(2)] * 7


def expansion(P, Pp, strict=False):
    for i in range(len(P)):
        for j in range(i):
            a, b = sq(P[i], P[j]), sq(Pp[i], Pp[j])
            if b < a or (strict and not b > a):
                return False
    return True


# ------------------------------------------------------------ claims
def c1():
    for nm, (P, Pp) in (("E1", E1()[:2]), ("E3", E3(3)[:2]), ("E4", E4()[:2])):
        jr = joint_rank(P, Pp, range(len(P)))
        for m in (Q(1, 3), Q(1), Q(2), Q(5, 7)):
            c = (1 - m * m) * recip(1 + m * m)
            s = 2 * m * recip(1 + m * m)
            qs = []
            for p, pp in zip(P, Pp):
                first = tuple((a + b) * Q(1, 2) + c * (a - b) * Q(1, 2) for a, b in zip(p, pp))
                second = tuple(s * (a - b) * Q(1, 2) for a, b in zip(p, pp))
                qs.append(first + second)
            good = c * c + s * s == 1
            for i in range(len(P)):
                for j in range(i):
                    sig = (1 - c) * Q(1, 2)
                    if sq(qs[i], qs[j]) != (1 - sig) * sq(P[i], P[j]) + sig * sq(Pp[i], Pp[j]):
                        good = False
            claim("C1 %s m=%s distances interpolate linearly in sigma=(1-c)/2" % (nm, m), good)
            claim("C1 %s m=%s affine rank of interpolant = jrank = %d" % (nm, m, jr), aff_rank(qs) == jr)


def c2():
    spec = [("E1", E1()[:2], 16, 6, None, None),
            ("E3", E3(3)[:2], 7, 6, (3, 3, 1), None),
            ("E3b", E3(2)[:2], 7, 5, (2, 2, 3), 4),
            ("E4", E4()[:2], 7, 6, None, None)]
    for nm, (P, Pp), N, jr_exp, inert_exp, rd in spec:
        G, Gp = gram_c(P), gram_c(Pp)
        jr = joint_rank(P, Pp, range(N))
        rG, rGp = bareiss_rank(G), bareiss_rank(Gp)
        claim("C2 %s N=%d" % (nm, N), len(P) == N)
        claim("C2 %s rank G = aff rank p, rank G' = aff rank p'" % nm, rG == aff_rank(P) and rGp == aff_rank(Pp))
        if nm == "E1":
            claim("C2 E1 rank G = rank G' = 3", rG == 3 and rGp == 3)
        S = [[G[i][j] + Gp[i][j] for j in range(N)] for i in range(N)]
        claim("C2 %s rank(G+G') = jrank = %d" % (nm, jr_exp), bareiss_rank(S) == jr == jr_exp)
        Dd = [[Gp[i][j] - G[i][j] for j in range(N)] for i in range(N)]
        ip = inertia_desc(Dd)
        claim("C2 %s inertia(G'-G)=%s satisfies n_+ >= jrank - rank G, n_- >= jrank - rank G'" % (nm, ip),
              ip[0] >= jr - rG and ip[1] >= jr - rGp)
        if inert_exp is not None:
            claim("C2 %s inertia(G'-G) = %s" % (nm, inert_exp), ip == inert_exp)
        if rd is not None:
            claim("C2 %s rank(G'-G) = %d" % (nm, rd), bareiss_rank(Dd) == rd)
        # (d): G_ij = -(1/2)(D_ij - rowmean_i - colmean_j + totalmean)
        Dm = [[sq(P[i], P[j]) for j in range(N)] for i in range(N)]
        rm = [sum(Dm[i], Q(0)) * Q(1, N) for i in range(N)]
        tm = sum(rm, Q(0)) * Q(1, N)
        claim("C2 %s G = -(1/2) J D J (double centring)" % nm,
              all(G[i][j] == -(Dm[i][j] - rm[i] - rm[j] + tm) * Q(1, 2) for i in range(N) for j in range(N)))
        iG = inertia_desc(G)
        claim("C2 %s G PSD of rank %d (charpoly/Descartes %s)" % (nm, rG, iG), iG[1] == 0 and iG[0] == rG)


def c3():
    good = True
    for k in range(1, 11):
        w2k = Q(1)
        for t in range(1, k + 1):
            w2k = w2k * recip(t)             # omega_{2k} = pi^k / k!
        # recursion omega_n = (2 pi / n) omega_{n-2} on the rational parts
        w_rec = Q(1)
        for n in range(2, 2 * k + 1, 2):
            w_rec = w_rec * 2 * recip(n)
        km1 = 1
        for t in range(1, k):
            km1 *= t
        if not (w2k == w_rec and k * w2k == recip(km1)):
            good = False
    claim("C3a sigma_{2k-1}/2 = pi^k/(k-1)!, k=1..10", good)
    V = [Q(3), Q(-2), Q(5), Q(-1), Q(1, 7)]
    a = Q(-2)
    good = True
    for k in range(1, 7):
        # I_k(u) = int_0^{u-a} w^{k-1} V(u-w) dw ; build as bivariate {(i,j): coef} in (u,w)
        biv = {}
        for e, ve in enumerate(V):
            # (u-w)^e = sum_t C(e,t) u^{e-t} (-w)^t
            cb = 1
            for t in range(e + 1):
                key = (e - t, t + k - 1)
                biv[key] = biv.get(key, Q(0)) + ve * cb * (-1) ** t
                cb = cb * (e - t)
                cb = Q(cb) * recip(t + 1)
        # integrate in w from 0 to W: w^j -> W^{j+1}/(j+1), then W = u - a
        upoly = {}
        for (i, j), cf in biv.items():
            cf2 = cf * recip(j + 1)
            # u^i (u-a)^{j+1}
            cb = 1
            for t in range(j + 2):
                upoly[i + j + 1 - t] = upoly.get(i + j + 1 - t, Q(0)) + cf2 * cb * (-a) ** t
                cb = Q(cb * (j + 1 - t)) * recip(t + 1)
        for _ in range(k):
            upoly = {e - 1: e * c for e, c in upoly.items() if e >= 1}
        fk = 1
        for t in range(1, k):
            fk *= t
        for e in range(0, 12):
            target = fk * V[e] if e < len(V) else Q(0)
            if upoly.get(e, Q(0)) != target:
                good = False
    claim("C3b d^k/du^k int_a^u (u-v)^{k-1}V(v)dv = (k-1)! V(u), k=1..6 (substitution w=u-v)", good)


def prodP(beta, j):
    out = Q(1)
    for m in range(j):
        out = out * (beta - m)
    return out


def fct(n):
    out = 1
    for t in range(1, n + 1):
        out *= t
    return out


def c4():
    ga = all((prodP(Q(b, 2), k) > 0) for k in range(1, 13) for b in range(2 * k - 1, 2 * k + 7))
    gb = all(prodP(Q(2 * k - 2, 2), k) == 0 and prodP(Q(2 * k - 2, 2), k - 1) == fct(k - 1) for k in range(1, 13))
    gc = all(prodP(Q(2 * k - 3, 2), k) < 0 for k in range(2, 13))
    claim("C4A b>=2k-1 positive / b=2k-2 delta (k-1)! / b=2k-3 negative", ga and gb and gc)
    ha = all((prodP(Q(b, 2), k - 1) > 0) for k in range(2, 13) for b in range(2 * k - 3, 2 * k + 7))
    hb = all(prodP(Q(2 * k - 4, 2), k - 1) == 0 and prodP(Q(2 * k - 4, 2), k - 2) == fct(k - 2) for k in range(2, 13))
    hc = all(prodP(Q(2 * k - 5, 2), k - 1) < 0 for k in range(3, 13))
    claim("C4B b>=2k-3 positive / b=2k-4 delta (k-2)! / b=2k-5 negative", ha and hb and hc)


def c5():
    st = 2026
    good = True
    cnt = 0
    while cnt < 40:
        v = []
        for _ in range(9):
            st = gen(st)
            v.append(Q(st % 19 - 9))
        R = []
        for _ in range(3):
            st = gen(st)
            R.append(Q(1 + st % 37))
        pi_, pj, pl = v[0:3], v[3:6], v[6:9]
        Dij = sq(pi_, pj)
        if Dij == 0:
            continue
        # solve pow_i(p_i + lam e) = pow_j(p_i + lam e) for lam (linear: (2 lam - 1) Dij = Ri - Rj)
        lam = (R[0] - R[1] + Dij) * recip(2 * Dij)
        f = [a + lam * (b - a) for a, b in zip(pi_, pj)]
        pw = [sq(f, x) - r for x, r in ((pi_, R[0]), (pj, R[1]), (pl, R[2]))]
        if pw[0] != pw[1] or Phi(Dij, sq(pi_, pl), sq(pj, pl), R[0], R[1], R[2]) != 2 * Dij * (pw[0] - pw[2]):
            good = False
        cnt += 1
    claim("C5a Phi = 2 D_ij (pow_i - pow_l)(radical foot), 40 LCG draws", good and st == 1751560842)
    grid = range(4)
    gs = True
    gt = True
    for a in grid:
        for b in grid:
            for c in grid:
                for x in grid:
                    for y in grid:
                        for z in grid:
                            A, B, C, Ri, Rj, Rl = Q(a), Q(b), Q(c), Q(x), Q(y), Q(z)
                            if Phi(A, B, C, Ri, Rj, Rl) != Phi(A, C, B, Rj, Ri, Rl):
                                gs = False
                            cm = 2 * (A * B + A * C + B * C) - A * A - B * B - C * C
                            if Phi(A, B, C, Ri, Rj, Rl) + Phi(C, A, B, Rj, Rl, Ri) + Phi(B, C, A, Rl, Ri, Rj) != -cm:
                                gt = False
    claim("C5b swap symmetry (grid {0..3}^6 determines degree<=3-per-variable polynomials)", gs)
    claim("C5c triangle identity sum = -CM (grid {0..3}^6 proof)", gt)
    good = True
    cnt = 0
    while cnt < 30:
        v = []
        for _ in range(6):
            st = gen(st)
            v.append(Q(st % 19 - 9))
        R = []
        for _ in range(3):
            st = gen(st)
            R.append(Q(1 + st % 37))
        p = [v[0:2], v[2:4], v[4:6]]
        twoA = (p[1][0] - p[0][0]) * (p[2][1] - p[0][1]) - (p[2][0] - p[0][0]) * (p[1][1] - p[0][1])
        if twoA == 0:
            continue
        # unknowns (l0,l1,l2): l0+l1+l2 = 1 and pow_j(c) - pow_0(c) = 0 for j=1,2 with c = sum l p
        # pow_j(c)-pow_0(c) = -2<c, p_j - p_0> + |p_j|^2 - |p_0|^2 - R_j + R_0
        rows = [[Q(1), Q(1), Q(1), Q(1)]]
        for j in (1, 2):
            dj = [p[j][0] - p[0][0], p[j][1] - p[0][1]]
            rhs = (p[j][0] ** 2 + p[j][1] ** 2) - (p[0][0] ** 2 + p[0][1] ** 2) - R[j] + R[0]
            rows.append([2 * (p[t][0] * dj[0] + p[t][1] * dj[1]) for t in range(3)] + [rhs])

        def det3(M):
            return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                    - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                    + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
        base = [r[:3] for r in rows]
        dt = det3(base)
        l2 = det3([[r[0], r[1], r[3]] for r in rows]) * recip(dt)
        D01, D02, D12 = sq(p[0], p[1]), sq(p[0], p[2]), sq(p[1], p[2])
        cm = 2 * (D01 * D02 + D01 * D12 + D02 * D12) - D01 * D01 - D02 * D02 - D12 * D12
        if Phi(D01, D02, D12, R[0], R[1], R[2]) != -l2 * cm or cm != 4 * twoA * twoA:
            good = False
        cnt += 1
    claim("C5d Phi = -lambda_l * CM (Cramer barycentrics), CM = 16 Area^2, 30 draws", good and st == 1367191900)


def disjoint_cert(D, Ra, Rb):
    t = D - Ra - Rb
    return t > 0 and t * t > 4 * Ra * Rb


def c6():
    P, Pp, R = E1()
    claim("C6a E1 strict expansion", expansion(P, Pp, strict=True))
    claim("C6b E1 jrank(all)=6, N=16", joint_rank(P, Pp, range(16)) == 6 and len(P) == 16)
    mx = 0
    kept = 0
    for i in range(16):
        for j in range(i + 1, 16):
            if disjoint_cert(sq(P[i], P[j]), R[i], R[j]):
                continue
            kept += 1
            S = [k for k in range(16) if k == i or k == j or
                 not (disjoint_cert(sq(P[i], P[k]), R[i], R[k]) or disjoint_cert(sq(P[j], P[k]), R[j], R[k]))]
            mx = max(mx, joint_rank(P, Pp, S))
    claim("C6c E1 max jrank(Nhat_ij) over possibly-intersecting pairs = %d <= 5 (spec: 3)" % mx, mx == 3 and kept == 45)
    x = (Q(3, 7),) * 3
    claim("C6d E1 (3/7,3/7,3/7) in balls 0..6", all(sq(x, P[t]) <= R[t] for t in range(7)))


def c7():
    Ri, Rj = Q(4), Q(2)

    def f(dd):
        return (dd * dd + Ri - Rj) * recip(2 * dd)
    start, end = (0, 1, -1), (0, Q(5, 4), -1)
    f0, f1 = f(start[1]), f(end[1])
    claim("C7 feet and disk radii", f0 == Q(3, 2) and f1 == Q(57, 40) and f0 * f0 < Ri and f1 * f1 < Ri)
    def lengths(x):
        return tuple(abs(x[i] - x[j]) for i, j in ((0, 1), (0, 2), (1, 2)))
    before, after = lengths(start), lengths(end)
    claim("C7 expansion 1->5/4, 1->1, 2->9/4", before == (1, 1, 2) and
          after == (Q(5, 4), 1, Q(9, 4)) and all(a <= b for a, b in zip(before, after)))
    Rk = Q(198, 25)
    g0 = Rk - 5 - 2 * f0
    g1 = Rk - 5 - 2 * f1
    # direct recomputation of pow_i(f)-pow_k(f) with k at -1
    h0 = (f0 * f0 - Ri) - ((f0 + 1) ** 2 - Rk)
    h1 = (f1 * f1 - Ri) - ((f1 + 1) ** 2 - Rk)
    claim("C7 (I2) -2/25 at time 0, 7/100 at time 1", g0 == h0 == Q(-2, 25) and g1 == h1 == Q(7, 100))
    Rk1 = Q(15129, 2500)
    claim("C7 (I1) pow_k(f0)=124/625>0, pow_k(f1)<0", (f0 + 1) ** 2 - Rk1 == Q(124, 625) and (f1 + 1) ** 2 - Rk1 < 0)
    claim("C7 witness x=1 in B_i, B_j(time 0), B_k (both radii)",
          all((1 - x) ** 2 <= r for z in (Rk, Rk1) for x, r in zip(start, (Ri, Rj, z))))


def c8():
    P, Pp, g = E3(3)
    claim("C8 E3 phases monotone; expansion; jrank 6", g and expansion(P, Pp) and joint_rank(P, Pp, range(7)) == 6)
    P, Pp, g = E3(2)
    claim("C8 E3b phases monotone; jrank 5", g and joint_rank(P, Pp, range(7)) == 5)


def c9():
    P, Pp, R = E4()
    claim("C9a E4 expansion and D'_01 > D_01", expansion(P, Pp) and sq(Pp[0], Pp[1]) > sq(P[0], P[1]))
    claim("C9b origin in all 7 balls", all(sq((0, 0, 0), P[t]) <= R[t] for t in range(7)))
    claim("C9c jrank = 6", joint_rank(P, Pp, range(7)) == 6)
    good = True
    for l in range(2, 7):
        pairs = ((0, 1), (0, l), (1, l))
        D0 = [sq(P[a], P[b]) for a, b in pairs]
        D1 = [sq(Pp[a], Pp[b]) for a, b in pairs]
        # expand Phi(sigma) symbolically: each D(sigma) = D0 + sigma (D1 - D0) -> coefficient lists
        lin = [[d0, d1 - d0] for d0, d1 in zip(D0, D1)]

        def ml(p, q):
            out = [Q(0)] * (len(p) + len(q) - 1)
            for i, x in enumerate(p):
                for j, y in enumerate(q):
                    out[i + j] += x * y
            return out

        def ad(p, q, s=1):
            n = max(len(p), len(q))
            return [(p[i] if i < len(p) else 0) + s * (q[i] if i < len(q) else 0) for i in range(n)]
        Dij, Dil, Djl = lin
        t1 = ml([2 * x for x in Dij], ad([R[l] - R[0]], Dil, -1))
        t2 = ml(ad(Dij, [R[0] - R[1]]), ad(ad(Djl, Dil, -1), Dij, -1))
        poly = ad(t1, t2, -1) + [Q(0)] * 3
        C, B, A = poly[0], poly[1], poly[2]
        ok = C > 0 and A + B + C > 0
        if A > 0 and 0 < -B < 2 * A:
            ok = ok and 4 * A * C > B * B
        if not ok:
            good = False
    claim("C9d Phi_l(sigma) > 0 on [0,1] for l = 2..6 (symbolic quadratic + vertex test)", good)


def c10():
    bad = 0
    base = __file__[:__file__.rfind("/") + 1]
    for fn in ("independent_recheck.py", "verify_kp599.py"):
        with open(base + fn, encoding="utf-8") as fh:
            tree = ast.parse(fh.read())
        for nd in ast.walk(tree):
            if isinstance(nd, ast.Constant) and type(nd.value) in (float, complex):
                bad += 1
            elif isinstance(nd, ast.Call) and getattr(nd.func, "id", None) in ("float", "complex"):
                bad += 1
            elif isinstance(nd, (ast.BinOp, ast.AugAssign)) and type(nd.op) in (ast.Div, ast.FloorDiv):
                bad += 1
            elif isinstance(nd, ast.Assign) and getattr(nd.value, "id", None) in {"complex", "float"}:
                bad += 1
            elif isinstance(nd, ast.BinOp) and type(nd.op) is ast.Pow and type(getattr(nd.right, "op", None)) is ast.USub:
                bad += 1
            elif isinstance(nd, ast.Call) and getattr(nd.func, "id", None) in {"Q", "Fr", "Fraction"} and any(type(getattr(a, "value", None)) is bool for a in nd.args):
                bad += 1
            elif isinstance(nd, ast.Assert):
                bad += 1
            elif isinstance(nd, ast.Import) and any(a.name.split(".")[0] not in ("sys", "ast", "fractions", "hashlib") for a in nd.names):
                bad += 1
            elif isinstance(nd, ast.ImportFrom) and (nd.module or "").split(".")[0] not in ("sys", "ast", "fractions", "hashlib"):
                bad += 1
    claim("C10 hygiene of both verifier sources (%d violations)" % bad, bad == 0)


if __name__ == "__main__":
    print("independent_recheck.py -- blind re-check of CLAIMS_SPEC.md")
    for f in (c1, c2, c3, c4, c5, c6, c7, c8, c9, c10):
        f()
    good = sum(RESULTS)
    print("INDEPENDENT_RECHECK: %d/%d claims confirmed%s" % (good, len(RESULTS), "" if good == len(RESULTS) == 76 else " -- FAILURE"))
    sys.exit(0 if good == len(RESULTS) == 76 else 1)
