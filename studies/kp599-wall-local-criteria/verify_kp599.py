#!/usr/bin/env python3
"""verify_kp599.py -- primary exact verifier for KP599 / Kneser-Poulsen (#599).

Pure stdlib, exact rational arithmetic only (int / fractions.Fraction).
No floats, no '/' operator, no assert statements (enforced by the self-hygiene check C10).
Exit status 0 iff every check passes.  Claims are specified in CLAIMS_SPEC.md (C1..C10).
"""
import sys
import ast
from fractions import Fraction

CHECKS = []


def check(name, ok):
    ok = type(ok) is bool and ok
    CHECKS.append((name, ok))
    sys.stdout.write(("PASS  " if ok else "FAIL  ") + name + "\n")
    return ok


def Fr(a, b=1):
    return Fraction(a, b)


def inv(x):
    x = Fraction(x)
    return Fraction(x.denominator, x.numerator)


HALF = Fraction(1, 2)


# ---------------------------------------------------------------- vectors / matrices
def vsub(u, v):
    return tuple(a - b for a, b in zip(u, v))


def vadd(u, v):
    return tuple(a + b for a, b in zip(u, v))


def vscale(c, u):
    return tuple(c * a for a in u)


def dot(u, v):
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def sqd(u, v):
    w = vsub(u, v)
    return dot(w, w)


def rank(M):
    A = [[Fraction(x) for x in row] for row in M]
    if not A:
        return 0
    rows, cols = len(A), len(A[0])
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        ip = inv(A[r][c])
        for i in range(rows):
            if i != r and A[i][c] != 0:
                f = A[i][c] * ip
                A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        r += 1
        if r == rows:
            break
    return r


def affine_rank(pts):
    return rank([list(p) + [Fraction(1)] for p in pts]) - 1


def jrank(P, Q, idx):
    return rank([list(P[i]) + list(Q[i]) + [Fraction(1)] for i in idx]) - 1


def inertia_ldl(A):
    """Exact symmetric LDL^T by congruence; returns (n_plus, n_minus, n_zero).
    Zero pivots with nonzero off-diagonal entries are repaired by the congruence
    x_i <- x_i + sgn x_j (sgn = +1 or -1, chosen so the new pivot is nonzero)."""
    A = [[Fraction(x) for x in row] for row in A]
    n = len(A)
    pos = neg = 0
    alive = list(range(n))
    while alive:
        k = None
        for i in alive:
            if A[i][i] != 0:
                k = i
                break
        if k is None:
            pair = None
            for i in alive:
                for j in alive:
                    if A[i][j] != 0:
                        pair = (i, j)
                        break
                if pair is not None:
                    break
            if pair is None:
                break
            i, j = pair
            sgn = 1 if (2 * A[i][j] + A[j][j]) != 0 else -1
            for r in range(n):
                A[r][i] += sgn * A[r][j]
            for r in range(n):
                A[i][r] += sgn * A[j][r]
            k = i
        piv = A[k][k]
        if piv > 0:
            pos += 1
        else:
            neg += 1
        alive.remove(k)
        ip = inv(piv)
        for i in alive:
            f = A[i][k] * ip
            if f != 0:
                for j in range(n):
                    A[i][j] -= f * A[k][j]
        for i in alive:
            A[i][k] = Fraction(0)
            A[k][i] = Fraction(0)
    return pos, neg, n - pos - neg


def centered_gram(P):
    n = len(P)
    d = len(P[0])
    cen = tuple(sum((p[t] for p in P), Fraction(0)) * Fr(1, n) for t in range(d))
    X = [vsub(p, cen) for p in P]
    return [[dot(X[i], X[j]) for j in range(n)] for i in range(n)]


def madd(A, B, s=1):
    return [[a + s * b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum((A[i][t] * B[t][j] for t in range(m)), Fraction(0)) for j in range(p)] for i in range(n)]


def to_frac_pts(L):
    if any(len(p) != 3 or any(type(x) not in (int, Fraction) for x in p) for p in L):
        check("invalid coordinates", False)
        sys.exit(1)
    return [tuple(Fraction(x) for x in p) for p in L]


# ---------------------------------------------------------------- examples
def example_E1():
    cl = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    arms = [(2, 0, 0), (3, 0, 0), (0, 2, 0), (0, 3, 0), (0, 0, 2), (0, 0, 3)]
    movers = [(4, 0, 0), (0, 4, 0), (0, 0, 4)]
    P = to_frac_pts(cl + arms + movers)
    Q = [vscale(2, p) for p in P[:13]]
    Q += to_frac_pts([(8, HALF, 0), (0, 8, HALF), (HALF, 0, 8)])
    R = [Fraction(1)] * 16
    return P, Q, R


def example_E3(phases=3):
    P = to_frac_pts([(2, 0, 0), (0, 2, 0), (0, 0, 2), (0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)])
    cur = [list(p) for p in P]
    ok = True
    for a in range(phases):
        e = [Fraction(0)] * 3
        e[a] = Fraction(1)
        for k in range(len(cur)):
            if k != a and dot(e, vsub(cur[a], cur[k])) < 0:
                ok = False
        cur[a][a] += 1
    Q = [tuple(p) for p in cur]
    return P, Q, ok


def example_E4():
    f5 = Fr(1, 5)
    c = Fr(1, 100)
    P = to_frac_pts([(-1, 0, 0), (1, 0, 0), (0, f5, 0), (0, 0, f5), (f5, f5, 0), (0, f5, f5), (f5, 0, f5)])
    W = to_frac_pts([(c, 0, 0), (0, c, 0), (0, 0, c), (c, -c, 0), (0, 0, 0)])
    Q = to_frac_pts([(Fr(-6, 5), 0, 0), (Fr(6, 5), 0, 0)])
    Q += [vadd(vscale(Fr(11, 10), P[2 + t]), W[t]) for t in range(5)]
    R = [Fraction(2)] * 7
    return P, Q, R


def dist_matrix(P):
    n = len(P)
    return [[sqd(P[i], P[j]) for j in range(n)] for i in range(n)]


def is_expansion(P, Q, strict=False):
    n = len(P)
    for i in range(n):
        for j in range(i + 1, n):
            a, b = sqd(P[i], P[j]), sqd(Q[i], Q[j])
            if b < a or (strict and b == a):
                return False
    return True


def certified_disjoint(Dij, Ri, Rj):
    t = Dij - Ri - Rj
    return t > 0 and t * t > 4 * Ri * Rj


def phi(Dij, Dil, Djl, Ri, Rj, Rl):
    return 2 * Dij * (Rl - Ri - Dil) - (Dij + Ri - Rj) * (Djl - Dil - Dij)


def lcg(x):
    return (1103515245 * x + 12345) % 2147483648


# ---------------------------------------------------------------- multivariate polynomials
def padd(p, q):
    r = dict(p)
    for m, c in q.items():
        r[m] = r.get(m, Fraction(0)) + c
        if r[m] == 0:
            del r[m]
    return r


def pmul(p, q):
    r = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            r[m] = r.get(m, Fraction(0)) + c1 * c2
            if r[m] == 0:
                del r[m]
    return r


def pscale(c, p):
    return {m: c * v for m, v in p.items() if c * v != 0}


def pvar(i, n=6):
    m = [0] * n
    m[i] = 1
    return {tuple(m): Fraction(1)}


def pconst(c, n=6):
    return {tuple([0] * n): Fraction(c)} if c != 0 else {}


def phi_poly(Dij, Dil, Djl, Ri, Rj, Rl):
    t1 = pmul(pscale(2, Dij), padd(padd(Rl, pscale(-1, Ri)), pscale(-1, Dil)))
    t2 = pmul(padd(padd(Dij, Ri), pscale(-1, Rj)), padd(padd(Djl, pscale(-1, Dil)), pscale(-1, Dij)))
    return padd(t1, pscale(-1, t2))


# ---------------------------------------------------------------- univariate polynomial helpers (coeff lists)
def upoly_add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def upoly_deriv(p):
    return [i * p[i] for i in range(1, len(p))] or [Fraction(0)]


def upoly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def binom(n, k):
    r = 1
    for t in range(k):
        r = r * (n - t)
    for t in range(1, k + 1):
        r = Fraction(r) * inv(t)
    return Fraction(r)


def fact(n):
    r = 1
    for t in range(2, n + 1):
        r *= t
    return r


def Pprod(beta, j):
    r = Fraction(1)
    for m in range(j):
        r *= (beta - m)
    return r


# ================================================================ claims
def C1():
    exs = {"E1": example_E1()[:2], "E3": example_E3()[:2], "E4": example_E4()[:2]}
    for name, (P, Q) in exs.items():
        jr = jrank(P, Q, range(len(P)))
        for m in (Fr(1, 3), Fr(1), Fr(2), Fr(5, 7)):
            den = inv(1 + m * m)
            c = (1 - m * m) * den
            s = 2 * m * den
            ok_circle = (c * c + s * s == 1)
            qs = []
            for p, pp in zip(P, Q):
                a = vscale(HALF, vadd(p, pp))
                b = vscale(HALF, vsub(p, pp))
                qs.append(vadd(a, vscale(c, b)) + vscale(s, b))
            ok = ok_circle
            for i in range(len(P)):
                for j in range(i + 1, len(P)):
                    lhs = sqd(qs[i], qs[j])
                    rhs = (1 + c) * HALF * sqd(P[i], P[j]) + (1 - c) * HALF * sqd(Q[i], Q[j])
                    if lhs != rhs:
                        ok = False
            check("C1 %s m=%s: |q_i-q_j|^2 = ((1+c)/2)D + ((1-c)/2)D' for all pairs" % (name, m), ok)
            check("C1 %s m=%s: affine rank of interpolated configuration = jrank = %d" % (name, m, jr),
                  affine_rank(qs) == jr)


def C2():
    E1 = example_E1()
    E3 = example_E3(3)
    E3b = example_E3(2)
    E4 = example_E4()
    table = [("E1", E1[0], E1[1], dict(N=16, rG=3, rGp=3, jr=6)),
             ("E3", E3[0], E3[1], dict(N=7, jr=6, inert=(3, 3, 1))),
             ("E3b", E3b[0], E3b[1], dict(N=7, jr=5, inert=(2, 2, 3), rdiff=4)),
             ("E4", E4[0], E4[1], dict(N=7, jr=6))]
    for name, P, Q, exp in table:
        N = len(P)
        G = centered_gram(P)
        Gp = centered_gram(Q)
        jr = jrank(P, Q, range(N))
        rG, rGp = rank(G), rank(Gp)
        check("C2 %s: N=%d" % (name, exp["N"]), N == exp["N"])
        check("C2 %s: rank G = affine rank p (%d), rank G' = affine rank p' (%d)" % (name, rG, rGp),
              rG == affine_rank(P) and rGp == affine_rank(Q))
        if "rG" in exp:
            check("C2 %s: rank G = %d, rank G' = %d" % (name, exp["rG"], exp["rGp"]),
                  rG == exp["rG"] and rGp == exp["rGp"])
        check("C2 %s: rank(G+G') = jrank = %d" % (name, exp["jr"]), rank(madd(G, Gp)) == jr == exp["jr"])
        Dg = madd(Gp, G, -1)
        npl, nmi, nze = inertia_ldl(Dg)
        check("C2 %s: inertia(G'-G) = (%d,%d,%d); n_+ >= jrank-rank G and n_- >= jrank-rank G'" % (name, npl, nmi, nze),
              npl >= jr - rG and nmi >= jr - rGp)
        if "inert" in exp:
            check("C2 %s: inertia(G'-G) equals %s" % (name, exp["inert"]), (npl, nmi, nze) == exp["inert"])
        if "rdiff" in exp:
            check("C2 %s: rank(G'-G) = %d (so the n_+ <= 2 criterion is strictly weaker than rank <= 2)" % (name, exp["rdiff"]),
                  rank(Dg) == exp["rdiff"] and npl == 2)
        # G = -(1/2) J Dmat J
        Dm = dist_matrix(P)
        J = [[(Fraction(1) if i == j else Fraction(0)) - Fr(1, N) for j in range(N)] for i in range(N)]
        JDJ = matmul(matmul(J, Dm), J)
        check("C2 %s: G = -(1/2) J Dmat J" % name,
              all(G[i][j] == -HALF * JDJ[i][j] for i in range(N) for j in range(N)))
        pG = inertia_ldl(G)
        check("C2 %s: G is PSD with rank %d (LDL^T inertia %s)" % (name, rG, pG), pG[1] == 0 and pG[0] == rG)


def C3():
    w = {0: Fraction(1), 1: Fraction(2)}
    for n in range(2, 22):
        w[n] = 2 * inv(n) * w[n - 2]
    ok = all(k * w[2 * k] == inv(fact(k - 1)) for k in range(1, 11))
    check("C3a polar constant sigma_{2k-1}/2 = pi^k/(k-1)! for k=1..10", ok)
    V = [Fraction(3), Fraction(-2), Fraction(5), Fraction(-1), Fr(1, 7)]
    a = Fraction(-2)
    ok = True
    for k in range(1, 7):
        # I_k(u) = int_a^u (u-v)^{k-1} V(v) dv = sum_j C(k-1,j) u^{k-1-j} (-1)^j int_a^u v^{j+e} V_e dv
        I = [Fraction(0)]
        for j in range(k):
            cj = binom(k - 1, j) * (-1) ** j
            for e, Ve in enumerate(V):
                pw = j + e + 1
                coef = cj * Ve * inv(pw)
                # coef * u^{k-1-j} * (u^pw - a^pw)
                term = [Fraction(0)] * (k - 1 - j + pw + 1)
                term[k - 1 - j + pw] += coef
                term[k - 1 - j] -= coef * a ** pw
                I = upoly_add(I, term)
        Dk = I
        for _ in range(k):
            Dk = upoly_deriv(Dk)
        target = [fact(k - 1) * x for x in V]
        if upoly_trim(Dk) != upoly_trim(target):
            ok = False
    check("C3b d^k/du^k int_a^u (u-v)^{k-1} V(v) dv = (k-1)! V(u), k=1..6 (exact polynomial calculus)", ok)


def C4():
    okA = True
    for k in range(1, 13):
        for b in range(0, 2 * k + 7):
            beta = Fr(b, 2)
            if b >= 2 * k - 1 and not Pprod(beta, k) > 0:
                okA = False
            if b == 2 * k - 2 and not (Pprod(beta, k) == 0 and Pprod(beta, k - 1) == fact(k - 1)):
                okA = False
            if b == 2 * k - 3 and k >= 2 and not Pprod(beta, k) < 0:
                okA = False
    check("C4A sign table: k-th derivative coefficient >0 (b>=2k-1), delta case (b=2k-2), <0 at b=2k-3", okA)
    okB = True
    for k in range(2, 13):
        for b in range(0, 2 * k + 7):
            beta = Fr(b, 2)
            if b >= 2 * k - 3 and not Pprod(beta, k - 1) > 0:
                okB = False
            if b == 2 * k - 4 and not (Pprod(beta, k - 1) == 0 and Pprod(beta, k - 2) == fact(k - 2)):
                okB = False
            if b == 2 * k - 5 and k >= 3 and not Pprod(beta, k - 1) < 0:
                okB = False
    check("C4B sign table: (k-1)-th coefficient >0 (b>=2k-3), delta case (b=2k-4), <0 at b=2k-5", okB)


def C5():
    x = 2026
    okA = True
    done = 0
    while done < 40:
        vals = []
        for _ in range(9):
            x = lcg(x)
            vals.append(Fraction((x % 19) - 9))
        rs = []
        for _ in range(3):
            x = lcg(x)
            rs.append(Fraction(1 + (x % 37)))
        pi_, pj, pl = tuple(vals[0:3]), tuple(vals[3:6]), tuple(vals[6:9])
        Ri, Rj, Rl = rs
        Dij = sqd(pi_, pj)
        if Dij == 0:
            continue
        lam = (Dij + Ri - Rj) * inv(2 * Dij)
        f = vadd(pi_, vscale(lam, vsub(pj, pi_)))
        powi = sqd(f, pi_) - Ri
        powj = sqd(f, pj) - Rj
        powl = sqd(f, pl) - Rl
        val = phi(Dij, sqd(pi_, pl), sqd(pj, pl), Ri, Rj, Rl)
        if not (powi == powj and val == 2 * Dij * (powi - powl)):
            okA = False
        done += 1
    check("C5a Phi = 2 D_ij (pow_i(f) - pow_l(f)) at the radical foot, 40 LCG configurations in Z^3", okA and x == 1751560842)
    a, b, c, Ri, Rj, Rl = [pvar(i) for i in range(6)]
    P1 = phi_poly(a, b, c, Ri, Rj, Rl)
    P1s = phi_poly(a, c, b, Rj, Ri, Rl)
    check("C5b swap symmetry Phi(a,b,c,Ri,Rj,Rl) = Phi(a,c,b,Rj,Ri,Rl) (symbolic)", padd(P1, pscale(-1, P1s)) == {})
    P2 = phi_poly(c, a, b, Rj, Rl, Ri)
    P3 = phi_poly(b, c, a, Rl, Ri, Rj)
    CM = padd(pscale(2, padd(padd(pmul(a, b), pmul(a, c)), pmul(b, c))),
              pscale(-1, padd(padd(pmul(a, a), pmul(b, b)), pmul(c, c))))
    total = padd(padd(padd(P1, P2), P3), CM)
    check("C5c triangle identity Phi_ij|l + Phi_jl|i + Phi_li|j = -CM (symbolic expansion)", total == {})
    okD = True
    done = 0
    while done < 30:
        vals = []
        for _ in range(6):
            x = lcg(x)
            vals.append(Fraction((x % 19) - 9))
        rs = []
        for _ in range(3):
            x = lcg(x)
            rs.append(Fraction(1 + (x % 37)))
        p0, p1, p2 = tuple(vals[0:2]), tuple(vals[2:4]), tuple(vals[4:6])
        A2 = (p1[0] - p0[0]) * (p2[1] - p0[1]) - (p2[0] - p0[0]) * (p1[1] - p0[1])
        if A2 == 0:
            continue
        rows = []
        for pj, Rj_ in ((p1, rs[1]), (p2, rs[2])):
            rows.append((2 * (pj[0] - p0[0]), 2 * (pj[1] - p0[1]),
                         dot(pj, pj) - dot(p0, p0) - Rj_ + rs[0]))
        (a1, b1, e1), (a2, b2, e2) = rows
        det = a1 * b2 - b1 * a2
        cx = (e1 * b2 - b1 * e2) * inv(det)
        cy = (a1 * e2 - e1 * a2) * inv(det)
        cc = (cx, cy)
        lam2 = ((p0[0] - cc[0]) * (p1[1] - cc[1]) - (p1[0] - cc[0]) * (p0[1] - cc[1])) * inv(A2)
        D01, D02, D12 = sqd(p0, p1), sqd(p0, p2), sqd(p1, p2)
        cmv = 2 * (D01 * D02 + D01 * D12 + D02 * D12) - (D01 * D01 + D02 * D02 + D12 * D12)
        val = phi(D01, D02, D12, rs[0], rs[1], rs[2])
        if val != -lam2 * cmv or cmv != 4 * A2 * A2:
            okD = False
        done += 1
    check("C5d Phi_ij|l = -lambda_l(radical center) * CM, CM = 16 Area^2, 30 planar LCG triangles", okD and x == 1367191900)


def C6():
    P, Q, R = example_E1()
    N = len(P)
    check("C6a E1 is an expansion with every pair strictly changed", is_expansion(P, Q, strict=True))
    jr = jrank(P, Q, range(N))
    velocity = [vsub(q, p) for p, q in zip(P, Q, strict=True)]
    check("C6b E1 jrank = 6, N = 16, straight interpolation expands (BC Remark 1 applies)",
          jr == 6 and N == 16 and
          min(dot(vsub(P[i], P[j]), vsub(velocity[i], velocity[j]))
              for i in range(N) for j in range(i)) == 1)
    worst = -1
    ok = True
    npairs = 0
    for i in range(N):
        for j in range(i + 1, N):
            if certified_disjoint(sqd(P[i], P[j]), R[i], R[j]):
                continue
            npairs += 1
            Nh = [k for k in range(N) if k in (i, j) or
                  (not certified_disjoint(sqd(P[i], P[k]), R[i], R[k]) and
                   not certified_disjoint(sqd(P[j], P[k]), R[j], R[k]))]
            r = jrank(P, Q, Nh)
            worst = max(worst, r)
            if r > 5:
                ok = False
    check("C6c E1 every possibly-intersecting pair (%d pairs) has jrank(Nhat_ij) <= 5 (max %d)" % (npairs, worst),
          ok and npairs == 45 and worst == 3)
    c = (Fr(3, 7), Fr(3, 7), Fr(3, 7))
    check("C6d E1 Gorbovickis hypothesis fails: (3/7,3/7,3/7) lies in balls 0..6 (5 > d+1 others meet B_0 cap B_1)",
          all(sqd(c, P[t]) <= R[t] for t in range(7)))


def C7():
    Ri, Rj = Fraction(4), Fraction(2)
    xi, xk = Fraction(0), Fraction(-1)
    xj0, xj1 = Fraction(1), Fr(5, 4)

    def foot(dj):
        return (dj * dj + Ri - Rj) * inv(2 * dj)
    f0, f1 = foot(xj0), foot(xj1)
    check("C7 E2 radical feet f(0)=3/2, f(1)=57/40, disk radius^2 Ri-f^2 > 0 at both times",
          f0 == Fr(3, 2) and f1 == Fr(57, 40) and Ri - f0 * f0 > 0 and Ri - f1 * f1 > 0)
    exp_ok = ((xj1 - xi) ** 2 >= (xj0 - xi) ** 2 and (xj1 - xk) ** 2 >= (xj0 - xk) ** 2)
    check("C7 E2 expansion: d_ij 1->5/4, d_ik 1->1, d_jk 2->9/4", exp_ok and
          (xj0 - xi, xj1 - xi, xi - xk, xj0 - xk, xj1 - xk) == (1, Fr(5, 4), 1, 2, Fr(9, 4)))
    Rk2 = Fr(198, 25)

    def cut(f, Rk):  # pow_i(f) - pow_k(f) ; > 0 means k strictly owns the foot (halfspace cuts the wall)
        return (f - xi) ** 2 - Ri - ((f - xk) ** 2 - Rk)
    check("C7 E2 (I2) k does not cut the wall at time 0 (value -2/25) but cuts it at time 1 (value 7/100)",
          cut(f0, Rk2) == Fr(-2, 25) and cut(f1, Rk2) == Fr(7, 100))
    Rk1 = Fr(15129, 2500)
    pk0 = (f0 - xk) ** 2 - Rk1
    pk1 = (f1 - xk) ** 2 - Rk1
    check("C7 E2 (I1) B_k misses the wall disk at time 0 (pow_k(f0)=124/625>0) but meets it at time 1",
          pk0 == Fr(124, 625) and pk1 < 0)
    w = Fraction(1)
    ok = True
    for Rk in (Rk1, Rk2):
        if not ((w - xi) ** 2 <= Ri and (w - xj0) ** 2 <= Rj and (w - xk) ** 2 <= Rk):
            ok = False
    check("C7 E2 triple intersection B_i cap B_j cap B_k nonempty at time 0 (witness x=1), both variants", ok)


def C8():
    P, Q, ok = example_E3(3)
    check("C8 E3 each of the 3 straight-line phases is distance-monotone in R^3", ok)
    check("C8 E3 final configuration is an expansion and jrank = 6 > d+2", is_expansion(P, Q) and jrank(P, Q, range(7)) == 6)
    P2, Q2, ok2 = example_E3(2)
    check("C8 E3b (phases 0,1) monotone, jrank = 5", ok2 and jrank(P2, Q2, range(7)) == 5)


def C9():
    P, Q, R = example_E4()
    N = len(P)
    check("C9a E4 expansion on all 21 pairs and D'_ij > D_ij for the wall (i,j)=(0,1)",
          N == 7 and Q[2][0] == Fr(1, 100) and is_expansion(P, Q) and sqd(Q[0], Q[1]) > sqd(P[0], P[1]))
    o = (Fraction(0),) * 3
    check("C9b E4 origin lies in all 7 balls at time 0, so N_01 contains all five l", all(sqd(o, P[t]) <= R[t] for t in range(N)))
    jr = jrank(P, Q, range(N))
    check("C9c E4 jrank(N_01) = 6: condition (a) [<= d+2 = 5] fails, (b') rank bound [<= d+4 = 7] holds", jr == 6)
    ok = True
    for l in range(2, N):
        D0 = (sqd(P[0], P[1]), sqd(P[0], P[l]), sqd(P[1], P[l]))
        D1 = (sqd(Q[0], Q[1]), sqd(Q[0], Q[l]), sqd(Q[1], Q[l]))
        # Phi(sigma) is quadratic; get coefficients from values at sigma = 0, 1/2, 1
        vals = []
        for sg in (Fraction(0), HALF, Fraction(1)):
            Ds = [(1 - sg) * x + sg * y for x, y in zip(D0, D1)]
            vals.append(phi(Ds[0], Ds[1], Ds[2], R[0], R[1], R[l]))
        v0, vh, v1 = vals
        C = v0
        A = 2 * v1 - 4 * vh + 2 * v0
        B = v1 - v0 - A
        cert = C > 0 and A + B + C > 0
        if A > 0 and (-B) > 0 and (-B) < 2 * A:
            cert = cert and (4 * A * C - B * B > 0)
        # re-check the quadratic reproduces Phi at two more points
        for sg in (Fr(1, 3), Fr(3, 4)):
            Ds = [(1 - sg) * x + sg * y for x, y in zip(D0, D1)]
            if phi(Ds[0], Ds[1], Ds[2], R[0], R[1], R[l]) != A * sg * sg + B * sg + C:
                cert = False
        if not cert:
            ok = False
    check("C9d E4 every l strictly power-owns the radical foot of (i,j) for all sigma in [0,1] (quadratic certificates)", ok)


def C10():
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    bad = []
    allowed = {"sys", "ast", "fractions", "hashlib"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            bad.append("float/complex literal")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("float", "complex"):
            bad.append("float()/complex() call")
        if isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, (ast.Div, ast.FloorDiv)):
            bad.append("'/' or '//' operator")
        if isinstance(node, ast.Assign) and getattr(node.value, "id", "") in ("float", "complex"):
            bad.append("inexact name")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow) and isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
            bad.append("negative exponent")
        if isinstance(node, ast.Call) and getattr(node.func, "id", "") in ("Fr", "Fraction") and any(isinstance(a, ast.Constant) and type(a.value) is bool for a in node.args):
            bad.append("boolean argument")
        if isinstance(node, ast.Assert):
            bad.append("assert")
        if isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] not in allowed:
                    bad.append("import " + al.name)
        if isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in allowed:
                bad.append("from-import " + str(node.module))
    check("C10 hygiene: no float literal/call, no '/' or '//', no assert, stdlib-only imports (%d violations)" % len(bad),
          not bad)


def main():
    sys.stdout.write("verify_kp599.py -- KP599 Kneser-Poulsen #599 exact verifier\n")
    for fn in (C1, C2, C3, C4, C5, C6, C7, C8, C9, C10):
        fn()
    npass = sum(1 for _, ok in CHECKS if ok)
    if npass == len(CHECKS) == 77:
        sys.stdout.write("VERIFY_KP599: ALL %d CHECKS PASS\n" % len(CHECKS))
        return 0
    sys.stdout.write("VERIFY_KP599: %d/%d CHECKS PASS -- FAILURE\n" % (npass, len(CHECKS)))
    return 1


if __name__ == "__main__":
    sys.exit(main())
