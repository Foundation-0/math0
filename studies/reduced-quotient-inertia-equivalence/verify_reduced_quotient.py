#!/usr/bin/env python3
"""Exact verifier: reduced quotient and Sylvester inertia for Riesz charges on
affinely dependent sites.

Setting (notation of arXiv:2612.22234, Sections 2, 3 and 7). Sites a_1..a_N span
an affine space Pi of dimension m <= N-1. Exponent alpha > 0, d = alpha + 1,
r = 1 - 1/d. For lambda in the open simplex, F = (1/r) log G - log J with
G = sum c_i lambda_i^r, c_i = q_i^(1/d), J = sum_{i<j} |a_i - a_j|^2 lambda_i lambda_j.
The fiber over x in the open hull is K_x = {lambda > 0 : sum lambda_i = 1,
sum lambda_i a_i = x}; its direction space K has dimension k = N - 1 - m.
The reduced quotient is Ftilde(x) = max over K_x of F.

At an equilibrium p with barycentric weights lambda (charges q_i = lambda_i R_i^d,
that is kappa = 1) the script checks, in exact rational arithmetic:

  * F is stationary on the simplex and V is stationary on Pi;
  * on K the Hessian of F is -(1/(dJ)) sum (R_i/lambda_i)(v_i - lambda_i T)^2 < 0;
  * the Schur complement of the K-block equals (1/J)(2I - S^{-1}/d) in the
    coordinates w = sum v_i a_i, and has the inertia of Hess V|Pi = 2 alpha (2dS - I);
  * In(Hess F on the simplex) = (n+, n- + k, n0) of Hess V|Pi (Haynsworth);
  * (1/alpha) Hess log V - Hess Ftilde = (1/(dJ)) S^{-1} (2dS - I)^2;
  * the differential of p -> sum Lambda_i(p) a_i is 2dS;
  * min over the fiber of the variance form is w^T S^{-1} w (Gauss-Markov).

Inertia is computed twice: by symmetric elimination and by Descartes' rule on the
characteristic polynomial (exact for real-rooted polynomials). A small float
section checks the envelope numerically and only reports booleans.

Standard library only. Every check raises on failure, so -O changes nothing.
Writes REDUCED_QUOTIENT_CERT.json next to this file.
"""

import hashlib
import json
import math
import os
import sys
from fractions import Fraction as Fr
from itertools import combinations

CHECK_COUNT = [0]


class VerificationError(Exception):
    pass


def require(cond, msg):
    CHECK_COUNT[0] += 1
    if not cond:
        raise VerificationError(msg)


# ---------------------------------------------------------------------------
# exact linear algebra
# ---------------------------------------------------------------------------

def zeros(r, c):
    return [[Fr(0)] * c for _ in range(r)]


def eye(n):
    M = zeros(n, n)
    for i in range(n):
        M[i][i] = Fr(1)
    return M


def T(M):
    return [list(row) for row in zip(*M)]


def mul(A, B):
    Bt = T(B)
    return [[sum((a * b for a, b in zip(row, col)), Fr(0)) for col in Bt] for row in A]


def add(A, B, s=1):
    return [[a + s * b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def scal(c, A):
    return [[c * a for a in row] for row in A]


def quad(M, v):
    return sum((v[i] * M[i][j] * v[j] for i in range(len(v)) for j in range(len(v))), Fr(0))


def inv(M):
    n = len(M)
    A = [list(M[i]) + eye(n)[i] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        require(piv is not None, "singular matrix in inv")
        A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        A[c] = [x / pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]


def rank(rows):
    A = [list(r) for r in rows]
    rk, cols = 0, len(A[0]) if A else 0
    for c in range(cols):
        piv = next((r for r in range(rk, len(A)) if A[r][c] != 0), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        for r in range(len(A)):
            if r != rk and A[r][c] != 0:
                f = A[r][c] / A[rk][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[rk])]
        rk += 1
    return rk


def nullspace(rows, n):
    """Basis of {v in Q^n : rows v = 0} from the reduced row echelon form."""
    A = [list(r) for r in rows]
    pivots, rk = [], 0
    for c in range(n):
        piv = next((r for r in range(rk, len(A)) if A[r][c] != 0), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        pv = A[rk][c]
        A[rk] = [x / pv for x in A[rk]]
        for r in range(len(A)):
            if r != rk and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[rk])]
        pivots.append(c)
        rk += 1
    free = [c for c in range(n) if c not in pivots]
    basis = []
    for f in free:
        v = [Fr(0)] * n
        v[f] = Fr(1)
        for i, pc in enumerate(pivots):
            v[pc] = -A[i][f]
        basis.append(v)
    return basis


def inertia_elim(M):
    """(n+, n-, n0) by symmetric elimination with 1x1 and 2x2 pivots."""
    A = [list(r) for r in M]
    idx = list(range(len(A)))
    pos = neg = 0
    while idx:
        k = next((i for i in idx if A[i][i] != 0), None)
        if k is not None:
            pv = A[k][k]
            if pv > 0:
                pos += 1
            else:
                neg += 1
            rest = [i for i in idx if i != k]
            for i in rest:
                f = A[i][k] / pv
                if f != 0:
                    for j in rest:
                        A[i][j] -= f * A[k][j]
            idx = rest
            continue
        pair = next(((i, j) for i, j in combinations(idx, 2) if A[i][j] != 0), None)
        if pair is None:
            break
        i, j = pair
        b = A[i][j]
        pos += 1
        neg += 1
        Binv = {(i, i): Fr(0), (j, j): Fr(0), (i, j): 1 / b, (j, i): 1 / b}
        rest = [t for t in idx if t not in (i, j)]
        upd = {}
        for r in rest:
            for c in rest:
                upd[(r, c)] = sum((A[r][s] * Binv[(s, t)] * A[t][c]
                                   for s in (i, j) for t in (i, j)), Fr(0))
        for (r, c), u in upd.items():
            A[r][c] -= u
        idx = rest
    return (pos, neg, len(A) - pos - neg)


def charpoly(M):
    """Coefficients c_0..c_n of det(xI - M), Faddeev-LeVerrier, exact."""
    n = len(M)
    coeffs = [Fr(0)] * (n + 1)
    coeffs[n] = Fr(1)
    Mk = zeros(n, n)
    for k in range(1, n + 1):
        Mk = add(mul(M, Mk), scal(coeffs[n - k + 1], eye(n)))
        AM = mul(M, Mk)
        coeffs[n - k] = -sum((AM[i][i] for i in range(n)), Fr(0)) / k
    return coeffs


def sign_changes(seq):
    s = [x for x in seq if x != 0]
    return sum(1 for a, b in zip(s, s[1:]) if (a > 0) != (b > 0))


def inertia_descartes(M):
    c = charpoly(M)
    n = len(M)
    z = next(i for i in range(n + 1) if c[i] != 0)
    pos = sign_changes(c)
    neg = sign_changes([c[i] * (-1) ** i for i in range(n + 1)])
    require(pos + neg + z == n, "characteristic polynomial not real-rooted")
    return (pos, neg, z)


def inertia(M):
    if not M:
        return (0, 0, 0)
    a = inertia_elim(M)
    b = inertia_descartes(M)
    require(a == b, "inertia mismatch between elimination and Descartes: %s %s" % (a, b))
    return a


# ---------------------------------------------------------------------------
# the model
# ---------------------------------------------------------------------------

def frs(xs):
    return [Fr(x) for x in xs]


def analyse(sites, lam, alpha):
    """All exact quantities at the equilibrium p = sum lam_i a_i with q_i = lam_i R_i^d."""
    sites = [frs(a) for a in sites]
    lam = frs(lam)
    alpha = Fr(alpha)
    N, m = len(sites), len(sites[0])
    d = alpha + 1
    r = 1 - 1 / d
    require(all(l > 0 for l in lam) and sum(lam) == 1, "lambda not in the open simplex")
    aff = rank([[x - y for x, y in zip(a, sites[-1])] for a in sites[:-1]])
    require(aff == m, "sites must span R^m")
    k = N - 1 - m
    p = [sum(l * a[t] for l, a in zip(lam, sites)) for t in range(m)]
    b = [[p[t] - a[t] for t in range(m)] for a in sites]
    R = [sum(x * x for x in bi) for bi in b]
    require(all(Ri > 0 for Ri in R), "equilibrium at a source")
    Dm = [[sum((x - y) ** 2 for x, y in zip(ai, aj)) for aj in sites] for ai in sites]
    J = sum(Dm[i][j] * lam[i] * lam[j] for i in range(N) for j in range(i + 1, N))
    require(J == sum(l * Ri for l, Ri in zip(lam, R)), "parallel-axis identity")
    gradJ = [sum(Dm[i][j] * lam[j] for j in range(N)) for i in range(N)]
    require(all(gradJ[i] == R[i] + J for i in range(N)), "dJ/dlambda_i = R_i + J (Eq. 2.4)")

    # charges q_i = lam_i R_i^d, c_i = q_i^(1/d); then c_i lam_i^(r-1) = R_i exactly
    g = list(R)                       # c_i lam_i^(r-1)
    G = sum(gi * li for gi, li in zip(g, lam))
    gradF = [g[i] / G - gradJ[i] / J for i in range(N)]
    require(all(gradF[i] == gradF[0] for i in range(N)), "F stationary on the simplex")
    H = zeros(N, N)
    for i in range(N):
        for j in range(N):
            hG = (r - 1) * g[i] / lam[i] / G if i == j else Fr(0)
            hG -= r * g[i] * g[j] / G ** 2
            hJ = Dm[i][j] / J - gradJ[i] * gradJ[j] / J ** 2
            H[i][j] = hG - hJ

    # potential side, kappa = 1: q_i R_i^(-alpha-1) = lam_i, q_i R_i^(-alpha-2) = lam_i/R_i
    gradV = [sum(-2 * alpha * lam[i] * b[i][t] for i in range(N)) for t in range(m)]
    require(all(x == 0 for x in gradV), "V stationary at p")
    S = [[sum(lam[i] * b[i][s] * b[i][t] / R[i] for i in range(N)) for t in range(m)]
         for s in range(m)]
    require(sum(S[t][t] for t in range(m)) == 1, "trace S = 1")
    HV = [[sum(-2 * alpha * lam[i] * (1 if s == t else 0)
               + 4 * alpha * (alpha + 1) * lam[i] * b[i][s] * b[i][t] / R[i]
               for i in range(N)) for t in range(m)] for s in range(m)]
    twodS_I = add(scal(2 * d, S), eye(m), -1)
    require(HV == scal(2 * alpha, twodS_I), "Hess V|Pi = 2 alpha kappa (2dS - I) (Eq. 2.3)")
    Vval = sum(l * Ri for l, Ri in zip(lam, R))   # sum q_i R_i^-alpha with kappa = 1

    # tangent space of the simplex, fiber K, complement C
    Tb = [[Fr(1) if t == i else (Fr(-1) if t == N - 1 else Fr(0)) for t in range(N)]
          for i in range(N - 1)]
    cons = [[Fr(1)] * N] + [[a[t] for a in sites] for t in range(m)]
    Kb = nullspace(cons, N)
    require(len(Kb) == k, "dim K = N - 1 - m")
    Cb = []
    for t in Tb:
        if rank(Kb + Cb + [t]) > len(Kb) + len(Cb):
            Cb.append(t)
    require(len(Cb) == m, "complement of K in T has dimension m")
    HT = [[quad_bil(H, u, v) for v in Tb] for u in Tb]
    basis = Kb + Cb
    M = [[quad_bil(H, u, v) for v in basis] for u in basis]
    MKK = [row[:k] for row in M[:k]]
    MKC = [row[k:] for row in M[:k]]
    MCC = [row[k:] for row in M[k:]]

    # closed form on K (fiber concavity)
    def fiber_form(v):
        Tv = sum(vi * Ri for vi, Ri in zip(v, R)) / J
        return -sum(R[i] / lam[i] * (v[i] - lam[i] * Tv) ** 2 for i in range(N)) / (d * J)
    probes = list(Kb) + [[x + y for x, y in zip(u, v)] for u, v in combinations(Kb, 2)]
    for v in probes:
        require(quad(H, v) == fiber_form(v), "closed-form fiber Hessian")
        require(fiber_form(v) < 0, "strict fiber concavity")

    if k > 0:
        schur = add(MCC, mul(T(MKC), mul(inv(MKK), MKC)), -1)
    else:
        schur = MCC
    WC = T([[sum(c[i] * sites[i][t] for i in range(N)) for t in range(m)] for c in Cb])
    WCi = inv(WC)
    HFt = mul(T(WCi), mul(schur, WCi))
    Si = inv(S)
    formula = scal(1 / J, add(scal(2, eye(m)), scal(1 / d, Si), -1))
    require(HFt == formula, "Hess Ftilde = (1/J)(2I - S^{-1}/d)")

    # Pythagorean split: d2F[v,v] = Hess Ftilde[w,w] - (1/(dJ)) sum (R_i/lam_i)(u_i - u*_i)^2
    for v in Tb + [[x + y for x, y in zip(s, t)] for s, t in combinations(Tb, 2)]:
        w = [sum(v[i] * sites[i][t] for i in range(N)) for t in range(m)]
        tau = sum(vi * Ri for vi, Ri in zip(v, R)) / J
        u = [v[i] - tau * lam[i] for i in range(N)]
        Siw = [sum(Si[s][t] * w[t] for t in range(m)) for s in range(m)]
        ustar = [lam[i] / R[i] * sum(-b[i][t] * Siw[t] for t in range(m)) for i in range(N)]
        resid = sum(R[i] / lam[i] * (u[i] - ustar[i]) ** 2 for i in range(N))
        require(quad(H, v) == quad(HFt, w) - resid / (d * J), "Pythagorean split of d2F")

    # gap identity (1/alpha) Hess log V - Hess Ftilde = (1/(dJ)) S^{-1} (2dS - I)^2
    HlogV = scal(1 / (alpha * Vval), HV)
    gap = add(HlogV, HFt, -1)
    require(gap == scal(1 / (d * J), mul(Si, mul(twodS_I, twodS_I))), "gap identity")

    # differential of Theta(p) = sum Lambda_i(p) a_i equals 2dS
    dw = [[-2 * d * lam[i] * b[i][t] / R[i] for t in range(m)] for i in range(N)]
    sdw = [sum(dw[i][t] for i in range(N)) for t in range(m)]
    dLam = [[dw[i][t] - lam[i] * sdw[t] for t in range(m)] for i in range(N)]
    DTheta = [[sum(sites[i][s] * dLam[i][t] for i in range(N)) for t in range(m)]
              for s in range(m)]
    require(DTheta == scal(2 * d, S), "D Theta = 2dS")

    # Gauss-Markov: Schur complement of the variance form over K is S^{-1} in w
    Psi = [[(R[i] / lam[i] if i == j else Fr(0)) - R[i] * R[j] / J for j in range(N)]
           for i in range(N)]
    P = [[quad_bil(Psi, u, v) for v in basis] for u in basis]
    if k > 0:
        PS = add([row[k:] for row in P[k:]],
                 mul(T([row[k:] for row in P[:k]]),
                     mul(inv([row[:k] for row in P[:k]]), [row[k:] for row in P[:k]])), -1)
    else:
        PS = [row[k:] for row in P[k:]]
    require(mul(T(WCi), mul(PS, WCi)) == Si, "min over fiber of variance form = S^{-1}")

    In_V = inertia(HV)
    In_Ft = inertia(HFt)
    In_HT = inertia(HT)
    In_KK = inertia(MKK) if k else (0, 0, 0)
    In_sc = inertia(schur)
    require(In_KK == (0, k, 0), "K-block negative definite")
    require(In_Ft == In_V, "In(Hess Ftilde) = In(Hess V|Pi)")
    require(In_sc == In_V, "In(Schur) = In(Hess V|Pi)")
    require(In_HT == (In_V[0], In_V[1] + k, In_V[2]), "In(Hess F) = In(V) + (0, k, 0)")
    require(In_HT == tuple(x + y for x, y in zip(In_KK, In_sc)), "Haynsworth additivity")
    gapIn = inertia(gap)
    require(gapIn[1] == 0, "gap PSD")
    require(gapIn[2] == In_V[2], "gap kernel = ker Hess V")
    return {
        "N": N, "m": m, "k": k, "d": d, "p": p, "R": R, "J": J, "S": S, "H": H,
        "HT": HT, "HV": HV, "HFt": HFt, "Kb": Kb, "gap": gap, "In_V": In_V,
        "In_Ft": In_Ft, "In_HT": In_HT, "schur": schur, "MKK": MKK, "lam": lam,
        "sites": sites, "alpha": alpha, "fiber_form": fiber_form, "Si": Si,
        "twodS_I": twodS_I,
    }


def quad_bil(M, u, v):
    return sum((u[i] * M[i][j] * v[j] for i in range(len(u)) for j in range(len(v))), Fr(0))


def S_str(x):
    return str(x)


def mat_str(M):
    return [[str(x) for x in row] for row in M]


# ---------------------------------------------------------------------------
# configurations
# ---------------------------------------------------------------------------

ALPHAS = ["1/2", "1", "2", "3"]
EXTRA_ALPHAS = ["1/3", "7/4", "5"]

SQUARE = [(0, 0), (1, 0), (1, 1), (0, 1)]
TRIANGLE = [(0, 0), (4, 0), (1, 3)]
QUAD = [(0, 0), (5, 0), (4, 3), (1, 4)]
PENT = [(0, 0), (4, 0), (6, 3), (3, 6), (-1, 3)]
HEX = [(0, 0), (3, -1), (6, 1), (6, 4), (2, 6), (-1, 3)]
TRI_PLUS_INNER = [(0, 0), (6, 0), (0, 6), (1, 2)]
LINE3 = [(0,), (1,), (3,)]
LINE4 = [(0,), (1,), (3,), (7,)]
SPACE5 = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1)]
SPACE6 = [(0, 0, 0), (2, 0, 0), (0, 2, 0), (0, 0, 2), (2, 2, 0), (1, 1, 2)]
OCT_PLANE = [(1, 0), (-1, 0), (0, 1), (0, -1),
             (Fr(3, 5), Fr(4, 5)), (Fr(-3, 5), Fr(-4, 5)),
             (Fr(4, 5), Fr(-3, 5)), (Fr(-4, 5), Fr(3, 5))]
HEX_SYM = [(1, 0), (-1, 0), (Fr(3, 5), Fr(4, 5)), (Fr(-3, 5), Fr(-4, 5)),
           (Fr(-3, 5), Fr(4, 5)), (Fr(3, 5), Fr(-4, 5))]

NAMED = {
    "square": SQUARE, "triangle": TRIANGLE, "quadrilateral": QUAD, "pentagon": PENT,
    "hexagon": HEX, "triangle_with_inner_site": TRI_PLUS_INNER, "line3": LINE3,
    "line4": LINE4, "space5": SPACE5, "space6": SPACE6, "octagon_sym": OCT_PLANE,
    "hexagon_sym": HEX_SYM,
}


def grid(N, D):
    """All lambda with positive integer numerators summing to D."""
    def rec(n, rem):
        if n == 1:
            yield (rem,)
            return
        for x in range(1, rem - n + 2):
            for rest in rec(n - 1, rem - x):
                yield (x,) + rest
    for t in rec(N, D):
        yield [Fr(x, D) for x in t]


def is_source(sites, lam):
    m = len(sites[0])
    p = [sum(Fr(l) * Fr(a[t]) for l, a in zip(lam, sites)) for t in range(m)]
    return any(all(Fr(a[t]) == p[t] for t in range(m)) for a in sites)


# ---------------------------------------------------------------------------
# sections
# ---------------------------------------------------------------------------

def section_square():
    out = {}
    lam = [Fr(1, 4)] * 4
    res = analyse(SQUARE, lam, "1/2")
    v = [Fr(1), Fr(-1), Fr(1), Fr(-1)]
    require(sum(v) == 0 and all(sum(v[i] * Fr(SQUARE[i][t]) for i in range(4)) == 0
                                for t in range(2)), "v in K")
    val = quad(res["H"], v)
    require(val == Fr(-32, 3), "square fiber curvature -32/3")
    kappa = Fr(4)
    HVk = scal(kappa, res["HV"])
    require(HVk == scal(Fr(2), eye(2)), "Hess V = 2I with kappa = 4 (q_i = R_i^(3/2))")
    require(res["In_V"] == (2, 0, 0) and res["In_HT"] == (2, 1, 0), "square inertias")
    require(res["HFt"] == scal(Fr(4, 3), eye(2)), "square Hess Ftilde = (4/3) I")
    out["fiber_direction"] = [str(x) for x in v]
    out["d2F_fiber"] = str(val)
    out["hess_V_kappa_4"] = mat_str(HVk)
    out["hess_Ftilde"] = mat_str(res["HFt"])
    out["inertia_hess_V"] = list(res["In_V"])
    out["inertia_hess_F_simplex"] = list(res["In_HT"])
    out["unqualified_prop_7_2_holds_here"] = False
    per_alpha = {}
    for a in ALPHAS + EXTRA_ALPHAS:
        rr = analyse(SQUARE, lam, a)
        require(quad(rr["H"], v) == -16 / rr["d"], "square fiber curvature -16/d")
        require(rr["In_V"] == (2, 0, 0) and rr["In_HT"] == (2, 1, 0), "square all alpha")
        per_alpha[a] = {"d2F_fiber": str(quad(rr["H"], v)),
                        "hess_Ftilde_diag": str(rr["HFt"][0][0]),
                        "inertia_F": list(rr["In_HT"])}
    out["per_alpha"] = per_alpha
    return out


def section_sweep():
    """All lambda on rational grids, all alphas, N = 3..6 planar plus m = 1 and m = 3."""
    plan = [
        ("triangle", TRIANGLE, 12), ("quadrilateral", QUAD, 10),
        ("square", SQUARE, 10), ("pentagon", PENT, 9), ("hexagon", HEX, 8),
        ("triangle_with_inner_site", TRI_PLUS_INNER, 9),
        ("line3", LINE3, 10), ("line4", LINE4, 9),
        ("space5", SPACE5, 8), ("space6", SPACE6, 8),
        ("hexagon_sym", HEX_SYM, 8), ("octagon_sym", OCT_PLANE, 9),
    ]
    hist = {}
    cases = 0
    v_min_f_saddle = 0
    for name, sites, D in plan:
        for lam in grid(len(sites), D):
            if is_source(sites, lam):
                continue
            for a in ALPHAS:
                res = analyse(sites, lam, a)
                cases += 1
                key = "%s|N=%d|m=%d|V=%s|F=%s" % (
                    name, res["N"], res["m"], "".join(map(str, res["In_V"])),
                    "".join(map(str, res["In_HT"])))
                hist[key] = hist.get(key, 0) + 1
                if res["In_V"] == (res["m"], 0, 0) and res["k"] > 0:
                    v_min_f_saddle += 1
                    require(res["In_HT"][1] == res["k"], "Morse index of F at a V-minimum = k")
    require(v_min_f_saddle > 0, "found V-minima on dependent sites")
    return {"cases": cases, "inertia_histogram": dict(sorted(hist.items())),
            "v_minimum_with_F_saddle_cases": v_min_f_saddle}


def section_degenerate():
    lam = [Fr(1, 3), Fr(1, 12), Fr(1, 3), Fr(1, 4)]
    res = analyse(QUAD, lam, "1/2")
    require(res["In_V"] == (1, 0, 1), "degenerate Coulomb equilibrium on asymmetric quadrilateral")
    require(res["In_Ft"] == (1, 0, 1) and res["In_HT"] == (1, 1, 1), "degenerate inertia law")
    lam2 = [Fr(1, 8), Fr(1, 8), Fr(3, 8), Fr(3, 8)]
    rh = [(2, 0), (-2, 0), (0, 1), (0, -1)]
    res2 = analyse(rh, lam2, "1")
    require(res2["In_V"] == (1, 0, 1) and res2["In_HT"] == (1, 1, 1), "rhombus degenerate")
    return {
        "asymmetric_quadrilateral": {"sites": [list(map(str, s)) for s in QUAD],
                                     "lambda": [str(x) for x in lam], "alpha": "1/2",
                                     "S": mat_str(res["S"]),
                                     "inertia_V": list(res["In_V"]),
                                     "inertia_Ftilde": list(res["In_Ft"]),
                                     "inertia_F_simplex": list(res["In_HT"])},
        "rhombus": {"sites": [list(map(str, s)) for s in rh],
                    "lambda": [str(x) for x in lam2], "alpha": "1",
                    "inertia_V": list(res2["In_V"]),
                    "inertia_F_simplex": list(res2["In_HT"])},
    }


def section_vanishing_charge():
    """A fourth site whose weight tends to zero: the reduced Hessian converges to the
    triangle's, the fiber curvature diverges like -R_4 u_4^2/(dJ eps)."""
    tri = [(0, 0), (6, 0), (0, 6)]
    a4 = (5, 5)
    p = (Fr(2), Fr(2))
    alpha = "1"

    def bary(y):
        return [1 - y[0] / 6 - y[1] / 6, y[0] / 6, y[1] / 6]

    base = analyse(tri, bary(p), alpha)
    out = {"triangle_hess_Ftilde": mat_str(base["HFt"]), "steps": []}
    prev = None
    for e in [Fr(1, 10), Fr(1, 100), Fr(1, 1000), Fr(1, 10000), Fr(1, 10 ** 6)]:
        y = ((p[0] - e * 5) / (1 - e), (p[1] - e * 5) / (1 - e))
        lam = [(1 - e) * x for x in bary(y)] + [e]
        res = analyse(tri + [a4], lam, alpha)
        require(res["p"] == list(p), "fixed equilibrium point")
        u = res["Kb"][0]
        u = [x / u[3] for x in u]
        curv = res["fiber_form"](u)
        limit = -res["R"][3] / (res["d"] * res["J"])
        err_c = abs(e * curv - limit)
        err_h = max(abs(x - y) for rx, ry in zip(res["HFt"], base["HFt"]) for x, y in zip(rx, ry))
        require(err_h <= 10 * e, "reduced Hessian converges linearly")
        require(err_c <= 10 * e, "rescaled fiber curvature converges")
        require(res["In_Ft"] == base["In_V"], "reduced inertia equals the triangle's")
        if prev is not None:
            require(err_h < prev, "monotone convergence")
        prev = err_h
        out["steps"].append({"eps": str(e), "eps_times_fiber_curvature": str(e * curv),
                             "limit": str(limit), "max_abs_hess_Ftilde_error": str(err_h),
                             "inertia_F_simplex": list(res["In_HT"])})
    return out


def section_minimal_family():
    """For each m in {1,2,3} and N = m+2 (and larger N planar), a V-minimum whose
    lambda is a saddle of F of index N-1-m."""
    rows = []
    specs = [
        ("line3", LINE3, [Fr(1, 3)] * 3, ALPHAS),
        ("square", SQUARE, [Fr(1, 4)] * 4, ALPHAS),
        ("pentagon", PENT, None, ALPHAS),
        ("hexagon_sym", HEX_SYM, [Fr(1, 6)] * 6, ALPHAS),
        ("octagon_sym", OCT_PLANE, [Fr(1, 8)] * 8, ALPHAS),
        ("space5", SPACE5, [Fr(1, 5)] * 5, ["2", "3"]),
    ]
    for name, sites, lam, alphas in specs:
        if lam is None:
            lam = best_isotropic(sites)
        for a in alphas:
            res = analyse(sites, lam, a)
            require(res["In_V"] == (res["m"], 0, 0), "V-minimum (%s, alpha=%s)" % (name, a))
            require(res["In_HT"] == (res["m"], res["k"], 0), "F saddle of index k")
            rows.append({"name": name, "N": res["N"], "m": res["m"], "alpha": a,
                         "lambda": [str(x) for x in lam],
                         "inertia_V": list(res["In_V"]), "inertia_F_simplex": list(res["In_HT"])})
    # space5 at alpha = 1/2 and 1: tr(2dS - I) = 2d - 3 is 0 and 1, so check no minimum
    for a in ["1/2", "1"]:
        res = analyse(SPACE5, [Fr(1, 5)] * 5, a)
        tr = sum(res["twodS_I"][t][t] for t in range(3))
        require(tr == 2 * res["d"] - 3, "trace of 2dS - I in R^3")
        require(res["In_V"][0] < 3, "no minimum for alpha >= (m-2)/2 here")
        if a == "1/2":
            require(tr == 0, "harmonic in R^3 at alpha = 1/2")
        else:
            require(tr == 1 and res["In_V"] == (2, 1, 0), "alpha = 1: trace 1, inertia (2,1,0)")
    # space5 at alpha = 1/4 < (m-2)/2: V has a nondegenerate local maximum, and the
    # critical point of F is a local maximum, not a saddle (README line 3)
    res = analyse(SPACE5, [Fr(1, 5)] * 5, "1/4")
    require(res["In_V"] == (0, 3, 0), "V local maximum at alpha = 1/4")
    require(res["In_HT"] == (0, 4, 0), "F local maximum at alpha = 1/4")
    return rows


def best_isotropic(sites):
    """Deterministic grid lambda minimising |S - I/m| (max entry) for a V-minimum."""
    N, m = len(sites), len(sites[0])
    best = None
    for lam in grid(N, 12):
        if is_source(sites, lam):
            continue
        p = [sum(l * Fr(a[t]) for l, a in zip(lam, sites)) for t in range(m)]
        b = [[p[t] - Fr(a[t]) for t in range(m)] for a in sites]
        R = [sum(x * x for x in bi) for bi in b]
        S = [[sum(lam[i] * b[i][s] * b[i][t] / R[i] for i in range(N)) for t in range(m)]
             for s in range(m)]
        err = max(abs(S[s][t] - (Fr(1, m) if s == t else 0)) for s in range(m) for t in range(m))
        key = (err, [str(x) for x in lam])
        if best is None or key < best[0]:
            best = (key, lam)
    return best[1]


def section_mutations():
    """Each mutated claim must be rejected."""
    rejected = {}
    sq = analyse(SQUARE, [Fr(1, 4)] * 4, "1/2")
    # M1 unqualified Prop. 7.2 as an inertia statement
    rejected["unqualified_equivalence_In_F_eq_In_V"] = sq["In_HT"] != sq["In_V"]
    # M2 minimising over the fiber (sign-flipped K block) instead of maximising
    q = analyse(QUAD, [Fr(3, 10), Fr(1, 5), Fr(3, 10), Fr(1, 5)], "1")
    k = q["k"]
    rejected["fiber_block_positive_inf_convention"] = k > 0 and inertia(q["MKK"]) != (k, 0, 0)
    # M3 dropping the 1/d factor
    wrong = scal(1 / q["J"], add(scal(2, eye(2)), q["Si"], -1))
    rejected["missing_1_over_d"] = wrong != q["HFt"]
    # M4 Ftilde equals (1/alpha) log V up to second order
    rejected["ftilde_equals_log_V"] = any(x != 0 for row in q["gap"] for x in row)
    # M5 wrong Morse shift N - m instead of N - 1 - m
    rejected["wrong_shift_N_minus_m"] = q["In_HT"] != (q["In_V"][0], q["In_V"][1] + q["N"] - q["m"],
                                                        q["In_V"][2])
    # M6 a perturbed charge breaks stationarity: replace R_1 by 2 R_1 in c_i lam_i^(r-1)
    lam = q["lam"]
    R = list(q["R"])
    g = [2 * R[0]] + R[1:]
    G = sum(gi * li for gi, li in zip(g, lam))
    Dm = [[sum((x - y) ** 2 for x, y in zip(ai, aj)) for aj in q["sites"]] for ai in q["sites"]]
    gJ = [sum(Dm[i][j] * lam[j] for j in range(4)) for i in range(4)]
    gF = [g[i] / G - gJ[i] / q["J"] for i in range(4)]
    rejected["perturbed_charge_not_critical"] = any(x != gF[0] for x in gF)
    for name, ok in rejected.items():
        require(ok, "mutation not rejected: " + name)
    return rejected


def section_float_envelope():
    """Numerical cross-check of the envelope: Ftilde by direct fiber maximisation.
    Reports booleans only."""
    sites = [(0.0, 0.0), (5.0, 0.0), (4.0, 3.0), (1.0, 4.0)]
    lam0 = [Fr(3, 10), Fr(1, 5), Fr(3, 10), Fr(1, 5)]
    alpha = 1.0
    d = alpha + 1
    r = 1 - 1 / d
    ex = analyse(QUAD, lam0, "1")
    p = [float(x) for x in ex["p"]]
    q = []
    for l, a in zip(lam0, sites):
        R = (p[0] - a[0]) ** 2 + (p[1] - a[1]) ** 2
        q.append(float(l) * R ** d)
    c = [qi ** (1 / d) for qi in q]
    u = [float(x) for x in ex["Kb"][0]]

    def F(lam):
        G = sum(ci * li ** r for ci, li in zip(c, lam))
        J = sum(((sites[i][0] - sites[j][0]) ** 2 + (sites[i][1] - sites[j][1]) ** 2)
                * lam[i] * lam[j] for i in range(4) for j in range(i + 1, 4))
        return math.log(G) / r - math.log(J)

    def logV(x):
        return math.log(sum(qi * ((x[0] - a[0]) ** 2 + (x[1] - a[1]) ** 2) ** (-alpha)
                            for qi, a in zip(q, sites))) / alpha

    def particular(x):
        # solve lam_1..lam_3 with lam_4 = 0: sum = 1, sum lam a = x
        A = [[1.0, 1.0, 1.0], [sites[0][0], sites[1][0], sites[2][0]],
             [sites[0][1], sites[1][1], sites[2][1]]]
        rhs = [1.0, x[0], x[1]]
        det = lambda M: (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                         - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                         + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
        D0 = det(A)
        sol = []
        for j in range(3):
            Aj = [row[:] for row in A]
            for i in range(3):
                Aj[i][j] = rhs[i]
            sol.append(det(Aj) / D0)
        return sol + [0.0]

    def Ftilde(x):
        base = particular(x)
        lo, hi = -1e9, 1e9
        for bi, ui in zip(base, u):
            if ui > 0:
                lo = max(lo, -bi / ui)
            elif ui < 0:
                hi = min(hi, -bi / ui)
        lo, hi = lo + 1e-15, hi - 1e-15
        phi = (math.sqrt(5) - 1) / 2
        a, b = lo, hi
        for _ in range(200):
            x1, x2 = b - phi * (b - a), a + phi * (b - a)
            f1 = F([bi + x1 * ui for bi, ui in zip(base, u)])
            f2 = F([bi + x2 * ui for bi, ui in zip(base, u)])
            if f1 < f2:
                a = x1
            else:
                b = x2
        t = (a + b) / 2
        return F([bi + t * ui for bi, ui in zip(base, u)])

    h = 1e-3
    Hn = [[0.0, 0.0], [0.0, 0.0]]
    for i in range(2):
        for j in range(2):
            def at(si, sj):
                x = list(p)
                x[i] += si * h
                x[j] += sj * h
                return Ftilde(x)
            Hn[i][j] = (at(1, 1) - at(1, -1) - at(-1, 1) + at(-1, -1)) / (4 * h * h)
    He = [[float(x) for x in row] for row in ex["HFt"]]
    scale = max(abs(x) for row in He for x in row)
    hess_ok = max(abs(Hn[i][j] - He[i][j]) for i in range(2) for j in range(2)) < 1e-3 * scale
    touch_ok = abs(Ftilde(p) - logV(p)) < 1e-9
    below_ok = all(logV([p[0] + dx, p[1] + dy]) - Ftilde([p[0] + dx, p[1] + dy]) > 1e-9
                   for dx, dy in [(0.2, 0.0), (0.0, -0.2), (0.15, 0.1)])
    require(hess_ok, "finite-difference Hessian of Ftilde matches the Schur formula")
    require(touch_ok, "Ftilde touches (1/alpha) log V at the equilibrium")
    require(below_ok, "Ftilde < (1/alpha) log V away from the equilibrium")
    return {"hessian_matches_schur_formula": hess_ok, "touches_log_V_at_equilibrium": touch_ok,
            "strictly_below_log_V_off_equilibrium": below_ok}


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    cert = {
        "statement": {
            "inertia_law": "In(Hess F on the simplex) = (n+(V), n-(V) + N - 1 - m, n0(V)); "
                           "In(Hess Ftilde) = In(Hess V|Pi)",
            "reduced_hessian": "Hess Ftilde = (1/J)(2I - S^-1/d)",
            "fiber_hessian": "d2F[v,v] = -(1/(dJ)) sum (R_i/lambda_i)(v_i - lambda_i T)^2, "
                             "T = sum v_i R_i / J, v in K",
            "gap": "(1/alpha) Hess log V - Hess Ftilde = (1/(dJ)) S^-1 (2dS - I)^2",
            "normalisation": "q_i = lambda_i R_i^d (kappa = 1) unless stated",
        },
        "square": section_square(),
        "sweep": section_sweep(),
        "degenerate": section_degenerate(),
        "vanishing_charge": section_vanishing_charge(),
        "minimal_family": section_minimal_family(),
        "mutations_rejected": section_mutations(),
        "float_envelope": section_float_envelope(),
    }
    cert["checks"] = CHECK_COUNT[0]
    cert["result"] = "PASS"
    text = json.dumps(cert, sort_keys=True, indent=1) + "\n"
    name = "REDUCED_QUOTIENT_CERT.json"
    if len(sys.argv) == 3 and sys.argv[1] == "--out":
        name = os.path.basename(sys.argv[2])
    path = os.path.join(here, name)
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(text)
    print("checks", CHECK_COUNT[0])
    print("cases", cert["sweep"]["cases"])
    print("cert_sha256", hashlib.sha256(text.encode("utf-8")).hexdigest())
    print("PASS")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        print("FAIL:", exc)
        sys.exit(1)
