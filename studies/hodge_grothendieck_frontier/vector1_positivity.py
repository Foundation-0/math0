#!/usr/bin/env python3
"""vector1_positivity.py - exact-Q witnesses for the Vector 1 companion document.

Hodge-Grothendieck frontier study, 2026-12-31.
Pure stdlib: int + fractions.Fraction only. ZERO floats, ZERO bare asserts.
Every check is fail-closed (raises ValueError) and registered in CHECKS.

Groups:
  A  exact rational linear algebra self-tests
  B  PolPos witnesses: same pos(F,Fbar), polarized vs unpolarized (Q^4, weight 1; Q^2, weight 0)
  C  Frobenius-shortness bridge: similitude spectral-purity theorem + both necessity witnesses
  D  orthogonality of signature-blindness and Ext-blindness (Q-toys + unit-corner corner re-verification)
  E  J3(O) arithmetic self-tests (octonions, norm, adjoint, Glennie polynomials)
  F  Strike #3: do cubic + inverse-Lefschetz (star) numbers determine Q8^2?
  G  special-vs-exceptional obstruction: G8 = 0 in free associative ring and on Sym_3(Q),
     G8 != 0 on J3(O) with exact invariants
"""
import random
import sys
from math import lcm
from fractions import Fraction
from itertools import combinations_with_replacement, product

HALF = Fraction(1, 2)
CHECKS = []


def check(name, cond):
    """Fail-closed registration: every check raises on failure."""
    CHECKS.append((name, bool(cond)))
    if not cond:
        raise ValueError("FAIL: " + name)


# ============================================================ group A: exact linear algebra
def mat_mul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]


def mat_T(A):
    return [list(r) for r in zip(*A)]


def mat_sub(A, B):
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_scale(c, A):
    return [[c * a for a in r] for r in A]


def eye(n):
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_vec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def inertia(M):
    """(pos, neg, zero) inertia of a symmetric rational matrix, exact Sylvester LDL^T."""
    m = [[Fraction(x) for x in r] for r in M]
    pos = neg = 0
    while m:
        n = len(m)
        p = next((i for i in range(n) if m[i][i]), None)
        if p is None:
            pair = next(((i, j) for i in range(n) for j in range(i) if m[i][j]), None)
            if pair is None:
                return pos, neg, n
            i, j = pair
            m[i] = [x + y for x, y in zip(m[i], m[j])]
            for row in m:
                row[i] += row[j]
            p = i
        d = m[p][p]
        if d > 0:
            pos += 1
        else:
            neg += 1
        keep = [i for i in range(n) if i != p]
        m = [[m[i][j] - Fraction(m[i][p] * m[p][j], d) for j in keep] for i in keep]
    return pos, neg, 0


def charpoly(M):
    """Exact characteristic polynomial det(xI - M) over Q, Faddeev-LeVerrier."""
    n = len(M)
    M = [[Fraction(x) for x in r] for r in M]
    I = eye(n)
    # c[0] = 1; M_k = M*(M_{k-1} + c_{k-1} I); c_k = -tr(M_k)/k
    cs = [Fraction(1)]
    B = [row[:] for row in I]  # B_0 = I
    for k in range(1, n + 1):
        MB = mat_mul(M, B)
        c = -sum(MB[i][i] for i in range(n)) / k
        cs.append(c)
        B = [[MB[i][j] + (c if i == j else 0) for j in range(n)] for i in range(n)]
    # poly coefficients low-to-high: det(xI-M) = x^n + c1 x^{n-1} + ... + cn
    return list(reversed(cs))  # [cn, ..., c1, 1] low-to-high


def poly_mul(p, q):
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_from_roots(roots):
    """Product of (x - r) over roots, low-to-high coefficients."""
    p = [Fraction(1)]
    for r in roots:
        p = poly_mul(p, [-Fraction(r), Fraction(1)])
    return p


def poly_eval(p, x):
    out = Fraction(0)
    for c in reversed(p):
        out = out * x + c
    return out


def g_linalg():
    rng = random.Random(101)
    for _ in range(20):
        n = rng.randint(1, 5)
        M = [[Fraction(rng.randint(-3, 3), rng.randint(1, 3)) for _ in range(n)] for _ in range(n)]
        cp = charpoly(M)
        check("charpoly degree", len(cp) == n + 1 and cp[-1] == 1)
        check("charpoly(M) = 0 (Cayley-Hamilton)",
              all(sum(cp[k] * mat_mul_power(M, k)[i][j] for k in range(n + 1)) == 0
                  for i in range(n) for j in range(n)))
        # inertia of a random symmetric matrix equals signature of LDL
        S = [[Fraction(rng.randint(-2, 2)) for _ in range(n)] for _ in range(n)]
        S = [[S[i][j] + S[j][i] for j in range(n)] for i in range(n)]
        p, ng, z = inertia(S)
        check("inertia totals", p + ng + z == n)
    # charpoly of diag
    check("charpoly diag", charpoly([[Fraction(2), 0], [0, Fraction(-1, 2)]])
          == poly_from_roots([Fraction(2), Fraction(-1, 2)]))


def mat_mul_power(M, k):
    n = len(M)
    R = eye(n)
    for _ in range(k):
        R = mat_mul(R, M)
    return R


# ============================================================ group B: PolPos witnesses
# Weight-1 Hodge structure on Q^4: complex structure J = J0 (+) J0, J0 = [[0,-1],[1,0]].
# Alternating forms S_A = 1/2 (w (+) -w), S_B = 1/2 (w (+) w), w = [[0,-1],[1,0]].
# S_A comes from the INDEFINITE Hermitian form h = diag(1,-1) on C^2 (S(x,y) = 1/2 Im z_x^T H zbar_y);
# S_B from the DEFINITE h = diag(1,1).  Same J, hence same filtrations F, Fbar, hence same pos.
J0 = [[Fraction(0), Fraction(-1)], [Fraction(1), Fraction(0)]]
W0 = [[Fraction(0), Fraction(-1)], [Fraction(1), Fraction(0)]]  # alternating omega


def block_diag(A, B):
    n, m = len(A), len(B)
    out = [[Fraction(0)] * (n + m) for _ in range(n + m)]
    for i in range(n):
        for j in range(n):
            out[i][j] = A[i][j]
    for i in range(m):
        for j in range(m):
            out[n + i][n + j] = B[i][j]
    return out


J4 = block_diag(J0, J0)
S_A = mat_scale(HALF, block_diag(W0, mat_scale(-1, W0)))
S_B = mat_scale(HALF, block_diag(W0, W0))


def bilinear(S, x, y):
    return sum(x[i] * S[i][j] * y[j] for i in range(len(x)) for j in range(len(y)))


def gram(S, bas):
    return [[bilinear(S, u, v) for v in bas] for u in bas]


def is_alternating(S, bas):
    """True iff S(u,v) + S(v,u) == 0 for all basis pairs (so also S(u,u) == 0).

    Tests full skew-symmetry, not just the diagonal: the symmetric form
    [[0,1],[1,0]] vanishes on basis diagonals but is not alternating.
    """
    g = gram(S, bas)
    n = len(bas)
    return all(g[i][j] + g[j][i] == 0 for i in range(n) for j in range(n))


def g_polpos():
    bas = eye(4)
    # --- compatibility S(Jx,Jy) = S(x,y)  <=>  S(H^{1,0},H^{1,0}) = 0 (Hodge form condition)
    for S, nm in ((S_A, "A"), (S_B, "B")):
        lhs = gram(S, [mat_vec(J4, list(r)) for r in bas])
        rhs = gram(S, bas)
        # S(Jx,Jy) as a gram: bilinear(S, Jx, Jy)
        lhs = [[bilinear(S, mat_vec(J4, list(u)), mat_vec(J4, list(v))) for v in bas] for u in bas]
        check("compatibility S(Jx,Jy)=S(x,y) witness " + nm, lhs == rhs)
        check("S alternating " + nm, is_alternating(S, bas))
    # teeth: the alternating test must reject symmetric forms such as
    # [[0,1],[1,0]], which vanish on basis diagonals but are not alternating
    check("alternating test rejects symmetric [[0,1],[1,0]]",
          not is_alternating([[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]], eye(2)))
    # --- PolPos: Q_S(x,y) = S(Jx, y) must be symmetric; its inertia is the polarization certificate
    for S, nm, want in ((S_A, "A", (2, 2, 0)), (S_B, "B", (4, 0, 0))):
        Q = [[bilinear(S, mat_vec(J4, list(u)), list(v)) for v in bas] for u in bas]
        check("Q_S symmetric " + nm, Q == mat_T(Q))
        got = inertia(Q)
        check("PolPos inertia witness " + nm + " = " + str(want), got == want)
    # g_S(x,y) = S(x, Jy) = -Q_S (alternating); inertia of g_A is (2,2), of g_B is (0,4)
    gA = [[bilinear(S_A, list(u), mat_vec(J4, list(v))) for v in bas] for u in bas]
    gB = [[bilinear(S_B, list(u), mat_vec(J4, list(v))) for v in bas] for u in bas]
    check("g_A inertia (2,2)", inertia(gA) == (2, 2, 0))
    check("g_B inertia (0,4)", inertia(gB) == (0, 4, 0))
    # --- pos(F,Fbar) computed exactly over Q(i): F^1 = ker(J - iI), Fbar^1 = ker(J + iI)
    h10, h01, opp = hodge_numbers_qi(J4)
    check("h^{1,0} = h^{0,1} = 2", (h10, h01) == (2, 2))
    check("opposed: F^1 + Fbar^1 = C^4", opp == 4)
    pos = sorted([-1] * h10 + [1] * h01)
    check("pos(F,Fbar) = {-1,-1,1,1} (identical for S_A and S_B, same J)", pos == [-1, -1, 1, 1])
    # --- weight-0 minimal witness on Q^2: pos = {0,0} for both, PolPos = inertia(S)
    S0u = [[Fraction(1), 0], [0, Fraction(-1)]]
    S0p = [[Fraction(1), 0], [0, Fraction(1)]]
    check("weight-0 unpolarized inertia (1,1)", inertia(S0u) == (1, 1, 0))
    check("weight-0 polarized inertia (2,0)", inertia(S0p) == (2, 0, 0))


# ---- Q(i) arithmetic for exact Hodge numbers
def ci_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def ci_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def ci_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def ci_scale(c, a):
    return (c * a[0], c * a[1])


def rank_qi(rows, n):
    """Rank over Q(i) of rows (list of lists of (re,im))."""
    m = [[ci for ci in r] for r in rows]
        # gaussian elimination
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(m)) if m[i][c] != (0, 0)), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        pv = m[r][c]
        inv = (pv[0] / (pv[0] ** 2 + pv[1] ** 2), -pv[1] / (pv[0] ** 2 + pv[1] ** 2))
        m[r] = [ci_mul(x, inv) for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != (0, 0):
                f = m[i][c]
                m[i] = [ci_sub(x, ci_mul(f, y)) for x, y in zip(m[i], m[r])]
        piv.append(c)
        r += 1
    return r


def hodge_numbers_qi(J):
    """h^{1,0} = dim ker(J - iI) over Q(i); opposition = dim(ker(J-iI) + ker(J+iI))."""
    n = len(J)
    I = eye(n)
    Ji = [[(J[i][j], Fraction(0)) for j in range(n)] for i in range(n)]
    iI = [[(Fraction(0), I[i][j]) for j in range(n)] for i in range(n)]
    minus = [[ci_sub(Ji[i][j], iI[i][j]) for j in range(n)] for i in range(n)]
    plus = [[ci_add(Ji[i][j], iI[i][j]) for j in range(n)] for i in range(n)]
    h10 = n - rank_qi(minus, n)
    h01 = n - rank_qi(plus, n)
    # dim of sum of the two kernels = n - rank of stacked... use: dim(k1+k2) = d1+d2-dim(k1∩k2);
    # k1∩k2 = ker of stacked matrix
    stacked = minus + plus
    inter = n - rank_qi(stacked, n)
    return h10, h01, h10 + h01 - inter


# ============================================================ group C: Frobenius-shortness bridge
def g_similitude():
    bas = eye(4)
    # --- Witness A (unpolarized, PolPos (2,2)) with phi commuting with J, q = 1, eigenvalues 3,3,1/3,1/3
    phi = mat_scale(Fraction(1, 3), [
        [5, 0, 4, 0],
        [0, 5, 0, 4],
        [4, 0, 5, 0],
        [0, 4, 0, 5]])
    phi = [[Fraction(x) for x in r] for r in phi]
    check("phi J = J phi (preserves F and Fbar)", mat_mul(phi, J4) == mat_mul(J4, phi))
    check("phi^T S_A phi = S_A (similitude q=1)",
          mat_mul(mat_mul(mat_T(phi), S_A), phi) == S_A)
    cp = charpoly(phi)
    check("charpoly(phi) = (x-3)^2 (x-1/3)^2",
          cp == poly_from_roots([Fraction(3), Fraction(3), Fraction(1, 3), Fraction(1, 3)]))
    check("PolPos of witness A indefinite (2,2)",
          inertia([[bilinear(S_A, mat_vec(J4, list(u)), list(v)) for v in bas] for u in bas]) == (2, 2, 0))
    # --- Witness B (polarized, PolPos definite) with unitary phi_B: purity HOLDS (positive direction)
    phiB = mat_scale(Fraction(1, 5), [
        [3, 0, 4, 0],
        [0, 3, 0, 4],
        [-4, 0, 3, 0],
        [0, -4, 0, 3]])
    phiB = [[Fraction(x) for x in r] for r in phiB]
    check("phiB J = J phiB", mat_mul(phiB, J4) == mat_mul(J4, phiB))
    check("phiB^T S_B phiB = S_B (q=1)",
          mat_mul(mat_mul(mat_T(phiB), S_B), phiB) == S_B)
    cpB = charpoly(phiB)
    # eigenvalues (3±4i)/5 each doubled: charpoly = (x^2 - 6/5 x + 1)^2
    quad = [Fraction(1), Fraction(-6, 5), Fraction(1)]  # low-to-high: 1 - 6/5 x + x^2
    check("charpoly(phiB) = (x^2 - 6x/5 + 1)^2", cpB == poly_mul(quad, quad))
    # roots of x^2 - 6/5 x + 1 are (3±4i)/5 with |lambda|^2 = (9+16)/25 = 1 = q
    check("PolPos of witness B definite (4,0)",
          inertia([[bilinear(S_B, mat_vec(J4, list(u)), list(v)) for v in bas] for u in bas]) == (4, 0, 0))
    # --- Necessity witness 1: drop "phi commutes with C" (keep PolPos definite): purity breaks
    phiN = [[Fraction(2), 0, 0, 0], [0, Fraction(1, 2), 0, 0], [0, 0, Fraction(1), 0], [0, 0, 0, Fraction(1)]]
    check("phiN^T S_B phiN = S_B (similitude q=1, polarized witness)",
          mat_mul(mat_mul(mat_T(phiN), S_B), phiN) == S_B)
    check("phiN J != J phiN (does NOT preserve the Hodge structure)",
          mat_mul(phiN, J4) != mat_mul(J4, phiN))
    cpN = charpoly(phiN)
    check("charpoly(phiN) = (x-2)(x-1/2)(x-1)^2",
          cpN == poly_from_roots([Fraction(2), Fraction(1, 2), Fraction(1), Fraction(1)]))
    # --- Necessity witness 2 (converse fails): purity holds but PolPos indefinite (phi = id on witness A)
    check("id is a q=1 similitude of S_A", mat_mul(mat_mul(mat_T(eye(4)), S_A), eye(4)) == S_A)
    check("yet PolPos of witness A is indefinite (2,2): purity does NOT imply PolPos definite",
          inertia([[bilinear(S_A, mat_vec(J4, list(u)), list(v)) for v in bas] for u in bas]) == (2, 2, 0))
    # --- positive-direction theorem check on a second polarized example with q != 1
    # phi = 2 * phiB: similitude factor q = 4; eigenvalues 2(3±4i)/5, |lambda|^2 = 4 = q
    phi2 = mat_scale(Fraction(2), phiB)
    check("(2 phiB)^T S_B (2 phiB) = 4 S_B (q=4)",
          mat_mul(mat_mul(mat_T(phi2), S_B), phi2) == mat_scale(Fraction(4), S_B))
    cp2 = charpoly(phi2)
    quad2 = [Fraction(4), Fraction(-12, 5), Fraction(1)]  # x^2 - 12/5 x + 4 = (x - 2(3+4i)/5)(x - 2(3-4i)/5)
    check("charpoly(2 phiB) = (x^2 - 12x/5 + 4)^2", cp2 == poly_mul(quad2, quad2))


# ============================================================ group D: orthogonality toys
def g_orthogonality():
    # --- Ext axis, exact Q toy (companion study E pattern): unipotent representations rho_c of Z on Q^2
    def rho(c, n):
        return [[Fraction(1), Fraction(c * n)], [Fraction(0), Fraction(1)]]
    # trace blindness
    check("trace blind: tr rho_c(n) = 2 for c in {0,1,2}, n in {1,2,3}",
          all(rho(c, n)[0][0] + rho(c, n)[1][1] == 2 for c in (0, 1, 2) for n in (1, 2, 3)))
    check("charpoly blind: (x-1)^2 for all c",
          all(charpoly(rho(c, 1)) == poly_from_roots([Fraction(1), Fraction(1)]) for c in (0, 1, 2)))
    # rho_0 not isomorphic to rho_1: no invertible intertwiner T with T rho_0(n) = rho_1(n) T
    # T = [[a,b],[c,d]]: T = rho_1(n) T for all n forces c=d=0, so det T = 0.
    sols = []
    for a in range(-2, 3):
        for b in range(-2, 3):
            for c in range(-2, 3):
                for d in range(-2, 3):
                    T = [[Fraction(a), Fraction(b)], [Fraction(c), Fraction(d)]]
                    if all(mat_mul(T, rho(0, n)) == mat_mul(rho(1, n), T) for n in (1, 2, 3)):
                        sols.append((a, b, c, d))
    check("Hom(rho_0,rho_1) all singular (no invertible intertwiner)",
          all(a * d - b * c == 0 for (a, b, c, d) in sols) and len(sols) > 0)
    # rho_1 isomorphic to rho_2 (gauge c -> lambda c): T = diag(2,1) gives T rho_1(n) = rho_2(n) T
    T = [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(1)]]
    check("rho_1 ~= rho_2 via diag gauge (Hom invertible)",
          all(mat_mul(T, rho(1, n)) == mat_mul(rho(2, n), T) for n in (1, 2, 3)))
    # --- Biext axis: companion study F three-step Heisenberg corner, re-verified exactly (integer valuations)
    # generators over Z_ell, ell = 5, u = 2: t = diag(u^2,u,1), A = I + ell^alpha E12,
    # B = I + ell^beta E23, C = I + u ell^nu E13.  Lattice L_k = (+) ell^{k_i} Z_ell e_i is stable
    # iff v_ell(g_ij) + k_j - k_i >= 0 for every generator g and all i,j.
    def v_ell(x, ell=5):
        x = Fraction(x)
        if x == 0:
            return 10 ** 9
        n, d = x.numerator, x.denominator
        v = 0
        while n % ell == 0:
            n //= ell
            v += 1
        while d % ell == 0:
            d //= ell
            v -= 1
        return v

    def unitcorner_fix(alpha, beta, nu, ell=5, u=2, R=3):
        gens = []
        t = [[Fraction(0)] * 3 for _ in range(3)]
        t[0][0], t[1][1], t[2][2] = Fraction(u * u), Fraction(u), Fraction(1)
        gens.append(t)
        A = eye(3)
        A[0][1] = Fraction(ell) ** alpha
        gens.append(A)
        B = eye(3)
        B[1][2] = Fraction(ell) ** beta
        gens.append(B)
        C = eye(3)
        C[0][2] = Fraction(u) * Fraction(ell) ** nu
        gens.append(C)
        fix = []
        for k1 in range(-R, R + 1):
            for k2 in range(-R, R + 1):
                for k3 in range(-R, R + 1):
                    k = (k1, k2, k3)
                    ok = True
                    for g in gens:
                        for i in range(3):
                            for j in range(3):
                                if g[i][j] != 0 and v_ell(g[i][j], ell) + k[j] - k[i] < 0:
                                    ok = False
                    if ok:
                        fix.append(k)
        return fix

    def sector(alpha, beta, nu, R=3):
        gamma = min(nu, alpha + beta)
        return [(k1, k2, k3) for k1 in range(-R, R + 1) for k2 in range(-R, R + 1) for k3 in range(-R, R + 1)
                if k2 - k1 >= -alpha and k3 - k2 >= -beta and k3 - k1 >= -gamma]

    def tips(fix):
        """companion study F Prop 1.3: in apartment coordinates (x,y) = (k2-k1, k3-k2), the tip set is
        {(x,y) in region : (x-1,y) and (x,y-1) not in region} (dominance-minimal vertices)."""
        pts = set((k[1] - k[0], k[2] - k[1]) for k in fix)
        return sorted((x, y) for (x, y) in pts
                      if (x - 1, y) not in pts and (x, y - 1) not in pts)

    for (al, be, nu) in ((1, 1, 5), (1, 1, 2), (1, 1, 1), (1, 1, 0), (0, 0, -1), (2, 1, 1)):
        fix = unitcorner_fix(al, be, nu)
        sec = sector(al, be, nu)
        check("companion study F Fix = truncated Weyl sector (alpha,beta,nu)=(%d,%d,%d)" % (al, be, nu),
              sorted(fix) == sorted(sec))
        tau = max(0, al + be - nu)
        tp = tips(fix)
        check("companion study F tip count = tau+1 = %d at (%d,%d,%d)" % (tau + 1, al, be, nu), len(tp) == tau + 1)
    # same 2-step classes (alpha,beta) = (1,1), different corner nu: same graded pieces, different Biext
    f_forced = unitcorner_fix(1, 1, 5)   # nu >= alpha+beta: corner invisible, unique apex
    f_corner = unitcorner_fix(1, 1, 0)   # genuine corner: tau = 2, three tips
    check("Biext separates corners with identical 2-step data: tip counts 1 vs 3",
          len(tips(f_forced)) == 1 and len(tips(f_corner)) == 3)


# ============================================================ main (stage 1 groups; E,F,G appended below)
def main():
    only = sys.argv[1] if len(sys.argv) > 1 else None
    if only in (None, "ABCD"):
        g_linalg()
        g_polpos()
        g_similitude()
        g_orthogonality()
    if only in (None, "EFG"):
        g_j3o()
        g_strike3()
        g_obstruction()
    npass = sum(1 for _, ok in CHECKS if ok)
    print("SUMMARY: %d PASS, %d FAIL" % (npass, len(CHECKS) - npass))
    if npass != len(CHECKS):
        raise ValueError("failures present")
    print("RESULT: ALL CHECKS PASS")


# ============================================================ groups E,F,G (J3(O)) - appended in stage 2
# ---------------------------------------------------------------- octonions (Fano plane)
def table_from_fano():
    t = [[None] * 8 for _ in range(8)]
    for i in range(8):
        t[0][i] = t[i][0] = (1, i)
    for i in range(1, 8):
        t[i][i] = (-1, 0)
    for a, b, c in ((1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)):
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            t[x][y], t[y][x] = (1, z), (-1, z)
    return t


FANO = table_from_fano()


def omul(x, y):
    out = [0] * 8
    for i, a in enumerate(x):
        if a:
            row = FANO[i]
            for j, b in enumerate(y):
                if b:
                    s, k = row[j]
                    out[k] += s * a * b
    return out


def omul_cd(x, y):
    """Cayley-Dickson doubling (a,b)(c,d) = (ac - conj(d)b, da + b conj(c))."""
    if len(x) == 1:
        return [x[0] * y[0]]
    h = len(x) // 2
    a, b, c, d = x[:h], x[h:], y[:h], y[h:]

    def cj(u):
        return [u[0]] + [-t for t in u[1:]]
    return ([p - q for p, q in zip(omul_cd(a, c), omul_cd(cj(d), b))]
            + [p + q for p, q in zip(omul_cd(d, a), omul_cd(b, cj(c)))])


def oconj(x):
    return [x[0]] + [-t for t in x[1:]]


def odot(x, y):
    return sum(a * b for a, b in zip(x, y))


def unit(k):
    return [Fraction(1 if i == k else 0) for i in range(8)]


# ---------------------------------------------------------------- J3(O): [d1,d2,d3, x1(8), x2(8), x3(8)]
def mk(d, x1=None, x2=None, x3=None):
    z = [Fraction(0)] * 8
    return [Fraction(t) for t in d] + list(x1 or z) + list(x2 or z) + list(x3 or z)


def slots(X):
    return X[:3], [X[3:11], X[11:19], X[19:27]]


ONE = mk((1, 1, 1))


def vadd(*vs):
    return [sum(c) for c in zip(*vs)]


def vscale(c, X):
    return [c * t for t in X]


def vsub(X, Y):
    return [a - b for a, b in zip(X, Y)]


def tr(X):
    return X[0] + X[1] + X[2]


def Tf(X, Y):
    return sum(a * b for a, b in zip(X[:3], Y[:3])) + 2 * sum(a * b for a, b in zip(X[3:], Y[3:]))


def jordan_twice(X, Y):
    d, x = slots(X)
    e, y = slots(Y)
    diag = [d[i] * e[i] + odot(x[(i + 1) % 3], y[(i + 1) % 3]) + odot(x[(i + 2) % 3], y[(i + 2) % 3])
            for i in range(3)]
    out = [2 * a for a in diag]
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        u, v = oconj(omul(y[j], x[k])), oconj(omul(x[j], y[k]))
        out += [((d[j] + d[k]) * y[i][t] + (e[j] + e[k]) * x[i][t] + u[t] + v[t]) for t in range(8)]
    return out


def jordan(X, Y):
    return vscale(HALF, jordan_twice(X, Y))

def norm(X):
    d, x = slots(X)
    return (d[0] * d[1] * d[2] - sum(d[i] * odot(x[i], x[i]) for i in range(3))
            + 2 * omul(omul(x[0], x[1]), x[2])[0])


def sharp(X):
    d, x = slots(X)
    out = [d[(i + 1) % 3] * d[(i + 2) % 3] - odot(x[i], x[i]) for i in range(3)]
    for i in range(3):
        u = oconj(omul(x[(i + 1) % 3], x[(i + 2) % 3]))
        out += [u[t] - d[i] * x[i][t] for t in range(8)]
    return out


def cross(X, Y):
    return vsub(vsub(sharp(vadd(X, Y)), sharp(X)), sharp(Y))


def cup3(X, Y, Z):
    return Tf(cross(X, Y), Z)


def Uop(X, Y, mul=jordan):
    XY = mul(X, Y)
    return vsub(vscale(2, mul(X, XY)), mul(mul(X, X), Y))

def tripleop(X, Y, Z, mul=jordan):
    a, b, c = mul(mul(X, Y), Z), mul(mul(Z, Y), X), mul(mul(X, Z), Y)
    return vscale(2, vsub(vadd(a, b), c))

def H8(X, Y, Z, mul=jordan):
    XY = mul(X, Y)
    lhs = tripleop(Uop(X, Uop(Y, Z, mul), mul), Z, XY, mul)
    rhs = Uop(X, Uop(Y, Uop(Z, XY, mul), mul), mul)
    return vsub(lhs, rhs)

def G8(A, B, C):
    return vsub(H8(A, B, C), H8(B, A, C))


def integral_coordinates(X):
    """Clear denominators and return the integer vector and its scale."""
    d = lcm(*(a.denominator for a in X))
    return [a.numerator * (d // a.denominator) for a in X], d


def Q8(A, B, C):
    a, da = integral_coordinates(A)
    b, db = integral_coordinates(B)
    c, dc = integral_coordinates(C)
    # Each H8 term has seven products, and Q8 has multidegree (3,3,3).
    G = vsub(H8(a, b, c, jordan_twice), H8(b, a, c, jordan_twice))
    return Fraction(Tf(G, c), 3 * 2 ** 7 * (da * db * dc) ** 3)


def lefschetz_inverse(E, Z):
    n = norm(E)
    return vsub(vscale(Fraction(Tf(Z, E), 2 * n), E), vscale(Fraction(1, n), Uop(E, Z)))


def star(X, Y):
    """X star Y = L_1^{-1}(X . Y): the inverse-Lefschetz product at the unit."""
    return lefschetz_inverse(ONE, cross(X, Y))


def hodge_product(E, X, Y):
    """Theorem 1 product on classes from cup product + inverse Lefschetz at E."""
    v = cup3(E, E, E)
    tx, ty = Fraction(3 * cup3(E, E, X), v), Fraction(3 * cup3(E, E, Y), v)
    st = lefschetz_inverse(E, cross(X, Y))
    c = Fraction(3 * cup3(E, X, Y), 2 * v)
    return vsub(vscale(HALF, vsub(vadd(vscale(tx, Y), vscale(ty, X)), st)), vscale(c, E))


def det_frac(mat):
    m = [[Fraction(x) for x in r] for r in mat]
    n, out = len(m), Fraction(1)
    for c in range(n):
        p = next((i for i in range(c, n) if m[i][c]), None)
        if p is None:
            return Fraction(0)
        if p != c:
            m[c], m[p] = m[p], m[c]
            out = -out
        out *= m[c][c]
        for i in range(c + 1, n):
            f = Fraction(m[i][c], m[c][c])
            if f:
                m[i] = [x - f * y for x, y in zip(m[i], m[c])]
    return out


def hodge_gram(E, Xs):
    v = cup3(E, E, E)
    t = [Fraction(3 * cup3(E, E, X), v) for X in Xs]
    return [[Fraction(2, 3) * t[i] * t[j] - Fraction(6 * cup3(E, Xs[i], Xs[j]), v)
             for j in range(len(Xs))] for i in range(len(Xs))]


def glennie_bound(E, A, B, C):
    return det_frac(hodge_gram(E, [A, B])) * det_frac(hodge_gram(E, [A, B, C])) ** 2 * Fraction(1, 2592)


def basis27():
    out = []
    for i in list(range(3)) + [3 + 8 * s + k for s in range(3) for k in range(8)]:
        v = [Fraction(0)] * 27
        v[i] = Fraction(1)
        out.append(v)
    return out


def g_j3o():
    rng = random.Random(202)
    B = basis27()
    # octonion law: Fano = Cayley-Dickson on basis
    check("octonion Fano law = Cayley-Dickson on basis",
          all(omul(unit(i), unit(j)) == omul_cd(unit(i), unit(j)) for i in range(8) for j in range(8)))
    # composition law on basis
    prod = [[omul(unit(i), unit(j)) for j in range(8)] for i in range(8)]
    check("octonion composition law on basis",
          all(odot(prod[a][b], prod[c][d]) + odot(prod[a][d], prod[c][b]) == 2 * (a == c) * (b == d)
              for a, b, c, d in product(range(8), repeat=4)))
    S = []
    for _ in range(6):
        X = [Fraction(0)] * 27
        for i in list(range(3)) + [3 + 8 * s + k for s in range(3) for k in range(8)]:
            X[i] = Fraction(rng.randint(-2, 2))
        S.append(X)
    check("adjoint identity X## = N(X) X", all(sharp(sharp(X)) == vscale(norm(X), X) for X in S))
    check("T(X#,X) = 3N(X)", all(Tf(sharp(X), X) == 3 * norm(X) for X in S))
    check("cup cube = 6N", all(cup3(X, X, X) == 6 * norm(X) for X in S))
    check("U_X Y = T(X,Y)X - X# x Y",
          all(Uop(X, Y) == vsub(vscale(Tf(X, Y), X), cross(sharp(X), Y)) for X, Y in zip(S, S[1:])))
    check("inverse Lefschetz at unit on basis",
          all(cross(ONE, lefschetz_inverse(ONE, b)) == b for b in B))
    check("Thm 1: Jordan = cup + inverse Lefschetz on 50 basis pairs",
          all(hodge_product(ONE, X, Y) == jordan(X, Y)
              for X, Y in list(combinations_with_replacement(B, 2))[:50]))
    # witness triples of companion study A Thm 5(b)
    e = unit
    A1 = mk((0, 0, 0), e(0), e(0), e(1))
    B1 = mk((0, 0, 0), e(2), e(4), e(7))
    C1 = mk((1, 0, -1))
    A2 = mk((0, 0, 0), e(0), e(0), e(3))
    B2 = mk((0, 0, 0), e(1), e(2), vscale(-1, e(1)))
    G = G8(A1, B1, C1)
    check("exceptional triple: Q8 = -4", Q8(A1, B1, C1) == Fraction(-4))
    check("exceptional triple: |G8|^2 = 72", Tf(G, G) == 72)
    check("exceptional triple: T(G8,C) = 3 Q8 = -12", Tf(G, C1) == Fraction(-12))
    check("special triple in J3(H): G8 = 0", G8(A2, B2, C1) == [Fraction(0)] * 27)
    check("Glennie bound equality at unit: bound = 72 = |G8|^2",
          glennie_bound(ONE, A1, B1, C1) == 72)
    V1 = [ONE, A1, B1, C1]
    V2 = [ONE, A2, B2, C1]
    check("the 20 intersection numbers of the two triples agree",
          all(cup3(V1[i], V1[j], V1[k]) == cup3(V2[i], V2[j], V2[k])
              for i, j, k in combinations_with_replacement(range(4), 3)))
    # G8 vanishes on random J3(H) triples (quaternion slots only)
    def rnd_h():
        X = [Fraction(0)] * 27
        for i in list(range(3)) + [3 + 8 * s + k for s in range(3) for k in range(4)]:
            X[i] = Fraction(rng.randint(-1, 1))
        return X
    check("G8 vanishes on dense J3(H) triples",
          all(G8(rnd_h(), rnd_h(), rnd_h()) == [Fraction(0)] * 27 for _ in range(3)))
    check("G8 nonzero on dense J3(O) triples",
          any(G8(S[0], S[1], S[2]) != [Fraction(0)] * 27 for _ in range(1)))


# ---------------------------------------------------------------- group F: Strike #3
def dataset84(A, B, C):
    """The 84 triple numbers of {1,A,B,C,A*B,B*C,C*A} (star = inverse Lefschetz at 1)."""
    V = [ONE, A, B, C, star(A, B), star(B, C), star(C, A)]
    vectors, denom = zip(*(integral_coordinates(x) for x in V))
    pair_products = {(i, j): cross(vectors[i], vectors[j])
                     for i, j in combinations_with_replacement(range(7), 2)}
    return tuple(Fraction(Tf(pair_products[i, j], vectors[k]), denom[i] * denom[j] * denom[k])
                 for i, j, k in combinations_with_replacement(range(7), 3))


def coords3(A, B, C):
    return list(A) + list(B) + list(C)


def uncoords3(v):
    return v[:27], v[27:54], v[54:81]


def poly_interp(xs, ys):
    """Exact Newton interpolation: coefficients low-to-high of the polynomial through (xs,ys)."""
    n = len(xs)
    coef = list(ys)
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            coef[i] = (coef[i] - coef[i - 1]) / (xs[i] - xs[i - j])
    std = [Fraction(0)] * n
    poly = [Fraction(1)]
    for i in range(n):
        for k, c in enumerate(poly):
            std[k] += coef[i] * c
        if i + 1 < n:
            newpoly = [Fraction(0)] * (len(poly) + 1)
            for k, c in enumerate(poly):
                newpoly[k] -= c * xs[i]
                newpoly[k + 1] += c
            poly = newpoly
    return std


def jacobian_at(p, fn, deg):
    """Exact Jacobian of fn: Q^81 -> Q^m at p by interpolation along each coordinate."""
    ts = [Fraction(t) for t in range(deg + 1)]
    m = None
    cols = []
    for e in range(81):
        evals = []
        for t in ts:
            q = list(p)
            q[e] += t
            A, B, C = uncoords3(q)
            evals.append(fn(A, B, C))
        if m is None:
            m = len(evals[0])
        col = []
        for comp in range(m):
            std = poly_interp(ts, [ev[comp] for ev in evals])
            col.append(std[1] if len(std) > 1 else Fraction(0))
        cols.append(col)
    return [[cols[e][r] for e in range(81)] for r in range(m)]


def rank_frac(rows):
    m = [list(r) for r in rows]
    if not m:
        return 0
    ncols = len(m[0])
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[r])]
        r += 1
    return r


def g_strike3():
    e = unit
    A1 = mk((0, 0, 0), e(0), e(0), e(1))
    B1 = mk((0, 0, 0), e(2), e(4), e(7))
    C1 = mk((1, 0, -1))
    A2 = mk((0, 0, 0), e(0), e(0), e(3))
    B2 = mk((0, 0, 0), e(1), e(2), vscale(-1, e(1)))
    d1 = dataset84(A1, B1, C1)
    d2 = dataset84(A2, B2, C1)
    diffs = [(i, a, b) for i, (a, b) in enumerate(zip(d1, d2)) if a != b]
    check("Strike3: the 84 cubic+star numbers SEPARATE the Thm5b pair (12 entries differ)",
          len(diffs) == 12 and d1 != d2)
    check("Strike3: Q8^2 differs on the pair (16 vs 0)",
          Q8(A1, B1, C1) ** 2 == 16 and Q8(A2, B2, C1) ** 2 == 0)
    # independent cross-check (26): depth-1 Jordan-product number diverges
    check("Strike3 cross-check: cup3(A o A, B, B) = -12 vs -8",
          cup3(jordan(A1, A1), B1, B1) == Fraction(-12)
          and cup3(jordan(A2, A2), B2, B2) == Fraction(-8))
    # --- local determination rank computations (exact Jacobians) ---
    # (i) at the exceptional triple T1: rank J_D = 29 = dim moduli, dQ8 in row span
    pT1 = coords3(A1, B1, C1)
    JT1 = jacobian_at(pT1, dataset84, 3)
    rT1 = rank_frac(JT1)
    check("Strike3 local: rank J_D(T1) = 29 = dim moduli (81-52)", rT1 == 29)
    JqT1 = jacobian_at(pT1, lambda A, B, C: (Q8(A, B, C),), 3)
    check("Strike3 local: dQ8 in row span of J_D at T1 (rank stays 29)",
          rank_frac(JT1 + [JqT1[0]]) == 29)
    # (ii) at the companion study B collision stratum p0: rank drops to 28 and dQ8 ESCAPES
    A0 = mk((1, 0, -1))
    B0 = mk((0, 0, 0), e(0), e(0), e(1))
    C0 = mk((0, 0, 0), e(2), e(4), e(6))
    p0 = coords3(A0, B0, C0)
    check("Strike3 stratum: Q8(p0) = 0", Q8(A0, B0, C0) == 0)
    J0 = jacobian_at(p0, dataset84, 3)
    r0 = rank_frac(J0)
    check("Strike3 stratum: rank J_D(p0) = 28 < 29 (rank drop)", r0 == 28)
    Jq0 = jacobian_at(p0, lambda A, B, C: (Q8(A, B, C),), 3)
    check("Strike3 stratum: dQ8 ESCAPES the row span at p0 (rank 28 -> 29)",
          rank_frac(J0 + [Jq0[0]]) == 29)
    # (iii) the escaping kernel directions are single C-coordinates 60,70,80 with dQ8 = 4,4,-4
    # verify directly: Q8(p0 + t e_j) is exactly linear in t with slope 4,4,-4
    for j, slope in ((60, Fraction(4)), (70, Fraction(4)), (80, Fraction(-4))):
        ts = [Fraction(t) for t in range(10)]
        ys = []
        for t in ts:
            p = list(p0)
            p[j] += t
            A, B, C = uncoords3(p)
            ys.append(Q8(A, B, C))
        std = poly_interp(ts, ys)
        check("Strike3 stratum: Q8(p0 + t e%d) = %s t exactly (linear)" % (j, slope),
              std[0] == 0 and std[1] == slope and all(std[k] == 0 for k in range(2, 10)))
    # (iv) documented search: fixed-seed random sample on the stratum family plus
    # exact symmetric pairs around p0 in the verified three-direction span. The
    # symmetric pairs share datasets by the parity identity, so the dataset-collision
    # counter is exercised instead of passing vacuously; every collision is reported.
    rng = random.Random(777)

    def rnd_slot(h=1):
        return [Fraction(rng.randint(-h, h)) for _ in range(8)]
    samples = []
    for _ in range(120):
        A = mk([Fraction(rng.randint(-2, 2)) for _ in range(3)])
        B = mk((0, 0, 0), rnd_slot(), rnd_slot(), rnd_slot())
        C = mk((0, 0, 0), rnd_slot(), rnd_slot(), rnd_slot())
        samples.append((A, B, C))
    A0 = mk((1, 0, -1))
    B0 = mk((0, 0, 0), e(0), e(0), e(1))
    C0 = mk((0, 0, 0), e(2), e(4), e(6))
    p0 = coords3(A0, B0, C0)
    for t1, t2, t3 in product((-2, -1, 1, 2), repeat=3):
        vp, vm = list(p0), list(p0)
        vp[60], vp[70], vp[80] = vp[60] + t1, vp[70] + t2, vp[80] + t3
        vm[60], vm[70], vm[80] = vm[60] - t1, vm[70] - t2, vm[80] - t3
        samples.append(uncoords3(vp))
        samples.append(uncoords3(vm))
    seen = {}
    nshare = ncol = 0
    for A, B, C in samples:
        d = dataset84(A, B, C)
        q = Q8(A, B, C) ** 2
        if d in seen:
            nshare += 1
            if seen[d] != q:
                ncol += 1
        else:
            seen[d] = q
    print("Strike3 search: %d samples, %d dataset-sharing pairs, %d unequal-Q8^2 collisions"
          % (len(samples), nshare, ncol))
    check("Strike3 search: %d dataset-sharing pairs, 0 unequal-Q8^2 collisions" % nshare,
          ncol == 0 and nshare > 0)


# ---------------------------------------------------------------- group G: obstruction theorem
def word_mul(p, q):
    out = {}
    for u, a in p.items():
        for v, b in q.items():
            out[u + v] = out.get(u + v, Fraction(0)) + a * b
    return {w: c for w, c in out.items() if c}


def word_lin(*terms):
    out = {}
    for c, p in terms:
        for w, x in p.items():
            out[w] = out.get(w, Fraction(0)) + c * x
    return {w: x for w, x in out.items() if x}


def g_obstruction():
    # (1) G8 = 0 identically in the free associative ring (Glennie)
    def fmul(p, q):
        return word_lin((HALF, word_mul(p, q)), (HALF, word_mul(q, p)))

    def fquad(p, q):
        return word_mul(word_mul(p, q), p)

    def ftri(p, q, r):
        return word_lin((1, word_mul(word_mul(p, q), r)), (1, word_mul(word_mul(r, q), p)))

    def fh8(x, y, z):
        xy = fmul(x, y)
        return word_lin((1, ftri(fquad(x, fquad(y, z)), z, xy)), (-1, fquad(x, fquad(y, fquad(z, xy)))))
    x, y, z = {"x": Fraction(1)}, {"y": Fraction(1)}, {"z": Fraction(1)}
    h = fh8(x, y, z)
    g = word_lin((1, h), (-1, fh8(y, x, z)))
    check("free associative ring: H8 = (xyzyxzxy + yxzxyzyx)/2",
          h == {"xyzyxzxy": HALF, "yxzxyzyx": HALF})
    check("free associative ring: G8 = 0 identically", g == {})
    # (2) G8 = 0 on Sym_3(Q) with symmetrized product (special Jordan algebra)
    def sym_jordan(X, Y):
        n = len(X)
        XY = mat_mul(X, Y)
        YX = mat_mul(Y, X)
        return [[HALF * (XY[i][j] + YX[i][j]) for j in range(n)] for i in range(n)]

    def sym_U(X, Y):
        XY = sym_jordan(X, Y)
        XX = sym_jordan(X, X)
        return [[2 * sym_jordan(X, XY)[i][j] - sym_jordan(XX, Y)[i][j] for j in range(3)] for i in range(3)]

    def sym_triple(X, Y, Z):
        a = sym_jordan(sym_jordan(X, Y), Z)
        b = sym_jordan(sym_jordan(Z, Y), X)
        c = sym_jordan(sym_jordan(X, Z), Y)
        return [[2 * (a[i][j] + b[i][j] - c[i][j]) for j in range(3)] for i in range(3)]

    def sym_H8(X, Y, Z):
        XY = sym_jordan(X, Y)
        return [[sym_triple(sym_U(X, sym_U(Y, Z)), Z, XY)[i][j]
                 - sym_U(X, sym_U(Y, sym_U(Z, XY)))[i][j] for j in range(3)] for i in range(3)]

    def sym_G8(A, B, C):
        h1 = sym_H8(A, B, C)
        h2 = sym_H8(B, A, C)
        return [[h1[i][j] - h2[i][j] for j in range(3)] for i in range(3)]

    rng = random.Random(303)
    ok = True
    for _ in range(4):
        Ms = []
        for _ in range(3):
            M = [[Fraction(rng.randint(-2, 2)) for _ in range(3)] for _ in range(3)]
            M = [[M[i][j] + M[j][i] for j in range(3)] for i in range(3)]  # symmetrize
            Ms.append(M)
        if sym_G8(Ms[0], Ms[1], Ms[2]) != [[Fraction(0)] * 3 for _ in range(3)]:
            ok = False
    check("G8 = 0 on Sym_3(Q) under symmetrized product (special)", ok)
    # (3) G8 != 0 on J3(O): the obstruction invariant values
    e = unit
    A1 = mk((0, 0, 0), e(0), e(0), e(1))
    B1 = mk((0, 0, 0), e(2), e(4), e(7))
    C1 = mk((1, 0, -1))
    G = G8(A1, B1, C1)
    check("obstruction invariant: G8(A,B,C) != 0 on J3(O)", G != [Fraction(0)] * 27)
    check("obstruction invariant: Q8 = -4, |G8|^2 = 72, bound = 72 (extremal)",
          Q8(A1, B1, C1) == Fraction(-4) and Tf(G, G) == 72 and glennie_bound(ONE, A1, B1, C1) == 72)
    # (4) B2 answer witness: G8-axis and stabilizer-axis are independent:
    #     Sym_3(Q) is special (G8=0) yet has proper stabilizers; J3(O) is exceptional (G8!=0).
    check("B2: special algebra Sym_3(Q) exists (G8=0) while J3(O) is exceptional (G8!=0)",
          ok and G != [Fraction(0)] * 27)


if __name__ == "__main__":
    main()
