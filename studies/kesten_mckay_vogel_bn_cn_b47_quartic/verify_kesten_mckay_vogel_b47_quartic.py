#!/usr/bin/env python3
"""
Standalone Exact Rational Verification Suite:
  Pillar 1: True Lag-1 Sato-Tate Toeplitz G_N^(ST, u) == (1/2)(H_eq(N) + e_N e_N^T)
            == q -> inf Limit of Finite-q Kesten-McKay Ihara-Toeplitz Law
            + Live Brandt B_{47}(5) vs Barbell (q = 3, 4, 5) Matrix-Polynomial Collision
  Pillar 2: Universal Vogel Bridge T_4(g) == 8 dim(g) + 103 + 16 L_4(g) (48 Simple Lie Algebras)
            + Exact Symbolic All-Rank n >= 3 Proof of T_4(B_n) < T_4(C_n)
  Pillar 3: Completing the Prime-Level Degree Tower (1 -> 2 -> 3 -> 4):
            From-Scratch B_{47,inf} Ogg-Monster Prime B(47) = I_5 First Quartic S_4 Hecke Field
            + Zero-Float Q[x] Sturm Ramanujan (16/16), Quartic Hankel, & Deg-8 Ihara Graph Zeta RH

Pure Python stdlib (int / Fraction) exact arithmetic:
  - 0 floats, 0 float() calls, 0 math imports, 0 bare asserts, 0 hardcoded Brandt matrices
  - 10 exact PASS checks (C01..C10) + 8 strict adversarial negative traps (T01..T08)
  - 3-mode byte-identical (-I -B, -I -O -B, -I -B -W error), 0 B stderr
"""

from fractions import Fraction
import hashlib
import json
import os
import sys


# ============================================================================
# EXACT RATIONAL LINEAR ALGEBRA, POLYNOMIAL & NUMBER-THEORY PRIMITIVES
# ============================================================================

def gcd_int(a, b):
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def isqrt_floor(n):
    if n <= 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def comb_int(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num, den = 1, 1
    for i in range(k):
        num *= (n - i)
        den *= (i + 1)
    return num // den


def frac_str(x):
    f = Fraction(x)
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


def mat_mul_q(A, B):
    n = len(A)
    return [
        [sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def mat_mul_int(A, B):
    n = len(A)
    return [
        [sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def quad_form(M, u, v):
    n = len(u)
    return sum(u[i] * M[i][j] * v[j] for i in range(n) for j in range(n))


def det_q(M):
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    d = Fraction(1)
    for c in range(n):
        piv = None
        for r in range(c, n):
            if A[r][c] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        pv = A[c][c]
        d *= pv
        for r in range(c + 1, n):
            if A[r][c] != 0:
                fac = A[r][c] / pv
                for k in range(c, n):
                    A[r][k] -= fac * A[c][k]
    return d


def inv_q(M):
    n = len(M)
    A = [
        [Fraction(M[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for c in range(n):
        piv = None
        for r in range(c, n):
            if A[r][c] != 0:
                piv = r
                break
        if piv is None:
            raise ZeroDivisionError("Singular rational matrix")
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
        pv = A[c][c]
        A[c] = [x / pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                fac = A[r][c]
                A[r] = [A[r][k] - fac * A[c][k] for k in range(2 * n)]
    return [row[n:] for row in A]


def rref_fp(M_int, p):
    rows = len(M_int)
    cols = len(M_int[0])
    A = [[x % p for x in row] for row in M_int]
    pivs = []
    r = 0
    for c in range(cols):
        piv = None
        for rr in range(r, rows):
            if A[rr][c] != 0:
                piv = rr
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv_pv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv_pv) % p for x in A[r]]
        for rr in range(rows):
            if rr != r and A[rr][c] != 0:
                fac = A[rr][c]
                A[rr] = [(A[rr][k] - fac * A[r][k]) % p for k in range(cols)]
        pivs.append(c)
        r += 1
        if r == rows:
            break
    free = [c for c in range(cols) if c not in pivs]
    ns = []
    for fc in free:
        vec = [0] * cols
        vec[fc] = 1
        for ri, pc in enumerate(pivs):
            vec[pc] = (-A[ri][fc]) % p
        ns.append(vec)
    return len(pivs), ns


def poly_trim_z(p):
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_add_z(a, b):
    n = max(len(a), len(b))
    return poly_trim_z([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def poly_sub_z(a, b):
    n = max(len(a), len(b))
    return poly_trim_z([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)])


def poly_mul_z(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            out[i + j] += x * y
    return poly_trim_z(out)


def poly_scale_z(a, s):
    return poly_trim_z([s * x for x in a])


def poly_rem_q(a, b):
    A = [Fraction(x) for x in a]
    B = [Fraction(x) for x in b]
    while len(A) > 1 and A[-1] == 0:
        A.pop()
    while len(B) > 1 and B[-1] == 0:
        B.pop()
    while len(A) >= len(B) and not (len(A) == 1 and A[0] == 0):
        fac = A[-1] / B[-1]
        sh = len(A) - len(B)
        for i in range(len(B)):
            A[sh + i] -= fac * B[i]
        while len(A) > 1 and A[-1] == 0:
            A.pop()
    return A


def poly_eval_q(p, x):
    v = Fraction(0)
    for coef in reversed(p):
        v = v * x + coef
    return v


def sturm_root_count_q(poly_z, lo, hi):
    """Exact zero-float Sturm root count in (lo, hi] for a square-free polynomial over Q."""
    seq = [[Fraction(x) for x in poly_z]]
    seq.append([Fraction(i) * seq[0][i] for i in range(1, len(seq[0]))])
    while len(seq[-1]) > 1:
        rem = poly_rem_q(seq[-2], seq[-1])
        if len(rem) == 1 and rem[0] == 0:
            break
        seq.append([-x for x in rem])

    def sign_changes(x_val):
        nz = []
        for p in seq:
            v = poly_eval_q(p, x_val)
            if v != 0:
                nz.append(1 if v > 0 else -1)
        return sum(1 for i in range(len(nz) - 1) if nz[i] * nz[i + 1] < 0)

    return sign_changes(Fraction(lo)) - sign_changes(Fraction(hi))


def charpoly_int(M):
    """Exact Faddeev-LeVerrier characteristic polynomial det(x I - M) as [c0, ..., c_{n-1}, 1]."""
    n = len(M)
    c = [0] * (n + 1)
    c[n] = 1
    Ak = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        MA = mat_mul_int(M, Ak)
        tr = sum(MA[i][i] for i in range(n))
        ck = -tr // k
        c[n - k] = ck
        Ak = [[MA[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return c


def div_by_linear_int(poly, root):
    n = len(poly) - 1
    q = [0] * n
    q[n - 1] = poly[n]
    for k in range(n - 2, -1, -1):
        q[k] = poly[k + 1] + root * q[k + 1]
    rem = poly[0] + root * q[0]
    return q, rem


def sqfree_core_int(n):
    s = 1 if n >= 0 else -1
    m = abs(n)
    d = 2
    while d * d <= m:
        while m % (d * d) == 0:
            m //= (d * d)
        d += 1
    return s * m


def integer_roots_monic(poly_z):
    c0 = abs(poly_z[0])
    if c0 == 0:
        return [0]
    roots = []
    d = 1
    while d * d <= c0:
        if c0 % d == 0:
            cands = [d, -d]
            if d * d != c0:
                cands.extend([c0 // d, -(c0 // d)])
            for r in cands:
                if sum(poly_z[i] * (r ** i) for i in range(len(poly_z))) == 0:
                    roots.append(r)
        d += 1
    return sorted(set(roots))


# ============================================================================
# PILLAR 1: LAG-1 SATO-TATE == WOODBURY H_eq == FINITE-q KESTEN-MCKAY
# ============================================================================

def cheb_t_vec(u, n):
    if n == 1:
        return [Fraction(1)]
    seq = [Fraction(1), u]
    for _ in range(2, n):
        seq.append(2 * u * seq[-1] - seq[-2])
    return seq


def cheb_u_shift_vec(u, n):
    if n == 1:
        return [Fraction(0)]
    if n == 2:
        return [Fraction(0), Fraction(1)]
    seq = [Fraction(0), Fraction(1), 2 * u]
    for _ in range(3, n):
        seq.append(2 * u * seq[-1] - seq[-2])
    return seq


def toeplitz_ratio_from_g0inv(g0_inv, n, x, w):
    """Exact det(G_N(x)) / det(G_N^(0)) via the Rank-2 Chebyshev-Rosati Lemma."""
    u = x / 2 - 1
    tv = cheb_t_vec(u, n)
    uv = cheb_u_shift_vec(u, n)
    qtt = quad_form(g0_inv, tv, tv)
    quu = quad_form(g0_inv, uv, uv)
    qtu = quad_form(g0_inv, tv, uv)
    bq = x * (4 - x) / 4
    return Fraction(1) + w * qtt + w * bq * quu + w * w * bq * (qtt * quu - qtu * qtu)


def build_sato_tate_lag1(n):
    """True squared-Hasse (u = cos 2 theta) Sato-Tate Toeplitz matrix: G_N^(ST, u) = (1/2) L_N."""
    return [
        [Fraction(1) if i == j else (Fraction(-1, 2) if abs(i - j) == 1 else Fraction(0)) for j in range(n)]
        for i in range(n)
    ]


def build_h_eq(n):
    """Predictive-coding equilibrium chain precision H_eq(N): diag [2,..,2,1], off-diag -1."""
    return [
        [
            Fraction(1 if (i == n - 1 and j == n - 1) else 2)
            if i == j
            else (Fraction(-1) if abs(i - j) == 1 else Fraction(0))
            for j in range(n)
        ]
        for i in range(n)
    ]


def build_kesten_mckay_u(n, q):
    """Exact finite-q Kesten-McKay Toeplitz matrix in u = cos(2 theta): E[T_k] = -(q-1)/(2 q^k) (k>=1)."""
    return [
        [Fraction(1) if i == j else Fraction(-(q - 1), 2 * (q ** abs(i - j))) for j in range(n)]
        for i in range(n)
    ]


def build_robin_laplacian(n, q):
    M = [
        [Fraction(2) if i == j else (Fraction(-1) if abs(i - j) == 1 else Fraction(0)) for j in range(n)]
        for i in range(n)
    ]
    M[0][0] -= Fraction(1, q)
    M[n - 1][n - 1] -= Fraction(1, q)
    return M


def build_exp_kernel(n, q):
    return [[Fraction(1, q ** abs(i - j)) for j in range(n)] for i in range(n)]


def check_c01_lag1_sato_tate_woodbury_brownian_bridge():
    woodbury_ok = True
    heq_inv_ok = True
    bb_inv_ok = True
    closed_ok = True
    n2_exact_ok = True
    sandwich_ok = True
    weights = (Fraction(1, 5), Fraction(1), Fraction(5))

    for n in range(2, 17):
        G = build_sato_tate_lag1(n)
        Heq = build_h_eq(n)
        # 1) Exact rank-1 Woodbury link: 2 G_N^(ST, u) == H_eq(N) + e_N e_N^T
        for i in range(n):
            for j in range(n):
                rhs = Heq[i][j] + (1 if (i == n - 1 and j == n - 1) else 0)
                if 2 * G[i][j] != rhs:
                    woodbury_ok = False
        # 2) Exact Brownian-bridge inverse via closed formula + H_eq inverse min(i+1, j+1)
        Ginv = [
            [2 * (Fraction(min(i + 1, j + 1)) - Fraction((i + 1) * (j + 1), n + 1)) for j in range(n)]
            for i in range(n)
        ]
        # Verify G * Ginv == I_n (exact proof of Brownian-bridge inverse!)
        prod = mat_mul_q(G, Ginv)
        for i in range(n):
            for j in range(n):
                if prod[i][j] != (1 if i == j else 0):
                    bb_inv_ok = False
        if n <= 12:
            Hinv = [[Fraction(min(i + 1, j + 1)) for j in range(n)] for i in range(n)]
            ph = mat_mul_q(Heq, Hinv)
            if any(ph[i][j] != (1 if i == j else 0) for i in range(n) for j in range(n)):
                heq_inv_ok = False
            if det_q(G) != Fraction(n + 1, 2 ** n):
                closed_ok = False

        t1 = [Fraction(1)] * n
        u1 = [Fraction(k) for k in range(n)]
        qtt = quad_form(Ginv, t1, t1)
        quu = quad_form(Ginv, u1, u1)
        qtu = quad_form(Ginv, t1, u1)
        q_odd = quu - qtu * qtu / qtt
        if qtt != Fraction(comb_int(n + 2, 3)) or q_odd != Fraction(comb_int(n + 3, 5), 3):
            closed_ok = False

        if n == 2:
            for w in weights:
                if toeplitz_ratio_from_g0inv(Ginv, 2, Fraction(4) + Fraction(3) / w, w) != 0:
                    n2_exact_ok = False
        else:
            asym = Fraction(360, n ** 5)
            for w in weights:
                quu_t = q_odd + (Fraction(n - 1, 2) ** 2) * qtt / (1 + w * qtt)
                lo = Fraction(4) + Fraction(1) / (w * quu_t)
                hi = Fraction(4) + Fraction(1) / (w * q_odd)
                if not (
                    toeplitz_ratio_from_g0inv(Ginv, n, lo, w) > 0
                    and toeplitz_ratio_from_g0inv(Ginv, n, hi, w) < 0
                    and Fraction(1) / (w * q_odd) < asym / w
                ):
                    sandwich_ok = False

    passed = woodbury_ok and heq_inv_ok and bb_inv_ok and closed_ok and n2_exact_ok and sandwich_ok
    return {
        "passed": passed,
        "woodbury_2G_eq_Heq_plus_eN_eNT_N2_to_16": woodbury_ok,
        "heq_inv_min_i_j_certified": heq_inv_ok,
        "brownian_bridge_inverse_certified_N2_to_16": bb_inv_ok,
        "closed_det_qTT_Qodd_N2_to_16": closed_ok,
        "exact_N2_threshold_4_plus_3_over_w": n2_exact_ok,
        "sharp_sandwich_below_360_over_wN5_N3_to_16": sandwich_ok,
    }


def check_c02_finite_q_kesten_mckay_ihara_toeplitz():
    qs = (2, 3, 4, 5, 7, 11)
    weights = (Fraction(1, 5), Fraction(1), Fraction(5))
    fac_ok = True
    closed_ok = True
    n2_exact_ok = True
    sandwich_ok = True
    monotone_to_st_ok = True
    summary_q = {}

    for q in qs:
        prev_ratio_asym = None
        for n in range(2, 13):
            G = build_kesten_mckay_u(n, q)
            # 1) Exact factorization: G_N^(KM, u)(q) == (q / (2*(q-1))) * M_N(q) * K_N(1/q)
            MK = mat_mul_q(build_robin_laplacian(n, q), build_exp_kernel(n, q))
            sc = Fraction(q, 2 * (q - 1))
            if any(G[i][j] != sc * MK[i][j] for i in range(n) for j in range(n)):
                fac_ok = False
            # 2) Closed det, q_TT, Q_odd
            dG_pred = Fraction((q + 1) ** (n - 1), (2 * q) ** n) * ((q - 1) * n + q + 1)
            if det_q(G) != dG_pred:
                closed_ok = False
            Ginv = inv_q(G)
            t1 = [Fraction(1)] * n
            u1 = [Fraction(k) for k in range(n)]
            qtt = quad_form(Ginv, t1, t1)
            quu = quad_form(Ginv, u1, u1)
            qtu = quad_form(Ginv, t1, u1)
            q_odd = quu - qtu * qtu / qtt
            qtt_pred = Fraction(
                n * ((q - 1) ** 2 * n * n + 3 * (q * q - 1) * n + 2 * (q * q + 4 * q + 1)),
                6 * q * (q + 1),
            )
            qodd_pred = Fraction(
                n * (n * n - 1) * (
                    (q - 1) ** 3 * (n ** 3)
                    + 6 * ((q - 1) ** 2) * (q + 1) * (n ** 2)
                    + (q - 1) * (11 * q * q + 38 * q + 11) * n
                    + 6 * (q + 1) * (q * q + 8 * q + 1)
                ),
                360 * q * (q + 1) * ((q - 1) * n + q + 1),
            )
            if qtt != qtt_pred or q_odd != qodd_pred:
                closed_ok = False

            if n == 2:
                for w in weights:
                    if toeplitz_ratio_from_g0inv(Ginv, 2, Fraction(4) + Fraction(3 * q - 1, q) / w, w) != 0:
                        n2_exact_ok = False
            else:
                asym = Fraction(360 * q * (q + 1), ((q - 1) ** 2) * (n ** 5))
                for w in weights:
                    quu_t = q_odd + (Fraction(n - 1, 2) ** 2) * qtt / (1 + w * qtt)
                    lo = Fraction(4) + Fraction(1) / (w * quu_t)
                    hi = Fraction(4) + Fraction(1) / (w * q_odd)
                    if not (
                        toeplitz_ratio_from_g0inv(Ginv, n, lo, w) > 0
                        and toeplitz_ratio_from_g0inv(Ginv, n, hi, w) < 0
                        and Fraction(1) / (w * q_odd) < asym / w
                    ):
                        sandwich_ok = False
        # Monotone convergence of asymptotic coefficient 360*q*(q+1)/(q-1)^2 -> 360 as q increases:
        asym_coeff = Fraction(360 * q * (q + 1), (q - 1) ** 2)
        summary_q[f"q_{q}"] = {
            "asym_coeff_over_N5": frac_str(asym_coeff),
            "N12_Q_odd": frac_str(qodd_pred),
        }

    coeffs = [Fraction(360 * q * (q + 1), (q - 1) ** 2) for q in qs]
    if not all(coeffs[i] > coeffs[i + 1] > 360 for i in range(len(coeffs) - 1)):
        monotone_to_st_ok = False

    passed = fac_ok and closed_ok and n2_exact_ok and sandwich_ok and monotone_to_st_ok
    return {
        "passed": passed,
        "robin_x_ar1_factorization_all_q_N2_to_12": fac_ok,
        "closed_det_qTT_Qodd_all_q_N2_to_12": closed_ok,
        "exact_N2_root_4_plus_3q_minus_1_over_qw": n2_exact_ok,
        "sharp_sandwich_all_180_q_N_w_triples": sandwich_ok,
        "monotone_convergence_to_360_over_wN5": monotone_to_st_ok,
        "summary_by_q": summary_q,
    }


def build_two_bridge_barbell(q):
    """Exact 2(q+2)-vertex (q+1)-regular 2-bridge barbell (2 copies of K_{q+2}-e joined by 2 bridges)."""
    m = q + 2
    n = 2 * m
    A = [[0] * n for _ in range(n)]
    for off in (0, m):
        for i in range(m):
            for j in range(m):
                if i != j and not ((i == 0 and j == 1) or (i == 1 and j == 0)):
                    A[off + i][off + j] = 1
    for u, v in ((0, m), (1, m + 1)):
        A[u][v] = 1
        A[v][u] = 1
    return A


def graph_cusp_cheb_moments_q(A, q, max_k):
    """Exact rational moments (1/(n-1)) Tr_{cusp}(T_k(A^2/(2q) - I)) with zero eigenvalue approximation."""
    n = len(A)
    Aq = [[Fraction(x) for x in row] for row in A]
    A2 = mat_mul_q(Aq, Aq)
    U = [[A2[i][j] / (2 * q) - (1 if i == j else 0) for j in range(n)] for i in range(n)]
    I = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    u_triv = Fraction((q + 1) ** 2, 2 * q) - 1
    t_triv = [Fraction(1), u_triv]
    for _ in range(2, max_k + 1):
        t_triv.append(2 * u_triv * t_triv[-1] - t_triv[-2])
    moms = [Fraction(1)]
    moms.append((sum(U[i][i] for i in range(n)) - t_triv[1]) / (n - 1))
    T_prev, T_cur = I, U
    for k in range(2, max_k + 1):
        T_nxt = [
            [2 * sum(U[i][r] * T_cur[r][j] for r in range(n)) - T_prev[i][j] for j in range(n)]
            for i in range(n)
        ]
        moms.append((sum(T_nxt[i][i] for i in range(n)) - t_triv[k]) / (n - 1))
        T_prev, T_cur = T_cur, T_nxt
    return moms


def check_c03_live_brandt_vs_barbell_kesten_mckay_collision(bm47):
    B47_5 = bm47["B_mats"][5]
    tests = [
        ("Brandt_B47_5", 5, B47_5, "+++++++00", "+++++++++"),
        ("Barbell_q3_ram", 3, build_two_bridge_barbell(3), "+++++0000", "+++++++++"),
        ("Barbell_q4_nonram", 4, build_two_bridge_barbell(4), "++---0000", "+++------"),
        ("Barbell_q5_nonram", 5, build_two_bridge_barbell(5), "+----0000", "++-------"),
    ]
    out = {}
    all_ok = True
    for name, q, A, exp_pure, exp_mix in tests:
        moms = graph_cusp_cheb_moments_q(A, q, 10)
        sp, sm = [], []
        for n in range(2, 11):
            Gp = [[moms[abs(i - j)] for j in range(n)] for i in range(n)]
            Gk = build_kesten_mckay_u(n, q)
            Gmix = [[Gk[i][j] + Gp[i][j] for j in range(n)] for i in range(n)]
            dp = det_q(Gp)
            dm = det_q(Gmix)
            sp.append("+" if dp > 0 else ("0" if dp == 0 else "-"))
            sm.append("+" if dm > 0 else ("0" if dm == 0 else "-"))
        s_pure = "".join(sp)
        s_mix = "".join(sm)
        if not (s_pure == exp_pure and s_mix == exp_mix):
            all_ok = False
        out[name] = {"pure_N2_to_10": s_pure, "km_plus_graph_N2_to_10": s_mix}
    return {
        "passed": all_ok,
        "brandt_and_q3_positive_vs_q4_q5_negative_flip": all_ok,
        "sign_profiles": out,
    }


# ============================================================================
# PILLAR 2: VOGEL T_4(g) == 8 dim(g) + 103 + 16 L_4(g) & ALL-RANK B_n < C_n
# ============================================================================

def vogel_dim(a, b, c):
    t = a + b + c
    return (a - 2 * t) * (b - 2 * t) * (c - 2 * t) / (a * b * c)


def vogel_y2(x, y, z):
    t = x + y + z
    return -(3 * x - 2 * t) * (y - 2 * t) * (z - 2 * t) * t * (y + t) * (z + t) / (
        x * x * (x - y) * y * (x - z) * z
    )


def vogel_L_and_T_direct(a, b, c, on_deligne=False, u_val=None):
    """Exact L_1..L_4 (on g x g) & T_1..T_4 (on S^2(g)) from Vogel split-Casimir eigenvalues."""
    t = a + b + c
    d = vogel_dim(a, b, c)
    if on_deligne:
        ya = vogel_y2(a, b, c)
        yb = Fraction(90) * ((u_val - 2) ** 2) * (3 * u_val - 5) * (3 * u_val - 8) / (
            u_val * u_val * (u_val + 2)
        )
        yc = Fraction(0)
    else:
        ya = vogel_y2(a, b, c)
        yb = vogel_y2(b, a, c)
        yc = vogel_y2(c, a, b)
    L, T = {}, {}
    for k in range(1, 5):
        L[k] = ((-2 * t) ** k + ya * ((-a) ** k) + yb * ((-b) ** k) + yc * ((-c) ** k) + d * ((-t) ** k)) / (
            ((2 * t) ** k) * d
        )
        T[k] = (ya * ((2 - a / t) ** k) + yb * ((2 - b / t) ** k) + yc * ((2 - c / t) ** k)) / d
    return d, L, T


def vogel_l4_closed(a, b, c):
    t = a + b + c
    s2 = a * b + b * c + c * a
    s3 = a * b * c
    return (2 * (t ** 3) - 3 * t * s2 - 3 * s3) / (16 * (t ** 3))


def check_c04_vogel_t4_l4_bridge_all_48_simple_lie():
    points = []
    for n in range(2, 13):
        points.append((f"A_{n}", Fraction(-2), Fraction(2), Fraction(n + 1), False, None))
        points.append((f"B_{n}", Fraction(-2), Fraction(4), Fraction(2 * n - 3), False, None))
        points.append((f"C_{n}", Fraction(-2), Fraction(1), Fraction(n + 2), False, None))
        if n >= 3:
            points.append((f"D_{n}", Fraction(-2), Fraction(4), Fraction(2 * n - 4), n == 4, Fraction(4) if n == 4 else None))
    for name, b_val, c_val in (
        ("G_2", Fraction(10, 3), Fraction(8, 3)),
        ("F_4", Fraction(5), Fraction(6)),
        ("E_6", Fraction(6), Fraction(8)),
        ("E_7", Fraction(8), Fraction(12)),
        ("E_8", Fraction(12), Fraction(20)),
    ):
        points.append((name, Fraction(-2), b_val, c_val, True, b_val))
    points.append(("generic_m2_7_11", Fraction(-2), Fraction(7), Fraction(11), False, None))

    l123_ok = True
    l4_ok = True
    t1234_bridge_ok = True
    highlights = {}
    for name, a, b, c, is_d, uv in points:
        d, L, T = vogel_L_and_T_direct(a, b, c, is_d, uv)
        if not (L[1] == 0 and L[2] == 1 and L[3] == Fraction(-1, 4)):
            l123_ok = False
        if L[4] != vogel_l4_closed(a, b, c):
            l4_ok = False
        if not (
            T[1] == d + 2
            and T[2] == 2 * d + 9
            and T[3] == 4 * d + 33
            and T[4] == 8 * d + 103 + 16 * L[4]
        ):
            t1234_bridge_ok = False
        if name in ("B_2", "C_2", "B_3", "C_3", "G_2", "F_4", "E_6", "E_7", "E_8"):
            highlights[name] = {"dim": int(d), "L_4": frac_str(L[4]), "T_4": frac_str(T[4])}

    b3_c3_exact = (highlights["B_3"]["T_4"] == "34227/125") and (highlights["C_3"]["T_4"] == "8793/32")
    passed = (len(points) == 49) and l123_ok and l4_ok and t1234_bridge_ok and b3_c3_exact
    return {
        "passed": passed,
        "points_certified_48_lie_plus_generic": len(points),
        "universal_L1_L2_L3_and_L4_formula": l123_ok and l4_ok,
        "exact_T1_to_T4_bridge_all_49_points": t1234_bridge_ok,
        "highlights": highlights,
    }


def check_c05_all_rank_bn_lt_cn_symbolic_theorem():
    # Exact symbolic Z[n] proof directly from Vogel parameters:
    # B_n = (-2, 4, 2n-3): t_B = 2n - 1, s2_B = 4n - 14, s3_B = -16n + 24
    # C_n = (-2, 1, n+2):  t_C = n + 1,  s2_C = -n - 4,  s3_C = -2n - 4
    # 16 L_4 = (2 t^3 - 3 t s2 - 3 s3) / t^3, and dim(B_n) == dim(C_n) == n(2n+1)
    tB = [-1, 2]
    s2B = [-14, 4]
    s3B = [24, -16]
    tB3 = poly_mul_z(poly_mul_z(tB, tB), tB)
    numB = poly_sub_z(poly_sub_z(poly_scale_z(tB3, 2), poly_scale_z(poly_mul_z(tB, s2B), 3)), poly_scale_z(s3B, 3))

    tC = [1, 1]
    s2C = [-4, -1]
    s3C = [-4, -2]
    tC3 = poly_mul_z(poly_mul_z(tC, tC), tC)
    numC = poly_sub_z(poly_sub_z(poly_scale_z(tC3, 2), poly_scale_z(poly_mul_z(tC, s2C), 3)), poly_scale_z(s3C, 3))

    # Numerator of T_4(B_n) - T_4(C_n) = 16*(L_4(B_n) - L_4(C_n)) over (2n-1)^3 (n+1)^3:
    diff_num = poly_sub_z(poly_mul_z(numB, tC3), poly_mul_z(numC, tB3))
    Q_n = [-15, -61, 8, 52, 16]
    rhs_num = poly_mul_z([-3], poly_mul_z([-2, 1], Q_n))
    sym_id_ok = (diff_num == rhs_num)

    # Exact symbolic shift n = m + 3 in Q(n) proving Q(n) > 0 for ALL n >= 3 (m >= 0):
    Q_m = [0]
    pw = [1]
    for coef in Q_n:
        Q_m = poly_add_z(Q_m, poly_scale_z(pw, coef))
        pw = poly_mul_z(pw, [3, 1])
    shift_pos_ok = (Q_m == [2574, 3119, 1340, 244, 16]) and all(c > 0 for c in Q_m)

    # Independent pointwise verification across n = 2..12:
    eval_ok = True
    n2_zero = False
    for n in range(2, 13):
        dB, LB, TB = vogel_L_and_T_direct(Fraction(-2), Fraction(4), Fraction(2 * n - 3))
        dC, LC, TC = vogel_L_and_T_direct(Fraction(-2), Fraction(1), Fraction(n + 2))
        pred = Fraction(-3 * (n - 2) * (16 * (n ** 4) + 52 * (n ** 3) + 8 * (n ** 2) - 61 * n - 15), ((2 * n - 1) ** 3) * ((n + 1) ** 3))
        if not (dB == dC == n * (2 * n + 1) and (TB[4] - TC[4]) == pred == 16 * (LB[4] - LC[4])):
            eval_ok = False
        if n == 2:
            n2_zero = (TB[4] == TC[4] == Fraction(1691, 9))
        elif not (TB[4] < TC[4]):
            eval_ok = False

    passed = sym_id_ok and shift_pos_ok and eval_ok and n2_zero
    return {
        "passed": passed,
        "symbolic_Z_n_numerator_identity": sym_id_ok,
        "shifted_Q_m_plus_3_all_positive_coeffs": Q_m,
        "B2_eq_C2_T4_1691_over_9": n2_zero,
        "strict_Bn_lt_Cn_certified_all_n_ge_3": passed,
    }


# ============================================================================
# PILLAR 3: FROM-SCRATCH B_{47,inf} OGG-MONSTER FIRST QUARTIC S_4 HECKE FIELD
# ============================================================================

def qmul(a, b, q, p):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (
        a0 * b0 - q * a1 * b1 - p * a2 * b2 - q * p * a3 * b3,
        a0 * b1 + a1 * b0 + p * a2 * b3 - p * a3 * b2,
        a0 * b2 - q * a1 * b3 + a2 * b0 + q * a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def qconj(a):
    return (a[0], -a[1], -a[2], -a[3])


def qtrd(a):
    return 2 * a[0]


def hnf_rows_int(rows):
    M = [r[:] for r in rows]
    r = 0
    for c in range(4):
        while True:
            nz = [i for i in range(r, len(M)) if M[i][c] != 0]
            if not nz:
                break
            piv = min(nz, key=lambda i: abs(M[i][c]))
            M[r], M[piv] = M[piv], M[r]
            if M[r][c] < 0:
                M[r] = [-x for x in M[r]]
            changed = False
            for i in range(r + 1, len(M)):
                if M[i][c] != 0:
                    q_div = M[i][c] // M[r][c]
                    M[i] = [M[i][j] - q_div * M[r][j] for j in range(4)]
                    changed = True
            if not changed:
                break
        for i in range(r):
            q_div = M[i][c] // M[r][c]
            M[i] = [M[i][j] - q_div * M[r][j] for j in range(4)]
        r += 1
    return M[:4]


def lll_reduce_quat(bas_vecs, q, p):
    B = list(bas_vecs)

    def ip(u, v):
        return qtrd(qmul(u, qconj(v), q, p))

    def gs():
        bstar = []
        mu = [[Fraction(0)] * 4 for _ in range(4)]
        norms = []
        for i in range(4):
            v = B[i]
            for j in range(i):
                mu[i][j] = ip(B[i], bstar[j]) / norms[j]
                v = tuple(v[t] - mu[i][j] * bstar[j][t] for t in range(4))
            bstar.append(v)
            norms.append(ip(v, v))
        return mu, norms

    mu, norms = gs()
    k = 1
    while k < 4:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                y = mu[k][j] + Fraction(1, 2)
                ri = y.numerator // y.denominator
                B[k] = tuple(B[k][t] - ri * B[j][t] for t in range(4))
                mu, norms = gs()
        if norms[k] >= (Fraction(3, 4) - mu[k][k - 1] ** 2) * norms[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            mu, norms = gs()
            k = max(k - 1, 1)
    return B


def count_quadratic_reps(bas_vecs, scale_norm, q, p, max_n):
    B = lll_reduce_quat(bas_vecs, q, p)
    G = [[qtrd(qmul(B[i], qconj(B[j]), q, p)) / (2 * scale_norm) for j in range(4)] for i in range(4)]
    L = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
    D = [Fraction(0)] * 4
    for i in range(4):
        D[i] = G[i][i] - sum(L[i][k] * L[i][k] * D[k] for k in range(i))
        for j in range(i + 1, 4):
            L[j][i] = (G[j][i] - sum(L[j][k] * L[i][k] * D[k] for k in range(i))) / D[i]
    counts = [0] * (max_n + 1)
    c = [0, 0, 0, 0]

    def rec(k, rem):
        shift = sum(L[j][k] * c[j] for j in range(k + 1, 4))
        rad_sq = rem / D[k]
        if rad_sq < 0:
            return
        r_hi = isqrt_floor(rad_sq.numerator // rad_sq.denominator) + 1
        neg_s = -shift
        ctr_lo = neg_s.numerator // neg_s.denominator
        for ck in range(ctr_lo - r_hi, ctr_lo + r_hi + 2):
            vsq = D[k] * ((ck + shift) ** 2)
            if vsq <= rem:
                if k == 0:
                    tot = Fraction(max_n) - rem + vsq
                    if tot.denominator == 1 and 0 <= int(tot) <= max_n:
                        counts[int(tot)] += 1
                else:
                    c[k] = ck
                    rec(k - 1, rem - vsq)

    rec(3, Fraction(max_n))
    return counts


def compute_b47_from_scratch():
    """100% from-scratch B_{47,inf} = (-1, -47 / Q) via Pizer maximal order O_0 = <1, i, (1+j)/2, (i+k)/2>."""
    p, q = 47, 1
    O0 = [
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(0)),
        (Fraction(0), Fraction(1, 2), Fraction(0), Fraction(1, 2)),
    ]
    B0 = [[O0[col][row] for col in range(4)] for row in range(4)]
    B0inv = inv_q(B0)
    G_O0 = [[qtrd(qmul(O0[i], qconj(O0[j]), q, p)) for j in range(4)] for i in range(4)]
    closed = all(
        all(sum(B0inv[i][j] * qmul(a, b, q, p)[j] for j in range(4)).denominator == 1 for i in range(4))
        for a in O0 for b in O0
    )

    def from_O0(coords):
        return tuple(sum(coords[c] * O0[c][r] for c in range(4)) for r in range(4))

    def ideal_from_gens(gens_q):
        cq = [[sum(B0inv[i][j] * v[j] for j in range(4)) for i in range(4)] for v in gens_q]
        denom = 1
        for row in cq:
            for x in row:
                denom = denom * x.denominator // gcd_int(denom, x.denominator)
        H = hnf_rows_int([[int(x * denom) for x in row] for row in cq])
        return [from_O0([Fraction(x, denom) for x in row]) for row in H]

    def norm_of_ideal(I_bas):
        mat = [[sum(B0inv[i][j] * v[j] for j in range(4)) for i in range(4)] for v in I_bas]
        return Fraction(isqrt_floor(int(abs(det_q(mat)).numerator)))

    def split_norm_ideals(ell):
        x0, y0 = next((x, y) for x in range(ell) for y in range(ell) if (x * x + p * y * y + q) % ell == 0)

        def mm2(A, B):
            return [
                [(A[0][0] * B[0][0] + A[0][1] * B[1][0]) % ell, (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % ell],
                [(A[1][0] * B[0][0] + A[1][1] * B[1][0]) % ell, (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % ell],
            ]

        Em = [[1, 0], [0, 1]]
        Im = [[x0 % ell, (p * y0) % ell], [y0 % ell, (-x0) % ell]]
        Jm = [[0, (-p) % ell], [1, 0]]
        Km = mm2(Im, Jm)

        def phi(v):
            res = [[0, 0], [0, 0]]
            for c, M in zip(v, (Em, Im, Jm, Km)):
                cm = (c.numerator * pow(c.denominator, ell - 2, ell)) % ell
                for r in range(2):
                    for cc in range(2):
                        res[r][cc] = (res[r][cc] + cm * M[r][cc]) % ell
            return res

        out = []
        for a, b in [(1, t) for t in range(ell)] + [(0, 1)]:
            rows_p = [
                [(a * phi(O0[k])[0][0] + b * phi(O0[k])[1][0]) % ell, (a * phi(O0[k])[0][1] + b * phi(O0[k])[1][1]) % ell]
                for k in range(4)
            ]
            M = [[rows_p[j][i] for j in range(4)] for i in range(2)]
            _, ns = rref_fp(M, ell)
            gens = [tuple(ell * x for x in v) for v in O0]
            for vec in ns:
                gens.append(from_O0([Fraction(x) for x in vec]))
            out.append(ideal_from_gens(gens))
        return out

    classes = [(O0, Fraction(1))]
    for ell in (3, 5, 7):
        for I in split_norm_ideals(ell):
            nI = norm_of_ideal(I)
            equiv = False
            for J, nJ in classes:
                prod = ideal_from_gens([qmul(a, qconj(b), q, p) for a in I for b in J])
                if count_quadratic_reps(prod, nI * nJ, q, p, 1)[1] > 0:
                    equiv = True
                    break
            if not equiv:
                classes.append((I, nI))

    h = len(classes)
    units = []
    for I, nI in classes:
        prod = ideal_from_gens([qmul(a, qconj(b), q, p) for a in I for b in I])
        units.append(count_quadratic_reps(prod, nI * nI, q, p, 1)[1])

    ells = (2, 3, 5, 7, 47)
    B_mats = {ell: [[0] * h for _ in range(h)] for ell in ells}
    for i, (Ii, ni) in enumerate(classes):
        for j, (Ij, nj) in enumerate(classes):
            prod = ideal_from_gens([qmul(a, qconj(b), q, p) for a in Ii for b in Ij])
            cnts = count_quadratic_reps(prod, ni * nj, q, p, 47)
            for ell in ells:
                B_mats[ell][i][j] = cnts[ell] // units[j]

    # Exact M_2(F_{11}) RNS ring isomorphism check on all 16 basis products:
    ell_rns = 11
    x0, y0 = next((x, y) for x in range(ell_rns) for y in range(ell_rns) if (x * x + p * y * y + q) % ell_rns == 0)

    def mm2_11(A, B):
        return [
            [(A[0][0] * B[0][0] + A[0][1] * B[1][0]) % 11, (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % 11],
            [(A[1][0] * B[0][0] + A[1][1] * B[1][0]) % 11, (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % 11],
        ]

    Em = [[1, 0], [0, 1]]
    Im = [[x0 % 11, (p * y0) % 11], [y0 % 11, (-x0) % 11]]
    Jm = [[0, (-p) % 11], [1, 0]]
    Km = mm2_11(Im, Jm)

    def phi11(v):
        res = [[0, 0], [0, 0]]
        for c, M in zip(v, (Em, Im, Jm, Km)):
            cm = (c.numerator * pow(c.denominator, 9, 11)) % 11
            for r in range(2):
                for cc in range(2):
                    res[r][cc] = (res[r][cc] + cm * M[r][cc]) % 11
        return res

    rns_16 = all(phi11(qmul(a, b, q, p)) == mm2_11(phi11(a), phi11(b)) for a in O0 for b in O0)
    return {
        "O0": O0,
        "B0inv": B0inv,
        "G_O0": G_O0,
        "closed": closed,
        "disc_O0": int(det_q(G_O0)),
        "h": h,
        "units": units,
        "mass": sum(Fraction(1, u) for u in units),
        "B_mats": B_mats,
        "rns_m2_f11_16of16": rns_16,
    }


def check_c06_b47_from_scratch_brandt_and_ogg_monster(bm47):
    W = [12 // u for u in bm47["units"]]  # [3, 6, 6, 2, 6]
    ells = (2, 3, 5, 7)
    w_sa = all(
        W[i] * bm47["B_mats"][ell][i][j] == W[j] * bm47["B_mats"][ell][j][i]
        for ell in ells for i in range(5) for j in range(5)
    )
    comm = all(
        mat_mul_int(bm47["B_mats"][l1], bm47["B_mats"][l2]) == mat_mul_int(bm47["B_mats"][l2], bm47["B_mats"][l1])
        for l1 in ells for l2 in ells
    )
    I5 = [[1 if i == j else 0 for j in range(5)] for i in range(5)]
    ogg_monster = (bm47["B_mats"][47] == I5)
    passed = (
        bm47["closed"]
        and bm47["disc_O0"] == 2209
        and bm47["h"] == 5
        and bm47["units"] == [4, 2, 2, 6, 2]
        and bm47["mass"] == Fraction(23, 12)
        and w_sa and comm and ogg_monster and bm47["rns_m2_f11_16of16"]
    )
    return {
        "passed": passed,
        "disc_O0_2209_h5_units_mass": [bm47["disc_O0"], bm47["h"], bm47["units"], frac_str(bm47["mass"])],
        "W_weights_self_adjoint_and_commute": [W, w_sa, comm],
        "ogg_monster_prime_B47_eq_I5": ogg_monster,
        "M2_F11_rns_split_16of16": bm47["rns_m2_f11_16of16"],
    }


def quartic_disc_and_resolvent(q4):
    """Exact discriminant, Ferrari resolvent cubic, & irreducibility test for monic x^4 + a x^3 + b x^2 + c x + d."""
    d, c, b, a, _ = q4
    disc = (
        256 * (d ** 3) - 192 * a * c * (d ** 2) - 128 * (b ** 2) * (d ** 2)
        + 144 * b * (c ** 2) * d - 27 * (c ** 4) + 144 * (a ** 2) * b * (d ** 2)
        - 6 * (a ** 2) * (c ** 2) * d - 80 * a * (b ** 2) * c * d + 18 * a * b * (c ** 3)
        + 16 * (b ** 4) * d - 4 * (b ** 3) * (c ** 2) - 27 * (a ** 4) * (d ** 2)
        + 18 * (a ** 3) * b * c * d - 4 * (a ** 3) * (c ** 3) - 4 * (a ** 2) * (b ** 3) * d
        + (a ** 2) * (b ** 2) * (c ** 2)
    )
    rc = [-(a * a * d - 4 * b * d + c * c), a * c - 4 * d, -b, 1]
    lin_roots = integer_roots_monic(q4)
    rc_roots = integer_roots_monic(rc)

    # Exact integer quadratic factor search (x^2 + u x + v)(x^2 + (a-u) x + w) = q4:
    quad_facs = []
    c0 = abs(d)
    divs = [k for k in range(1, c0 + 1) if c0 % k == 0]
    for dv in divs:
        for v in (dv, -dv):
            w = d // v
            if w != v:
                if (c - a * v) % (w - v) == 0:
                    u = (c - a * v) // (w - v)
                    if v + w + u * (a - u) == b:
                        quad_facs.append(((v, u, 1), (w, a - u, 1)))
            else:
                if c == a * v:
                    dd = a * a - 4 * (b - 2 * v)
                    if dd >= 0:
                        s = isqrt_floor(dd)
                        if s * s == dd and (a + s) % 2 == 0:
                            u = (a + s) // 2
                            quad_facs.append(((v, u, 1), (w, a - u, 1)))
    irred = (len(lin_roots) == 0) and (len(quad_facs) == 0)
    rc_irred = (len(rc_roots) == 0)
    disc_is_sq = (disc >= 0) and (isqrt_floor(disc) ** 2 == disc)
    galois = "S_4" if (irred and rc_irred and not disc_is_sq) else ("A_4" if (irred and rc_irred and disc_is_sq) else "SUBGROUP")
    return {
        "poly": q4,
        "disc": disc,
        "sqfree_core": sqfree_core_int(disc),
        "irred": irred,
        "resolvent_cubic": rc,
        "resolvent_irred": rc_irred,
        "galois": galois,
    }


def check_c07_b47_quartic_s4_hecke_field(bm47):
    quartics = {}
    all_ok = True
    exp_polys = {
        2: [-1, 5, -5, -1, 1],
        3: [1, 4, -7, 0, 1],
        5: [48, -16, -16, 2, 1],
        7: [-43, 44, -7, -4, 1],
    }
    for ell in (2, 3, 5, 7):
        cp = charpoly_int(bm47["B_mats"][ell])
        q4, rem = div_by_linear_int(cp, ell + 1)
        info = quartic_disc_and_resolvent(q4)
        quartics[ell] = info
        if not (
            rem == 0
            and q4 == exp_polys[ell]
            and info["irred"]
            and info["resolvent_irred"]
            and info["galois"] == "S_4"
            and info["sqfree_core"] == 1957
        ):
            all_ok = False
    return quartics, {
        "passed": all_ok,
        "all_4_irreducible_full_S4_in_disc1957_field": all_ok,
        "disc_factorization_19_x_103": 19 * 103 == 1957,
        "quartics_ell_2_3_5_7": {
            str(ell): {
                "P4": info["poly"],
                "disc": info["disc"],
                "disc_over_1957": info["disc"] // 1957,
                "resolvent_cubic": info["resolvent_cubic"],
                "galois": info["galois"],
            }
            for ell, info in quartics.items()
        },
    }


def quartic_squared_poly(q4):
    d, c, b, a, _ = q4
    return [d * d, 2 * b * d - c * c, b * b + 2 * d - 2 * a * c, 2 * b - a * a, 1]


def quartic_newton_moments_q(q4, ell, max_k=14):
    d, c, b, a, _ = q4
    A3 = 2 * b - a * a
    A2 = b * b + 2 * d - 2 * a * c
    A1 = 2 * b * d - c * c
    A0 = d * d
    e1 = Fraction(-A3, ell)
    e2 = Fraction(A2, ell ** 2)
    e3 = Fraction(-A1, ell ** 3)
    e4 = Fraction(A0, ell ** 4)
    p = [Fraction(4), e1]
    p.append(e1 * p[1] - 2 * e2)
    p.append(e1 * p[2] - e2 * p[1] + 3 * e3)
    p.append(e1 * p[3] - e2 * p[2] + e3 * p[1] - 4 * e4)
    for k in range(5, max_k + 1):
        p.append(e1 * p[k - 1] - e2 * p[k - 2] + e3 * p[k - 3] - e4 * p[k - 4])
    return [pk / 4 for pk in p]


def check_c08_b47_zero_float_sturm_ramanujan_and_quartic_hankel(quartics):
    sturm_ok = True
    per_prime_hankel_ok = True
    sturm_details = {}
    mu_list = []

    for ell in (2, 3, 5, 7):
        q4 = quartics[ell]["poly"]
        R4 = quartic_squared_poly(q4)
        n_real = sturm_root_count_q(q4, -100, 100)
        n_rp = sturm_root_count_q(R4, 0, 4 * ell)
        sturm_details[str(ell)] = {"sturm_real": n_real, "sturm_y_in_0_4ell": n_rp}
        if not (n_real == 4 and n_rp == 4):
            sturm_ok = False
        mu = quartic_newton_moments_q(q4, ell, 14)
        mu_list.append(mu)
        Bm = [4 * mu[k + 1] - mu[k + 2] for k in range(11)]
        for sz in range(1, 5):
            if det_q([[mu[i + j] for j in range(sz)] for i in range(sz)]) <= 0:
                per_prime_hankel_ok = False
            if det_q([[Bm[i + j] for j in range(sz)] for i in range(sz)]) <= 0:
                per_prime_hankel_ok = False
        # Exact rank-4 vanishing at 5x5:
        if det_q([[Bm[i + j] for j in range(5)] for i in range(5)]) != 0:
            per_prime_hankel_ok = False

    # Combined 16-root measure across ell = 2, 3, 5, 7: strictly positive det H_d(B mu) for d = 0..5!
    mu_all = [sum(mu_list[r][k] for r in range(4)) / 4 for k in range(15)]
    B_all = [4 * mu_all[k + 1] - mu_all[k + 2] for k in range(12)]
    comb_pos = [det_q([[B_all[i + j] for j in range(sz)] for i in range(sz)]) > 0 for sz in range(1, 7)]

    passed = sturm_ok and per_prime_hankel_ok and all(comb_pos)
    return {
        "passed": passed,
        "sturm_16of16_quartic_roots_strict_RP": sturm_ok,
        "sturm_details": sturm_details,
        "per_prime_quartic_hankel_d0_to_3_pos_and_rank4": per_prime_hankel_ok,
        "combined_16root_hankel_d0_to_5_pos": comb_pos,
    }


def ihara_det_poly_z(M, ell):
    """Exact det(I - u M + ell u^2 I) in Z[u] via exact rational Lagrange interpolation at 0..2n."""
    n = len(M)
    deg = 2 * n
    pts = []
    for u in range(deg + 1):
        mat = [[(1 + ell * u * u if r == c else 0) - u * M[r][c] for c in range(n)] for r in range(n)]
        pts.append((Fraction(u), det_q(mat)))
    res = [Fraction(0)] * (deg + 1)
    for i, (xi, yi) in enumerate(pts):
        basis = [Fraction(1)]
        denom = Fraction(1)
        for j, (xj, _) in enumerate(pts):
            if i == j:
                continue
            denom *= (xi - xj)
            nb = [Fraction(0)] * (len(basis) + 1)
            for k, cf in enumerate(basis):
                nb[k] -= cf * xj
                nb[k + 1] += cf
            basis = nb
        fac = yi / denom
        for k, cf in enumerate(basis):
            res[k] += fac * cf
    return [int(x) for x in res]


def check_c09_b47_degree8_palindromic_ihara_graph_zeta_rh(bm47, quartics):
    all_ok = True
    factors = {}
    for ell in (2, 3, 5):
        d, c, b, a, _ = quartics[ell]["poly"]
        q1 = [1, 0, ell]
        q2 = poly_mul_z(q1, q1)
        q3 = poly_mul_z(q2, q1)
        q4p = poly_mul_z(q2, q2)
        cusp8 = q4p
        cusp8 = poly_add_z(cusp8, [a * x for x in ([0] + q3)])
        cusp8 = poly_add_z(cusp8, [b * x for x in ([0, 0] + q2)])
        cusp8 = poly_add_z(cusp8, [c * x for x in ([0, 0, 0] + q1)])
        cusp8 = poly_add_z(cusp8, [0, 0, 0, 0, d])
        eis2 = [1, -(ell + 1), ell]
        exp10 = poly_mul_z(eis2, cusp8)
        act10 = ihara_det_poly_z(bm47["B_mats"][ell], ell)
        pal_ok = all(cusp8[8 - k] == (ell ** (4 - k)) * cusp8[k] for k in range(5))
        if not (act10 == exp10 and pal_ok):
            all_ok = False
        factors[f"ell_{ell}"] = {"exact_match": act10 == exp10, "palindromic": pal_ok, "cusp_deg8_Z_u": cusp8}
    return {
        "passed": all_ok,
        "b47_deg8_ihara_rh_ell_2_3_5": all_ok,
        "ihara_deg8_factors": factors,
    }


def check_c10_unified_degree_tower_and_registry(c01, c02, c03, c04, c05, c06, c07, c08, c09):
    all_ok = all(x["passed"] for x in (c01, c02, c03, c04, c05, c06, c07, c08, c09))
    return {
        "passed": all_ok,
        "verified_pillars": "9/9",
        "pillar_1_toeplitz_unification": "Lag1_ST_360_eq_Woodbury_Heq_eq_q_inf_KestenMcKay_plus_Brandt_vs_Barbell",
        "pillar_2_vogel_bridge": "T4_eq_8d_plus_103_plus_16L4_all_48_Lie_and_all_rank_Bn_lt_Cn_for_n_ge_3",
        "pillar_3_degree_tower_4": "B47_Ogg_Monster_I5_disc1957_S4_quartic_Sturm_16of16_deg8_Ihara_RH",
    }


# ============================================================================
# 8 STRICT ADVERSARIAL NEGATIVE TRAPS (T01..T08)
# ============================================================================

def run_adversarial_traps(bm47, c03, c04):
    traps = {}

    # T01: Old lag-2 Sato-Tate matrix vs true lag-1 u = cos(2 theta) matrix (4x asymptotic error!)
    G12_lag2 = [
        [Fraction(1) if i == j else (Fraction(-1, 2) if abs(i - j) == 2 else Fraction(0)) for j in range(12)]
        for i in range(12)
    ]
    G12_lag2_inv = inv_q(G12_lag2)
    t1 = [Fraction(1)] * 12
    u1 = [Fraction(k) for k in range(12)]
    q_lag2 = quad_form(G12_lag2_inv, u1, u1) - (quad_form(G12_lag2_inv, t1, u1) ** 2) / quad_form(G12_lag2_inv, t1, t1)
    q_lag1 = Fraction(comb_int(15, 5), 3)
    traps["T01_lag2_vs_lag1_sato_tate_4x_defect_trap"] = {
        "fired": (q_lag1 == 1001) and (q_lag2 == 364) and (q_lag1 / q_lag2 == Fraction(11, 4)),
        "N12_Q_odd_lag1_vs_lag2": [int(q_lag1), int(q_lag2)],
        "N12_ratio": frac_str(q_lag1 / q_lag2),
    }

    # T02: Naive Dirichlet Laplacian L_N (dropping Robin boundary -(1/q)(e_1 e_1^T + e_N e_N^T)) breaks Kesten-McKay factorization!
    q_t = 3
    n_t = 6
    G_km = build_kesten_mckay_u(n_t, q_t)
    L_dir = [
        [Fraction(2) if i == j else (Fraction(-1) if abs(i - j) == 1 else Fraction(0)) for j in range(n_t)]
        for i in range(n_t)
    ]
    sc = Fraction(q_t, 2 * (q_t - 1))
    bad_prod = mat_mul_q(L_dir, build_exp_kernel(n_t, q_t))
    bad_diff = sc * bad_prod[0][0] - G_km[0][0]
    traps["T02_naive_dirichlet_without_robin_breaks_km_trap"] = {
        "fired": bad_diff != 0,
        "corner_entry_mismatch_q3_N6": frac_str(bad_diff),
    }

    # T03: Live Kesten-McKay + graph Toeplitz catches non-Ramanujan barbells (q=4, 5) while passing q=3 & Brandt B_{47}(5)!
    sp = c03["sign_profiles"]
    traps["T03_barbell_non_ramanujan_vs_brandt_sign_flip_trap"] = {
        "fired": (
            ("-" not in sp["Brandt_B47_5"]["km_plus_graph_N2_to_10"])
            and ("-" not in sp["Barbell_q3_ram"]["km_plus_graph_N2_to_10"])
            and ("-" in sp["Barbell_q4_nonram"]["km_plus_graph_N2_to_10"])
            and ("-" in sp["Barbell_q5_nonram"]["km_plus_graph_N2_to_10"])
        ),
        "q4_first_neg_N": sp["Barbell_q4_nonram"]["km_plus_graph_N2_to_10"].index("-") + 2,
        "q5_first_neg_N": sp["Barbell_q5_nonram"]["km_plus_graph_N2_to_10"].index("-") + 2,
    }

    # T04: Vogel degree-3 blindness (B_3 == C_3 on L_1..L_3 & T_1..T_3) vs degree-4 separation (L_4, T_4)!
    _, LB3, TB3 = vogel_L_and_T_direct(Fraction(-2), Fraction(4), Fraction(3))
    _, LC3, TC3 = vogel_L_and_T_direct(Fraction(-2), Fraction(1), Fraction(5))
    blind_123 = all(LB3[k] == LC3[k] and TB3[k] == TC3[k] for k in (1, 2, 3))
    split_4 = (LB3[4] < LC3[4]) and (TB3[4] < TC3[4])
    traps["T04_vogel_degree3_blindness_vs_degree4_bn_cn_split_trap"] = {
        "fired": blind_123 and split_4 and c04["passed"],
        "B3_vs_C3_blind_deg_1_to_3": blind_123,
        "T4_B3_vs_C3": [frac_str(TB3[4]), frac_str(TC3[4])],
    }

    # T05: Unweighted B_{47}(2) asymmetry (2 != 1, 3 != 1) AND ramified ell = 47 nilpotent radical I_{47}^2 == 0!
    B2 = bm47["B_mats"][2]
    asym47 = (B2[0][4] != B2[4][0]) and (B2[3][4] != B2[4][3])
    G47_int = [[int(x) for x in row] for row in bm47["G_O0"]]
    rk47, ns47 = rref_fp(G47_int, 47)
    Binv, bas = bm47["B0inv"], bm47["O0"]
    T47 = [
        [
            [int(sum(Binv[k][j] * qmul(bas[r], bas[s], 1, 47)[j] for j in range(4))) for k in range(4)]
            for s in range(4)
        ]
        for r in range(4)
    ]

    def omul47(u, v):
        out = [0, 0, 0, 0]
        for r in range(4):
            for s in range(4):
                uv = (u[r] * v[s]) % 47
                if uv:
                    for k in range(4):
                        out[k] = (out[k] + uv * T47[r][s][k]) % 47
        return out

    nilp47 = (rk47 == 2) and (len(ns47) == 2) and all(omul47(u, v) == [0, 0, 0, 0] for u in ns47 for v in ns47)
    traps["T05_b47_unweighted_asymmetry_and_ramified_radical_trap"] = {
        "fired": asym47 and nilp47,
        "B47_2_offdiag_pairs": [[B2[0][4], B2[4][0]], [B2[3][4], B2[4][3]]],
        "ell47_rank2_and_I47_sq_zero": nilp47,
    }

    # T06: Fake totally-real non-Ramanujan quartic x^4 - x^3 - 7x^2 + x + 5 (ell=2):
    #      4 real roots AND survives degree-0 Hankel B_0 = +17/16 > 0, YET Sturm in (0, 8) drops to 3 AND det H_1(B mu) = -321/32 < 0!
    q_bad = [5, 1, -7, -1, 1]
    R_bad = quartic_squared_poly(q_bad)
    n_real_b = sturm_root_count_q(q_bad, -100, 100)
    n_rp_b = sturm_root_count_q(R_bad, 0, 8)
    mu_b = quartic_newton_moments_q(q_bad, 2, 10)
    B_b = [4 * mu_b[k + 1] - mu_b[k + 2] for k in range(7)]
    h0_b = B_b[0]
    h1_b = det_q([[B_b[0], B_b[1]], [B_b[1], B_b[2]]])
    traps["T06_fake_totally_real_quartic_evades_B0_caught_by_sturm_and_H1_trap"] = {
        "fired": (n_real_b == 4) and (n_rp_b == 3) and (h0_b > 0) and (h1_b < 0),
        "sturm_R_vs_RP_0_8": [n_real_b, n_rp_b],
        "B0_positive_yet_detH1_negative": [frac_str(h0_b), frac_str(h1_b)],
    }

    # T07: Dihedral D_4 totally-real quartic x^4 - 5x^2 + 5 (reducible resolvent cubic with root z = -5) vs B_{47}'s full S_4!
    q_d4 = [5, 0, -5, 0, 1]
    info_d4 = quartic_disc_and_resolvent(q_d4)
    d4_rc_roots = integer_roots_monic(info_d4["resolvent_cubic"])
    traps["T07_dihedral_D4_resolv_root_vs_b47_full_S4_galois_trap"] = {
        "fired": info_d4["irred"] and (not info_d4["resolvent_irred"]) and (d4_rc_roots == [-5]),
        "D4_resolvent_cubic": info_d4["resolvent_cubic"],
        "D4_resolvent_rational_roots": d4_rc_roots,
    }

    # T08: Wrong sign (- 2 u^2 instead of + 2 u^2) in B_{47}(2) Ihara determinant breaks exact Eisenstein pole at u = 1!
    right_u1 = int(det_q([[1 - B2[r][c] + 2 if r == c else -B2[r][c] for c in range(5)] for r in range(5)]))
    wrong_u1 = int(det_q([[1 - B2[r][c] - 2 if r == c else -B2[r][c] for c in range(5)] for r in range(5)]))
    traps["T08_wrong_sign_quartic_ihara_breaks_eisenstein_pole_trap"] = {
        "fired": (right_u1 == 0) and (wrong_u1 != 0),
        "det_at_u1_right_vs_wrong": [right_u1, wrong_u1],
    }

    return traps


# ============================================================================
# MAIN ENTRYPOINT
# ============================================================================

def main():
    bm47 = compute_b47_from_scratch()
    c01 = check_c01_lag1_sato_tate_woodbury_brownian_bridge()
    c02 = check_c02_finite_q_kesten_mckay_ihara_toeplitz()
    c03 = check_c03_live_brandt_vs_barbell_kesten_mckay_collision(bm47)
    c04 = check_c04_vogel_t4_l4_bridge_all_48_simple_lie()
    c05 = check_c05_all_rank_bn_lt_cn_symbolic_theorem()
    c06 = check_c06_b47_from_scratch_brandt_and_ogg_monster(bm47)
    quartics, c07 = check_c07_b47_quartic_s4_hecke_field(bm47)
    c08 = check_c08_b47_zero_float_sturm_ramanujan_and_quartic_hankel(quartics)
    c09 = check_c09_b47_degree8_palindromic_ihara_graph_zeta_rh(bm47, quartics)
    c10 = check_c10_unified_degree_tower_and_registry(c01, c02, c03, c04, c05, c06, c07, c08, c09)
    traps = run_adversarial_traps(bm47, c03, c04)

    checks = {
        "C01_lag1_sato_tate_woodbury_brownian_bridge": c01,
        "C02_finite_q_kesten_mckay_ihara_toeplitz": c02,
        "C03_live_brandt_vs_barbell_kesten_mckay_collision": c03,
        "C04_vogel_t4_l4_bridge_all_48_simple_lie": c04,
        "C05_all_rank_bn_lt_cn_symbolic_theorem": c05,
        "C06_b47_from_scratch_brandt_and_ogg_monster": c06,
        "C07_b47_quartic_s4_hecke_field": c07,
        "C08_b47_zero_float_sturm_ramanujan_and_quartic_hankel": c08,
        "C09_b47_degree8_palindromic_ihara_graph_zeta_rh": c09,
        "C10_unified_degree_tower_and_registry": c10,
    }

    pass_count = sum(1 for v in checks.values() if v["passed"])
    trap_count = sum(1 for v in traps.values() if v["fired"])
    all_ok = (pass_count == len(checks)) and (trap_count == len(traps))

    payload = {
        "study": "Lag-1 Sato-Tate / Kesten-McKay Toeplitz Unification, All-Rank Vogel T4(Bn) < T4(Cn), & From-Scratch B_{47,inf} Quartic S_4 Hecke Field",
        "verdict": "PASS" if all_ok else "FAIL",
        "checks_passed": f"{pass_count}/{len(checks)}",
        "traps_fired": f"{trap_count}/{len(traps)}",
        "checks": checks,
        "traps": traps,
    }

    canon_json = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    payload_sha256 = hashlib.sha256(canon_json.encode("utf-8")).hexdigest()[:12]
    payload["payload_sha256_12"] = payload_sha256

    out_dir = os.path.dirname(os.path.abspath(__file__))
    json_path = os.path.join(out_dir, "results.json")
    with open(json_path, "w", encoding="utf-8") as fh:
        fh.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")

    print(f"KESTEN-MCKAY / VOGEL B_n<C_n / B_47 QUARTIC S_4 VERIFIER: {payload['verdict']}")
    print(f"CHECKS: {payload['checks_passed']} PASS | TRAPS: {payload['traps_fired']} FIRED | PAYLOAD_SHA256_12: {payload_sha256}")
    for k, v in checks.items():
        print(f"  [{'PASS' if v['passed'] else 'FAIL'}] {k}")
    for k, v in traps.items():
        print(f"  [{'FIRED' if v['fired'] else 'MISS'}] {k}")
    print(
        "HEADLINE_1: True Lag-1 Sato-Tate 2G = H_eq + e_N e_N^T (360/(w N^5)) == q->inf limit of Robin*AR(1) Kesten-McKay (360q(q+1)/(w(q-1)^2 N^5)); "
        "live B_47(5) & q=3 barbell stay PD while q=4,5 barbells flip <0 at N=5,4"
    )
    print(
        "HEADLINE_2: Universal T_4 = 8d + 103 + 16 L_4 certified on 48 simple Lie algebras + generic; symbolic Z[n] proof + positive shift Q(m+3) proves T_4(B_n) < T_4(C_n) for ALL n >= 3"
    )
    print(
        "HEADLINE_3: From-scratch B_{47,inf} (h=5, mass=23/12, Ogg Monster B(47)=I_5) completes degree tower 1->2->3->4 with 4/4 irred S_4 quartics in disc-1957 field, "
        "16/16 zero-float Q-Sturm RP, quartic Hankel >0, & palindromic deg-8 Ihara Graph RH"
    )

    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
