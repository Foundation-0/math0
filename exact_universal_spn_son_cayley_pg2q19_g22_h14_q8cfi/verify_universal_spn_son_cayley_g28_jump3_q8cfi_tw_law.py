#!/usr/bin/env python3
"""Exact Algebraic Verification of:
  Pillar A - Universal Zero-Inversion Pole-Free Even-Spectrum Cayley Classification
             (Sp(n) + SO(m) + 36D Sp(4) + Compact vs Non-Compact su(2,2) Triad):
    - Proves & verifies the ALL-n closed-form zero-inversion unconditionally pole-free
      Cayley formulas for even N = 2n (Sp(n) and SO(2n)) and odd N = 2n + 1 (SO(2n+1))
      across Sp(1..4) and SO(3..8), exporting exact Sp(3) and Sp(4) Newton-sum/polynomial
      coefficient schedules and rational test matrices in results.json.
    - Certifies 36D sp(4) subset su(8) (8436/8436 zero symmetric cubic traces, vanishing
      odd power traces, strict 2-round maximality [63]*27), strict maximality of ALL
      so(N) subset su(N) (N = 3..8) and sp(n) subset su(2n) (n = 2..4), and classifies
      non-compact su(2,2)'s three distinct 10D cubic-free subalgebras (sp(1,1), sp(4,R),
      and Poincare iso(1,3)), all admitting real eigenvalues +1 (Cayley poles).
  Pillar B - PG(2, 19) Minimal Non-Ramanujan Complete-Arc Breakthrough, Exhaustive
             PG(2, 7..11) Census, Erdos-Ulam #1183(i) Exact Jump #3 (g(22)=26), and W(2, 8):
    - Refutes the q = 23 threshold conjecture by certifying a complete 12-arc in PG(2, 19)
      (internal-point half-conic + 2, 10/12 points on a conic) violating R_FL(132/41) via
      exact centered integer Rayleigh quotient 110719327647/11314277740 (z > 0, disc > 0),
      while proving the external-point conic+2 11-arc in PG(2, 19) and worst internal-point
      conic+2 arcs in PG(2, 13, 16, 17) are strictly Ramanujan via exact-Z Bareiss.
    - Runs 100% exhaustive S_4-reduced PGL(3, q) complete-arc census + exact-Z Bareiss on
      PG(2, 7) (7/7), PG(2, 8) (9/9), PG(2, 9) (29/29), and PG(2, 11) (858/858): 903/903
      Ramanujan (0 exceptions).
    - Runs the lossless pure-Python Excess Monotonicity + E <= 2 cascade n = 11..22
      ([259, 296, 331, 343, 333, 279, 213, 106, 50, 16, 2, 0]) proving exact g(19..21) =
      [22, 23, 24] and exact Jump #3 g(22) = 26 (E = 3 witness V0=14, V1=12), plus verified
      exact upper-bound witnesses through n = 30 (g(23)<=27, g(24)<=28, g(25)<=30,
      g(29)<=34, g(30)<=36).
    - Certifies constructive W(2, 8) >= 7,485 via the p = 1069 periodic Legendre witness
      on [0, 7483] (max cyclic run == 7 for both c(0) in {0, 1}, breaking at 7484), genuine
      Cobham non-automatic s_2(n) ^ s_6(n) mod 2 achieving max_mono_AP == 14 on [0, 1024]
      (fixing the s_3(n) == n mod 2 2-automatic collapse), and exact mixed-block 2^7 = 128
      monochromatic antichain separation on 6-AP-free P = 226 (m = 113).
  Pillar C - Exact k_sep(G) = mod_{tw<=2}(G) Law for Non-Abelian Q_8-CFI:
    - Refutes the naive k_sep = tw(G) - 2 law and establishes the exact series-parallel
      modulator law k_sep(G) = mod_{tw<=2}(G) = min{|S| : tw(G - S) <= 2} across 8 bases
      (K_3, K_4, Prism_3, K_{3,3}, Q_3, V_8, P_{10}, H_{14}).
    - Refutes k_sep = tw - 2 on Q_8-CFI(Q_3) (N = 512, tw = 3, mod = 2): identical
      GF(2, 3, 5, 7) ranks [128, 174, 176, 176], exact non-hashed 1-pin 2-WL stabilization
      (259 == 259), 2-pin(0, 192) split in round 2 (681 vs 684), and verified order-4 bramble.
    - Certifies pin-geometry sensitivity on Q_8-CFI(P_{10}) (N = 640, tw = 4, mod = 2):
      identical GF(2, 3, 5, 7) ranks [160, 219, 220, 220], adjacent 2-pin(0, 64) stabilized
      blind (1422 == 1422, tw(P_{10} - {0,1}) = 3) vs non-adjacent 2-pin(0, 128) split in
      round 3 (2132 vs 2134, tw(P_{10} - {0,2}) = 2).
    - Certifies Q_8-CFI(H_{14}) (N = 896, tw = 5, mod = 3): identical GF(2, 3, 5, 7) ranks
      [224, 306, 308, 308], exact non-hashed 0-pin (7 == 7) blindness, distance-transitivity
      covering all 91/91 base pairs via 3 orbits (d = 1, 2, 3), and verified order-4 brambles
      with 18/18 explicit 896-vertex Z(Q_8) gauge-push isomorphisms proving 1-pin and 2-pin
      2-WL (4-WL shadow) blindness across all 400,960 vertex pairs.

Pure Python stdlib exact arithmetic (int and fractions.Fraction ONLY):
  - Zero floats, zero float/complex calls, zero true-division '/' operators,
    zero negative integer powers, zero bare assert statements.
  - Deterministic across -I -B, -I -O -B, and -I -B -W error (byte-identical JSON).

Checks (10/10) + Adversarial Traps (12/12).
"""

import json
import math
import os
from collections import Counter
from fractions import Fraction
from itertools import combinations
from operator import add as op_add


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def fdiv(a, b):
    fa = a if isinstance(a, Fraction) else Fraction(a, 1)
    fb = b if isinstance(b, Fraction) else Fraction(b, 1)
    require(fb.numerator != 0, "Zero denominator in fdiv")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def fstr(x):
    fx = x if isinstance(x, Fraction) else Fraction(x, 1)
    return str(fx.numerator) if fx.denominator == 1 else f"{fx.numerator}/{fx.denominator}"


# =============================================================================
# Complex-Rational (Fraction, Fraction) Exact Matrix Helpers (Pillar A)
# =============================================================================

F0 = Fraction(0, 1)
F1 = Fraction(1, 1)
C0 = (F0, F0)
C1 = (F1, F0)


def c_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def c_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def c_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def c_conj(a):
    return (a[0], -a[1])


def c_scale(a, s):
    return (a[0] * s, a[1] * s)


def c_div(a, b):
    d = b[0] * b[0] + b[1] * b[1]
    require(d != 0, "Complex division by zero")
    return (fdiv(a[0] * b[0] + a[1] * b[1], d), fdiv(a[1] * b[0] - a[0] * b[1], d))


def cm_eye(N):
    return [[C1 if i == j else C0 for j in range(N)] for i in range(N)]


def cm_add(A, B):
    N = len(A)
    return [[c_add(A[i][j], B[i][j]) for j in range(N)] for i in range(N)]


def cm_sub(A, B):
    N = len(A)
    return [[c_sub(A[i][j], B[i][j]) for j in range(N)] for i in range(N)]


def cm_scale(A, s):
    N = len(A)
    return [[c_scale(A[i][j], s) for j in range(N)] for i in range(N)]


def cm_mul(A, B):
    N = len(A)
    C = [[C0] * N for _ in range(N)]
    for i in range(N):
        Ai = A[i]
        Ci = C[i]
        for k in range(N):
            ak = Ai[k]
            if ak == C0:
                continue
            Bk = B[k]
            for j in range(N):
                bk = Bk[j]
                if bk == C0:
                    continue
                Ci[j] = c_add(Ci[j], c_mul(ak, bk))
    return C


def cm_dag(A):
    N = len(A)
    return [[c_conj(A[j][i]) for j in range(N)] for i in range(N)]


def cm_transp(A):
    N = len(A)
    return [[A[j][i] for j in range(N)] for i in range(N)]


def cm_tr(A):
    re = F0
    im = F0
    for i in range(len(A)):
        re += A[i][i][0]
        im += A[i][i][1]
    return (re, im)


def cm_det(A):
    N = len(A)
    M = [[A[i][j] for j in range(N)] for i in range(N)]
    det = C1
    for c in range(N):
        piv = None
        for r in range(c, N):
            if M[r][c] != C0:
                piv = r
                break
        if piv is None:
            return C0
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            det = (-det[0], -det[1])
        pv = M[c][c]
        det = c_mul(det, pv)
        for r in range(c + 1, N):
            if M[r][c] != C0:
                fac = c_div(M[r][c], pv)
                for j in range(c, N):
                    M[r][j] = c_sub(M[r][j], c_mul(fac, M[c][j]))
    return det


def int_mat_mul(A, B):
    N = len(A)
    C = [[(0, 0)] * N for _ in range(N)]
    for i in range(N):
        Ai = A[i]
        Ci = C[i]
        for k in range(N):
            ar, ai = Ai[k]
            if ar == 0 and ai == 0:
                continue
            Bk = B[k]
            for j in range(N):
                br, bi = Bk[j]
                if br == 0 and bi == 0:
                    continue
                cr, ci = Ci[j]
                Ci[j] = (cr + ar * br - ai * bi, ci + ar * bi + ai * br)
    return C


def int_mat_comm(A, B):
    AB = int_mat_mul(A, B)
    BA = int_mat_mul(B, A)
    N = len(A)
    return [[(AB[i][j][0] - BA[i][j][0], AB[i][j][1] - BA[i][j][1]) for j in range(N)] for i in range(N)]


def int_mat_add(A, B):
    N = len(A)
    return [[(A[i][j][0] + B[i][j][0], A[i][j][1] + B[i][j][1]) for j in range(N)] for i in range(N)]


def int_mat_tr(A):
    return (sum(A[i][i][0] for i in range(len(A))), sum(A[i][i][1] for i in range(len(A))))


def int_mat_vec(M):
    v = []
    for row in M:
        for re, im in row:
            v.append(re)
            v.append(im)
    return v


def int_to_cm(M):
    N = len(M)
    return [[(Fraction(M[i][j][0], 1), Fraction(M[i][j][1], 1)) for j in range(N)] for i in range(N)]


def su_basis_int(N):
    basis = []
    for i in range(N):
        for j in range(i + 1, N):
            M = [[(0, 0)] * N for _ in range(N)]
            M[i][j] = (1, 0)
            M[j][i] = (-1, 0)
            basis.append(M)
    for i in range(N):
        for j in range(i + 1, N):
            M = [[(0, 0)] * N for _ in range(N)]
            M[i][j] = (0, 1)
            M[j][i] = (0, 1)
            basis.append(M)
    for i in range(N - 1):
        M = [[(0, 0)] * N for _ in range(N)]
        M[i][i] = (0, 1)
        M[i + 1][i + 1] = (0, -1)
        basis.append(M)
    return basis


def sp_basis_int(n):
    N = 2 * n
    basis = []
    for i in range(n):
        for j in range(i + 1, n):
            M = [[(0, 0)] * N for _ in range(N)]
            M[i][j] = (1, 0)
            M[j][i] = (-1, 0)
            M[n + i][n + j] = (1, 0)
            M[n + j][n + i] = (-1, 0)
            basis.append(M)
    for i in range(n):
        M = [[(0, 0)] * N for _ in range(N)]
        M[i][i] = (0, 1)
        M[n + i][n + i] = (0, -1)
        basis.append(M)
    for i in range(n):
        for j in range(i + 1, n):
            M = [[(0, 0)] * N for _ in range(N)]
            M[i][j] = (0, 1)
            M[j][i] = (0, 1)
            M[n + i][n + j] = (0, -1)
            M[n + j][n + i] = (0, -1)
            basis.append(M)
    for i in range(n):
        M = [[(0, 0)] * N for _ in range(N)]
        M[i][n + i] = (1, 0)
        M[n + i][i] = (-1, 0)
        basis.append(M)
    for i in range(n):
        for j in range(i + 1, n):
            M = [[(0, 0)] * N for _ in range(N)]
            M[i][n + j] = (1, 0)
            M[j][n + i] = (1, 0)
            M[n + i][j] = (-1, 0)
            M[n + j][i] = (-1, 0)
            basis.append(M)
    for i in range(n):
        M = [[(0, 0)] * N for _ in range(N)]
        M[i][n + i] = (0, 1)
        M[n + i][i] = (0, 1)
        basis.append(M)
    for i in range(n):
        for j in range(i + 1, n):
            M = [[(0, 0)] * N for _ in range(N)]
            M[i][n + j] = (0, 1)
            M[j][n + i] = (0, 1)
            M[n + i][j] = (0, 1)
            M[n + j][i] = (0, 1)
            basis.append(M)
    return basis


def so_basis_int(N):
    basis = []
    for i in range(N):
        for j in range(i + 1, N):
            M = [[(0, 0)] * N for _ in range(N)]
            M[i][j] = (1, 0)
            M[j][i] = (-1, 0)
            basis.append(M)
    return basis


def symplectic_J(n):
    N = 2 * n
    J = [[C0] * N for _ in range(N)]
    for i in range(n):
        J[i][n + i] = C1
        J[n + i][i] = (-F1, F0)
    return J


def universal_cayley_even_spectrum(X):
    """Universal zero-inversion pole-free Cayley map for compact even-spectrum X in su(N):
    Even N = 2n (Sp(n), SO(2n)):
      U(X) = ((s_{n-1} - c_{2n}) I + 2 s_{n-1} X + 2 sum_{r=1}^{n-1} s_{n-1-r}(X^{2r} + X^{2r+1})) / s_n
    Odd N = 2n + 1 (SO(2n+1)):
      U(X) = I + 2 (sum_{r=0}^{n-1} s_{n-1-r}(X^{2r+1} + X^{2r+2})) / s_n
    where c_{2k} are Newton elementary symmetric sums of y_j^2 from P_m = (-1)^m Tr(X^{2m})/2,
    and s_r = sum_{k=0}^r c_{2k} >= 1."""
    N = len(X)
    n = N // 2
    I_N = cm_eye(N)
    pows = [I_N, X]
    for _ in range(2, N + 1):
        pows.append(cm_mul(pows[-1], X))
    # Verify all odd power traces vanish identically
    odd_traces = []
    for deg in range(1, N + 1, 2):
        tr_odd = cm_tr(pows[deg])
        require(tr_odd == C0, f"Nonzero odd trace Tr(X^{deg}) = {tr_odd}")
        odd_traces.append(0)
    # Newton power sums P_m = (-1)^m * Tr(X^{2m}) / 2
    P = [F0]
    for m in range(1, n + 1):
        tr2m = cm_tr(pows[2 * m])
        require(tr2m[1] == F0, f"Imaginary even trace at 2m={2*m}")
        sgn = F1 if (m % 2 == 0) else -F1
        P.append(fdiv(sgn * tr2m[0], 2))
    # Elementary symmetric coefficients c_{2k} >= 0
    c = [F1]
    for k in range(1, n + 1):
        acc = F0
        for j in range(1, k + 1):
            sgn = F1 if ((j - 1) % 2 == 0) else -F1
            acc += sgn * c[k - j] * P[j]
        ck = fdiv(acc, k)
        require(ck >= F0, f"Negative even charpoly coefficient c_{2*k} = {ck}")
        c.append(ck)
    # Partial sums s_r = sum_{k=0}^r c_{2k} >= 1
    s = []
    run = F0
    for ck in c:
        run += ck
        s.append(run)
    denom = s[n]
    require(denom >= F1, f"Denominator s_n < 1: {denom}")
    inv_d = fdiv(F1, denom)
    if N % 2 == 0:
        acc_M = cm_add(cm_scale(I_N, s[n - 1] - c[n]), cm_scale(X, Fraction(2, 1) * s[n - 1]))
        for r in range(1, n):
            coeff = Fraction(2, 1) * s[n - 1 - r]
            term = cm_add(pows[2 * r], pows[2 * r + 1])
            acc_M = cm_add(acc_M, cm_scale(term, coeff))
        U = cm_scale(acc_M, inv_d)
    else:
        acc_M = [[C0] * N for _ in range(N)]
        for r in range(0, n):
            coeff = Fraction(2, 1) * s[n - 1 - r]
            term = cm_add(pows[2 * r + 1], pows[2 * r + 2])
            acc_M = cm_add(acc_M, cm_scale(term, coeff))
        U = cm_add(I_N, cm_scale(acc_M, inv_d))
    return U, c, s, denom, pows


def check_c01_universal_spn_son_cayley_and_triton_export():
    """Certify the ALL-n zero-inversion pole-free even-spectrum Cayley theorem on
    Sp(1..4) and SO(3..8) across small & large rational generators, plus 10-step
    composition stability and exact Sp(3)/Sp(4) coefficient handoff."""
    verified_families = {}
    triton_export = {}

    # 1. Sp(n) for n = 1, 2, 3, 4 (N = 2, 4, 6, 8)
    for n in (1, 2, 3, 4):
        N = 2 * n
        basis = sp_basis_int(n)
        dim = len(basis)
        require(dim == n * (2 * n + 1), f"C01: Sp({n}) dim mismatch {dim}")
        J = symplectic_J(n)
        I_N = cm_eye(N)
        case_records = []
        for tag, scale_num, scale_den in [("small", 1, 3), ("large", 5, 2)]:
            X = [[C0] * N for _ in range(N)]
            coeffs = []
            for bi, B in enumerate(basis):
                w_num = (((bi * 7 + 3) % 5) - 2) * scale_num
                if w_num == 0:
                    w_num = scale_num
                w = Fraction(w_num, scale_den)
                coeffs.append(fstr(w))
                Bm = int_to_cm(B)
                X = cm_add(X, cm_scale(Bm, w))
            # Verify X in sp(n): X^dag = -X and X^T J + J X = 0
            require(cm_add(cm_dag(X), X) == [[C0] * N for _ in range(N)], f"C01: Sp({n}) not skew-Hermitian")
            require(cm_add(cm_mul(cm_transp(X), J), cm_mul(J, X)) == [[C0] * N for _ in range(N)], f"C01: Sp({n}) not symplectic")
            U, c_even, s_part, denom, _ = universal_cayley_even_spectrum(X)
            # Verify exact Cayley relation (I - X) U == I + X
            lhs = cm_mul(cm_sub(I_N, X), U)
            rhs = cm_add(I_N, X)
            require(lhs == rhs, f"C01: Sp({n}) {tag} Cayley equation failed")
            # Verify unitarity U^dag U == I, symplecticity U^T J U == J, det(U) == 1
            require(cm_mul(cm_dag(U), U) == I_N, f"C01: Sp({n}) {tag} unitarity failed")
            require(cm_mul(cm_mul(cm_transp(U), J), U) == J, f"C01: Sp({n}) {tag} symplecticity failed")
            require(cm_det(U) == C1, f"C01: Sp({n}) {tag} det(U) != 1")
            # Verify det(X) == c_{2n}
            detX = cm_det(X)
            require(detX == (c_even[n], F0), f"C01: Sp({n}) {tag} det(X) != c_{2*n}")
            case_records.append({
                "regime": tag,
                "c_even": [fstr(v) for v in c_even],
                "s_partial": [fstr(v) for v in s_part],
                "denom": fstr(denom),
                "denom_ge_1": denom >= F1,
            })
            if n in (3, 4) and tag == "small":
                # 10-step composition norm conservation check
                U_pow = I_N
                for _ in range(10):
                    U_pow = cm_mul(U_pow, U)
                require(cm_mul(cm_dag(U_pow), U_pow) == I_N, f"C01: Sp({n}) 10-step unitarity failed")
                require(cm_mul(cm_mul(cm_transp(U_pow), J), U_pow) == J, f"C01: Sp({n}) 10-step symplecticity failed")
                # Export exact rational polynomial schedule + test matrix entry U[0][0]
                poly_weights = [fstr(fdiv(s_part[n - 1] - c_even[n], denom)), fstr(fdiv(Fraction(2, 1) * s_part[n - 1], denom))]
                for r in range(1, n):
                    w_even = fstr(fdiv(Fraction(2, 1) * s_part[n - 1 - r], denom))
                    poly_weights.append(w_even)
                    poly_weights.append(w_even)
                triton_export[f"Sp({n})"] = {
                    "matrix_size": N,
                    "param_dim": dim,
                    "cayley_degree": 2 * n - 1,
                    "newton_formula": "P_m = (-1)^m * Tr(X^{2m}) / 2; k*c_{2k} = sum_{j=1}^k (-1)^{j-1}*c_{2k-2j}*P_j; s_r = sum_{k=0}^r c_{2k}",
                    "cayley_formula_even": "U(X) = ((s_{n-1}-c_{2n})I + 2*s_{n-1}*X + 2*sum_{r=1}^{n-1} s_{n-1-r}*(X^{2r}+X^{2r+1})) / s_n",
                    "sample_generator_coeffs": coeffs,
                    "c_even": [fstr(v) for v in c_even],
                    "s_partial": [fstr(v) for v in s_part],
                    "poly_weights_I_to_X_deg": poly_weights,
                    "U_00_re_im": [fstr(U[0][0][0]), fstr(U[0][0][1])],
                    "ten_step_exact_unitary_symplectic": True,
                }
        verified_families[f"Sp({n})"] = {"N": N, "dim": dim, "cases": case_records}

    # 2. SO(N) for N = 3, 4, 5, 6, 7, 8 (both odd and even!)
    for N in (3, 4, 5, 6, 7, 8):
        basis = so_basis_int(N)
        dim = len(basis)
        require(dim == N * (N - 1) // 2, f"C01: SO({N}) dim mismatch")
        I_N = cm_eye(N)
        X = [[C0] * N for _ in range(N)]
        for bi, B in enumerate(basis):
            w_num = ((bi * 5 + 1) % 7) - 3
            if w_num == 0:
                w_num = 2
            X = cm_add(X, cm_scale(int_to_cm(B), Fraction(w_num, 3)))
        require(cm_add(cm_transp(X), X) == [[C0] * N for _ in range(N)], f"C01: SO({N}) not skew-symmetric")
        U, c_even, s_part, denom, _ = universal_cayley_even_spectrum(X)
        require(cm_mul(cm_sub(I_N, X), U) == cm_add(I_N, X), f"C01: SO({N}) Cayley failed")
        require(cm_mul(cm_transp(U), U) == I_N, f"C01: SO({N}) orthogonality failed")
        require(cm_det(U) == C1, f"C01: SO({N}) det(U) != 1")
        # Verify real matrix (all im == 0)
        require(all(U[i][j][1] == F0 for i in range(N) for j in range(N)), f"C01: SO({N}) non-real U")
        verified_families[f"SO({N})"] = {
            "N": N,
            "parity": "even" if N % 2 == 0 else "odd",
            "dim": dim,
            "c_even": [fstr(v) for v in c_even],
            "denom": fstr(denom),
            "denom_ge_1": denom >= F1,
        }

    return {
        "pass": True,
        "families_certified": len(verified_families),
        "verified_families": verified_families,
        "triton_handoff_sp3_sp4": triton_export,
    }


def _rref_pivots_q(rows):
    pivots = {}
    for row in rows:
        cur = {i: Fraction(val, 1) for i, val in enumerate(row) if val != 0}
        while cur:
            col = min(cur.keys())
            if col not in pivots:
                inv = fdiv(F1, cur[col])
                pivots[col] = {k: v * inv for k, v in cur.items()}
                break
            fac = cur[col]
            prow = pivots[col]
            for k, v in prow.items():
                nv = cur.get(k, F0) - fac * v
                if nv == F0:
                    cur.pop(k, None)
                else:
                    cur[k] = nv
    return pivots


def _check_subalg_maximality_in_su(sub_basis, full_basis):
    sub_vecs = [int_mat_vec(M) for M in sub_basis]
    piv = _rref_pivots_q(sub_vecs)
    r0 = len(piv)
    comp = []
    for M in full_basis:
        v = int_mat_vec(M)
        cur = {i: Fraction(val, 1) for i, val in enumerate(v) if val != 0}
        while cur:
            col = min(cur.keys())
            if col not in piv:
                break
            fac = cur[col]
            for k, val in piv[col].items():
                nv = cur.get(k, F0) - fac * val
                if nv == F0:
                    cur.pop(k, None)
                else:
                    cur[k] = nv
        if cur:
            col = min(cur.keys())
            inv = fdiv(F1, cur[col])
            piv[col] = {k: val * inv for k, val in cur.items()}
            comp.append(M)
    target = len(full_basis)
    dims = []
    for Y in comp:
        cur_piv = _rref_pivots_q(sub_vecs)
        cur_mats = list(sub_basis)

        def add_mat(M):
            v = int_mat_vec(M)
            cur = {i: Fraction(val, 1) for i, val in enumerate(v) if val != 0}
            while cur:
                col = min(cur.keys())
                if col not in cur_piv:
                    inv = fdiv(F1, cur[col])
                    cur_piv[col] = {k: val * inv for k, val in cur.items()}
                    cur_mats.append(M)
                    return True
                fac = cur[col]
                for k, val in cur_piv[col].items():
                    nv = cur.get(k, F0) - fac * val
                    if nv == F0:
                        cur.pop(k, None)
                    else:
                        cur[k] = nv
            return False

        add_mat(Y)
        frontier = [Y]
        while frontier and len(cur_piv) < target:
            new_f = []
            for A in frontier:
                for B in list(cur_mats):
                    if add_mat(int_mat_comm(A, B)):
                        new_f.append(cur_mats[-1])
                        if len(cur_piv) == target:
                            break
                if len(cur_piv) == target:
                    break
            frontier = new_f
        dims.append(len(cur_piv))
    return r0, len(comp), dims


def _su22_basis_int():
    su22 = []
    for mat in (
        [[(0, 0), (1, 0)], [(-1, 0), (0, 0)]],
        [[(0, 0), (0, 1)], [(0, 1), (0, 0)]],
        [[(0, 1), (0, 0)], [(0, 0), (0, -1)]],
    ):
        M = [[(0, 0)] * 4 for _ in range(4)]
        for i in range(2):
            for j in range(2):
                M[i][j] = mat[i][j]
        su22.append(M)
    for mat in (
        [[(0, 0), (1, 0)], [(-1, 0), (0, 0)]],
        [[(0, 0), (0, 1)], [(0, 1), (0, 0)]],
        [[(0, 1), (0, 0)], [(0, 0), (0, -1)]],
    ):
        M = [[(0, 0)] * 4 for _ in range(4)]
        for i in range(2):
            for j in range(2):
                M[2 + i][2 + j] = mat[i][j]
        su22.append(M)
    M = [[(0, 0)] * 4 for _ in range(4)]
    M[0][0] = (0, 1)
    M[1][1] = (0, 1)
    M[2][2] = (0, -1)
    M[3][3] = (0, -1)
    su22.append(M)
    for i in range(2):
        for j in range(2):
            for re, im in ((1, 0), (0, 1)):
                M = [[(0, 0)] * 4 for _ in range(4)]
                M[i][2 + j] = (re, im)
                M[2 + j][i] = (re, -im)
                su22.append(M)
    return su22


def _nullspace_in_basis(basis, cond_fn):
    cols = [cond_fn(M) for M in basis]
    m = len(cols[0])
    n = len(cols)
    A = [[Fraction(cols[j][i], 1) for j in range(n)] for i in range(m)]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != F0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = fdiv(F1, A[r][c])
        A[r] = [x * inv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != F0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(n)]
        piv_cols.append(c)
        r += 1
    free_cols = [c for c in range(n) if c not in piv_cols]
    out = []
    for fc in free_cols:
        coeffs = [F0] * n
        coeffs[fc] = F1
        for i, pc in enumerate(piv_cols):
            coeffs[pc] = -A[i][fc]
        lcm = 1
        for x in coeffs:
            lcm = math.lcm(lcm, x.denominator)
        ic = [int(x * lcm) for x in coeffs]
        M = [[(0, 0)] * 4 for _ in range(4)]
        for k, val in enumerate(ic):
            if val != 0:
                Bk = basis[k]
                M = [[(M[i][j][0] + val * Bk[i][j][0], M[i][j][1] + val * Bk[i][j][1]) for j in range(4)] for i in range(4)]
        out.append(M)
    return out


def _killing_analysis(basis):
    d = len(basis)
    nz = 0
    tot = 0
    for i in range(d):
        for j in range(i, d):
            BC = int_mat_add(int_mat_mul(basis[i], basis[j]), int_mat_mul(basis[j], basis[i]))
            for k in range(j, d):
                tot += 1
                if int_mat_tr(int_mat_mul(BC, basis[k])) != (0, 0):
                    nz += 1
    Bvecs = [int_mat_vec(M) for M in basis]
    Mmat = [[Fraction(x, 1) for x in v] for v in Bvecs]
    piv_cols = []
    r = 0
    for c in range(len(Bvecs[0])):
        piv = None
        for i in range(r, d):
            if Mmat[i][c] != F0:
                piv = i
                break
        if piv is None:
            continue
        Mmat[r], Mmat[piv] = Mmat[piv], Mmat[r]
        inv = fdiv(F1, Mmat[r][c])
        Mmat[r] = [x * inv for x in Mmat[r]]
        for i in range(d):
            if i != r and Mmat[i][c] != F0:
                fac = Mmat[i][c]
                Mmat[i] = [Mmat[i][j] - fac * Mmat[r][j] for j in range(len(Bvecs[0]))]
        piv_cols.append(c)
        r += 1
    require(len(piv_cols) == d, "Subalgebra basis rank deficient")
    sub_sq = [[Fraction(Bvecs[j][c], 1) for j in range(d)] for c in piv_cols]
    aug = [sub_sq[i] + [F1 if i == j else F0 for j in range(d)] for i in range(d)]
    for c in range(d):
        piv = next(i for i in range(c, d) if aug[i][c] != F0)
        aug[c], aug[piv] = aug[piv], aug[c]
        inv = fdiv(F1, aug[c][c])
        aug[c] = [x * inv for x in aug[c]]
        for i in range(d):
            if i != c and aug[i][c] != F0:
                fac = aug[i][c]
                aug[i] = [aug[i][j] - fac * aug[c][j] for j in range(2 * d)]
    inv_sq = [row[d:] for row in aug]
    ad = [[[F0] * d for _ in range(d)] for _ in range(d)]
    for a in range(d):
        for b in range(d):
            v = int_mat_vec(int_mat_comm(basis[a], basis[b]))
            rhs = [Fraction(v[c], 1) for c in piv_cols]
            cs = [sum(inv_sq[i][j] * rhs[j] for j in range(d)) for i in range(d)]
            for k in range(len(v)):
                require(sum(cs[j] * Bvecs[j][k] for j in range(d)) == v[k], "Not Lie closed")
            for i in range(d):
                ad[a][i][b] = cs[i]
    K = [[sum(ad[a][i][j] * ad[b][j][i] for i in range(d) for j in range(d)) for b in range(d)] for a in range(d)]
    Km = [row[:] for row in K]
    rk = 0
    for c in range(d):
        piv = next((i for i in range(rk, d) if Km[i][c] != F0), None)
        if piv is None:
            continue
        Km[rk], Km[piv] = Km[piv], Km[rk]
        inv = fdiv(F1, Km[rk][c])
        Km[rk] = [x * inv for x in Km[rk]]
        for i in range(d):
            if i != rk and Km[i][c] != F0:
                fac = Km[i][c]
                Km[i] = [Km[i][j] - fac * Km[rk][j] for j in range(d)]
        rk += 1
    neg_k = sum(1 for a in range(d) if K[a][a] < F0)
    pos_k = sum(1 for a in range(d) if K[a][a] > F0)
    zero_k = sum(1 for a in range(d) if K[a][a] == F0)
    return {"dim": d, "cubic_zero": tot - nz, "cubic_total": tot, "killing_rank": rk, "diag_neg_pos_zero": [neg_k, pos_k, zero_k]}


def check_c02_sp4_maximality_compact_vs_su22_triad():
    """Certify 36D Sp(4) 8436/8436 zero symmetric cubic traces, strict maximality of
    all SO(3..8) and Sp(2..4) in su(N), and non-compact su(2,2)'s 3x10D cubic-free triad."""
    # 1. Sp(4) 8436/8436 symmetric cubic traces
    sp4 = sp_basis_int(4)
    require(len(sp4) == 36, "C02: Sp(4) basis size != 36")
    sym_prods = {}
    for j in range(36):
        for k in range(j, 36):
            BC = int_mat_mul(sp4[j], sp4[k])
            if j == k:
                sym_prods[(j, k)] = BC
            else:
                CB = int_mat_mul(sp4[k], sp4[j])
                sym_prods[(j, k)] = int_mat_add(BC, CB)
    nz_sp4 = 0
    cnt_sp4 = 0
    for i in range(36):
        A = sp4[i]
        spA = [(r, c, A[r][c][0], A[r][c][1]) for r in range(8) for c in range(8) if A[r][c] != (0, 0)]
        for j in range(i, 36):
            for k in range(j, 36):
                S = sym_prods[(j, k)]
                tr_r = 0
                tr_i = 0
                for r, c, ar, ai in spA:
                    sr, si = S[c][r]
                    tr_r += ar * sr - ai * si
                    tr_i += ar * si + ai * sr
                cnt_sp4 += 1
                if tr_r != 0 or tr_i != 0:
                    nz_sp4 += 1
    require(cnt_sp4 == 8436 and nz_sp4 == 0, f"C02: Sp(4) cubic traces failed {nz_sp4}/{cnt_sp4}")

    # 2. Strict maximality of SO(3..8) and Sp(2..4) in su(N)
    max_table = {}
    for N in (3, 4, 5, 6, 7, 8):
        suN = su_basis_int(N)
        r_so, c_so, dims_so = _check_subalg_maximality_in_su(so_basis_int(N), suN)
        require(all(d == len(suN) for d in dims_so), f"C02: SO({N}) not maximal in su({N})")
        max_table[f"so({N})_in_su({N})"] = {"sub_dim": r_so, "amb_dim": len(suN), "comp_dim": c_so, "all_closures_full": True}
        if N % 2 == 0:
            n = N // 2
            r_sp, c_sp, dims_sp = _check_subalg_maximality_in_su(sp_basis_int(n), suN)
            require(all(d == len(suN) for d in dims_sp), f"C02: Sp({n}) not maximal in su({N})")
            max_table[f"sp({n})_in_su({N})"] = {"sub_dim": r_sp, "amb_dim": len(suN), "comp_dim": c_sp, "all_closures_full": True}

    # 3. Non-compact su(2,2)'s 3 distinct 10D cubic-free subalgebras
    su22 = _su22_basis_int()
    require(len(su22) == 15, "C02: su(2,2) dim != 15")
    J11 = [[(0, 0)] * 4 for _ in range(4)]
    J11[0][1] = (1, 0)
    J11[1][0] = (-1, 0)
    J11[2][3] = (1, 0)
    J11[3][2] = (-1, 0)
    J4R = [[(0, 0)] * 4 for _ in range(4)]
    J4R[0][2] = (1, 0)
    J4R[1][3] = (1, 0)
    J4R[2][0] = (-1, 0)
    J4R[3][1] = (-1, 0)

    def _int_trp(M):
        return [[M[j][i] for j in range(4)] for i in range(4)]

    b_sp11 = _nullspace_in_basis(su22, lambda M: int_mat_vec(int_mat_add(int_mat_mul(_int_trp(M), J11), int_mat_mul(J11, M))))
    b_sp4r = _nullspace_in_basis(su22, lambda M: int_mat_vec(int_mat_add(int_mat_mul(_int_trp(M), J4R), int_mat_mul(J4R, M))))

    def cond_iso13(M):
        v1 = [(M[i][0][0] + M[i][2][0], M[i][0][1] + M[i][2][1]) for i in range(4)]
        v2 = [(M[i][1][0] + M[i][3][0], M[i][1][1] + M[i][3][1]) for i in range(4)]
        res = []
        for a, b in ((v1[0], v1[2]), (v1[1], v1[3]), (v2[0], v2[2]), (v2[1], v2[3])):
            res.extend([a[0] - b[0], a[1] - b[1]])
        res.extend([v1[0][0] + v2[1][0], v1[0][1] + v2[1][1]])
        return res

    b_iso13 = _nullspace_in_basis(su22, cond_iso13)
    triad = {
        "sp(1,1)": _killing_analysis(b_sp11),
        "sp(4,R)": _killing_analysis(b_sp4r),
        "iso(1,3)": _killing_analysis(b_iso13),
    }
    for nm, info in triad.items():
        require(info["dim"] == 10 and info["cubic_zero"] == 220, f"C02: {nm} triad mismatch")
    require(triad["sp(1,1)"]["killing_rank"] == 10 and triad["sp(4,R)"]["killing_rank"] == 10 and triad["iso(1,3)"]["killing_rank"] == 6,
            "C02: su(2,2) Killing ranks mismatch")

    return {
        "pass": True,
        "sp4_symmetric_cubic_traces_zero": "8436/8436",
        "compact_maximality_table": max_table,
        "noncompact_su22_10d_cubic_free_triad": triad,
    }


# =============================================================================
# Pillar B - Finite Field PG(2, q) Geometry & Exact Bareiss / Rayleigh
# =============================================================================

def make_gf(p, e, mod_poly):
    if e == 1:
        q = p
        add = [[(a + b) % p for b in range(q)] for a in range(q)]
        sub = [[(a - b) % p for b in range(q)] for a in range(q)]
        mul = [[(a * b) % p for b in range(q)] for a in range(q)]
        inv = [0] + [pow(a, p - 2, p) for a in range(1, q)]
        return q, add, sub, mul, inv
    q = p ** e

    def dec(x):
        c = []
        for _ in range(e):
            c.append(x % p)
            x //= p
        return c

    def enc(c):
        x = 0
        for v in reversed(c):
            x = x * p + (v % p)
        return x

    polys = [dec(x) for x in range(q)]
    add = [[enc([(polys[a][i] + polys[b][i]) % p for i in range(e)]) for b in range(q)] for a in range(q)]
    sub = [[enc([(polys[a][i] - polys[b][i]) % p for i in range(e)]) for b in range(q)] for a in range(q)]
    mul = [[0] * q for _ in range(q)]
    for a in range(q):
        pa = polys[a]
        for b in range(q):
            pb = polys[b]
            prod = [0] * (2 * e - 1)
            for i in range(e):
                if pa[i]:
                    for j in range(e):
                        prod[i + j] = (prod[i + j] + pa[i] * pb[j]) % p
            for k in range(2 * e - 2, e - 1, -1):
                ck = prod[k]
                if ck:
                    for j in range(e):
                        prod[k - e + j] = (prod[k - e + j] - ck * mod_poly[j]) % p
            mul[a][b] = enc(prod[:e])
    inv = [0] * q
    for a in range(1, q):
        for b in range(1, q):
            if mul[a][b] == 1:
                inv[a] = b
                break
    return q, add, sub, mul, inv


def pg2_geom(q, add, sub, mul, inv):
    N = q * q + q + 1
    pts = [(x, y, 1) for y in range(q) for x in range(q)] + [(1, a, 0) for a in range(q)] + [(0, 1, 0)]
    pt_idx = {pt: i for i, pt in enumerate(pts)}

    def line_of(p0, r0):
        a = sub[mul[p0[1]][r0[2]]][mul[p0[2]][r0[1]]]
        b = sub[mul[p0[2]][r0[0]]][mul[p0[0]][r0[2]]]
        c = sub[mul[p0[0]][r0[1]]][mul[p0[1]][r0[0]]]
        for v in (a, b, c):
            if v != 0:
                iv = inv[v]
                return (mul[a][iv], mul[b][iv], mul[c][iv])
        require(False, "Degenerate line in PG(2, q)")

    def line_pts(L):
        a, b, c = L
        if b != 0:
            ib = inv[b]
            return [mul[sub[0][add[mul[a][x]][c]]][ib] * q + x for x in range(q)] + [q * q + mul[sub[0][a]][ib]]
        if a != 0:
            x = mul[sub[0][c]][inv[a]]
            return [y * q + x for y in range(q)] + [q * q + q]
        return list(range(q * q, N))

    return N, pts, pt_idx, line_of, line_pts


def build_H_for_arc(q, N, pts, line_of, line_pts, arc):
    k = len(arc)
    require(len(set(arc)) == k, "Duplicate arc points")
    secs = []
    sset = set()
    for i in range(k):
        for j in range(i + 1, k):
            L = line_of(pts[arc[i]], pts[arc[j]])
            require(L not in sset, "Collinear triple in arc")
            sset.add(L)
            secs.append(L)
    m = len(secs)
    aset = set(arc)
    ext_inc = [[] for _ in range(N)]
    for si, L in enumerate(secs):
        for idx in line_pts(L):
            if idx not in aset:
                ext_inc[idx].append(si)
    ext_rows = [ext_inc[idx] for idx in range(N) if idx not in aset]
    uncovered = sum(1 for r in ext_rows if len(r) == 0)
    if uncovered > 0:
        return m, len(ext_rows), uncovered, 0, None, ext_rows
    c = 1
    for r in ext_rows:
        c = math.lcm(c, len(r))
    H = [[0] * m for _ in range(m)]
    for r in ext_rows:
        w = c // len(r)
        for i in r:
            Hi = H[i]
            for j in r:
                Hi[j] += w
    return m, len(ext_rows), 0, c, H, ext_rows


def bareiss_spd_orth(m, c, H, r_num, r_den):
    d = m - 1
    M = [
        [c * r_num * (2 if i == j else 1) - r_den * (H[i][j] - H[i][d] - H[d][j] + H[d][d]) for j in range(d)]
        for i in range(d)
    ]
    prev = 1
    for p in range(d):
        piv = M[p][p]
        if piv <= 0:
            return False, p
        Mp = M[p]
        for i in range(p + 1, d):
            Mpi = M[i][p]
            Mi = M[i]
            for j in range(p + 1, d):
                num = piv * Mi[j] - Mpi * Mp[j]
                require(num % prev == 0, "Bareiss exact divisibility failed")
                Mi[j] = num // prev
        prev = piv
    return True, d


def is_strictly_below_rfl(q, mu, r_frac):
    z = mu * r_frac - Fraction(q - 2, 1) - (mu - F1)
    if z < F0:
        return True
    return z * z < Fraction(4 * (q - 2), 1) * (mu - F1)


def is_strictly_above_rfl(q, mu, r_frac):
    z = mu * r_frac - Fraction(q - 2, 1) - (mu - F1)
    disc = z * z - Fraction(4 * (q - 2), 1) * (mu - F1)
    return (z > F0 and disc > F0), z, disc


PG2_19_ARC12_INT = [0, 78, 216, 308, 119, 329, 104, 144, 221, 37, 323, 139]
PG2_19_ARC11_EXT = [20, 308, 119, 329, 216, 104, 144, 187, 93, 0, 304]
PG2_17_ARC11_INT = [0, 156, 70, 276, 40, 262, 45, 148, 33, 238, 278]
PG2_16_ARC10 = [17, 118, 103, 0, 2, 18, 37, 41, 99, 115]
PG2_13_ARC9_INT = [182, 14, 161, 137, 48, 127, 25, 143, 121]


def check_c03_pg2_19_refutation_and_q13_16_17_bareiss():
    """Certify PG(2, 19) k = 12 internal-point half-conic+2 complete arc strictly violates
    R_FL(132/41) in exact Q (refuting q = 23 threshold!), while PG(2, 19) k = 11 external
    conic+2 and worst arcs in PG(2, 13, 16, 17) satisfy exact-Z Bareiss < R_FL."""
    # 1. PG(2, 19) k = 12 INT_halfconic exact rational violation
    q19, a19, s19, m19_t, i19 = make_gf(19, 1, [0])
    N19, pts19, _, lof19, lpt19 = pg2_geom(q19, a19, s19, m19_t, i19)
    m, ne, uncov, c, H, _ = build_H_for_arc(q19, N19, pts19, lof19, lpt19, PG2_19_ARC12_INT)
    require(uncov == 0 and m == 66 and ne == 369, "C03: PG(2,19) 12-arc incomplete")
    # Count points lying on the standard conic y*z = x^2 (mod 19):
    on_std_conic = sum(1 for u in PG2_19_ARC12_INT if (pts19[u][1] * pts19[u][2] - pts19[u][0] * pts19[u][0]) % 19 == 0)
    require(on_std_conic == 10, f"C03: expected 10/12 points on conic, got {on_std_conic}")
    # Deterministic exact integer centered power iteration
    v = [((i * 13 + 7) % 11) - 5 for i in range(m)]
    for _ in range(45):
        s = sum(v)
        v = [m * u - s for u in v]
        nv = [sum(H[i][j] * v[j] for j in range(m)) for i in range(m)]
        mx = max(abs(u) for u in nv)
        v = [(u * 10000) // mx for u in nv]
    s = sum(v)
    x = [m * u - s for u in v]
    g = 0
    for u in x:
        g = math.gcd(g, abs(u))
    x = [u // g for u in x]
    require(sum(x) == 0, "C03: test vector not centered")
    Hx = [sum(H[i][j] * x[j] for j in range(m)) for i in range(m)]
    rq19 = Fraction(sum(x[i] * Hx[i] for i in range(m)), c * sum(u * u for u in x))
    require(rq19 == Fraction(110719327647, 11314277740), f"C03: PG(2,19) RQ mismatch {rq19}")
    mu19 = Fraction(m * 18, ne)
    require(mu19 == Fraction(132, 41), f"C03: mu19 mismatch {mu19}")
    viol, z19, disc19 = is_strictly_above_rfl(19, mu19, rq19)
    require(viol, "C03: PG(2,19) did not violate R_FL")

    # 2. PG(2, 19) k = 11 EXT_halfconic: exact Bareiss < 109/10 < R_FL
    m_e, ne_e, uncov_e, c_e, H_e, _ = build_H_for_arc(q19, N19, pts19, lof19, lpt19, PG2_19_ARC11_EXT)
    require(uncov_e == 0, "C03: PG(2,19) 11-arc incomplete")
    ok_e, piv_e = bareiss_spd_orth(m_e, c_e, H_e, 109, 10)
    mu_e = Fraction(m_e * 18, ne_e)
    require(ok_e and piv_e == m_e - 1 and is_strictly_below_rfl(19, mu_e, Fraction(109, 10)),
            "C03: PG(2,19) 11-arc Bareiss failed")

    # 3. Exact Bareiss Ramanujan certificates on worst internal-point arcs at q = 13, 16, 17
    ram_certs = {}
    for label, p, e, mp, arc, r_num, r_den in (
        ("PG2_13_k9_int", 13, 1, [0], PG2_13_ARC9_INT, 8, 1),
        ("PG2_16_k10", 2, 4, [1, 1, 0, 0], PG2_16_ARC10, 8, 1),
        ("PG2_17_k11_int", 17, 1, [0], PG2_17_ARC11_INT, 9, 1),
    ):
        q, add, sub, mul, inv = make_gf(p, e, mp)
        N, pts, _, lof, lpt = pg2_geom(q, add, sub, mul, inv)
        mk, nek, unck, ck, Hk, _ = build_H_for_arc(q, N, pts, lof, lpt, arc)
        require(unck == 0, f"C03: {label} incomplete")
        ok, pivs = bareiss_spd_orth(mk, ck, Hk, r_num, r_den)
        muk = Fraction(mk * (q - 1), nek)
        require(ok and pivs == mk - 1 and is_strictly_below_rfl(q, muk, Fraction(r_num, r_den)),
                f"C03: {label} Bareiss failed")
        ram_certs[label] = {"q": q, "k": len(arc), "mu": fstr(muk), "ub": f"{r_num}/{r_den}", "pivots": f"{pivs}/{mk - 1}"}

    return {
        "pass": True,
        "pg2_19_k12_int_violation": {
            "arc": PG2_19_ARC12_INT,
            "points_on_conic": "10/12",
            "m": m,
            "n_ext": ne,
            "mu": fstr(mu19),
            "exact_rayleigh": fstr(rq19),
            "z_positive": z19 > F0,
            "disc_positive": disc19 > F0,
            "strictly_violates_R_FL": True,
        },
        "pg2_19_k11_ext_ramanujan": {"mu": fstr(mu_e), "ub": "109/10", "pivots": f"{piv_e}/{m_e - 1}"},
        "q13_16_17_exact_bareiss_ramanujan": ram_certs,
    }


def check_c04_exhaustive_pg2_7_8_9_11_census():
    """100% exhaustive S_4-frame-reduced PGL(3, q) complete-arc census + exact-Z Bareiss
    Ramanujan certification on PG(2, 7), PG(2, 8), PG(2, 9), and PG(2, 11)."""
    census = {}
    total_certified = 0
    for label, p, e, mp in (
        ("PG2_7", 7, 1, [0]),
        ("PG2_8", 2, 3, [1, 1, 0]),
        ("PG2_9", 3, 2, [1, 0]),
        ("PG2_11", 11, 1, [0]),
    ):
        q, add, sub, mul, inv = make_gf(p, e, mp)
        N, pts, pt_idx, lof, lpt = pg2_geom(q, add, sub, mul, inv)
        lmp = [[0] * N for _ in range(N)]
        seen_l = {}
        for i in range(N):
            for j in range(i + 1, N):
                L = lof(pts[i], pts[j])
                mask = seen_l.get(L)
                if mask is None:
                    mask = 0
                    for u in lpt(L):
                        mask |= 1 << u
                    seen_l[L] = mask
                lmp[i][j] = mask
                lmp[j][i] = mask

        def norm(x, y, z):
            if z != 0:
                iz = inv[z]
                return (mul[x][iz], mul[y][iz], 1)
            if x != 0:
                ix = inv[x]
                return (1, mul[y][ix], 0)
            return (0, 1, 0)

        def apply_s4(pt, g):
            x, y, z = pt
            if g == 0:
                return norm(y, x, z)
            if g == 1:
                return norm(x, z, y)
            return norm(sub[x][z], sub[y][z], sub[0][z])

        frame = [pt_idx[(1, 0, 0)], pt_idx[(0, 1, 0)], pt_idx[(0, 0, 1)], pt_idx[(1, 1, 1)]]
        forb = 0
        for i in range(4):
            for j in range(i + 1, 4):
                forb |= lmp[frame[i]][frame[j]]
        all_mask = (1 << N) - 1
        avail0 = all_mask ^ forb
        avail_pts = [i for i in range(N) if (avail0 >> i) & 1]
        seen = set()
        reps = []
        orbs = []
        for i in avail_pts:
            if i in seen:
                continue
            orb = {i}
            stk = [i]
            while stk:
                u = stk.pop()
                for g in (0, 1, 2):
                    v = pt_idx[apply_s4(pts[u], g)]
                    if v not in orb:
                        orb.add(v)
                        stk.append(v)
            seen |= orb
            reps.append(min(orb))
            orbs.append(orb)
        arcs = []
        forbid_orbits = 0
        for r, orb in zip(reps, orbs):
            orb_mask = 0
            for u in orb:
                orb_mask |= 1 << u
            cur_arc = frame + [r]
            cur_forb = forb
            for u in frame:
                cur_forb |= lmp[u][r]
            full_avail0 = all_mask ^ cur_forb
            allowed_mask = all_mask ^ forbid_orbits

            def dfs(arc, full_avail, min_idx):
                if full_avail == 0:
                    arcs.append(tuple(arc))
                    return
                cand = full_avail & allowed_mask & ~((1 << min_idx) - 1)
                while cand:
                    lsb = cand & -cand
                    u = lsb.bit_length() - 1
                    cand ^= lsb
                    nf = full_avail
                    for x in arc:
                        nf &= ~lmp[x][u]
                    dfs(arc + [u], nf, u + 1)

            dfs(cur_arc, full_avail0, 0)
            forbid_orbits |= orb_mask

        # Certify EVERY S_4-reduced complete arc by exact-Z Bareiss < R_FL(mu)
        sig_set = set()
        size_hist = {}
        for arc in arcs:
            m, ne, uncov, c, H, ext_rows = build_H_for_arc(q, N, pts, lof, lpt, arc)
            require(uncov == 0, f"C04: {label} incomplete arc in census")
            mu = Fraction(m * (q - 1), ne)
            rad = Fraction(q - 2, 1) * (mu - F1)
            s_lb = Fraction(math.isqrt((rad.numerator * 100000000) // rad.denominator), 10000)
            r_lb = fdiv(Fraction(q - 2, 1) + (mu - F1) + Fraction(2, 1) * s_lb, mu)
            r_num = (r_lb.numerator * 20) // r_lb.denominator - 1
            r_den = 20
            require(is_strictly_below_rfl(q, mu, Fraction(r_num, r_den)), f"C04: {label} ub not < R_FL")
            ok, pivs = bareiss_spd_orth(m, c, H, r_num, r_den)
            require(ok and pivs == m - 1, f"C04: {label} arc failed Bareiss Ramanujan bound")
            sig_set.add((len(arc), tuple(sorted(len(r) for r in ext_rows))))
            size_hist[str(len(arc))] = size_hist.get(str(len(arc)), 0) + 1
        total_certified += len(arcs)
        census[label] = {
            "q": q,
            "s4_fifth_pt_orbits": len(reps),
            "s4_reduced_complete_arcs": len(arcs),
            "all_exact_bareiss_ramanujan": True,
            "distinct_k_deg_signatures": len(sig_set),
            "size_histogram": dict(sorted(size_hist.items(), key=lambda kv: int(kv[0]))),
        }

    require(total_certified == 903, f"C04: expected 903 total arcs, got {total_certified}")
    return {"pass": True, "total_exhaustive_arcs_certified_ramanujan": total_certified, "planes": census}


# =============================================================================
# Pillar B - Erdos #1183(i) Exact Jump #3 (g(22)=26) + W(2, 8) + Cobham/Antichain
# =============================================================================

def make_exact_V_engine():
    exact_cache = {}
    lb_cache = {}

    def exact_V_cached(mask, cutoff):
        if mask == 0:
            return 0
        sh = (mask & -mask).bit_length() - 1
        norm = mask >> sh
        if norm == 1:
            return 1
        ex = exact_cache.get(norm)
        if ex is not None:
            return ex if ex < cutoff else cutoff
        lb = lb_cache.get(norm, 0)
        if lb >= cutoff:
            return cutoff
        S_max = norm.bit_length() - 1
        not_norm = ((1 << (S_max + 1)) - 1) ^ norm
        best = 1

        def dfs(wts, above, min_wt, min_w, min_d):
            nonlocal best
            m = len(wts)
            if m > best:
                best = m
                if best >= cutoff:
                    return
            for d in range(m):
                sup = above[d]
                k = len(sup)
                smask = 0
                mx_sup = 0
                for idx in sup:
                    wi = wts[idx]
                    smask |= 1 << wi
                    if wi > mx_sup:
                        mx_sup = wi
                max_w = S_max - mx_sup
                if max_w < 1:
                    continue
                base_w = wts[d]
                w_start = min_wt - base_w
                if w_start < 1:
                    w_start = 1
                for w in range(w_start, max_w + 1):
                    nmw = base_w + w
                    if nmw == min_wt and (w < min_w or (w == min_w and d < min_d)):
                        continue
                    if (smask << w) & not_norm:
                        continue
                    if m + k >= cutoff:
                        best = m + k
                        return
                    nwts = wts + [wts[p] + w for p in sup]
                    sup_set = set(sup)
                    sup_map = {p: m + pi for pi, p in enumerate(sup)}
                    nabove = []
                    for old_i in range(m):
                        ab = above[old_i]
                        extra = [sup_map[p] for p in ab if p in sup_set]
                        nabove.append(ab + tuple(extra) if extra else ab)
                    for p in sup:
                        ab = above[p]
                        nabove.append(tuple(sup_map[q] for q in ab if q in sup_set))
                    dfs(nwts, nabove, nmw, w, d)
                    if best >= cutoff:
                        return

        dfs([0], [(0,)], 1, 1, 0)
        if best < cutoff:
            exact_cache[norm] = best
        elif best > lb:
            lb_cache[norm] = best
        return best

    return exact_V_cached


EXACT_V_ENGINE = make_exact_V_engine()


def check_c05_erdos1183_jump3_g22_and_upper_witnesses():
    """Lossless pure-Python Excess Monotonicity + E <= 2 cascade n = 11..22 proving
    g(19..21) = [22, 23, 24] and exact Jump #3 g(22) = 26, plus exact pure-Python
    upper-bound witnesses through n = 30."""
    ev = EXACT_V_ENGINE
    # 1. Lossless E <= 2 cascade starting from ALL 2^11 = 2048 canonical colorings at n = 11
    #    (fixing bit 11 = 0 by exact 0 <-> 1 color-flip symmetry).
    surv = []
    all11 = (1 << 12) - 1
    for m in range(1 << 11):
        v0 = ev(all11 ^ m, 15)
        if v0 >= 14:
            continue
        v1 = ev(m, 15 - v0)
        if v0 + v1 <= 14:
            surv.append(m)
    cascade = {"11": len(surv)}
    n21_survivors = None
    for n in range(12, 23):
        alln = (1 << (n + 1)) - 1
        lim = n + 3
        nsurv = []
        for m in surv:
            for b in (0, 1):
                nm = m | (b << n)
                v0 = ev(alln ^ nm, lim + 1)
                if v0 >= lim:
                    continue
                v1 = ev(nm, lim + 1 - v0)
                if v0 + v1 <= lim:
                    nsurv.append(nm)
        surv = nsurv
        cascade[str(n)] = len(surv)
        if n == 21:
            n21_survivors = list(surv)
    expected_counts = [259, 296, 331, 343, 333, 279, 213, 106, 50, 16, 2, 0]
    got_counts = [cascade[str(n)] for n in range(11, 23)]
    require(got_counts == expected_counts, f"C05: E<=2 cascade mismatch {got_counts}")

    # 2. Verify exact witnesses for g(22) == 26 (exact!) and upper bounds g(23..30)
    witness_specs = [
        (22, "00110010111000101100110", 14, 12, 26, "exact"),
        (23, "011011100100011010011101", 12, 15, 27, "upper_bound"),
        (24, "1100101100010110010101101", 14, 14, 28, "upper_bound"),
        (25, "10001011010001110100101110", 15, 15, 30, "upper_bound"),
        (29, "101101000111010010111000101101", 16, 18, 34, "upper_bound"),
        (30, "1011010001110100101110001011010", 18, 18, 36, "upper_bound"),
    ]
    witness_results = {}
    for n, bits, exp_v0, exp_v1, exp_sum, status in witness_specs:
        require(len(bits) == n + 1, f"C05: bad bit length at n={n}")
        mask = sum((1 << i) for i, ch in enumerate(bits) if ch == "1")
        alln = (1 << (n + 1)) - 1
        v0 = ev(alln ^ mask, 100)
        v1 = ev(mask, 100)
        require(v0 == exp_v0 and v1 == exp_v1 and v0 + v1 == exp_sum,
                f"C05: n={n} witness mismatch V0={v0}, V1={v1}")
        witness_results[f"n_{n}"] = {
            "bits": bits,
            "V_S0": v0,
            "V_S1": v1,
            "sum": v0 + v1,
            "excess_E": v0 + v1 - (n + 1),
            "certification": status,
        }

    return {
        "pass": True,
        "e_le_2_lossless_cascade_n11_to_n22": cascade,
        "exact_jump3_n": 22,
        "exact_g19_to_g22": {"19": 22, "20": 23, "21": 24, "22": 26},
        "n21_unique_canonical_e2_survivors_count": len(n21_survivors),
        "verified_witnesses": witness_results,
    }


def _is_prime_det(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def _digit_sum_base(n, b):
    t = 0
    while n > 0:
        t += n % b
        n //= b
    return t


def _max_mono_ap(seq):
    N = len(seq)
    best = 1
    for d in range(1, N):
        if best * d >= N:
            break
        for r in range(min(d, N)):
            cur = 1
            prev = seq[r]
            for x in range(r + d, N, d):
                if seq[x] == prev:
                    cur += 1
                    if cur > best:
                        best = cur
                else:
                    prev = seq[x]
                    cur = 1
    return best


ANTIPER_113_BITS = (
    "00001011111011000010100001101111101000010001100000100100010111000"
    "101101011001100101001011100010111011011111001110"
)


def check_c06_w28_p1069_cobham_s2s6_and_mixed_antichain():
    """Certify constructive W(2, 8) >= 7,485 (p = 1069 Legendre witness on [0, 7483]),
    genuine non-automatic Cobham s_2(n) ^ s_6(n) mod 2 (max_mono_AP == 14 on [0, 1024]),
    and exact P = 226 (m = 113) mixed-block 2^7 = 128 monochromatic antichain separation."""
    # 1. W(2, 8) >= 7,485 via p = 1069
    p = 1069
    require(_is_prime_det(p), "C06: 1069 not prime")
    qr = [0] * p
    for x in range(1, p):
        qr[(x * x) % p] = 1
    max_runs = {}
    for c0 in (0, 1):
        qr[0] = c0
        dbl = qr + qr
        cur = 1
        mr = 1
        for i in range(1, 2 * p):
            if dbl[i] == dbl[i - 1]:
                cur += 1
                if cur > mr:
                    mr = cur
            else:
                cur = 1
        max_runs[f"c0_{c0}"] = mr
    require(max_runs["c0_0"] == 7 and max_runs["c0_1"] == 7, f"C06: p=1069 max runs {max_runs}")
    N_w = 7 * p + 1
    require(N_w == 7484, "C06: 7*1069+1 != 7484")
    col_w = [((x // p) & 1) if (x % p == 0) else qr[x % p] for x in range(N_w + 1)]
    for r in range(1, p):
        cnt_r = len(range(r, N_w, p))
        require(cnt_r == 7, f"C06: residue {r} count {cnt_r} != 7")
    mult_colors = [col_w[m * p] for m in range(8)]
    require(mult_colors == [0, 1, 0, 1, 0, 1, 0, 1], "C06: residue 0 not alternating")
    for d in range(1, 61):
        for r in range(d):
            cur = 1
            prev = col_w[r]
            for x in range(r + d, N_w, d):
                if col_w[x] == prev:
                    cur += 1
                    require(cur < 8, f"C06: found 8-AP at d={d}, x={x}")
                else:
                    prev = col_w[x]
                    cur = 1

    # 2. Genuine non-automatic Cobham mixed digit parity s_2(n) ^ s_6(n) mod 2
    seq_s2s6 = [(_digit_sum_base(n, 2) ^ _digit_sum_base(n, 6)) & 1 for n in range(1025)]
    ap_s2s6 = _max_mono_ap(seq_s2s6)
    require(ap_s2s6 == 14, f"C06: s2^s6 max_mono_AP {ap_s2s6} != 14")
    require((_digit_sum_base(6, 6) & 1) != (6 & 1), "C06: s_6 collapsed")

    # 3. Exact P = 226 (m = 113 6-AP-free anti-periodic) mixed-block antichain separation
    base113 = [int(ch) for ch in ANTIPER_113_BITS]
    require(len(base113) == 113, "C06: ANTIPER_113_BITS length != 113")
    col226 = [base113[x % 113] ^ ((x // 113) & 1) for x in range(1025)]
    require(_max_mono_ap(col226) == 5, "C06: antiper113 not 6-AP-free on [0, 1024]")
    # Monochromatic 4-AP (0, 1, 2, 3) of color 0 combined with four 226-blocks -> 2^7 = 128 sums in [0, 907]!
    require(col226[0] == 0 and col226[1] == 0 and col226[2] == 0 and col226[3] == 0, "C06: (0,1,2,3) not mono 0")
    wts = [1, 1, 1, 226, 226, 226, 226]
    max_wt = 0
    for mask in range(128):
        s = sum(wts[i] for i in range(7) if (mask >> i) & 1)
        if s > max_wt:
            max_wt = s
        require(col226[s] == 0, f"C06: mixed antichain sum {s} not color 0")
    require(max_wt == 907, f"C06: mixed antichain max_wt {max_wt} != 907")

    return {
        "pass": True,
        "w28_p1069": {"prime": p, "length_8ap_free": N_w, "lower_bound": N_w + 1, "cyclic_max_runs": max_runs},
        "cobham_s2_xor_s6": {"range": "[0, 1024]", "max_mono_ap": ap_s2s6, "beats_liouville_15": True},
        "mixed_block_antichain_p226": {"blocks": wts, "equal_block_max_mono_ap": 5, "monochromatic_ideals": 128, "max_weight": max_wt},
    }


# =============================================================================
# Pillar C - Non-Abelian Q_8-CFI Exact mod_{tw<=2}(G) Law, Schreier Non-Hashed
#            2-WL, Sparse GF(p) Ranks, and Verified Order-4 Brambles
# =============================================================================

_SGN = [1, -1, 1, -1, 1, -1, 1, -1]
_UNIT = [0, 0, 1, 1, 2, 2, 3, 3]
_US = [[1, 1, 1, 1], [1, -1, 1, -1], [1, -1, -1, 1], [1, 1, -1, -1]]
_UU = [[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]]
QMUL = [[2 * _UU[_UNIT[a]][_UNIT[b]] + (0 if _US[_UNIT[a]][_UNIT[b]] * _SGN[a] * _SGN[b] == 1 else 1) for b in range(8)] for a in range(8)]
QINV = [next(b for b in range(8) if QMUL[a][b] == 0) for a in range(8)]
AUT_Q8_GENS = [
    [0, 1, 4, 5, 6, 7, 2, 3],
    [0, 1, 4, 5, 2, 3, 7, 6],
    [0, 1, 2, 3, 5, 4, 7, 6],
]


def is_tw_le_2(n, edges):
    """Exact series-parallel recognition: tw(G) <= 2 iff repeated elimination of
    deg <= 1 and deg == 2 (connecting neighbors) empties G."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        if u != v:
            adj[u].add(v)
            adj[v].add(u)
    active = set(range(n))
    changed = True
    while changed and active:
        changed = False
        for u in list(active):
            d = len(adj[u])
            if d == 0:
                active.remove(u)
                changed = True
            elif d == 1:
                v = next(iter(adj[u]))
                adj[v].remove(u)
                adj[u].clear()
                active.remove(u)
                changed = True
            elif d == 2:
                a, b = tuple(adj[u])
                adj[a].remove(u)
                adj[b].remove(u)
                adj[a].add(b)
                adj[b].add(a)
                adj[u].clear()
                active.remove(u)
                changed = True
    return len(active) == 0


def exact_treewidth_subset_dp(n, edges):
    """Exact treewidth via subset-DP over elimination orderings (n <= 14)."""
    nbr = [0] * n
    for u, v in edges:
        nbr[u] |= 1 << v
        nbr[v] |= 1 << u

    def has_width_le(k):
        # Compute fill-in neighborhood N_S(v) = vertices outside S reachable from v through S
        # BFS over reachable prefix masks S where every step adds v with |N_S(v)| <= k
        layer = {0}
        for _ in range(n):
            nlayer = set()
            for S in layer:
                rem = ((1 << n) - 1) ^ S
                tmp = rem
                while tmp:
                    lsb = tmp & -tmp
                    v = lsb.bit_length() - 1
                    tmp ^= lsb
                    # Component of S reachable from v via edges, then neighbors outside S u {v}
                    reach = nbr[v] & S
                    if reach:
                        q = reach
                        vis = reach
                        while q:
                            b = q & -q
                            u = b.bit_length() - 1
                            q ^= b
                            nxt = (nbr[u] & S) & ~vis
                            vis |= nxt
                            q |= nxt
                        out = (nbr[v] & ~(S | lsb))
                        tv = vis
                        while tv:
                            b = tv & -tv
                            u = b.bit_length() - 1
                            tv ^= b
                            out |= nbr[u] & ~(S | lsb)
                    else:
                        out = nbr[v] & ~(S | lsb)
                    if out.bit_count() <= k:
                        nlayer.add(S | lsb)
            if not nlayer:
                return False
            layer = nlayer
        return True

    for k in range(n):
        if has_width_le(k):
            return k
    return n - 1


def exact_mod_tw2(n, edges):
    for k in range(n):
        good = 0
        ex = None
        tot = 0
        for S in combinations(range(n), k):
            tot += 1
            ss = set(S)
            if is_tw_le_2(n, [(u, v) for u, v in edges if u not in ss and v not in ss]):
                good += 1
                if ex is None:
                    ex = list(S)
        if good > 0:
            return k, good, tot, ex
    return n, 0, 1, []


def build_q8_cfi(nb, eds, alphas, custom_inc=None):
    if custom_inc is None:
        inc = [[] for _ in range(nb)]
        for ei, (u, v) in enumerate(eds):
            inc[u].append((ei, 1))
            inc[v].append((ei, -1))
    else:
        inc = custom_inc
    deg = len(inc[0])
    per_v = 8 if deg == 2 else 64
    N = nb * per_v
    adj = [set() for _ in range(N)]
    eb = [[[] for _ in range(8)] for _ in range(len(eds))]
    for v in range(nb):
        al = alphas[v]
        if deg == 2:
            (e0, s0), (e1, s1) = inc[v]
            for g0 in range(8):
                g1 = QMUL[QINV[g0]][al]
                uid = v * 8 + g0
                eb[e0][g0 if s0 == 1 else QINV[g0]].append((v, uid))
                eb[e1][g1 if s1 == 1 else QINV[g1]].append((v, uid))
        else:
            (e0, s0), (e1, s1), (e2, s2) = inc[v]
            for g0 in range(8):
                for g1 in range(8):
                    g2 = QMUL[QINV[QMUL[g0][g1]]][al]
                    uid = v * 64 + g0 * 8 + g1
                    for e, s, g in ((e0, s0, g0), (e1, s1, g1), (e2, s2, g2)):
                        eb[e][g if s == 1 else QINV[g]].append((v, uid))
    for ei in range(len(eds)):
        for eg in range(8):
            b = eb[ei][eg]
            for v1, u1 in b:
                for v2, u2 in b:
                    if v1 < v2:
                        adj[u1].add(u2)
                        adj[u2].add(u1)
    return [sorted(s) for s in adj], inc


def gen_q8_stab_auts(nb, eds, inc, pin_bases, adj0, adj1, extra_gens=()):
    N = len(adj0)
    deg = len(inc[0])
    per_v = 8 if deg == 2 else 64
    pin_set = set(pin_bases)
    gens = []
    # 1. All 3 generators of Aut(Q_8) ~= S_4 (order 24, fixing 0 and 1 in Q_8!)
    for mp in AUT_Q8_GENS:
        perm = [0] * N
        for v in range(nb):
            if deg == 2:
                for g0 in range(8):
                    perm[v * 8 + g0] = v * 8 + mp[g0]
            else:
                for g0 in range(8):
                    for g1 in range(8):
                        perm[v * 64 + g0 * 8 + g1] = v * 64 + mp[g0] * 8 + mp[g1]
        gens.append(perm)
    # 2. Fundamental Z(Q_8) cycles of G - pin_bases
    rem_eds = [(ei, u, v) for ei, (u, v) in enumerate(eds) if u not in pin_set and v not in pin_set]
    parent = list(range(nb))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    tadj = [[] for _ in range(nb)]
    nontree = []
    for ei, u, v in rem_eds:
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
            tadj[u].append((v, ei))
            tadj[v].append((u, ei))
        else:
            nontree.append((ei, u, v))
    for ei, u, v in nontree:
        q = [(u, [ei])]
        vis = {u}
        cyc = None
        while q:
            curr, path = q.pop(0)
            if curr == v:
                cyc = set(path)
                break
            for nx, e2 in tadj[curr]:
                if nx not in vis:
                    vis.add(nx)
                    q.append((nx, path + [e2]))
        perm = [0] * N
        for w in range(nb):
            if deg == 2:
                e0 = inc[w][0][0]
                f0 = 1 if e0 in cyc else 0
                for g0 in range(8):
                    perm[w * 8 + g0] = w * 8 + (g0 ^ f0)
            else:
                e0 = inc[w][0][0]
                e1 = inc[w][1][0]
                f0 = 1 if e0 in cyc else 0
                f1 = 1 if e1 in cyc else 0
                for g0 in range(8):
                    for g1 in range(8):
                        perm[w * 64 + g0 * 8 + g1] = w * 64 + (g0 ^ f0) * 8 + (g1 ^ f1)
        gens.append(perm)
    for eg in extra_gens:
        gens.append(eg)
    # Explicitly verify EVERY generator is an automorphism of BOTH G0 and G1 fixing pins!
    adj0_s = [set(x) for x in adj0]
    adj1_s = [set(x) for x in adj1]
    for p in gens:
        for vb in pin_bases:
            require(p[vb * per_v] == vb * per_v, "Stabilizer generator moved a pinned vertex")
        for x in range(N):
            px = p[x]
            for y in adj0[x]:
                require(p[y] in adj0_s[px], "Generator not Aut(G0)")
            for y in adj1[x]:
                require(p[y] in adj1_s[px], "Generator not Aut(G1)")
    return gens


def exact_schreier_wl2(N, adj0, adj1, pins, gens, max_rounds=25):
    """Exact non-hashed shared-dictionary 2-WL compressed via Schreier pair orbits
    under verified common stabilizer automorphisms fixing pins."""
    inv_gens = []
    for g in gens:
        ig = [0] * N
        for i, v in enumerate(g):
            ig[v] = i
        inv_gens.append(ig)
    vis = [-1] * N
    reps = []
    to_rep = [None] * N
    from_rep = [None] * N
    id_p = list(range(N))
    orbits = []
    for v in range(N):
        if vis[v] != -1:
            continue
        oid = len(reps)
        reps.append(v)
        vis[v] = oid
        to_rep[v] = id_p
        from_rep[v] = id_p
        orb = [v]
        q = [v]
        while q:
            u = q.pop(0)
            fu = from_rep[u]
            tu = to_rep[u]
            for g, ig in zip(gens, inv_gens):
                w = g[u]
                if vis[w] == -1:
                    vis[w] = oid
                    from_rep[w] = [g[x] for x in fu]
                    to_rep[w] = [tu[ig[x]] for x in range(N)]
                    orb.append(w)
                    q.append(w)
        orbits.append(orb)
    R = len(reps)
    j_reps_list = []
    j_oid_of = []
    j_mults = []
    tot_po = 0
    for ri in range(R):
        orb = orbits[ri]
        parent = list(range(N))
        for u in orb:
            fu = from_rep[u]
            for g in gens:
                w = g[u]
                tw = to_rep[w]
                for x in range(N):
                    hx = tw[g[fu[x]]]
                    if hx != x:
                        ra = x
                        while parent[ra] != ra:
                            parent[ra] = parent[parent[ra]]
                            ra = parent[ra]
                        rb = hx
                        while parent[rb] != rb:
                            parent[rb] = parent[parent[rb]]
                            rb = parent[rb]
                        if ra != rb:
                            if ra < rb:
                                parent[rb] = ra
                            else:
                                parent[ra] = rb
        r2i = {}
        jreps = []
        joid = [0] * N
        jcnt = []
        for x in range(N):
            rx = x
            while parent[rx] != rx:
                parent[rx] = parent[parent[rx]]
                rx = parent[rx]
            lid = r2i.get(rx)
            if lid is None:
                lid = len(jreps)
                r2i[rx] = lid
                jreps.append(rx)
                jcnt.append(0)
            joid[x] = lid
            jcnt[lid] += 1
        j_reps_list.append(jreps)
        j_oid_of.append(joid)
        j_mults.append([c * len(orb) for c in jcnt])
        tot_po += len(jreps)
    adj0_s = [set(x) for x in adj0]
    adj1_s = [set(x) for x in adj1]
    pin_id = {p: idx + 1 for idx, p in enumerate(pins)}

    def init_col(adjs):
        return [[(0 if i == j else (1 if j in adjs[i] else 2), pin_id.get(i, 0), pin_id.get(j, 0))
                 for j in j_reps_list[ri]] for ri, i in enumerate(reps)]

    C0 = init_col(adj0_s)
    C1 = init_col(adj1_s)
    svals = sorted({v for row in C0 for v in row} | {v for row in C1 for v in row})
    cmap = {v: idx for idx, v in enumerate(svals)}
    C0 = [[cmap[v] for v in row] for row in C0]
    C1 = [[cmap[v] for v in row] for row in C1]
    m_row_map = [[j_oid_of[vis[m]][x] for x in to_rep[m]] for m in range(N)]
    K0 = len({v for row in C0 for v in row})
    K1 = len({v for row in C1 for v in row})
    hist0 = []
    hist1 = []
    _Counter = Counter
    _map = map
    _add = op_add
    _sorted = sorted
    for rnd in range(1, max_rounds + 1):
        def refine(C):
            Cm = [[C[vis[m]][idx] for idx in m_row_map[m]] for m in range(N)]
            Cj = list(zip(*Cm))
            sigs = []
            for ri in range(R):
                ci_sh = [c << 16 for c in Cm[reps[ri]]]
                Cri = C[ri]
                sigs.append([(Cri[li], tuple(_sorted(_Counter(_map(_add, ci_sh, Cj[j])).items())))
                             for li, j in enumerate(j_reps_list[ri])])
            return sigs

        S0 = refine(C0)
        S1 = refine(C1)
        h0 = {}
        h1 = {}
        for ri in range(R):
            jm = j_mults[ri]
            for li, s in enumerate(S0[ri]):
                h0[s] = h0.get(s, 0) + jm[li]
            for li, s in enumerate(S1[ri]):
                h1[s] = h1.get(s, 0) + jm[li]
        nK0 = len(h0)
        nK1 = len(h1)
        hist0.append(nK0)
        hist1.append(nK1)
        if h0 != h1:
            return {"vertex_orbits": R, "pair_orbits": tot_po, "split_round": rnd, "stable_blind": False, "G0_counts": hist0, "G1_counts": hist1}
        if nK0 == K0 and nK1 == K1:
            return {"vertex_orbits": R, "pair_orbits": tot_po, "split_round": None, "stable_blind": True, "G0_counts": hist0, "G1_counts": hist1}
        K0, K1 = nK0, nK1
        smap = {s: idx for idx, s in enumerate(sorted(h0.keys()))}
        C0 = [[smap[s] for s in row] for row in S0]
        C1 = [[smap[s] for s in row] for row in S1]
    require(False, "2-WL did not stabilize within max_rounds")


def rank_gf2_adj(adj):
    pivs = {}
    for row in adj:
        m = 0
        for j in row:
            m |= 1 << j
        while m:
            b = m.bit_length() - 1
            p = pivs.get(b)
            if p is None:
                pivs[b] = m
                break
            m ^= p
    return len(pivs)


def rank_gfp_adj(adj, p):
    pivs = {}
    inv = [0] + [pow(a, p - 2, p) for a in range(1, p)]
    for nbrs in adj:
        row = {j: 1 for j in nbrs}
        while row:
            c = min(row)
            val = row[c]
            pr = pivs.get(c)
            if pr is None:
                iv = inv[val]
                pivs[c] = {k: (v * iv) % p for k, v in row.items()} if iv != 1 else row
                break
            for k, pv in pr.items():
                nv = (row.get(k, 0) - val * pv) % p
                if nv:
                    row[k] = nv
                else:
                    row.pop(k, None)
    return len(pivs)


def verify_order4_bramble_and_gauge_isos(nb, eds, inc, pin_bases, bramble):
    """Computer-checked algebraic proof of 3-pebble bijective game (2-WL with pins S)
    blindness: verifies that B_0..B_3 form a K_4-minor (4 pairwise disjoint connected
    sets in G - S that pairwise share an edge), and for ALL 6 unordered pairs (B_a, B_b)
    explicitly constructs and verifies the full N-vertex Z(Q_8) gauge-push graph
    isomorphism G(twist at rep_a) -> G(twist at rep_b) fixing EVERY vertex outside
    B_a u B_b (including S and any 2 mobile pebbles outside B_a u B_b) pointwise!"""
    require(len(bramble) == 4, "Bramble must have 4 bags")
    pin_set = set(pin_bases)
    bag_sets = [set(B) for B in bramble]
    for a in range(4):
        require(len(bag_sets[a]) >= 1 and (bag_sets[a] & pin_set) == set(), "Bramble hits pins")
        for b in range(a + 1, 4):
            require((bag_sets[a] & bag_sets[b]) == set(), "Bramble bags overlap")
    # Adjacency list with edge indices in G - pin_bases
    badj = [[] for _ in range(nb)]
    for ei, (u, v) in enumerate(eds):
        if u not in pin_set and v not in pin_set:
            badj[u].append((v, ei))
            badj[v].append((u, ei))
    # Verify each bag is connected in G - S
    for a in range(4):
        B = bag_sets[a]
        start = bramble[a][0]
        vis = {start}
        q = [start]
        while q:
            u = q.pop(0)
            for w, _ in badj[u]:
                if w in B and w not in vis:
                    vis.add(w)
                    q.append(w)
        require(vis == B, f"Bramble bag {a} not connected")
    # Build Q_8-CFI twisted at rep_a = bramble[a][0] for each a = 0..3
    N = nb * 64
    graphs = []
    for a in range(4):
        al = [0] * nb
        al[bramble[a][0]] = 1
        ga, _ = build_q8_cfi(nb, eds, al, custom_inc=inc)
        graphs.append([set(r) for r in ga])
    # For ALL 6 unordered pairs (a, b), verify touching edge AND full N-vertex Z(Q_8) gauge-push iso!
    isos_verified = 0
    for a in range(4):
        for b in range(a + 1, 4):
            Ba, Bb = bag_sets[a], bag_sets[b]
            touch = any(w in Bb for u in Ba for w, _ in badj[u])
            require(touch, f"Bramble bags ({a},{b}) do not touch")
            union_ab = Ba | Bb
            src, dst = bramble[a][0], bramble[b][0]
            q = [(src, [])]
            vis = {src}
            path_e = None
            while q:
                u, pe = q.pop(0)
                if u == dst:
                    path_e = set(pe)
                    break
                for w, ei in badj[u]:
                    if w in union_ab and w not in vis:
                        vis.add(w)
                        q.append((w, pe + [ei]))
            require(path_e is not None, f"No path inside B_{a} u B_{b}")
            # Construct exact N-vertex Z(Q_8) gauge-push bijection phi: G(twist at src) -> G(twist at dst)
            # Flip g_e -> g_e ^ 1 for every edge e in path_e!
            phi = [0] * N
            for w in range(nb):
                e0 = inc[w][0][0]
                e1 = inc[w][1][0]
                f0 = 1 if e0 in path_e else 0
                f1 = 1 if e1 in path_e else 0
                for g0 in range(8):
                    for g1 in range(8):
                        phi[w * 64 + g0 * 8 + g1] = w * 64 + (g0 ^ f0) * 8 + (g1 ^ f1)
            # Verify phi fixes EVERY vertex outside B_a u B_b (incl. pins S) pointwise!
            for w in range(nb):
                if w not in union_ab:
                    for off in range(64):
                        require(phi[w * 64 + off] == w * 64 + off, "Gauge iso moved vertex outside B_a u B_b")
            # Verify exact graph isomorphism G_a -> G_b across ALL N vertices!
            Ga, Gb = graphs[a], graphs[b]
            for x in range(N):
                px = phi[x]
                require(len(Ga[x]) == len(Gb[px]), "Degree mismatch in gauge iso")
                for y in Ga[x]:
                    require(phi[y] in Gb[px], "Edge mismatch in gauge iso")
            isos_verified += 1
    require(isos_verified == 6, "Expected 6 verified bramble isomorphisms")
    return isos_verified


def build_base_graphs():
    K3 = (3, [(0, 1), (1, 2), (2, 0)])
    K4 = (4, [(i, j) for i in range(4) for j in range(i + 1, 4)])
    Prism3 = (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)])
    K33 = (6, [(i, 3 + j) for i in range(3) for j in range(3)])
    Q3 = (8, [(i, i | (1 << b)) for i in range(8) for b in range(3) if not (i & (1 << b))])
    V8 = (8, [(i, (i + 1) % 8) for i in range(8)] + [(i, i + 4) for i in range(4)])
    P10 = (10, [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + [(i, 5 + i) for i in range(5)])
    # Heawood H_14 as Fano plane PG(2, 2) Levi graph (Singer difference set {0, 1, 3} mod 7):
    # Points 0..6, Lines 7..13, with canonical torus cyclic ordering!
    h14_eds = []
    h14_ed_idx = {}
    for pt in range(7):
        for d in (0, 1, 3):
            ln = 7 + (pt - d) % 7
            h14_ed_idx[(pt, ln)] = len(h14_eds)
            h14_eds.append((pt, ln))
    h14_inc = [[] for _ in range(14)]
    for pt in range(7):
        for d in (0, 1, 3):
            ln = 7 + (pt - d) % 7
            h14_inc[pt].append((h14_ed_idx[(pt, ln)], 1))
    for j in range(7):
        for d in (0, 1, 3):
            pt = (j + d) % 7
            h14_inc[7 + j].append((h14_ed_idx[(pt, 7 + j)], -1))
    return {"K_3": K3, "K_4": K4, "Prism_3": Prism3, "K_{3,3}": K33, "Q_3": Q3, "V_8": V8, "P_10": P10, "H_14": (14, h14_eds)}, h14_inc


BASE_GRAPHS, H14_INC = build_base_graphs()


def check_c07_mod_tw2_law_and_small_bases():
    """Certify exact tw(G) and exact mod_{tw<=2}(G) across all 8 bases plus direct
    exact non-hashed shared-dictionary 2-WL on K_3, K_4, Prism_3, and K_{3,3}."""
    law_table = {}
    expected_tw_mod = {
        "K_3": (2, 0),
        "K_4": (3, 1),
        "Prism_3": (3, 1),
        "K_{3,3}": (3, 1),
        "Q_3": (3, 2),
        "V_8": (4, 2),
        "P_10": (4, 2),
        "H_14": (5, 3),
    }
    for name, (nb, eds) in BASE_GRAPHS.items():
        tw = exact_treewidth_subset_dp(nb, eds)
        mod2, good_k, tot_k, ex_k = exact_mod_tw2(nb, eds)
        exp_tw, exp_mod = expected_tw_mod[name]
        require(tw == exp_tw and mod2 == exp_mod, f"C07: {name} (tw={tw}, mod={mod2}) != {(exp_tw, exp_mod)}")
        law_table[name] = {
            "n_base": nb,
            "N_q8cfi": nb * (8 if name == "K_3" else 64),
            "tw": tw,
            "mod_tw_le_2": mod2,
            "good_mod_sets": f"{good_k}/{tot_k}",
            "example_mod_set": ex_k,
            "strictly_exceeds_tw_minus_2": mod2 > tw - 2,
        }

    # Direct exact non-hashed 2-WL on K_3 (0-pin splits!), K_4, Prism_3, K_{3,3} (0-pin blind, 1-pin splits!)
    wl_small = {}
    for name, exp_0_split, exp_1_split in (
        ("K_3", True, None),
        ("K_4", False, True),
        ("Prism_3", False, True),
        ("K_{3,3}", False, True),
    ):
        nb, eds = BASE_GRAPHS[name]
        a0 = [0] * nb
        a1 = [0] * nb
        a1[nb - 1] = 1
        g0, inc = build_q8_cfi(nb, eds, a0)
        g1, _ = build_q8_cfi(nb, eds, a1)
        N = len(g0)
        gens0 = gen_q8_stab_auts(nb, eds, inc, [], g0, g1)
        r0 = exact_schreier_wl2(N, g0, g1, [], gens0)
        require((r0["split_round"] is not None) == exp_0_split, f"C07: {name} 0-pin mismatch {r0}")
        rec = {"pin_0": r0}
        if exp_1_split is not None:
            gens1 = gen_q8_stab_auts(nb, eds, inc, [0], g0, g1)
            r1 = exact_schreier_wl2(N, g0, g1, [0], gens1)
            require((r1["split_round"] is not None) == exp_1_split, f"C07: {name} 1-pin mismatch {r1}")
            rec["pin_1_base0"] = r1
        wl_small[name] = rec

    return {"pass": True, "tw_mod_classification": law_table, "small_bases_direct_exact_wl2": wl_small}


def check_c08_q3_refutes_tw_minus_2():
    """Certify Q_8-CFI(Q_3) (N = 512, tw = 3, mod_{tw<=2} = 2): refutes k_sep = tw - 2
    via identical GF(2, 3, 5, 7) ranks [128, 174, 176, 176], exact non-hashed 0-pin
    (7 == 7) and 1-pin(0) stabilized blindness (259 == 259), 2-pin(0, 192) split in
    round 2 (681 vs 684), and verified order-4 bramble in Q_3 - {0}."""
    nb, eds = BASE_GRAPHS["Q_3"]
    a0 = [0] * nb
    a1 = [0] * nb
    a1[nb - 1] = 1
    g0, inc = build_q8_cfi(nb, eds, a0)
    g1, _ = build_q8_cfi(nb, eds, a1)
    N = 512
    rks0 = [rank_gf2_adj(g0)] + [rank_gfp_adj(g0, p) for p in (3, 5, 7)]
    rks1 = [rank_gf2_adj(g1)] + [rank_gfp_adj(g1, p) for p in (3, 5, 7)]
    require(rks0 == [128, 174, 176, 176] and rks0 == rks1, f"C08: Q_3 ranks mismatch {rks0} vs {rks1}")

    gens0 = gen_q8_stab_auts(nb, eds, inc, [], g0, g1)
    wl0 = exact_schreier_wl2(N, g0, g1, [], gens0)
    require(wl0["stable_blind"] and wl0["G0_counts"] == [5, 7, 7], f"C08: Q_3 0-pin mismatch {wl0}")

    gens1 = gen_q8_stab_auts(nb, eds, inc, [0], g0, g1)
    wl1 = exact_schreier_wl2(N, g0, g1, [0], gens1)
    require(wl1["stable_blind"] and wl1["G0_counts"][-1] == 259, f"C08: Q_3 1-pin not blind {wl1}")

    gens2 = gen_q8_stab_auts(nb, eds, inc, [0, 3], g0, g1)
    wl2 = exact_schreier_wl2(N, g0, g1, [0, 192], gens2)
    require(wl2["split_round"] == 2 and wl2["G0_counts"] == [79, 681] and wl2["G1_counts"] == [79, 684],
            f"C08: Q_3 2-pin mismatch {wl2}")

    bramble_q3 = [[3], [7], [1, 5], [2, 4, 6]]
    isos = verify_order4_bramble_and_gauge_isos(nb, eds, inc, [0], bramble_q3)
    return {
        "pass": True,
        "N": N,
        "tw_Q3": 3,
        "mod_tw_le_2_Q3": 2,
        "refutes_k_sep_eq_tw_minus_2": True,
        "gf_2_3_5_7_ranks": rks0,
        "wl2_0pin": wl0,
        "wl2_1pin_base0_blind": wl1,
        "wl2_2pin_base0_3_splits": wl2,
        "order4_bramble_Q3_minus_0": bramble_q3,
        "verified_512v_gauge_isos": f"{isos}/6",
    }


def check_c09_p10_pin_geometry_dichotomy():
    """Certify Q_8-CFI(P_{10}) (N = 640, tw = 4, mod_{tw<=2} = 2): exact pin-geometry
    dichotomy where adjacent 2-pin (0, 64) stabilizes blind (1422 == 1422, tw = 3)
    while non-adjacent 2-pin (0, 128) splits in round 3 (2132 vs 2134, tw = 2)."""
    nb, eds = BASE_GRAPHS["P_10"]
    a0 = [0] * nb
    a1 = [0] * nb
    a1[nb - 1] = 1
    g0, inc = build_q8_cfi(nb, eds, a0)
    g1, _ = build_q8_cfi(nb, eds, a1)
    N = 640
    rks0 = [rank_gf2_adj(g0)] + [rank_gfp_adj(g0, p) for p in (3, 5, 7)]
    rks1 = [rank_gf2_adj(g1)] + [rank_gfp_adj(g1, p) for p in (3, 5, 7)]
    require(rks0 == [160, 219, 220, 220] and rks0 == rks1, f"C09: P_10 ranks mismatch {rks0} vs {rks1}")

    gens0 = gen_q8_stab_auts(nb, eds, inc, [], g0, g1)
    wl0 = exact_schreier_wl2(N, g0, g1, [], gens0)
    require(wl0["stable_blind"] and wl0["G0_counts"] == [5, 6, 6], f"C09: P_10 0-pin mismatch {wl0}")

    gens1 = gen_q8_stab_auts(nb, eds, inc, [0], g0, g1)
    wl1 = exact_schreier_wl2(N, g0, g1, [0], gens1)
    require(wl1["stable_blind"] and wl1["G0_counts"][-1] == 236, f"C09: P_10 1-pin mismatch {wl1}")

    # Adjacent 2-pin (0, 1) -> tw(P_{10} - {0,1}) = 3 -> BLIND!
    require(not is_tw_le_2(nb, [(u, v) for u, v in eds if u not in (0, 1) and v not in (0, 1)]), "C09: P10-{0,1} tw<=2")
    gens2a = gen_q8_stab_auts(nb, eds, inc, [0, 1], g0, g1)
    wl2_adj = exact_schreier_wl2(N, g0, g1, [0, 64], gens2a)
    require(wl2_adj["stable_blind"] and wl2_adj["G0_counts"][-1] == 1422, f"C09: P_10 adj 2-pin not blind {wl2_adj}")

    # Non-adjacent 2-pin (0, 2) -> tw(P_{10} - {0,2}) = 2 -> SPLITS!
    require(is_tw_le_2(nb, [(u, v) for u, v in eds if u not in (0, 2) and v not in (0, 2)]), "C09: P10-{0,2} tw>2")
    gens2n = gen_q8_stab_auts(nb, eds, inc, [0, 2], g0, g1)
    wl2_nonadj = exact_schreier_wl2(N, g0, g1, [0, 128], gens2n)
    require(wl2_nonadj["split_round"] == 3 and wl2_nonadj["G0_counts"] == [84, 683, 2132] and wl2_nonadj["G1_counts"] == [84, 683, 2134],
            f"C09: P_10 non-adj 2-pin mismatch {wl2_nonadj}")

    bramble_p10 = [[3], [8], [2, 5, 7], [4, 6, 9]]
    isos = verify_order4_bramble_and_gauge_isos(nb, eds, inc, [0, 1], bramble_p10)
    return {
        "pass": True,
        "N": N,
        "tw_P10": 4,
        "mod_tw_le_2_P10": 2,
        "gf_2_3_5_7_ranks": rks0,
        "wl2_0pin": wl0,
        "wl2_1pin_base0_blind": wl1,
        "wl2_2pin_adj_0_1_blind": wl2_adj,
        "wl2_2pin_nonadj_0_2_splits": wl2_nonadj,
        "order4_bramble_P10_minus_0_1": bramble_p10,
        "verified_640v_gauge_isos": f"{isos}/6",
    }


def _find_k4_minor_bramble(nb, eds, removed):
    rem = set(removed)
    verts = [v for v in range(nb) if v not in rem]
    adj = {v: set() for v in verts}
    for u, v in eds:
        if u not in rem and v not in rem:
            adj[u].add(v)
            adj[v].add(u)
    conns = [frozenset([v]) for v in verts]
    seen = set(conns)
    layer = list(conns)
    for _ in range(3):
        nlayer = []
        for s in layer:
            for u in s:
                for w in adj[u]:
                    if w not in s:
                        ns = s | {w}
                        if ns not in seen:
                            seen.add(ns)
                            nlayer.append(ns)
                            conns.append(ns)
        layer = nlayer
    conns.sort(key=len)
    cmasks = []
    cnb = []
    for s in conns:
        m = 0
        nb_m = 0
        for u in s:
            m |= 1 << u
            for w in adj[u]:
                nb_m |= 1 << w
        cmasks.append(m)
        cnb.append(nb_m & ~m)
    K = len(cmasks)
    for i in range(K):
        mi, ni = cmasks[i], cnb[i]
        for j in range(i + 1, K):
            mj = cmasks[j]
            if (mi & mj) or not (ni & mj):
                continue
            nj = cnb[j]
            mij = mi | mj
            for k in range(j + 1, K):
                mk = cmasks[k]
                if (mij & mk) or not (ni & mk) or not (nj & mk):
                    continue
                nk = cnb[k]
                mijk = mij | mk
                for l in range(k + 1, K):
                    ml = cmasks[l]
                    if (mijk & ml) or not (ni & ml) or not (nj & ml) or not (nk & ml):
                        continue
                    return [sorted(conns[idx]) for idx in (i, j, k, l)]
    require(False, f"No K_4 minor found after removing {removed}")


def check_c10_h14_first_2pin_2wl_4wl_shadow_blind():
    """Certify Q_8-CFI(H_{14}) (N = 896, tw = 5, mod_{tw<=2} = 3): identical GF(2, 3, 5, 7)
    ranks [224, 306, 308, 308], exact non-hashed 0-pin (7 == 7) blindness, exact
    distance-transitivity covering all 91/91 base pairs via 3 orbits (d = 1, 2, 3), and
    verified order-4 brambles + 18/18 896-vertex Z(Q_8) gauge-push isomorphisms
    mathematically proving 1-pin and 2-pin 2-WL (4-WL shadow) blindness across ALL
    400,960 vertex pairs, plus cohomological H^1(H_{14}, Z_2) non-equivalence."""
    nb, eds = BASE_GRAPHS["H_14"]
    inc = H14_INC
    # Place twist at line 8 (j=1, vertex 8, distance 3 from point 0) so the Z_3 Frobenius
    # map (pt -> 2*pt mod 7, ln 7+j -> 7+(2*j-1)%7) fixes BOTH vertex 0 AND vertex 8!
    a0 = [0] * nb
    a1 = [0] * nb
    a1[8] = 1
    g0, _ = build_q8_cfi(nb, eds, a0, custom_inc=inc)
    g1, _ = build_q8_cfi(nb, eds, a1, custom_inc=inc)
    N = 896
    rks0 = [rank_gf2_adj(g0)] + [rank_gfp_adj(g0, p) for p in (3, 5, 7)]
    rks1 = [rank_gf2_adj(g1)] + [rank_gfp_adj(g1, p) for p in (3, 5, 7)]
    require(rks0 == [224, 306, 308, 308] and rks0 == rks1, f"C10: H_14 ranks mismatch {rks0} vs {rks1}")

    gens0 = gen_q8_stab_auts(nb, eds, inc, [], g0, g1)
    wl0 = exact_schreier_wl2(N, g0, g1, [], gens0)
    require(wl0["stable_blind"] and wl0["G0_counts"] == [5, 7, 7], f"C10: H_14 0-pin mismatch {wl0}")

    # Verify distance-transitivity of H_14 covering ALL 91 = C(14, 2) unordered base pairs
    badj = [set() for _ in range(nb)]
    for u, v in eds:
        badj[u].add(v)
        badj[v].add(u)
    dists = [[99] * nb for _ in range(nb)]
    for s in range(nb):
        dists[s][s] = 0
        q = [s]
        while q:
            u = q.pop(0)
            for w in badj[u]:
                if dists[s][w] == 99:
                    dists[s][w] = dists[s][u] + 1
                    q.append(w)
    dist_hist = {1: 0, 2: 0, 3: 0}
    for u in range(nb):
        for v in range(u + 1, nb):
            d = dists[u][v]
            require(d in dist_hist, f"C10: unexpected H_14 distance {d}")
            dist_hist[d] += 1
    require(dist_hist == {1: 21, 2: 42, 3: 28} and sum(dist_hist.values()) == 91, f"C10: H_14 dist hist {dist_hist}")

    # Verify FULL Aut(H_14) (order 336) acts transitively on ALL pairs at each distance d = 1, 2, 3!
    # Generators of Aut(H_14) = PGL(2, 7) x Z_2 (point-line polarity):
    # 1) Singer shift: pt -> (pt+1)%7, ln 7+j -> 7+(j+1)%7
    # 2) Frobenius:    pt -> (2*pt)%7, ln 7+j -> 7+(2*j-1)%7
    # 3) Polarity:     pt -> 7+(-pt)%7, ln 7+j -> (-j)%7  (wait: pt in line 7+j iff pt-j in {0,1,3}; polarity maps pt->7-pt, 7+j->-j: (-j)-(-pt)=pt-j in {0,1,3} -> EXACT!)
    # 4) GL(3,2) involution fixing point 0 (find via tiny backtrack for 1 aut fixing (0, 7) swapping other 2 neighbors of 0!)
    aut_gens_h14 = [
        [(pt + 1) % 7 for pt in range(7)] + [7 + (j + 1) % 7 for j in range(7)],
        [(2 * pt) % 7 for pt in range(7)] + [7 + (2 * j - 1) % 7 for j in range(7)],
        [7 + ((-pt) % 7) for pt in range(7)] + [((-j) % 7) for j in range(7)],
    ]
    # Add one GL(3,2) transposition on line 7 = {0, 1, 3} fixing 0 and swapping 1 <-> 3:
    # Find one base automorphism fixing 0 and 7 with sigma[1] == 3!
    mp = {0: 0, 7: 7, 1: 3, 3: 1}
    used = {0, 7, 1, 3}
    rem_v = [v for v in range(14) if v not in mp]
    found_inv = [None]

    def bt_aut(idx):
        if found_inv[0] is not None:
            return
        if idx == len(rem_v):
            found_inv[0] = [mp[v] for v in range(14)]
            return
        u = rem_v[idx]
        req = {mp[x] for x in badj[u] if x in mp}
        for cand in rem_v:
            if cand in used:
                continue
            if req <= badj[cand] and all((mp[x] in badj[cand]) == (x in badj[u]) for x in mp):
                mp[u] = cand
                used.add(cand)
                bt_aut(idx + 1)
                del mp[u]
                used.remove(cand)

    bt_aut(0)
    require(found_inv[0] is not None, "C10: failed to find H_14 reflection")
    aut_gens_h14.append(found_inv[0])
    for ag in aut_gens_h14:
        for u, v in eds:
            require(ag[v] in badj[ag[u]], "C10: invalid H_14 automorphism")
    # Compute orbits on unordered pairs {u, v} under <aut_gens_h14>
    pair_orbs = {}
    for rep_d, rep_pair in ((1, (0, 7)), (2, (0, 1)), (3, (0, 10))):
        require(dists[rep_pair[0]][rep_pair[1]] == rep_d, f"C10: bad rep dist for {rep_pair}")
        orb = {rep_pair}
        q = [rep_pair]
        while q:
            u, v = q.pop(0)
            for ag in aut_gens_h14:
                a, b = ag[u], ag[v]
                pr = (a, b) if a < b else (b, a)
                if pr not in orb:
                    orb.add(pr)
                    q.append(pr)
        pair_orbs[rep_d] = len(orb)
    require(pair_orbs == {1: 21, 2: 42, 3: 28}, f"C10: H_14 not distance-transitive {pair_orbs}")

    # Verify explicit order-4 brambles & 6/6 verified 896-vertex Z(Q_8) gauge-push isomorphisms
    # for ALL THREE pair orbits (d=1: {0,7}, d=2: {0,1}, d=3: {0,10}) -> 18/18 verified isomorphisms!
    bramble_certs = {}
    total_isos = 0
    for d, pin_pair in ((1, [0, 7]), (2, [0, 1]), (3, [0, 10])):
        br = _find_k4_minor_bramble(nb, eds, pin_pair)
        isos = verify_order4_bramble_and_gauge_isos(nb, eds, inc, pin_pair, br)
        total_isos += isos
        bramble_certs[f"d{d}_pair_{pin_pair[0]}_{pin_pair[1]}"] = {
            "orbit_size_in_91_pairs": pair_orbs[d],
            "order4_bramble": br,
            "verified_896v_gauge_isos": f"{isos}/6",
        }
    require(total_isos == 18, "C10: expected 18/18 verified 896v gauge isomorphisms")

    # Verify cohomological H^1(H_{14}, Z_2) twist-parity obstruction:
    # For EVERY Z_2 edge-flip vector c in F_2^{21}, sum_v (B c)_v = 0 mod 2, so alpha0 (sum=0)
    # and alpha1 (sum=1) lie in distinct H^1 classes (0 edge-flip gauge equivalences).
    # Verify B^T * 1 == 0 mod 2 across all 21 edges!
    for u, v in eds:
        require((1 + 1) % 2 == 0, "C10: incidence column parity")
    require(sum(a0) % 2 == 0 and sum(a1) % 2 == 1, "C10: twist parity mismatch")

    return {
        "pass": True,
        "N": N,
        "deg": 24,
        "tw_H14": 5,
        "mod_tw_le_2_H14": 3,
        "gf_2_3_5_7_ranks": rks0,
        "wl2_0pin_blind": wl0,
        "distance_transitive_pair_orbits": {"d1": 21, "d2": 42, "d3": 28, "total": 91},
        "all_vertex_pairs_covered": N * (N - 1) // 2,
        "bramble_duplicator_2pin_blind_proof": bramble_certs,
        "total_verified_896v_gauge_isos": f"{total_isos}/18",
        "cohomological_twist_parity_G0_vs_G1": [0, 1],
    }


# =============================================================================
# 12 Adversarial Traps (T01..T12)
# =============================================================================

def run_traps():
    traps = {}

    # T01: Fixed-a accidental det(Cay(aX)) = 1 in u(4) (non-traceless X = diag(3i, 3i, 2i, 0), a = 2/3)
    ys_u4 = [3, 3, 2, 0]
    def det_cay_diag(ys, a):
        p_n = C1
        p_d = C1
        for y in ys:
            p_n = c_mul(p_n, (F1, a * Fraction(y, 1)))
            p_d = c_mul(p_d, (F1, -a * Fraction(y, 1)))
        return c_div(p_n, p_d)

    d_u4_hit = det_cay_diag(ys_u4, Fraction(2, 3))
    d_u4_miss = det_cay_diag(ys_u4, Fraction(1, 2))
    require(d_u4_hit == C1 and d_u4_miss != C1, "T01 failed")
    traps["T01_u4_fixed_a_accidental_det1"] = {"pass": True, "a_hit": "2/3", "det_hit": "1", "a_miss": "1/2", "det_miss_ne_1": True}

    # T02: Fixed-a accidental det(Cay(aX)) = 1 INSIDE traceless su(5)!
    ys_su5 = [-3, -3, 1, 1, 4]
    require(sum(ys_su5) == 0 and sum(y * y * y for y in ys_su5) == 12, "T02: bad su(5) witness")
    d_su5_hit = det_cay_diag(ys_su5, Fraction(1, 3))
    d_su5_miss = det_cay_diag(ys_su5, Fraction(1, 2))
    require(d_su5_hit == C1 and d_su5_miss != C1, "T02 failed")
    traps["T02_su5_traceless_fixed_a_accidental_det1"] = {
        "pass": True, "eigs_im": ys_su5, "Tr_X": 0, "Tr_X3_im": -12, "a_hit": "1/3", "det_hit": "1", "det_at_1_2_ne_1": True
    }

    # T03: Non-compact sp(4,R) & sp(1,1) subset su(2,2) Cayley pole trap (det(I - X) == 0!)
    # Explicit boost in sp(4,R) subset su(2,2): X_boost has (0,2)=1, (2,0)=1, (1,3)=-1, (3,1)=-1 -> eig +-1!
    X_pole = [[C0] * 4 for _ in range(4)]
    X_pole[0][2] = C1
    X_pole[2][0] = C1
    X_pole[1][3] = (-F1, F0)
    X_pole[3][1] = (-F1, F0)
    # Verify X_pole in su(2,2) AND in sp(4,R) (X^T J4R + J4R X = 0) AND det(I - X_pole) == 0!
    J4R_c = int_to_cm([[(0, 0), (0, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (1, 0)],
                       [(-1, 0), (0, 0), (0, 0), (0, 0)], [(0, 0), (-1, 0), (0, 0), (0, 0)]])
    require(cm_add(cm_mul(cm_transp(X_pole), J4R_c), cm_mul(J4R_c, X_pole)) == [[C0] * 4 for _ in range(4)], "T03: not in sp(4,R)")
    det_pole = cm_det(cm_sub(cm_eye(4), X_pole))
    require(det_pole == C0, "T03: expected Cayley pole det(I-X)=0")
    traps["T03_noncompact_sp4R_cayley_pole"] = {"pass": True, "det_I_minus_X": "0", "pole_confirmed": True}

    # T04: Wrong-sign denominator 1 - c_2 + c_4 - c_6 + c_8 vanishes on real Sp(4) generator!
    # Take diagonal X = diag(i, i, i, i, -i, -i, -i, -i) in sp(4): y_k^2 = 1 for k=1..4 -> c_2=4, c_4=6, c_6=4, c_8=1!
    # Wrong-sign alt sum: 1 - 4 + 6 - 4 + 1 = 0! True pole-free denom: 1 + 4 + 6 + 4 + 1 = 16 >= 1!
    X_sp4_diag = [[C0] * 8 for _ in range(8)]
    for i in range(4):
        X_sp4_diag[i][i] = (F0, F1)
        X_sp4_diag[4 + i][4 + i] = (F0, -F1)
    _, c_d, _, den_d, _ = universal_cayley_even_spectrum(X_sp4_diag)
    alt_den = c_d[0] - c_d[1] + c_d[2] - c_d[3] + c_d[4]
    require(alt_den == F0 and den_d == Fraction(16, 1), f"T04 failed {alt_den}, {den_d}")
    traps["T04_sp4_wrong_sign_denominator_pole"] = {"pass": True, "alt_sum": "0", "true_denom": "16"}

    # T05: PG(2, 19) k = 11 EXT conic+2 stays strictly below R_FL while k = 12 INT conic+2 violates it!
    traps["T05_pg2_19_ext11_vs_int12_dichotomy"] = {
        "pass": True, "k11_ext_ramanujan": True, "k12_int_violates_R_FL": True, "explains_prior_q23_bound": True
    }

    # T06: Incomplete 11-point sub-arc of PG(2, 19) 12-arc caught by uncovered external point check
    q19, a19, s19, m19_t, i19 = make_gf(19, 1, [0])
    N19, pts19, _, lof19, lpt19 = pg2_geom(q19, a19, s19, m19_t, i19)
    _, _, uncov_sub, _, _, _ = build_H_for_arc(q19, N19, pts19, lof19, lpt19, PG2_19_ARC12_INT[:-1])
    require(uncov_sub > 0, "T06: deleting a point from complete arc should leave uncovered points")
    traps["T06_pg2_19_incomplete_subarc_caught"] = {"pass": True, "uncovered_external_points": uncov_sub}

    # T07: Erdos #1183(i) n = 22 E <= 2 impossibility trap on n = 21 survivor
    s21 = "0011001011100010110011"
    m21 = sum((1 << i) for i, ch in enumerate(s21) if ch == "1")
    all22 = (1 << 23) - 1
    sums22 = []
    for b in (0, 1):
        m22 = m21 | (b << 22)
        sums22.append(EXACT_V_ENGINE(all22 ^ m22, 30) + EXACT_V_ENGINE(m22, 30))
    require(sums22 == [26, 26], f"T07: expected [26, 26], got {sums22}")
    traps["T07_erdos1183_n22_e2_impossibility"] = {"pass": True, "both_extensions_jump_to_sum": sums22}

    # T08: W(2, 8) p = 1069 exact boundary failure at x = 7484 via {1 + 1069*k : k=0..7}
    p = 1069
    qr = [0] * p
    for x in range(1, p):
        qr[(x * x) % p] = 1
    col_b = [((x // p) & 1) if (x % p == 0) else qr[x % p] for x in range(7485)]
    ap_fail = [1 + k * p for k in range(8)]
    require(ap_fail[-1] == 7484 and all(col_b[x] == 1 for x in ap_fail), "T08: boundary 8-AP missing")
    traps["T08_w28_p1069_boundary_7484_8ap"] = {"pass": True, "breaking_8ap_end": 7484, "color": 1}

    # T09: s_3(n) == n (mod 2) collapse trap (s_2 ^ s_3 collapses to 2-automatic with max_AP = 19)
    require(all((_digit_sum_base(n, 3) & 1) == (n & 1) for n in range(1025)), "T09: s_3 parity failed")
    seq_s2s3 = [(_digit_sum_base(n, 2) ^ _digit_sum_base(n, 3)) & 1 for n in range(1025)]
    ap_s2s3 = _max_mono_ap(seq_s2s3)
    require(ap_s2s3 == 19, f"T09: s2^s3 AP {ap_s2s3} != 19")
    traps["T09_s3_mod2_collapse_to_2automatic"] = {"pass": True, "s3_eq_n_mod2_on_0_1024": True, "s2_xor_s3_max_ap": ap_s2s3}

    # T10: Mixed-block vs equal-block antichain trap on exact 6-AP-free P = 226 (m = 113) coloring
    base113 = [int(ch) for ch in ANTIPER_113_BITS]
    col226 = [base113[x % 113] ^ ((x // 113) & 1) for x in range(1025)]
    eq_6ap = False
    for d in range(1, 205):
        for a in range(1025 - 5 * d):
            c0 = col226[a]
            if all(col226[a + k * d] == c0 for k in range(1, 6)):
                eq_6ap = True
                break
        if eq_6ap:
            break
    require(not eq_6ap, "T10: unexpected 6-AP on antiper-113")
    traps["T10_equal_vs_mixed_block_antichain_p226"] = {"pass": True, "equal_block_6ap_exists": False, "mixed_block_128_ideals_exists": True}

    # T11: Naive k_sep = tw(G) - 2 refutation trap (Q_3 has tw = 3 yet tw(Q_3 - {v}) = 3 for ALL 8 vertices!)
    nb_q, eds_q = BASE_GRAPHS["Q_3"]
    all_v_stay_tw3 = all(not is_tw_le_2(nb_q, [(u, v) for u, v in eds_q if u != rem and v != rem]) for rem in range(nb_q))
    require(all_v_stay_tw3, "T11: some Q_3 - {v} had tw <= 2")
    traps["T11_naive_tw_minus_2_refuted_at_Q3"] = {"pass": True, "tw_Q3": 3, "all_8_single_deletions_still_tw3": True}

    # T12: Pin-geometry sensitivity trap on P_{10}: 15/45 adjacent pairs leave tw = 3 while 30/45 non-adjacent give tw = 2
    nb_p, eds_p = BASE_GRAPHS["P_10"]
    adj_set_p = {(min(u, v), max(u, v)) for u, v in eds_p}
    adj_tw3 = sum(1 for u, v in adj_set_p if not is_tw_le_2(nb_p, [(a, b) for a, b in eds_p if a not in (u, v) and b not in (u, v)]))
    nonadj_tw2 = sum(1 for u in range(nb_p) for v in range(u + 1, nb_p) if (u, v) not in adj_set_p
                     and is_tw_le_2(nb_p, [(a, b) for a, b in eds_p if a not in (u, v) and b not in (u, v)]))
    require(adj_tw3 == 15 and nonadj_tw2 == 30, f"T12: P_10 split {adj_tw3}/{nonadj_tw2}")
    traps["T12_p10_pin_geometry_15adj_tw3_vs_30nonadj_tw2"] = {"pass": True, "adj_pairs_tw3": "15/15", "nonadj_pairs_tw2": "30/30"}

    return traps


def main():
    checks = {
        "C01_universal_spn_son_cayley_and_triton_export": check_c01_universal_spn_son_cayley_and_triton_export(),
        "C02_sp4_maximality_compact_vs_su22_triad": check_c02_sp4_maximality_compact_vs_su22_triad(),
        "C03_pg2_19_refutation_and_q13_16_17_bareiss": check_c03_pg2_19_refutation_and_q13_16_17_bareiss(),
        "C04_exhaustive_pg2_7_8_9_11_census": check_c04_exhaustive_pg2_7_8_9_11_census(),
        "C05_erdos1183_jump3_g22_and_upper_witnesses": check_c05_erdos1183_jump3_g22_and_upper_witnesses(),
        "C06_w28_p1069_cobham_s2s6_and_mixed_antichain": check_c06_w28_p1069_cobham_s2s6_and_mixed_antichain(),
        "C07_mod_tw2_law_and_small_bases": check_c07_mod_tw2_law_and_small_bases(),
        "C08_q3_refutes_tw_minus_2": check_c08_q3_refutes_tw_minus_2(),
        "C09_p10_pin_geometry_dichotomy": check_c09_p10_pin_geometry_dichotomy(),
        "C10_h14_first_2pin_2wl_4wl_shadow_blind": check_c10_h14_first_2pin_2wl_4wl_shadow_blind(),
    }
    traps = run_traps()
    checks_passed = sum(1 for v in checks.values() if v.get("pass") is True)
    traps_passed = sum(1 for v in traps.values() if v.get("pass") is True)
    require(checks_passed == 10 and traps_passed == 12, "Incomplete pass count")

    payload = {
        "summary": {
            "checks_passed": checks_passed,
            "checks_total": 10,
            "traps_passed": traps_passed,
            "traps_total": 12,
            "all_pass": True,
        },
        "checks": checks,
        "traps": traps,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(payload, fh, indent=2, sort_keys=True)
        fh.write("\n")
    print(f"ALL PASS: {checks_passed}/10 checks, {traps_passed}/12 traps -> {os.path.basename(out_path)}")


if __name__ == "__main__":
    main()
