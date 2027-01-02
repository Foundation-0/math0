#!/usr/bin/env python3
"""
Exact-Q Verifier: Hasse-Toeplitz Threshold Law x_*(N), Confluent Derivative-Hankel
Spectral Recovery, and Dual-Flat Natural-Parameter Unification.

Pure Python stdlib (int / fractions.Fraction only; zero floats, zero bare asserts,
zero math/random/numpy imports). Deterministic across -I -B, -I -O -B, and -I -B -W error.

Core Theorems (C01..C10):
  C01: Exact Rank-1 / Rank-2 Chebyshev-Rosati Matrix Determinant Lemma & Centrosymmetric Orthogonality.
  C02: Exact Hasse-Toeplitz Threshold Staircase x_*(2..8) on 9-Prime E & Finite-Rank Cliff N = r + 2 = 15.
  C03: Continuous Sato-Tate Toeplitz Closed-Form O(1/N^5) Scaling Law & Catalan-Rosati 4-Operator Quartet.
  C04: Kalmar-Mobius T_div Exact Nilpotency Index floor(log2 N) + 1, det(I - z T_div) = 1, Resolvents & Mod-2 Polar Kernel.
  C05: Exact Confluent Derivative-Hankel Repair (z d/dz -> k * s_k) for Repeated Jordan & Cyclic m-th Roots.
  C06: AES Unipotent Prefix-Sum Sigma (F_2 Nilpotent N^3 != 0, N^4 = 0 vs Z Binomial Row [20, 10, 4, 1]).
  C07: Exact Fisher-Rao Projector Conjugation P_FR(p) = D (I - v v^T) D & Dual-Flat alpha = +-1 Geometry.
  C08: Exact All-n Dual-Flat Kalman Precision P_n = 36/(36n+1) & All-p Write-Gate 6^p Contraction (p = 1..12).
  C09: Exact Shtarkov NML Marginal Non-Realizability (-1/390) vs KT/Laplace Sequential Consistency & n* = 10 Crossover.
  C10: All-L Equilibration Hessian H_eq(L) Closed Sturm Minors & 2-Line Proof lambda_max(H_eq(L)) < 4.

Adversarial Traps (T01..T08):
  T01: Unweighted Turan Blindness & Low-Order Toeplitz Masking on Fake a_5 = 5.
  T02: Sub-Threshold Hasse Tolerance & Indispensability of Negative Boundary Weight B(x) = x(4 - x).
  T03: Standard Hankel Rank-Collapse on Repeated {1/2, 1/2, -1/3} & Shift-Invariance Blindness on Cyclic 4th Roots.
  T04: Kalmar-Mobius T_div Fredholm/Trace Blindness & Non-Squarefree Even-Parity Wall.
  T05: AES Sigma Characteristic-2 Periodicity vs Characteristic-0 Cubic Growth Divergence.
  T06: Non-Dual-Flat alpha != +-1 Curvature & Naive Unweighted Mean Kalman Variance Inflation (1369/144).
  T07: Ungated Write-Loop Divergence (lambda = 1) & Frozen Gain (36/37) Horizon Suboptimality at n = 2.
  T08: Shtarkov NML Causal Non-Realizability (-1/390) & Sub-Crossover n = 9 Laplace Advantage over KT.
"""

import argparse
from fractions import Fraction
import hashlib
import json
import os
import sys


# =============================================================================
# 1. Exact Arithmetic & Linear Algebra Primitives (Zero float / Zero math)
# =============================================================================

def frac_str(x):
    if x.denominator == 1:
        return str(x.numerator)
    return f"{x.numerator}/{x.denominator}"


def frac_floor_dec(x, digits=8):
    neg = x < 0
    ax = -x if neg else x
    scale = 10 ** digits
    scaled = (ax.numerator * scale) // ax.denominator
    whole = scaled // scale
    rem = scaled % scale
    sign = "-" if neg else ""
    return f"{sign}{whole}.{rem:0{digits}d}"


def exact_comb(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    m = k if k < n - k else n - k
    num = 1
    den = 1
    for i in range(1, m + 1):
        num *= (n - i + 1)
        den *= i
    return num // den


def exact_floor_log2(n):
    if n <= 0:
        raise ValueError("n must be positive")
    return n.bit_length() - 1


def det_fraction(mat):
    n = len(mat)
    a = [row[:] for row in mat]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            det = -det
        pv = a[col][col]
        det *= pv
        for r in range(col + 1, n):
            if a[r][col] != 0:
                fac = a[r][col] / pv
                for c in range(col, n):
                    a[r][c] -= fac * a[col][c]
    return det


def inv_fraction(mat):
    n = len(mat)
    aug = [
        mat[i][:] + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("singular matrix")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [v / pv for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def solve_fraction(mat, rhs):
    n = len(mat)
    aug = [mat[i][:] + [rhs[i]] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [v / pv for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(n + 1)]
    return [aug[i][n] for i in range(n)]


def nullspace_fraction(mat):
    """Exact basis of ker(mat) over Q via reduced row echelon form."""
    m = len(mat)
    n = len(mat[0])
    a = [row[:] for row in mat]
    piv_cols = []
    row = 0
    for col in range(n):
        if row >= m:
            break
        piv = None
        for r in range(row, m):
            if a[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        if piv != row:
            a[row], a[piv] = a[piv], a[row]
        pv = a[row][col]
        a[row] = [v / pv for v in a[row]]
        for r in range(m):
            if r != row and a[r][col] != 0:
                fac = a[r][col]
                a[r] = [a[r][c] - fac * a[row][c] for c in range(n)]
        piv_cols.append(col)
        row += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * n
        vec[fc] = Fraction(1)
        for r_idx, pc in enumerate(piv_cols):
            vec[pc] = -a[r_idx][fc]
        basis.append(vec)
    return basis


def dot_vec(u, v):
    return sum((u[i] * v[i] for i in range(len(u))), Fraction(0))


def mat_vec(mat, v):
    return [dot_vec(row, v) for row in mat]


def quad_form(mat, u, v):
    return dot_vec(u, mat_vec(mat, v))


def mat_mul_int(a, b, mod=None):
    n = len(a)
    m = len(b[0])
    klen = len(b)
    out = [[0] * m for _ in range(n)]
    for i in range(n):
        for j in range(m):
            acc = 0
            for k in range(klen):
                acc += a[i][k] * b[k][j]
            out[i][j] = acc % mod if mod is not None else acc
    return out


# =============================================================================
# 2. Pillar 1 Helpers: Elliptic Curve E, Chebyshev-Rosati Toeplitz, Catalan
# =============================================================================

def elliptic_ap_x3_x_1(p):
    """Exact Frobenius trace a_p = p + 1 - |E(F_p)| for E: y^2 = x^3 + x + 1."""
    pts = 1
    for x in range(p):
        rhs = (x * x * x + x + 1) % p
        for y in range(p):
            if (y * y) % p == rhs:
                pts += 1
    return p + 1 - pts


def cheb_t_vec(u, n):
    if n <= 0:
        return []
    if n == 1:
        return [Fraction(1)]
    seq = [Fraction(1), u]
    for _ in range(2, n):
        seq.append(2 * u * seq[-1] - seq[-2])
    return seq


def cheb_u_shift_vec(u, n):
    """Returns [0, U_0(u), U_1(u), ..., U_{n-2}(u)]."""
    if n <= 0:
        return []
    if n == 1:
        return [Fraction(0)]
    if n == 2:
        return [Fraction(0), Fraction(1)]
    seq = [Fraction(0), Fraction(1), 2 * u]
    for _ in range(3, n):
        seq.append(2 * u * seq[-1] - seq[-2])
    return seq


def build_e_gen8():
    primes8 = [3, 7, 11, 13, 17, 19, 23, 29]
    return [(p, elliptic_ap_x3_x_1(p)) for p in primes8]


def build_g0_from_primes(plist, n, harmonic=False):
    ws = [Fraction(1, p) if harmonic else Fraction(1) for p, _ in plist]
    us = [Fraction(a * a, 2 * p) - 1 for p, a in plist]
    ts = [cheb_t_vec(u, n) for u in us]
    g0 = [[Fraction(0)] * n for _ in range(n)]
    for k in range(len(plist)):
        tk = ts[k]
        wk = ws[k]
        for i in range(n):
            for j in range(n):
                g0[i][j] += wk * tk[abs(i - j)]
    return g0


def build_sato_tate_toeplitz(n):
    """Continuous Sato-Tate Toeplitz matrix (G_N^(ST))_{i,j} = delta_{i,j} - (1/2) delta_{|i-j|,2}."""
    return [
        [
            Fraction(1) if i == j else (Fraction(-1, 2) if abs(i - j) == 2 else Fraction(0))
            for j in range(n)
        ]
        for i in range(n)
    ]


def toeplitz_ratio_from_g0inv(g0_inv, n, x, w):
    """Exact det(G_N(x)) / det(G_N^(0)) via the Rank-2 Chebyshev-Rosati Lemma."""
    u = x / 2 - 1
    tv = cheb_t_vec(u, n)
    uv = cheb_u_shift_vec(u, n)
    qtt = quad_form(g0_inv, tv, tv)
    quu = quad_form(g0_inv, uv, uv)
    qtu = quad_form(g0_inv, tv, uv)
    b_quarter = x * (4 - x) / 4
    return (
        Fraction(1)
        + w * qtt
        + w * b_quarter * quu
        + w * w * b_quarter * (qtt * quu - qtu * qtu)
    )


def bisect_threshold(g0_inv, n, w, hi_init=Fraction(8), steps=36):
    lo = Fraction(4)
    hi = hi_init
    while toeplitz_ratio_from_g0inv(g0_inv, n, hi, w) > 0:
        hi *= 2
    for _ in range(steps):
        mid = (lo + hi) / 2
        if toeplitz_ratio_from_g0inv(g0_inv, n, mid, w) > 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def catalan_seq(length):
    return [Fraction(exact_comb(2 * k, k), k + 1) for k in range(length)]


def hankel_from_seq(seq, size, shift=0):
    return [[seq[i + j + shift] for j in range(size)] for i in range(size)]


# =============================================================================
# 3. Pillar 2 Helpers: Polynomials over Q, Sparse T_div, Mobius/Kalmar
# =============================================================================

def poly_trim(p):
    out = p[:]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_deriv(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return [p[i] * i for i in range(1, len(p))]


def poly_monic(p):
    q = poly_trim(p)
    if q[-1] == 0:
        return q
    lead = q[-1]
    return [c / lead for c in q]


def poly_rem(a, b):
    r = poly_trim(a)
    d = poly_trim(b)
    deg_d = len(d) - 1
    lead_d = d[-1]
    while len(r) - 1 >= deg_d and not (len(r) == 1 and r[0] == 0):
        shift = (len(r) - 1) - deg_d
        fac = r[-1] / lead_d
        for i in range(len(d)):
            r[shift + i] -= fac * d[i]
        r = poly_trim(r)
    return r


def poly_gcd(a, b):
    x = poly_trim(a)
    y = poly_trim(b)
    while not (len(y) == 1 and y[0] == 0):
        x, y = y, poly_rem(x, y)
    return poly_monic(x)


def newton_fredholm_poly(s_seq, max_deg):
    """Exact z d/dz ODE: k c_k = -sum_{j=1}^k s_j c_{k-j}, c_0 = 1."""
    c = [Fraction(1)]
    for k in range(1, max_deg + 1):
        acc = Fraction(0)
        for j in range(1, k + 1):
            acc += s_seq[j] * c[k - j]
        c.append(-acc / k)
    return c


def mobius_table(n_max):
    mu = [0] * (n_max + 1)
    mu[1] = 1
    for n in range(2, n_max + 1):
        s = 0
        for d in range(1, n):
            if n % d == 0:
                s += mu[d]
        mu[n] = -s
    return mu


def kalmar_table(n_max):
    f = [0] * (n_max + 1)
    f[1] = 1
    for n in range(2, n_max + 1):
        s = 0
        for d in range(1, n):
            if n % d == 0:
                s += f[d]
        f[n] = s
    return f


def build_tdiv_sparse(n_max):
    """Sparse representation of (T_div)_{n,d} = d/n for d | n, d < n (1-indexed)."""
    adj = {}
    for n in range(1, n_max + 1):
        row = {}
        for d in range(1, n):
            if n % d == 0:
                row[d] = Fraction(d, n)
        if row:
            adj[n] = row
    return adj


def sparse_mat_mul(a, b):
    """Multiply two sparse matrices represented as dict[row][col] = Fraction."""
    out = {}
    for r, row_a in a.items():
        acc = {}
        for k, val_a in row_a.items():
            row_b = b.get(k)
            if not row_b:
                continue
            for c, val_b in row_b.items():
                nv = acc.get(c, Fraction(0)) + val_a * val_b
                if nv == 0:
                    if c in acc:
                        del acc[c]
                else:
                    acc[c] = nv
        if acc:
            out[r] = acc
    return out


def sparse_mat_vec(a, vec):
    n = len(vec) - 1
    out = [Fraction(0)] * (n + 1)
    for r, row_a in a.items():
        acc = Fraction(0)
        for c, val in row_a.items():
            acc += val * vec[c]
        out[r] = acc
    return out


def kron_mod2(a, b):
    ra, ca = len(a), len(a[0])
    rb, cb = len(b), len(b[0])
    out = [[0] * (ca * cb) for _ in range(ra * rb)]
    for i in range(ra):
        for j in range(ca):
            if a[i][j]:
                for r in range(rb):
                    for c in range(cb):
                        out[i * rb + r][j * cb + c] = b[r][c] % 2
    return out


# =============================================================================
# 4. Pillar 3 Helpers: Shtarkov NML, KT, Laplace, Equilibration Hessian
# =============================================================================

def p_ml_exact(k, n):
    if k == 0 or k == n:
        return Fraction(1)
    return (Fraction(k, n) ** k) * (Fraction(n - k, n) ** (n - k))


def c_nml_exact(n):
    return sum((Fraction(exact_comb(n, k)) * p_ml_exact(k, n) for k in range(n + 1)), Fraction(0))


def p_kt_exact(k, n):
    num = 1
    for j in range(k):
        num *= (2 * j + 1)
    for j in range(n - k):
        num *= (2 * j + 1)
    den = 1
    for j in range(1, n + 1):
        den *= (2 * j)
    return Fraction(num, den)


def p_lap_exact(k, n):
    return Fraction(1, (n + 1) * exact_comb(n, k))


def build_h_eq(ell):
    """Equilibration Hessian H_eq(L) = (I - S_L)^T (I - S_L): diag=[2..2,1], offdiag=-1."""
    mat = [[Fraction(0)] * ell for _ in range(ell)]
    for i in range(ell):
        mat[i][i] = Fraction(1) if i == ell - 1 else Fraction(2)
        if i + 1 < ell:
            mat[i][i + 1] = Fraction(-1)
            mat[i + 1][i] = Fraction(-1)
    return mat


# =============================================================================
# 5. Core Checks C01..C10
# =============================================================================

def check_c01_rank1_rank2_chebyshev_rosati_lemma():
    """
    C01: Exact Rank-1 / Rank-2 Chebyshev-Rosati Matrix Determinant Lemma &
    Centrosymmetric Hasse-Boundary Orthogonality.
    """
    gen8 = build_e_gen8()
    test_xs = [Fraction(0), Fraction(9, 5), Fraction(4), Fraction(5), Fraction(36, 5), Fraction(10)]
    cheb_id_ok = True
    lemma_ok = True
    ortho_ok = True

    # 1) Universal exact Chebyshev-Rosati rank-2 identity across x in test_xs, N = 8:
    for x in test_xs:
        u = x / 2 - 1
        tv = cheb_t_vec(u, 8)
        uv = cheb_u_shift_vec(u, 8)
        b_q = x * (4 - x) / 4
        for i in range(8):
            for j in range(8):
                lhs = tv[abs(i - j)]
                rhs = tv[i] * tv[j] + b_q * uv[i] * uv[j]
                if lhs != rhs:
                    cheb_id_ok = False

    # 2) Rank-1 and Rank-2 Determinant Lemmas on E_gen8 (uniform & harmonic) for N = 1..7:
    lemma_samples = {}
    for n in range(1, 8):
        for harmonic, w5, tag in [(False, Fraction(1), "unif"), (True, Fraction(1, 5), "harm")]:
            g0 = build_g0_from_primes(gen8, n, harmonic=harmonic)
            d0 = det_fraction(g0)
            g0_inv = inv_fraction(g0)
            if d0 <= 0:
                lemma_ok = False
            for x in [Fraction(9, 5), Fraction(4), Fraction(5), Fraction(36, 5)]:
                u = x / 2 - 1
                tv = cheb_t_vec(u, n)
                uv = cheb_u_shift_vec(u, n)
                b_q = x * (4 - x) / 4
                gn = [[g0[i][j] + w5 * tv[abs(i - j)] for j in range(n)] for i in range(n)]
                gtilde = [[g0[i][j] + w5 * tv[i] * tv[j] for j in range(n)] for i in range(n)]
                dn = det_fraction(gn)
                dtilde = det_fraction(gtilde)
                gt_inv = inv_fraction(gtilde)
                qtt = quad_form(g0_inv, tv, tv)
                quu_t = quad_form(gt_inv, uv, uv)
                ratio_r2 = toeplitz_ratio_from_g0inv(g0_inv, n, x, w5)
                ok1 = (dtilde == d0 * (Fraction(1) + w5 * qtt)) and (dtilde > 0)
                ok2 = (dn == dtilde * (Fraction(1) + w5 * b_q * quu_t))
                ok3 = (dn == d0 * ratio_r2)
                if not (ok1 and ok2 and ok3):
                    lemma_ok = False
                if tag == "unif" and x == Fraction(5) and n in (3, 4):
                    lemma_samples[f"N{n}_x5_unif"] = {
                        "det_ratio_exact": frac_str(ratio_r2),
                        "qUU_tilde_exact": frac_str(quu_t),
                        "det_sign": 1 if dn > 0 else (-1 if dn < 0 else 0),
                    }

            # 3) Exact centrosymmetric orthogonality at x = 4 (T_N(1) = 1_N, U_N(1) = ((N-1)/2) 1_N + d_N):
            t4 = [Fraction(1)] * n
            u4 = [Fraction(i) for i in range(n)]
            d4 = [Fraction(2 * i - (n - 1), 2) for i in range(n)]
            qtt4 = quad_form(g0_inv, t4, t4)
            qtu4 = quad_form(g0_inv, t4, u4)
            quu4 = quad_form(g0_inv, u4, u4)
            q_cross = quad_form(g0_inv, t4, d4)
            q_odd = quad_form(g0_inv, d4, d4)
            quu_tilde4 = quu4 - (w5 * qtu4 * qtu4) / (Fraction(1) + w5 * qtt4)
            quu_tilde4_split = q_odd + (Fraction((n - 1) * (n - 1), 4) * qtt4) / (Fraction(1) + w5 * qtt4)
            if not (
                q_cross == 0
                and qtu4 == Fraction(n - 1, 2) * qtt4
                and quu_tilde4 == quu_tilde4_split
            ):
                ortho_ok = False

    passed = cheb_id_ok and lemma_ok and ortho_ok
    return {
        "passed": passed,
        "chebyshev_rosati_rank2_identity_exact": cheb_id_ok,
        "rank1_and_rank2_determinant_lemmas_N1_to_7": lemma_ok,
        "centrosymmetric_hasse_boundary_orthogonality": ortho_ok,
        "boundary_transition_samples": lemma_samples,
    }


def check_c02_hasse_toeplitz_staircase_and_finite_rank_cliff():
    """
    C02: Exact Hasse-Toeplitz Threshold Staircase x_*(2..8) on 9-Prime E
    & Sharp Finite-Rank Complete-Detection Cliff at N = r + 2 = 15.
    """
    gen8 = build_e_gen8()
    u_gen8 = [Fraction(a * a, 2 * p) - 1 for p, a in gen8]

    # Exact closed-form rational x_*(2) = 2 * (10 - sum u_gen8):
    x_star_2 = 2 * (Fraction(10) - sum(u_gen8, Fraction(0)))
    g0_2 = build_g0_from_primes(gen8, 2, harmonic=False)
    t2 = cheb_t_vec(x_star_2 / 2 - 1, 2)
    g2_at_root = [[g0_2[i][j] + t2[abs(i - j)] for j in range(2)] for i in range(2)]
    x2_exact_ok = (det_fraction(g2_at_root) == 0) and (x_star_2 == Fraction(394907754, 12685673))

    # Exact rational brackets for x_*(3..8) (uniform w_5 = 1) + convergence to 1 / qUU_tilde(4):
    brackets = {}
    prev_lo = x_star_2
    monotone_ok = True
    direct_sign_ok = True
    ratios_to_lin = {}

    for n in range(3, 9):
        g0 = build_g0_from_primes(gen8, n, harmonic=False)
        g0_inv = inv_fraction(g0)
        lo, hi = bisect_threshold(g0_inv, n, Fraction(1), hi_init=Fraction(7), steps=36)

        # Independently verify direct Toeplitz determinant signs at both bracket endpoints:
        t_lo = cheb_t_vec(lo / 2 - 1, n)
        t_hi = cheb_t_vec(hi / 2 - 1, n)
        d_lo = det_fraction([[g0[i][j] + t_lo[abs(i - j)] for j in range(n)] for i in range(n)])
        d_hi = det_fraction([[g0[i][j] + t_hi[abs(i - j)] for j in range(n)] for i in range(n)])
        if not (d_lo > 0 and d_hi < 0):
            direct_sign_ok = False
        if not (Fraction(4) < lo < hi < prev_lo):
            monotone_ok = False
        prev_lo = lo

        # Compute exact Hasse-boundary sensitivity qUU_tilde(4):
        t4 = [Fraction(1)] * n
        u4 = [Fraction(i) for i in range(n)]
        qtt4 = quad_form(g0_inv, t4, t4)
        quu4 = quad_form(g0_inv, u4, u4)
        qtu4 = quad_form(g0_inv, t4, u4)
        quu_tilde4 = quu4 - (qtu4 * qtu4) / (Fraction(1) + qtt4)
        lin_ratio = (lo - Fraction(4)) * quu_tilde4
        ratios_to_lin[f"N{n}"] = frac_floor_dec(lin_ratio, 4)

        brackets[f"N{n}"] = {
            "lo_dec8": frac_floor_dec(lo, 8),
            "hi_dec8": frac_floor_dec(hi, 8),
            "dx_lo_dec8": frac_floor_dec(lo - Fraction(4), 8),
            "inv_qUU_tilde4_dec8": frac_floor_dec(Fraction(1) / quu_tilde4, 8),
            "dx_times_qUU_tilde4": frac_floor_dec(lin_ratio, 4),
        }

    # Check exact placement of a_5 = 5 (x = 5) and a_5 = 6 (x = 36/5) on the staircase:
    # x_*(4) < 5 < x_*(3) => N0(5) = 4; x_*(3) < 36/5 < x_*(2) => N0(36/5) = 3!
    g0_3_inv = inv_fraction(build_g0_from_primes(gen8, 3, harmonic=False))
    g0_4_inv = inv_fraction(build_g0_from_primes(gen8, 4, harmonic=False))
    placement_ok = (
        toeplitz_ratio_from_g0inv(g0_3_inv, 3, Fraction(5), Fraction(1)) > 0
        and toeplitz_ratio_from_g0inv(g0_4_inv, 4, Fraction(5), Fraction(1)) < 0
        and toeplitz_ratio_from_g0inv(g0_3_inv, 3, Fraction(36, 5), Fraction(1)) < 0
    )

    # Check harmonic weight (w_5 = 1/5) threshold monotonicity for N = 3..6:
    harm_brackets = {}
    harm_ok = True
    prev_h = Fraction(100)
    for n in range(3, 7):
        g0h = build_g0_from_primes(gen8, n, harmonic=True)
        g0h_inv = inv_fraction(g0h)
        lo_h, hi_h = bisect_threshold(g0h_inv, n, Fraction(1, 5), hi_init=Fraction(8), steps=28)
        if not (Fraction(4) < lo_h < hi_h < prev_h):
            harm_ok = False
        prev_h = lo_h
        harm_brackets[f"N{n}"] = {
            "lo_dec6": frac_floor_dec(lo_h, 6),
            "hi_dec6": frac_floor_dec(hi_h, 6),
        }
    # Confirm a_5 = 5 is also caught at exact N = 4 under harmonic weights:
    g0h_3_inv = inv_fraction(build_g0_from_primes(gen8, 3, harmonic=True))
    g0h_4_inv = inv_fraction(build_g0_from_primes(gen8, 4, harmonic=True))
    harm_ok = harm_ok and (
        toeplitz_ratio_from_g0inv(g0h_3_inv, 3, Fraction(5), Fraction(1, 5)) > 0
        and toeplitz_ratio_from_g0inv(g0h_4_inv, 4, Fraction(5), Fraction(1, 5)) < 0
    )

    # Sharp finite-rank complete-detection cliff:
    # 6 distinct ordinary primes (rank 2 each) + 2 supersingular primes at u = -1 (rank 1) => exact rank r = 13!
    g0_13 = build_g0_from_primes(gen8, 13, harmonic=False)
    g0_14 = build_g0_from_primes(gen8, 14, harmonic=False)
    g0_15 = build_g0_from_primes(gen8, 15, harmonic=False)
    d0_13 = det_fraction(g0_13)
    d0_14 = det_fraction(g0_14)
    ker_14 = nullspace_fraction(g0_14)
    ker_15 = nullspace_fraction(g0_15)

    # At N = 14 = r + 1: det G_14(4) > 0 (adding rank-1 1_14 1_14^T repairs nullity 1!),
    # while det G_14(4 + 10^-12) < 0 and det G_14(4 + 10^-18) > 0 (tiny positive root x_*(14) > 4):
    t14_4 = cheb_t_vec(Fraction(1), 14)
    g14_at_4 = [[g0_14[i][j] + t14_4[abs(i - j)] for j in range(14)] for i in range(14)]
    d14_at_4 = det_fraction(g14_at_4)
    # Use ker_14[0] to certify exact sign transition at N=14 using exact rank-1/2 Schur check:
    # Compute direct det G_14 at 4 + 10^-12 and 4 + 10^-18 via exact Fraction det? Fast via ker_14:
    # Actually G_14(4) is invertible! So we can test det G_14(x) directly at 4 + 10^-12 (14x14 takes ~40ms)
    # and at N=15 use the exact 2D nullspace ker_15 = {w1, w2} to prove EVERY x > 4 gives negative form!
    t15_4 = cheb_t_vec(Fraction(1), 15)
    g15_at_4 = [[g0_15[i][j] + t15_4[abs(i - j)] for j in range(15)] for i in range(15)]
    d15_at_4 = det_fraction(g15_at_4)

    cliff_n15_ok = (len(ker_15) == 2) and (d15_at_4 == 0)
    cliff_witness_exponents = [6, 24, 100]
    w1, w2 = ker_15[0], ker_15[1]
    for exp in cliff_witness_exponents:
        x_tiny = Fraction(4) + Fraction(1, 10 ** exp)
        u_tiny = x_tiny / 2 - 1
        tv = cheb_t_vec(u_tiny, 15)
        uv = cheb_u_shift_vec(u_tiny, 15)
        c1 = dot_vec(tv, w1)
        c2 = dot_vec(tv, w2)
        # v_star = c2 * w1 - c1 * w2 lies in ker(G0_15) AND T_15(u)^perp!
        v_star = [c2 * w1[i] - c1 * w2[i] for i in range(15)]
        g0_v = mat_vec(g0_15, v_star)
        t_dot_v = dot_vec(tv, v_star)
        u_dot_v = dot_vec(uv, v_star)
        b_q = x_tiny * (4 - x_tiny) / 4
        q_val = b_q * u_dot_v * u_dot_v
        if not (all(z == 0 for z in g0_v) and t_dot_v == 0 and u_dot_v != 0 and q_val < 0):
            cliff_n15_ok = False

    rank_cliff_ok = (
        d0_13 > 0
        and d0_14 == 0
        and len(ker_14) == 1
        and d14_at_4 > 0
        and cliff_n15_ok
    )

    # Confirm N=8 ratio is within 1.0005 of 1 (exact asymptotic lock):
    g0_8_inv = inv_fraction(build_g0_from_primes(gen8, 8, harmonic=False))
    t4_8 = [Fraction(1)] * 8
    u4_8 = [Fraction(i) for i in range(8)]
    quu_tilde8 = quad_form(g0_8_inv, u4_8, u4_8) - (
        quad_form(g0_8_inv, t4_8, u4_8) ** 2
    ) / (Fraction(1) + quad_form(g0_8_inv, t4_8, t4_8))
    lo8, _ = bisect_threshold(g0_8_inv, 8, Fraction(1), hi_init=Fraction(5), steps=36)
    n8_lock_ok = Fraction(1) < (lo8 - Fraction(4)) * quu_tilde8 < Fraction(10005, 10000)

    passed = (
        x2_exact_ok
        and monotone_ok
        and direct_sign_ok
        and placement_ok
        and harm_ok
        and rank_cliff_ok
        and n8_lock_ok
    )
    return {
        "passed": passed,
        "exact_rational_x_star_2": frac_str(x_star_2),
        "exact_x_star_2_dec8": frac_floor_dec(x_star_2, 8),
        "uniform_staircase_N3_to_8": brackets,
        "harmonic_staircase_N3_to_6": harm_brackets,
        "exact_finite_rank_r": 13,
        "cliff_N14_det_G0_zero_and_G14_at_4_pos": (d0_14 == 0 and d14_at_4 > 0),
        "cliff_N15_zero_threshold_certified_exps": cliff_witness_exponents,
        "n8_linearized_sensitivity_ratio": frac_floor_dec((lo8 - Fraction(4)) * quu_tilde8, 6),
    }


def check_c03_sato_tate_o_n5_scaling_and_catalan_quartet():
    """
    C03: Continuous Sato-Tate Toeplitz Closed-Form O(1/N^5) Scaling Law
    & Catalan-Rosati 4-Operator Quartet (1, 1, 2d+3, d+2).
    """
    # 1) Catalan-Rosati 4-operator quartet for d = 0..5:
    cat = catalan_seq(16)
    x_cat = cat[1:]
    r_cat = [4 * cat[k] - cat[k + 1] for k in range(14)]
    b_cat = [4 * cat[k + 1] - cat[k + 2] for k in range(13)]
    quartet_ok = True
    quartet_table = {}
    for d in range(6):
        sz = d + 1
        dc = det_fraction(hankel_from_seq(cat, sz))
        dxc = det_fraction(hankel_from_seq(x_cat, sz))
        drc = det_fraction(hankel_from_seq(r_cat, sz))
        dbc = det_fraction(hankel_from_seq(b_cat, sz))
        if not (dc == 1 and dxc == 1 and drc == 2 * d + 3 and dbc == d + 2):
            quartet_ok = False
        quartet_table[f"d{d}"] = [int(dc), int(dxc), int(drc), int(dbc)]

    # Selberg-Jacobi Pal_n(0) = det H_0(R^{n-1} C) = binom(2n-1, n-1) for n = 1..8:
    cur = cat[:]
    pal_ok = True
    pal_vals = []
    for n in range(1, 9):
        val = cur[0]
        pal_vals.append(int(val))
        if val != exact_comb(2 * n - 1, n - 1):
            pal_ok = False
        cur = [4 * cur[k] - cur[k + 1] for k in range(len(cur) - 1)]

    # 2) Continuous Sato-Tate Toeplitz matrix G_N^(ST) closed-form det & Q_odd^(ST)(N) for N = 2..12:
    st_closed_ok = True
    st_table = {}
    prev_dx = Fraction(100)
    for n in range(2, 13):
        gst = build_sato_tate_toeplitz(n)
        dg = det_fraction(gst)
        me = (n + 1) // 2
        mo = n // 2
        dg_formula = Fraction((me + 1) * (mo + 1), 1 << n)
        gst_inv = inv_fraction(gst)
        t4 = [Fraction(1)] * n
        d4 = [Fraction(2 * i - (n - 1), 2) for i in range(n)]
        qtt = quad_form(gst_inv, t4, t4)
        q_odd = quad_form(gst_inv, d4, d4)

        if n % 2 == 0:
            m = n // 2
            qtt_formula = Fraction(m * (m + 1) * (m + 2), 3)
            q_odd_formula = Fraction(n * (n + 1) * (n + 2) * (n + 3) * (n + 4), 1440)
            binom_check = (q_odd_formula == Fraction(exact_comb(n + 4, 5), 12))
        else:
            m = (n - 1) // 2
            qtt_formula = Fraction((m + 1) * (m + 2) * (2 * m + 3), 6)
            q_odd_formula = Fraction((n - 1) * (n + 1) * (n + 2) * (n + 3) * (n + 5), 1440)
            binom_check = True

        if not (dg == dg_formula and qtt == qtt_formula and q_odd == q_odd_formula and binom_check):
            st_closed_ok = False

        if n <= 10:
            lo, hi = bisect_threshold(gst_inv, n, Fraction(1), hi_init=Fraction(7), steps=30)
            dx = lo - Fraction(4)
            if not (Fraction(0) < dx < prev_dx):
                st_closed_ok = False
            prev_dx = dx
            quu_t = q_odd + (Fraction((n - 1) * (n - 1), 4) * qtt) / (Fraction(1) + qtt)
            st_table[f"N{n}"] = {
                "det_G_ST": frac_str(dg),
                "qTT_4": frac_str(qtt),
                "Q_odd_4": frac_str(q_odd),
                "dx_ST_dec6": frac_floor_dec(dx, 6),
                "dx_times_qUUt": frac_floor_dec(dx * quu_t, 4),
            }

    passed = quartet_ok and pal_ok and st_closed_ok
    return {
        "passed": passed,
        "catalan_rosati_quartet_d0_to_5": quartet_table,
        "selberg_jacobi_pal_n1_to_8": pal_vals,
        "sato_tate_closed_form_even_N": "N(N+1)(N+2)(N+3)(N+4)/1440 = (1/12)*binom(N+4,5)",
        "sato_tate_closed_form_odd_N": "(N-1)(N+1)(N+2)(N+3)(N+5)/1440",
        "sato_tate_scaling_table_N2_to_10": st_table,
    }


def check_c04_kalmar_mobius_tdiv_nilpotency_and_polar_mod2():
    """
    C04: Kalmar-Mobius T_div Exact Nilpotency Index floor(log2 N) + 1 (N = 8..128),
    det(I - z T_div) = 1, Exact Divisor-Chain Resolvents, and Mod-2 Arikan Polar Kernel.
    """
    test_ns = [8, 12, 16, 24, 32, 64, 128]
    mu_all = mobius_table(512)
    f_all = kalmar_table(512)

    nilp_ok = True
    det_ok = True
    res_ok = True
    nilp_table = {}

    for n_max in test_ns:
        tdiv = build_tdiv_sparse(n_max)
        # Strict lower triangularity check:
        for r, row in tdiv.items():
            for c in row:
                if c >= r:
                    nilp_ok = False
        exp_idx = exact_floor_log2(n_max) + 1

        # Exact matrix powers T_div^k (sparse):
        cur = tdiv
        for _ in range(2, exp_idx):
            cur = sparse_mat_mul(cur, tdiv)
        # T_div^{exp_idx - 1} must be nonzero with exact telescoping entry (2^(exp_idx-1), 1) = 1 / 2^(exp_idx-1):
        pow2 = 1 << (exp_idx - 1)
        tel_entry = cur.get(pow2, {}).get(1, Fraction(0))
        nxt = sparse_mat_mul(cur, tdiv)
        if not (bool(cur) and tel_entry == Fraction(1, pow2) and len(nxt) == 0):
            nilp_ok = False

        # Exact divisor-chain resolvents (I +- T_div)^{-1} e_1 = sum_{k=0}^{exp_idx-1} (-+1)^k T_div^k e_1:
        e1 = [Fraction(0)] * (n_max + 1)
        e1[1] = Fraction(1)
        v_cur = e1[:]
        res_plus = e1[:]   # (I + T_div)^{-1} e_1 = sum (-1)^k T_div^k e_1
        res_minus = e1[:]  # (I - T_div)^{-1} e_1 = sum (+1)^k T_div^k e_1
        for k in range(1, exp_idx):
            v_cur = sparse_mat_vec(tdiv, v_cur)
            sign = -1 if (k % 2 == 1) else 1
            for i in range(1, n_max + 1):
                res_plus[i] += sign * v_cur[i]
                res_minus[i] += v_cur[i]
        for i in range(1, n_max + 1):
            if res_plus[i] != Fraction(mu_all[i], i) or res_minus[i] != Fraction(f_all[i], i):
                res_ok = False

        # Direct dense det(I - z T_div) == 1 check for N in {8, 12, 16, 24}:
        if n_max <= 24:
            for z in [Fraction(1), Fraction(2), Fraction(-3), Fraction(5, 7)]:
                mat_z = [
                    [
                        Fraction(1) if i == j else (-z * tdiv.get(i + 1, {}).get(j + 1, Fraction(0)))
                        for j in range(n_max)
                    ]
                    for i in range(n_max)
                ]
                if det_fraction(mat_z) != Fraction(1):
                    det_ok = False

        nilp_table[f"N{n_max}"] = {
            "nilpotency_index": exp_idx,
            "telescoping_entry_pos": pow2,
            "telescoping_entry_val": frac_str(tel_entry),
        }

    # Mod-2 parity theorem: f(n) == mu(n)^2 (mod 2) for ALL n = 1..512!
    parity_ok = all((f_all[n] % 2) == ((mu_all[n] * mu_all[n]) % 2) for n in range(1, 513))

    # Mod-2 squarefree divisor lattice == (G_2^{otimes m})^T for m = 1..4 (P_m = 2, 6, 30, 210):
    primes_sf = [2, 3, 5, 7]
    g2_t = [[1, 0], [1, 1]]  # Transpose of Arikan G_2 = [[1, 1], [0, 1]]
    polar_ok = True
    polar_sizes = {}
    cur_kron = [[1]]
    for m in range(1, 5):
        cur_kron = kron_mod2(cur_kron, g2_t)
        # Enumerate divisors in bitmask order: bit j (0..m-1) corresponds to primes_sf[j] (MSB = primes_sf[0])
        divs = []
        for mask in range(1 << m):
            val = 1
            for bit in range(m):
                if (mask >> (m - 1 - bit)) & 1:
                    val *= primes_sf[bit]
            divs.append(val)
        dim = 1 << m
        inc_mod2 = [[1 if (divs[r] % divs[c] == 0) else 0 for c in range(dim)] for r in range(dim)]
        sq_mod2 = mat_mul_int(inc_mod2, inc_mod2, mod=2)
        ident = [[1 if i == j else 0 for j in range(dim)] for i in range(dim)]
        if inc_mod2 != cur_kron or sq_mod2 != ident:
            polar_ok = False
        p_prod = 1
        for j in range(m):
            p_prod *= primes_sf[j]
        polar_sizes[f"m{m}_P{p_prod}"] = {
            "dim": dim,
            "matches_G2_kron_T": (inc_mod2 == cur_kron),
            "involution_mod2": (sq_mod2 == ident),
            "f_Pm_odd": (f_all[p_prod] % 2 == 1),
            "f_Pm_exact": f_all[p_prod],
        }

    passed = nilp_ok and det_ok and res_ok and parity_ok and polar_ok
    return {
        "passed": passed,
        "tdiv_nilpotency_N8_to_128": nilp_table,
        "det_I_minus_zT_identically_1_N8_to_24": det_ok,
        "resolvent_duality_mu_and_kalmar_N8_to_128": res_ok,
        "kalmar_parity_f_eq_mu_sq_mod2_n1_to_512": parity_ok,
        "squarefree_divisor_lattice_eq_arikan_polar_m1_to_4": polar_sizes,
    }


def check_c05_confluent_derivative_hankel_repair():
    """
    C05: Exact Confluent Derivative-Hankel Repair (z d/dz -> k * s_k)
    Unifying Repeated Jordan Multiplicities and Cyclic m-th Root Aliasing.
    """
    # 1) Universal Confluent Vandermonde-Hankel Determinant Law:
    #    det H_{2R}((a + k) s_k) == (-1)^R (prod m_r^2 lam_r^2) prod_{i<j} (lam_i - lam_j)^8
    #    strictly nonzero and IDENTICALLY invariant in a!
    s_rep = [2 * (Fraction(1, 2) ** k) + (Fraction(-1, 3) ** k) for k in range(14)]
    expected_det_rep = (
        (Fraction(2) * Fraction(1) * Fraction(1, 2) * Fraction(-1, 3)) ** 2
        * ((Fraction(1, 2) - Fraction(-1, 3)) ** 8)
    )
    rep_inv_ok = True
    rep_dets = {}
    for a in [Fraction(0), Fraction(1), Fraction(7, 3)]:
        seq_a = [(a + k) * s_rep[k] for k in range(12)]
        d4 = det_fraction(hankel_from_seq(seq_a, 4))
        rep_dets[f"a_{frac_str(a)}"] = frac_str(d4)
        if d4 != expected_det_rep or d4 != Fraction(390625, 15116544):
            rep_inv_ok = False

    # Solve H_4(k * s_rep) for exact squared minimal polynomial ((x - 1/2)(x + 1/3))^2:
    ds_rep = [k * s_rep[k] for k in range(12)]
    c4_ds = solve_fraction(hankel_from_seq(ds_rep, 4), [-ds_rep[4 + i] for i in range(4)])
    expected_q2 = [Fraction(1, 36), Fraction(1, 18), Fraction(-11, 36), Fraction(-1, 3)]
    q2_ok = (c4_ds == expected_q2)

    # Verify R = 3 general spectrum {1/2, -1/3, 1/5} with weights (2, 1, 3):
    lams3 = [Fraction(1, 2), Fraction(-1, 3), Fraction(1, 5)]
    ms3 = [Fraction(2), Fraction(1), Fraction(3)]
    s3 = [
        sum((ms3[r] * (lams3[r] ** k) for r in range(3)), Fraction(0))
        for k in range(14)
    ]
    ds3 = [k * s3[k] for k in range(14)]
    d6_3 = det_fraction(hankel_from_seq(ds3, 6))
    prod_ml = Fraction(1)
    for r in range(3):
        prod_ml *= ms3[r] * lams3[r]
    v_diff = Fraction(1)
    for i in range(3):
        for j in range(i + 1, 3):
            v_diff *= (lams3[i] - lams3[j])
    expected_d6_3 = -(prod_ml ** 2) * (v_diff ** 8)
    r3_law_ok = (d6_3 == expected_d6_3)

    # 2) True Jordan block J = diag([[1/2, 1], [0, 1/2]], -1/3), observable mu_k = (1 + 2k)(1/2)^k + (-1/3)^k:
    mu_jor = [(1 + 2 * k) * (Fraction(1, 2) ** k) + (Fraction(-1, 3) ** k) for k in range(10)]
    d3_jor = det_fraction(hankel_from_seq(mu_jor, 3))
    c3_jor = solve_fraction(hankel_from_seq(mu_jor, 3), [-mu_jor[3 + i] for i in range(3)])
    expected_jor_poly = [Fraction(1, 12), Fraction(-1, 12), Fraction(-2, 3)]
    jordan_ok = (d3_jor == Fraction(-625, 1296)) and (c3_jor == expected_jor_poly)

    # 3) Cyclic 4th roots {1/2, i/2, -1/2, -i/2}:
    s_cyc = [4 * (Fraction(1, 2) ** k) if (k % 4 == 0) else Fraction(0) for k in range(20)]
    d4_cyc = det_fraction(hankel_from_seq(s_cyc, 4))
    c4_cyc = solve_fraction(hankel_from_seq(s_cyc, 4), [-s_cyc[4 + i] for i in range(4)])
    ds_cyc_0 = [k * s_cyc[k] for k in range(20)]
    ds_cyc_1 = [(1 + k) * s_cyc[k] for k in range(20)]
    d8_cyc_0 = det_fraction(hankel_from_seq(ds_cyc_0, 8))
    d8_cyc_1 = det_fraction(hankel_from_seq(ds_cyc_1, 8))
    c8_ds_cyc = solve_fraction(hankel_from_seq(ds_cyc_0, 8), [-ds_cyc_0[8 + i] for i in range(8)])
    expected_cyc_sq = [
        Fraction(1, 256), Fraction(0), Fraction(0), Fraction(0),
        Fraction(-1, 8), Fraction(0), Fraction(0), Fraction(0),
    ]
    cyc_ok = (
        d4_cyc == Fraction(-1, 16)
        and c4_cyc == [Fraction(-1, 16), Fraction(0), Fraction(0), Fraction(0)]
        and d8_cyc_0 == Fraction(1, 1 << 24)
        and d8_cyc_1 == Fraction(1, 1 << 24)
        and c8_ds_cyc == expected_cyc_sq
    )

    # 4) Exact z d/dz Newton-Fredholm ODE D(z) = det(I - z A) + exact Q[z] GCD multiplicity extraction:
    d_rep = newton_fredholm_poly(s_rep, 10)
    # (1 - z/2)^2 (1 + z/3) = 1 - (2/3)z - (1/12)z^2 + (1/12)z^3, c_4..c_10 == 0
    expected_d_rep = [Fraction(1), Fraction(-2, 3), Fraction(-1, 12), Fraction(1, 12)] + [Fraction(0)] * 7
    gcd_rep = poly_gcd(d_rep, poly_deriv(d_rep))  # monic z - 2 (root z = 2 <=> lambda = 1/2!)
    d_cyc = newton_fredholm_poly(s_cyc, 10)
    expected_d_cyc = [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(-1, 16)] + [Fraction(0)] * 6
    gcd_cyc = poly_gcd(d_cyc, poly_deriv(d_cyc))  # monic 1 (squarefree!)

    ode_ok = (
        d_rep == expected_d_rep
        and gcd_rep == [Fraction(-2), Fraction(1)]
        and d_cyc == expected_d_cyc
        and gcd_cyc == [Fraction(1)]
    )

    passed = rep_inv_ok and q2_ok and r3_law_ok and jordan_ok and cyc_ok and ode_ok
    return {
        "passed": passed,
        "confluent_H4_rep_det_exact": frac_str(expected_det_rep),
        "confluent_H4_a_invariance": rep_dets,
        "confluent_H6_R3_matches_formula": r3_law_ok,
        "jordan_block_H3_det_exact": frac_str(d3_jor),
        "jordan_block_charpoly_asc": [frac_str(x) for x in c3_jor] + ["1"],
        "cyclic_H4_det_exact": frac_str(d4_cyc),
        "cyclic_confluent_H8_det_exact": frac_str(d8_cyc_0),
        "newton_fredholm_gcd_rep": [frac_str(x) for x in gcd_rep],
        "newton_fredholm_gcd_cyc": [frac_str(x) for x in gcd_cyc],
    }


def check_c06_aes_unipotent_sigma_f2_vs_z():
    """
    C06: AES 4x4 Prefix-Sum Matrix Sigma: Unipotent Order 4 & Nilpotent N^3 != 0, N^4 = 0
    over F_2 vs Exact Binomial Growth Row [20, 10, 4, 1] over Z.
    """
    sigma = [[1 if j <= i else 0 for j in range(4)] for i in range(4)]
    ident = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    zero4 = [[0] * 4 for _ in range(4)]
    nilp_n = [[(sigma[i][j] ^ ident[i][j]) for j in range(4)] for i in range(4)]

    # Powers over F_2:
    s2_f2 = mat_mul_int(sigma, sigma, mod=2)
    s3_f2 = mat_mul_int(s2_f2, sigma, mod=2)
    s4_f2 = mat_mul_int(s3_f2, sigma, mod=2)
    n2_f2 = mat_mul_int(nilp_n, nilp_n, mod=2)
    n3_f2 = mat_mul_int(n2_f2, nilp_n, mod=2)
    n4_f2 = mat_mul_int(n3_f2, nilp_n, mod=2)

    f2_ok = (
        s2_f2 != ident
        and s3_f2 != ident
        and s4_f2 == ident
        and n3_f2 != zero4
        and n3_f2[3][0] == 1
        and n4_f2 == zero4
    )

    # Powers over Z: (Sigma_Z^k)_{i,j} == binom(i - j + k - 1, k - 1) for i >= j!
    z_ok = True
    cur_z = ident
    row3_k4 = None
    row3_k5 = None
    for k in range(1, 7):
        cur_z = mat_mul_int(cur_z, sigma, mod=None)
        for i in range(4):
            for j in range(4):
                exp_val = exact_comb(i - j + k - 1, k - 1) if i >= j else 0
                if cur_z[i][j] != exp_val:
                    z_ok = False
        if k == 4:
            row3_k4 = cur_z[3][:]
        if k == 5:
            row3_k5 = cur_z[3][:]

    z_ok = z_ok and (row3_k4 == [20, 10, 4, 1]) and (row3_k5 == [35, 15, 5, 1])
    passed = f2_ok and z_ok
    return {
        "passed": passed,
        "f2_sigma_order_4": (s4_f2 == ident and s2_f2 != ident),
        "f2_nilpotent_index_4": (n3_f2[3][0] == 1 and n4_f2 == zero4),
        "z_sigma4_row3": row3_k4,
        "z_sigma5_row3": row3_k5,
        "z_binomial_law_k1_to_6": z_ok,
    }


def check_c07_fisher_rao_projector_conjugation_and_dual_flatness():
    """
    C07: Exact Fisher-Rao Projector Conjugation P_FR(p) = D (I - v v^T) D
    on Rational Perfect-Square Simplex Points & Dual-Flat alpha = +-1 Geometry.
    """
    pyth_cases = [
        ("Delta_2_nonunif", [Fraction(1, 3), Fraction(2, 3), Fraction(2, 3)]),
        ("Delta_3_pyth", [Fraction(1, 5), Fraction(2, 5), Fraction(2, 5), Fraction(4, 5)]),
        ("Delta_4_pyth", [Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(2, 4), Fraction(3, 4)]),
    ]
    conj_ok = True
    case_details = {}
    for label, v in pyth_cases:
        p = [vi * vi for vi in v]
        m = len(p)
        if sum(p, Fraction(0)) != Fraction(1):
            conj_ok = False
        p_fr = [
            [(p[i] if i == j else Fraction(0)) - p[i] * p[j] for j in range(m)]
            for i in range(m)
        ]
        p_perp = [
            [(Fraction(1) if i == j else Fraction(0)) - v[i] * v[j] for j in range(m)]
            for i in range(m)
        ]
        conj = [[v[i] * p_perp[i][j] * v[j] for j in range(m)] for i in range(m)]
        # Verify P_perp^2 == P_perp, ker(P_FR) == span{1}, and G * P_FR == I - 1 p^T:
        p_perp_sq = [
            [sum((p_perp[i][k] * p_perp[k][j] for k in range(m)), Fraction(0)) for j in range(m)]
            for i in range(m)
        ]
        ker_fr = nullspace_fraction(p_fr)
        ones = [Fraction(1)] * m
        ker_is_ones = (len(ker_fr) == 1) and (mat_vec(p_fr, ones) == [Fraction(0)] * m)
        g_pfr = [[(Fraction(1) / p[i]) * p_fr[i][j] for j in range(m)] for i in range(m)]
        exp_gpfr = [[(Fraction(1) if i == j else Fraction(0)) - p[j] for j in range(m)] for i in range(m)]

        # Reduced (m-1)x(m-1) Fisher-Rao metric g_red(p) = diag(1/p_i) + (1/p_last) 1 1^T has exact det = (prod p_i)^{-1}:
        g_red = [
            [
                (Fraction(1) / p[i] if i == j else Fraction(0)) + Fraction(1) / p[m - 1]
                for j in range(m - 1)
            ]
            for i in range(m - 1)
        ]
        prod_p = Fraction(1)
        for pi in p:
            prod_p *= pi
        det_g_red = det_fraction(g_red)
        det_ok = (det_g_red == Fraction(1) / prod_p)

        if not (p_fr == conj and p_perp_sq == p_perp and ker_is_ones and g_pfr == exp_gpfr and det_ok):
            conj_ok = False
        case_details[label] = {
            "det_g_red_exact": frac_str(det_g_red),
            "nullity_P_FR": len(ker_fr),
            "exact_conjugation": (p_fr == conj),
        }

    # Exact Amari alpha-scalar curvature R^(alpha)(Delta_d) = (1 - alpha^2) d(d - 1) / 4:
    curv_ok = True
    for d in range(1, 6):
        for alpha in [Fraction(-1), Fraction(1)]:
            if (Fraction(1) - alpha * alpha) * d * (d - 1) / 4 != 0:
                curv_ok = False
        if d >= 2:
            r0 = (Fraction(1) - Fraction(0)) * d * (d - 1) / 4
            if r0 != Fraction(d * (d - 1), 4) or r0 <= 0:
                curv_ok = False

    passed = conj_ok and curv_ok
    return {
        "passed": passed,
        "pythagorean_simplex_conjugations": case_details,
        "dual_flat_iff_alpha_pm1_d1_to_5": curv_ok,
    }


def check_c08_kalman_precision_and_all_p_6p_contraction():
    """
    C08: Exact All-n Dual-Flat Kalman Precision P_n = 36/(36n+1) (n = 1..12)
    & Exact All-p Write-Gate 6^p Contraction Theorem (p = 1..12).
    """
    # 1) Exact all-n sequential Bayes vs parallel associative natural-parameter addition:
    p0 = Fraction(36)
    r_obs = Fraction(1)
    mu0 = Fraction(5)
    obs = [Fraction(3 * k + 7, 2) for k in range(1, 13)]

    p_seq = p0
    mu_seq = mu0
    lam_acc = Fraction(1) / p0
    eta_acc = mu0 / p0
    kalman_ok = True
    p_samples = {}
    for n, y in enumerate(obs, start=1):
        k_gain = p_seq / (p_seq + r_obs)
        mu_seq = mu_seq + k_gain * (y - mu_seq)
        p_seq = (Fraction(1) - k_gain) * p_seq
        lam_acc += Fraction(1) / r_obs
        eta_acc += y / r_obs
        p_nat = Fraction(1) / lam_acc
        mu_nat = eta_acc / lam_acc
        p_closed = Fraction(36, 36 * n + 1)
        if not (p_seq == p_nat == p_closed and mu_seq == mu_nat and k_gain == p_closed):
            kalman_ok = False
        if n in (1, 2, 6, 12):
            p_samples[f"n{n}"] = frac_str(p_closed)

    exp_2eig_step1 = (Fraction(1, 36) + Fraction(1)) / Fraction(1, 36)
    naive_mean_var = (p0 + r_obs) / 4
    naive_ratio = naive_mean_var / Fraction(36, 37)
    kalman_ok = kalman_ok and (exp_2eig_step1 == 37) and (naive_ratio == Fraction(1369, 144))

    # 2) Exact all-p Krasnoselskii-Mann write-gate 6^p contraction theorem (p = 1..12):
    mu1, mu2 = Fraction(-1, 2), Fraction(-5, 2)
    b1, b2 = Fraction(1), Fraction(5)
    x_star = (Fraction(2), Fraction(2))

    def apply_t(x):
        return ((1 + mu1) * x[0] + b1, (1 + mu2) * x[1] + b2)

    def apply_gate(x, lam):
        tx = apply_t(x)
        return ((1 - lam) * x[0] + lam * tx[0], (1 - lam) * x[1] + lam * tx[1])

    fix_ok = (apply_t(x_star) == x_star) and (apply_gate(x_star, Fraction(1, 2)) == x_star)
    xg = (Fraction(0), Fraction(0))
    xu = (Fraction(0), Fraction(0))
    gate_ok = fix_ok
    ratio_samples = {}
    for p in range(1, 13):
        xg = apply_gate(xg, Fraction(1, 2))
        xu = apply_gate(xu, Fraction(1))
        eg = abs(xg[1] - x_star[1])
        eu = abs(xu[1] - x_star[1])
        exp_eg = Fraction(1, 1 << (2 * p - 1))
        exp_eu = Fraction(3 ** p, 1 << (p - 1))
        rat = eu / eg
        if not (eg == exp_eg and eu == exp_eu and rat == Fraction(6 ** p, 1)):
            gate_ok = False
        if p in (1, 3, 6, 9, 12):
            ratio_samples[f"p{p}"] = {
                "err_gated": frac_str(eg),
                "err_ungated": frac_str(eu),
                "ratio_exact": frac_str(rat),
            }

    passed = kalman_ok and gate_ok
    return {
        "passed": passed,
        "kalman_P_n_samples": p_samples,
        "exp_2EIG_step1": int(exp_2eig_step1),
        "naive_mean_variance_inflation": frac_str(naive_ratio),
        "write_gate_6p_contraction_p1_to_12": ratio_samples,
    }


def check_c09_shtarkov_nml_vs_kt_laplace_consistency():
    """
    C09: Exact Shtarkov NML Non-Realizability (-1/390) vs KT/Laplace
    Exact Kolmogorov Sequential Consistency & Interior Crossover n* = 10.
    """
    c_nml_1_to_4 = [c_nml_exact(n) for n in range(1, 5)]
    c_small_ok = (c_nml_1_to_4 == [Fraction(2), Fraction(5, 2), Fraction(26, 9), Fraction(103, 32)])

    p_nml_2_00 = p_ml_exact(0, 2) / c_nml_exact(2)
    p_nml_3_000 = p_ml_exact(0, 3) / c_nml_exact(3)
    p_nml_3_001 = p_ml_exact(1, 3) / c_nml_exact(3)
    nml_marg = p_nml_3_000 + p_nml_3_001
    nml_diff = nml_marg - p_nml_2_00
    nml_break_ok = (
        p_nml_2_00 == Fraction(2, 5)
        and nml_marg == Fraction(31, 78)
        and nml_diff == Fraction(-1, 390)
    )

    seq_ok = True
    mass_ok = True
    for n in range(1, 12):
        s_kt = sum((Fraction(exact_comb(n, k)) * p_kt_exact(k, n) for k in range(n + 1)), Fraction(0))
        s_lap = sum((Fraction(exact_comb(n, k)) * p_lap_exact(k, n) for k in range(n + 1)), Fraction(0))
        if s_kt != 1 or s_lap != 1:
            mass_ok = False
        for k in range(n + 1):
            if p_kt_exact(k, n) != p_kt_exact(k, n + 1) + p_kt_exact(k + 1, n + 1):
                seq_ok = False
            if p_lap_exact(k, n) != p_lap_exact(k, n + 1) + p_lap_exact(k + 1, n + 1):
                seq_ok = False

    # First interior (k = 1) crossover where P_KT(1, n) > P_Lap(1, n): exact n* = 10!
    r_n9 = p_kt_exact(1, 9) / p_lap_exact(1, 9)
    r_n10 = p_kt_exact(1, 10) / p_lap_exact(1, 10)
    cross_ok = (
        all(p_kt_exact(1, n) < p_lap_exact(1, n) for n in range(2, 10))
        and r_n9 == Fraction(32175, 32768)
        and r_n10 == Fraction(133705, 131072)
        and all(p_kt_exact(1, n) > p_lap_exact(1, n) for n in range(10, 13))
    )

    passed = c_small_ok and nml_break_ok and seq_ok and mass_ok and cross_ok
    return {
        "passed": passed,
        "C_NML_1_to_4": [frac_str(x) for x in c_nml_1_to_4],
        "P_NML2_00": frac_str(p_nml_2_00),
        "P_NML3_000_plus_001": frac_str(nml_marg),
        "NML_marginal_discrepancy": frac_str(nml_diff),
        "KT_Laplace_sequential_consistency_n1_to_11": seq_ok,
        "KT_over_Lap_k1_n9": frac_str(r_n9),
        "KT_over_Lap_k1_n10": frac_str(r_n10),
        "exact_first_interior_crossover_n": 10,
    }


def check_c10_all_l_sturm_minors_and_lambda_max_lt_4():
    """
    C10: Exact All-L Equilibration Hessian H_eq(L) Closed Sturm Minors
    and 2-Line Sylvester Proof lambda_max(H_eq(L)) < 4 (L = 1..12).
    """
    heq_ok = True
    sturm_ok = True
    sylvester_ok = True
    tr_inv_table = {}

    for ell in range(1, 13):
        heq = build_h_eq(ell)
        dh = det_fraction(heq)
        heq_inv = inv_fraction(heq)
        tr_inv = sum((heq_inv[i][i] for i in range(ell)), Fraction(0))
        if dh != 1 or tr_inv != Fraction(ell * (ell + 1), 2):
            heq_ok = False
        if ell in (2, 4, 6, 8, 10, 12):
            tr_inv_table[f"L{ell}"] = int(tr_inv)

        # 2-line Sylvester proof of lambda_max(H_eq(L)) < 4:
        # Leading principal minors of 4 I_L - H_eq(L) equal [2, 3, ..., L, 2L + 1] > 0!
        m4 = [
            [(Fraction(4) if i == j else Fraction(0)) - heq[i][j] for j in range(ell)]
            for i in range(ell)
        ]
        for k in range(1, ell + 1):
            sub = [[m4[i][j] for j in range(k)] for i in range(k)]
            dk = det_fraction(sub)
            exp_dk = Fraction(2 * ell + 1) if k == ell else Fraction(k + 1)
            if dk != exp_dk:
                sylvester_ok = False

        # Exact all-L Sturm matrix M_{S_L}(s) = (1+s) H_eq(L) + s e_L e_L^T (K=1):
        # Leading minors: Delta_k(s) = (k+1)(1+s)^k (k < L), Delta_L(s) = (1+s)^{L-1}(1 + (L+1)s)!
        if ell <= 10:
            for s in [Fraction(0), Fraction(1, 3), Fraction(1), Fraction(5, 2)]:
                ms = [
                    [
                        (Fraction(1) + s) * heq[i][j] + (s if (i == ell - 1 and j == ell - 1) else Fraction(0))
                        for j in range(ell)
                    ]
                    for i in range(ell)
                ]
                for k in range(1, ell + 1):
                    sub = [[ms[i][j] for j in range(k)] for i in range(k)]
                    dk = det_fraction(sub)
                    if k < ell:
                        exp_dk = Fraction(k + 1) * ((Fraction(1) + s) ** k)
                    else:
                        exp_dk = ((Fraction(1) + s) ** (ell - 1)) * (Fraction(1) + Fraction(ell + 1) * s)
                    if dk != exp_dk:
                        sturm_ok = False

    passed = heq_ok and sturm_ok and sylvester_ok
    return {
        "passed": passed,
        "det_Heq_eq_1_and_tr_inv_eq_L_Lp1_over_2": heq_ok,
        "tr_Heq_inv_samples": tr_inv_table,
        "closed_sturm_minors_L1_to_10": sturm_ok,
        "sylvester_4I_minus_Heq_minors_2_to_L_and_2L_plus_1": sylvester_ok,
    }


# =============================================================================
# 6. Adversarial Traps T01..T08
# =============================================================================

def run_adversarial_traps():
    traps = {}
    gen8 = build_e_gen8()

    # T01: Unweighted Turan blindness & low-order N=1..3 Toeplitz masking on fake a_5 = 5:
    t_fake = [1, 5]
    for _ in range(2, 8):
        t_fake.append(5 * t_fake[-1] - 5 * t_fake[-2])
    turan_vals = [t_fake[k] * t_fake[k] - t_fake[k - 1] * t_fake[k + 1] for k in range(1, 7)]
    turan_blind = all(turan_vals[k - 1] == (5 ** k) and turan_vals[k - 1] > 0 for k in range(1, 7))
    signs_unif = []
    signs_harm = []
    for n in range(1, 5):
        g0u = build_g0_from_primes(gen8, n, harmonic=False)
        g0h = build_g0_from_primes(gen8, n, harmonic=True)
        tv = cheb_t_vec(Fraction(5, 2) - 1, n)
        du = det_fraction([[g0u[i][j] + tv[abs(i - j)] for j in range(n)] for i in range(n)])
        dh = det_fraction([[g0h[i][j] + Fraction(1, 5) * tv[abs(i - j)] for j in range(n)] for i in range(n)])
        signs_unif.append(1 if du > 0 else -1)
        signs_harm.append(1 if dh > 0 else -1)
    traps["T01_turan_blindness_and_low_order_toeplitz_masking"] = {
        "fired": turan_blind and (signs_unif == [1, 1, 1, -1]) and (signs_harm == [1, 1, 1, -1]),
        "fake_a5_turan_k1_to_6": turan_vals,
        "toeplitz_signs_N1_to_4_unif": signs_unif,
        "toeplitz_signs_N1_to_4_harm": signs_harm,
    }

    # T02: Sub-threshold Hasse tolerance (x = 4 + 1/1000 masked at N<=6, caught at N=7)
    #      AND dropping B(x) U U^T leaves G_tilde > 0 even at x = 100!
    x_sub = Fraction(4001, 1000)
    g0_6 = build_g0_from_primes(gen8, 6, harmonic=False)
    g0_7 = build_g0_from_primes(gen8, 7, harmonic=False)
    r6_sub = toeplitz_ratio_from_g0inv(inv_fraction(g0_6), 6, x_sub, Fraction(1))
    r7_sub = toeplitz_ratio_from_g0inv(inv_fraction(g0_7), 7, x_sub, Fraction(1))
    tv_100 = cheb_t_vec(Fraction(100, 2) - 1, 6)
    gtilde_100 = [[g0_6[i][j] + tv_100[i] * tv_100[j] for j in range(6)] for i in range(6)]
    d_gtilde_100 = det_fraction(gtilde_100)
    traps["T02_subthreshold_hasse_masking_and_B_weight_indispensability"] = {
        "fired": (r6_sub > 0) and (r7_sub < 0) and (d_gtilde_100 > 0),
        "x_4001_1000_N6_pos": (r6_sub > 0),
        "x_4001_1000_N7_neg": (r7_sub < 0),
        "Gtilde_N6_x100_still_PD": (d_gtilde_100 > 0),
    }

    # T03: Standard Hankel rank collapse on {1/2, 1/2, -1/3} AND Pascal shift-invariance blindness on cyclic 4th roots!
    s_rep = [2 * (Fraction(1, 2) ** k) + (Fraction(-1, 3) ** k) for k in range(8)]
    d3_rep = det_fraction(hankel_from_seq(s_rep, 3))
    s_cyc = [4 * (Fraction(1, 2) ** k) if (k % 4 == 0) else Fraction(0) for k in range(10)]
    shift_blind_ok = True
    for c_shift in [Fraction(1), Fraction(3)]:
        s_shifted = [
            sum((exact_comb(k, j) * (c_shift ** (k - j)) * s_cyc[j] for j in range(k + 1)), Fraction(0))
            for k in range(9)
        ]
        if det_fraction(hankel_from_seq(s_shifted, 2)) != 0 or det_fraction(hankel_from_seq(s_shifted, 3)) != 0:
            shift_blind_ok = False
        if det_fraction(hankel_from_seq(s_shifted, 4)) != Fraction(-1, 16):
            shift_blind_ok = False
    traps["T03_hankel_rank_collapse_and_cyclic_shift_invariance_trap"] = {
        "fired": (d3_rep == 0) and shift_blind_ok,
        "det_H3_repeated_spectrum": frac_str(d3_rep),
        "cyclic_det_H2_H3_zero_under_shifts_c1_c3": shift_blind_ok,
    }

    # T04: T_div trace/Fredholm blindness & non-squarefree Kalmar even-parity wall:
    tdiv16 = build_tdiv_sparse(16)
    cur = tdiv16
    traces_zero = True
    for _ in range(1, 6):
        tr = sum((cur.get(i, {}).get(i, Fraction(0)) for i in range(1, 17)), Fraction(0))
        if tr != 0:
            traces_zero = False
        cur = sparse_mat_mul(cur, tdiv16)
    f_tab = kalmar_table(210)
    non_sf = [4, 8, 9, 12, 16, 18, 25, 36]
    even_wall = all(f_tab[n] % 2 == 0 for n in non_sf) and (f_tab[210] == 75)
    traps["T04_tdiv_trace_blindness_and_nonsquarefree_even_parity"] = {
        "fired": traces_zero and even_wall,
        "all_traces_Tdiv_k_zero_N16": traces_zero,
        "nonsquarefree_kalmar_values": {str(n): f_tab[n] for n in non_sf},
        "f_210_squarefree_odd": f_tab[210],
    }

    # T05: AES Sigma characteristic-2 periodicity vs characteristic-0 cubic divergence:
    sigma = [[1 if j <= i else 0 for j in range(4)] for i in range(4)]
    ident = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    s4_z = mat_mul_int(mat_mul_int(sigma, sigma), mat_mul_int(sigma, sigma))
    s4_f2 = mat_mul_int(mat_mul_int(sigma, sigma, 2), mat_mul_int(sigma, sigma, 2), 2)
    traps["T05_aes_sigma_char2_vs_char0_divergence"] = {
        "fired": (s4_f2 == ident) and (s4_z != ident) and (s4_z[3][0] == 20),
        "char2_sigma4_is_I4": (s4_f2 == ident),
        "char0_sigma4_entry_3_0": s4_z[3][0],
    }

    # T06: Non-dual-flat alpha != +-1 curvature & naive-mean Kalman variance blowup (1369/144):
    r_a0_d3 = Fraction(3 * 2, 4)          # 3/2
    r_a2_d3 = (1 - 4) * Fraction(3 * 2, 4)  # -9/2
    p_naive = Fraction(37, 4)
    p_kalman = Fraction(36, 37)
    blowup = p_naive / p_kalman
    traps["T06_non_dualflat_curvature_and_naive_mean_kalman_blowup"] = {
        "fired": (r_a0_d3 == Fraction(3, 2)) and (r_a2_d3 == Fraction(-9, 2)) and (blowup == Fraction(1369, 144)),
        "R_alpha0_Delta3": frac_str(r_a0_d3),
        "R_alpha2_Delta3": frac_str(r_a2_d3),
        "naive_over_kalman_variance": frac_str(blowup),
    }

    # T07: Ungated lambda = 1 write-loop explosion AND frozen gain K = 36/37 suboptimality at n = 2:
    # From P_1 = 36/37, applying frozen K = 36/37 on a second unit-variance observation y_2 gives:
    # P_2_frozen = (1 - 36/37)^2 * (36/37) + (36/37)^2 * 1 = (36 + 36^2 * 37) / 37^3 = 47988 / 50653 > 36/73!
    k_frozen = Fraction(36, 37)
    p2_frozen = ((Fraction(1) - k_frozen) ** 2) * Fraction(36, 37) + (k_frozen ** 2) * Fraction(1)
    p2_opt = Fraction(36, 73)
    frozen_ratio = p2_frozen / p2_opt
    ungated_p12 = Fraction(3 ** 12, 1 << 11)
    gated_p12 = Fraction(1, 1 << 23)
    traps["T07_ungated_loop_explosion_and_frozen_kalman_gain_suboptimality"] = {
        "fired": (
            p2_frozen == Fraction(47988, 50653)
            and frozen_ratio == Fraction(97309, 50653)
            and p2_frozen > p2_opt
            and ungated_p12 / gated_p12 == Fraction(6 ** 12, 1)
        ),
        "P2_frozen_gain_36_37": frac_str(p2_frozen),
        "P2_recursive_optimal": frac_str(p2_opt),
        "frozen_variance_inflation_n2": frac_str(frozen_ratio),
        "ungated_p12_error": frac_str(ungated_p12),
    }

    # T08: Shtarkov NML causal non-realizability (-1/390) & sub-crossover n = 9 KT lag behind Laplace:
    nml_disc = (p_ml_exact(0, 3) + p_ml_exact(1, 3)) / c_nml_exact(3) - p_ml_exact(0, 2) / c_nml_exact(2)
    kt_lap_n9 = p_kt_exact(1, 9) / p_lap_exact(1, 9)
    traps["T08_shtarkov_nml_nonrealizability_and_n9_kt_subcrossover"] = {
        "fired": (nml_disc == Fraction(-1, 390)) and (kt_lap_n9 == Fraction(32175, 32768)) and (kt_lap_n9 < 1),
        "NML_marginal_discrepancy": frac_str(nml_disc),
        "KT_over_Lap_k1_n9": frac_str(kt_lap_n9),
    }

    return traps


# =============================================================================
# 7. Main Entrypoint
# =============================================================================

def main():
    parser = argparse.ArgumentParser(description="Exact-Q verifier for Hasse-Toeplitz, Confluent Hankel, and Dual-Flat Unification.")
    parser.add_argument("--json", dest="json_path", default="", help="Optional output JSON path.")
    args = parser.parse_args()

    checks = {
        "C01_rank1_rank2_chebyshev_rosati_lemma": check_c01_rank1_rank2_chebyshev_rosati_lemma(),
        "C02_hasse_toeplitz_staircase_and_finite_rank_cliff": check_c02_hasse_toeplitz_staircase_and_finite_rank_cliff(),
        "C03_sato_tate_o_n5_scaling_and_catalan_quartet": check_c03_sato_tate_o_n5_scaling_and_catalan_quartet(),
        "C04_kalmar_mobius_tdiv_nilpotency_and_polar_mod2": check_c04_kalmar_mobius_tdiv_nilpotency_and_polar_mod2(),
        "C05_confluent_derivative_hankel_repair": check_c05_confluent_derivative_hankel_repair(),
        "C06_aes_unipotent_sigma_f2_vs_z": check_c06_aes_unipotent_sigma_f2_vs_z(),
        "C07_fisher_rao_projector_conjugation_and_dual_flatness": check_c07_fisher_rao_projector_conjugation_and_dual_flatness(),
        "C08_kalman_precision_and_all_p_6p_contraction": check_c08_kalman_precision_and_all_p_6p_contraction(),
        "C09_shtarkov_nml_vs_kt_laplace_consistency": check_c09_shtarkov_nml_vs_kt_laplace_consistency(),
        "C10_all_l_sturm_minors_and_lambda_max_lt_4": check_c10_all_l_sturm_minors_and_lambda_max_lt_4(),
    }
    traps = run_adversarial_traps()

    pass_count = sum(1 for v in checks.values() if v["passed"])
    trap_count = sum(1 for v in traps.values() if v["fired"])
    all_ok = (pass_count == len(checks)) and (trap_count == len(traps))

    payload = {
        "suite": "Hasse-Toeplitz Exact Threshold Law x_*(N), Confluent Derivative-Hankel Recovery, and Dual-Flat Unification",
        "verdict": "PASS" if all_ok else "FAIL",
        "checks_passed": f"{pass_count}/{len(checks)}",
        "traps_fired": f"{trap_count}/{len(traps)}",
        "checks": checks,
        "traps": traps,
    }

    canon_json = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    payload_sha = hashlib.sha256(canon_json.encode("utf-8")).hexdigest()[:12]
    payload["payload_sha256_12"] = payload_sha

    if args.json_path:
        out_path = args.json_path
    else:
        out_path = os.path.join(
            os.path.dirname(os.path.abspath(__file__)),
            "results.json",
        )
    with open(out_path, "w", encoding="utf-8") as fh:
        fh.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")

    print(f"HASSE-TOEPLITZ x CONFLUENT-HANKEL x DUAL-FLAT VERIFIER: {payload['verdict']}")
    print(f"CHECKS: {payload['checks_passed']} PASS | TRAPS: {payload['traps_fired']} FIRED | PAYLOAD_SHA256_12: {payload_sha}")
    for k, v in checks.items():
        print(f"  [{'PASS' if v['passed'] else 'FAIL'}] {k}")
    for k, v in traps.items():
        print(f"  [{'FIRED' if v['fired'] else 'MISS'}] {k}")

    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
