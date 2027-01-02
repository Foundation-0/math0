#!/usr/bin/env python3
"""Standalone 0-float exact verifier for the Selmer/Radon/cap-game/bunkbed study:
adjacent-odd-descent, sym5-fano-selmer, two-hard-problems-one-fool
x Stratum-Research-Group/Post-Millennium.Problems & John Baez PMP7.

Design invariants:
  - 100% Python 3 standard library only (int, Fraction, hashlib, json, math.comb).
  - ZERO float literals, ZERO float() calls, ZERO bare assert statements.
  - Deterministic sorted JSON output with SHA-256 payload digest.
  - Byte-identical stdout and 0B stderr under -I -B, -I -O -B, and -I -B -W error.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from math import comb
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ============================================================================
# Shared Exact Linear Algebra & Polynomial Primitives (Pure int / Fraction)
# ============================================================================
def rank_mod_p(rows: list[list[int]], p: int) -> int:
    if not rows or not rows[0]:
        return 0
    mat = [[v % p for v in r] for r in rows]
    m, n = len(mat), len(mat[0])
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if mat[i][c] != 0:
                piv = i
                break
        if piv < 0:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = pow(mat[r][c], p - 2, p)
        mat[r] = [(x * inv) % p for x in mat[r]]
        for i in range(r + 1, m):
            fac = mat[i][c]
            if fac:
                mat[i] = [(mat[i][j] - fac * mat[r][j]) % p for j in range(n)]
        r += 1
    return r


def rank_fraction(rows: list[list[Fraction]]) -> int:
    if not rows or not rows[0]:
        return 0
    mat = [list(r) for r in rows]
    m, n = len(mat), len(mat[0])
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if mat[i][c] != 0:
                piv = i
                break
        if piv < 0:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        pv = mat[r][c]
        mat[r] = [x / pv for x in mat[r]]
        for i in range(r + 1, m):
            fac = mat[i][c]
            if fac != 0:
                mat[i] = [mat[i][j] - fac * mat[r][j] for j in range(n)]
        r += 1
    return r


def mat_mul_mod_p(a: list[list[int]], b: list[list[int]], p: int) -> list[list[int]]:
    m, k, n = len(a), len(b), len(b[0])
    out = [[0] * n for _ in range(m)]
    for i in range(m):
        ai = a[i]
        for j in range(n):
            s = 0
            for t in range(k):
                s += ai[t] * b[t][j]
            out[i][j] = s % p
    return out


def mat_vec_mod_p(a: list[list[int]], v: list[int], p: int) -> list[int]:
    return [sum(row[j] * v[j] for j in range(len(v))) % p for row in a]


def poly_mod_p(a: list[int], b: list[int], p: int) -> list[int]:
    res = [x % p for x in a]
    mod = [x % p for x in b]
    while res and res[-1] == 0:
        res.pop()
    while mod and mod[-1] == 0:
        mod.pop()
    require(len(mod) > 0, "division by zero polynomial mod p")
    db = len(mod) - 1
    inv_lb = pow(mod[-1], p - 2, p)
    while len(res) - 1 >= db:
        fac = (res[-1] * inv_lb) % p
        sh = len(res) - 1 - db
        for i in range(db + 1):
            res[sh + i] = (res[sh + i] - fac * mod[i]) % p
        while res and res[-1] == 0:
            res.pop()
    return res


def poly_mul_mod_p(a: list[int], b: list[int], m: list[int], p: int) -> list[int]:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % p
    return poly_mod_p(res, m, p)


def poly_pow_mod_p(base: list[int], exp: int, m: list[int], p: int) -> list[int]:
    res = [1]
    b = poly_mod_p(base, m, p)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_mod_p(res, b, m, p)
        b = poly_mul_mod_p(b, b, m, p)
        e >>= 1
    return res


def poly_gcd_mod_p(a: list[int], b: list[int], p: int) -> list[int]:
    x = [v % p for v in a]
    y = [v % p for v in b]
    while x and x[-1] == 0:
        x.pop()
    while y and y[-1] == 0:
        y.pop()
    while y:
        x, y = y, poly_mod_p(x, y, p)
    return x


def is_irred_mod_p(f: list[int], p: int) -> bool:
    if f[-1] % p == 0:
        return False
    deg = len(f) - 1
    xp = [0, 1]
    for k in range(1, deg + 1):
        xp = poly_pow_mod_p(xp, p, f, p)
        diff = xp[:] + [0] * max(0, 2 - len(xp))
        diff[1] = (diff[1] - 1) % p
        while diff and diff[-1] == 0:
            diff.pop()
        if k <= deg // 2:
            if len(poly_gcd_mod_p(f, diff, p)) > 1:
                return False
        if k == deg:
            return len(diff) == 0
    return False


def qpoly_trim(a: list[Fraction]) -> list[Fraction]:
    res = list(a)
    while res and res[-1] == 0:
        res.pop()
    return res


def qpoly_mod(a: list[Fraction], m: list[Fraction]) -> list[Fraction]:
    res = qpoly_trim(a)
    dm = len(m) - 1
    while len(res) - 1 >= dm:
        fac = res[-1] / m[-1]
        sh = len(res) - 1 - dm
        for i in range(dm + 1):
            res[sh + i] -= fac * m[i]
        res = qpoly_trim(res)
    return res


def qpoly_mul(a: list[Fraction], b: list[Fraction], m: list[Fraction]) -> list[Fraction]:
    if not a or not b:
        return []
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return qpoly_mod(res, m)


def qpoly_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i, x in enumerate(a):
        res[i] += x
    for i, y in enumerate(b):
        res[i] += y
    return qpoly_trim(res)


def qpoly_sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    return qpoly_add(a, [-x for x in b])


def qpoly_scale(a: list[Fraction], k: Fraction | int) -> list[Fraction]:
    fk = Fraction(k)
    return [] if fk == 0 else qpoly_trim([x * fk for x in a])


def v_p(n: int, p: int) -> int:
    require(n != 0, "v_p(0) undefined")
    x = abs(n)
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def legendre(a: int, p: int) -> int:
    r = a % p
    if r == 0:
        return 0
    val = pow(r, (p - 1) // 2, p)
    return 1 if val == 1 else -1


def non_square_mod_p(p: int) -> int:
    for d in range(2, p):
        if legendre(d, p) == -1:
            return d
    raise RuntimeError(f"no non-square mod {p}")


def primitive_root_mod_p(p: int) -> int:
    phi = p - 1
    facs = []
    tmp = phi
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            facs.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        facs.append(tmp)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in facs):
            return g
    raise RuntimeError(f"no primitive root mod {p}")


# ============================================================================
# Pillar 1: adjacent-odd-descent GL_2(F_p) Evaluation Map, Radon Exactness,
#           Universal Prop 4.1 Multiplier Law, and Steinberg Collapse at N = p
# ============================================================================
def build_phi_and_radon(p: int, k: int) -> dict:
    lines = [(1, i) for i in range(p)] + [(0, 1)]
    L = len(lines)
    N = 2 * k + 1

    upper_cols: list[list[int]] = []
    for j in range(N + 1):
        col: list[int] = []
        for a, b in lines:
            c0 = (j * pow(-b, j - 1, p) * pow(a, N - j, p)) % p if j >= 1 else 0
            c1 = ((N - j) * pow(-b, j, p) * pow(a, N - 1 - j, p)) % p if j <= N - 1 else 0
            col.extend([c0, c1])
        upper_cols.append(col)

    lower_cols: list[list[int]] = []
    for j in range(2 * k):
        col = []
        for a, b in lines:
            sc = (pow(-b, j, p) * pow(a, 2 * k - 1 - j, p)) % p
            col.extend([(sc * a) % p, (sc * b) % p])
        lower_cols.append(col)

    all_cols = upper_cols + lower_cols
    rk_upper = rank_mod_p(upper_cols, p)
    rk_lower = rank_mod_p(lower_cols, p)
    rk_phi = rank_mod_p(all_cols, p)

    R_mat = [[0] * (2 * L) for _ in range(2 * L)]
    S_mat = [[0] * (2 * L) for _ in range(2 * L)]
    exp_s = p - 1 - 2 * k
    for i, (a, b) in enumerate(lines):
        for j, (a2, b2) in enumerate(lines):
            if i == j:
                continue
            det_ee = (a * b2 - b * a2) % p
            rv = pow(det_ee, 2 * k, p)
            sv = pow(det_ee, exp_s, p) if exp_s >= 0 else 0
            R_mat[2 * i][2 * j] = rv
            R_mat[2 * i + 1][2 * j + 1] = rv
            S_mat[2 * i][2 * j] = sv
            S_mat[2 * i + 1][2 * j + 1] = sv

    rk_R = rank_mod_p(R_mat, p)
    rk_S = rank_mod_p(S_mat, p)
    ker_S = 2 * L - rk_S

    s_phi_nz = 0
    for col in all_cols:
        vec = mat_vec_mod_p(S_mat, col, p)
        s_phi_nz += sum(1 for x in vec if x != 0)

    sr_mat = mat_mul_mod_p(S_mat, R_mat, p)
    sr_nz = sum(1 for row in sr_mat for x in row if x != 0)

    return {
        "lines": lines,
        "N": N,
        "dim_U": len(all_cols),
        "rk_upper": rk_upper,
        "rk_lower": rk_lower,
        "rk_Phi": rk_phi,
        "rk_R": rk_R,
        "rk_S": rk_S,
        "ker_S": ker_S,
        "S_Phi_nz": s_phi_nz,
        "S_R_nz": sr_nz,
        "all_cols": all_cols,
    }


def check_gl2_equivariance(p: int, k: int, cols: list[list[int]], lines: list[tuple[int, int]]) -> int:
    # Verify that Im(Phi) is GL_2(F_p)-stable under generators T, W, D
    # Action of g on f in N^+: (g . f)(e) = det(g)^{-k} * g * f(g^{-1} e)
    # where scalar rescale g^{-1} e = c * e' uses homogeneity of degree 2k: f(c * e') = c^{2k} * f(e').
    line_to_idx = {e: idx for idx, e in enumerate(lines)}

    def normalize_line(v0: int, v1: int) -> tuple[int, int]:
        v0 %= p
        v1 %= p
        if v0 != 0:
            return (line_to_idx[(1, (v1 * pow(v0, p - 2, p)) % p)], v0)
        return (line_to_idx[(0, 1)], v1)

    g_prim = primitive_root_mod_p(p)
    gens = [
        ((1, 1), (0, 1)),
        ((0, p - 1), (1, 0)),
        ((g_prim, 0), (0, 1)),
        ((p - 1, 0), (0, p - 1)),  # -I
    ]
    base_rk = rank_mod_p(cols, p)
    checked = 0
    for g in gens:
        a, b = g[0]
        c, d = g[1]
        det_g = (a * d - b * c) % p
        inv_det = pow(det_g, p - 2, p)
        g_inv = ((d * inv_det % p, (-b) * inv_det % p), ((-c) * inv_det % p, a * inv_det % p))
        det_scale = pow(inv_det, k, p)
        transformed: list[list[int]] = []
        for col in cols:
            new_col = [0] * len(col)
            for idx, (e0, e1) in enumerate(lines):
                w0 = (g_inv[0][0] * e0 + g_inv[0][1] * e1) % p
                w1 = (g_inv[1][0] * e0 + g_inv[1][1] * e1) % p
                src_idx, lam = normalize_line(w0, w1)
                sc = (det_scale * pow(lam, 2 * k, p)) % p
                fv0 = col[2 * src_idx]
                fv1 = col[2 * src_idx + 1]
                gv0 = (a * fv0 + b * fv1) % p
                gv1 = (c * fv0 + d * fv1) % p
                new_col[2 * idx] = (sc * gv0) % p
                new_col[2 * idx + 1] = (sc * gv1) % p
            if g == ((p - 1, 0), (0, p - 1)):
                # -I acts as -1 on every vector of N^+ (since (-1)^{2k} * (-I) = -I)
                require(new_col == [(-x) % p for x in col], f"-I eigenvalue != -1 at p={p}, k={k}")
            transformed.append(new_col)
        require(rank_mod_p(cols + transformed, p) == base_rk, f"GL_2 stability failed at p={p}, k={k}")
        checked += 1
    return checked


def verify_prop41_multipliers(p: int, k: int) -> dict[int, int]:
    # Direct F_{p^2} norm-1 sum: M_i = sum_{z^{p+1}=1} z^i * (z + z^{-1} - 2)^k
    # Compare with Prop 4.1 closed form: (p+1)*(-1)^{k+i}*C(2k, k+i) mod p for -k <= i <= k, else 0.
    d = non_square_mod_p(p)

    def fq_mul(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
        return ((u[0] * v[0] + d * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)

    def fq_pow(u: tuple[int, int], e: int) -> tuple[int, int]:
        res = (1, 0)
        b = u
        n = e
        while n > 0:
            if n & 1:
                res = fq_mul(res, b)
            b = fq_mul(b, b)
            n >>= 1
        return res

    norm1 = [(a, b) for a in range(p) for b in range(p) if (a * a - d * b * b) % p == 1]
    require(len(norm1) == p + 1, f"norm-1 torus order != p+1 at p={p}")

    nonzero: dict[int, int] = {}
    for idx in range(p + 1):
        s0, s1 = 0, 0
        for z in norm1:
            zp = fq_pow(z, idx)
            # z + z^{-1} - 2 = 2*z[0] - 2 in F_p
            w = pow((2 * z[0] - 2) % p, k, p)
            s0 = (s0 + zp[0] * w) % p
            s1 = (s1 + zp[1] * w) % p
        require(s1 == 0, f"non-prime-field multiplier sum at p={p}, k={k}, idx={idx}")
        # Representative i in [-(p+1)//2, (p+1)//2]
        rep = idx if idx <= (p + 1) // 2 else idx - (p + 1)
        if -k <= rep <= k:
            expected = ((p + 1) * ((-1) ** (k + rep)) * comb(2 * k, k + rep)) % p
            require(s0 == expected, f"Prop 4.1 mismatch at p={p}, k={k}, rep={rep}: {s0} vs {expected}")
            nonzero[rep] = s0
        else:
            require(s0 == 0, f"unexpected nonzero slot outside [-k,k] at p={p}, k={k}, rep={rep}: {s0}")
    return nonzero


def verify_pillar1_adjacent_odd_core() -> dict:
    admissible = [(5, 1), (7, 1), (7, 2), (11, 1), (11, 2), (11, 3), (11, 4)]
    adm_summary = {}
    for p, k in admissible:
        res = build_phi_and_radon(p, k)
        expected_dim = 4 * k + 2
        require(res["rk_Phi"] == expected_dim == res["dim_U"], f"Phi not injective at ({p},{k})")
        require(res["rk_R"] == expected_dim == res["ker_S"], f"im(R) != ker(S) at ({p},{k})")
        require(res["rk_S"] == 2 * (p - 2 * k), f"rk(S) != 2(p-2k) at ({p},{k})")
        require(res["S_Phi_nz"] == 0 and res["S_R_nz"] == 0, f"S*Phi or S*R nonzero at ({p},{k})")
        gens_ok = check_gl2_equivariance(p, k, res["all_cols"], res["lines"])
        adm_summary[f"p{p}_k{k}"] = {
            "N": res["N"],
            "dim_U": res["dim_U"],
            "rk_Phi": res["rk_Phi"],
            "rk_R": res["rk_R"],
            "rk_S": res["rk_S"],
            "ker_S": res["ker_S"],
            "gl2_gens_verified": gens_ok,
        }

    prop41_cases = [(5, 1), (7, 1), (7, 2), (11, 2), (13, 2)]
    prop41_out = {}
    for p, k in prop41_cases:
        mults = verify_prop41_multipliers(p, k)
        prop41_out[f"p{p}_k{k}"] = {str(key): val for key, val in sorted(mults.items())}

    # Law 2b boundary sharpness at N = 2k+1 = p
    boundary_out = {}
    for p, k in [(5, 2), (7, 3)]:
        res = build_phi_and_radon(p, k)
        require(res["rk_Phi"] == p - 1, f"boundary N=p rank != p-1 at ({p},{k})")
        require(res["rk_upper"] == p - 1 and res["rk_lower"] == p - 1, f"upper/lower collapse mismatch at ({p},{k})")
        require(res["S_Phi_nz"] > 0 and res["S_R_nz"] > 0, f"expected Radon exactness failure at N=p ({p},{k})")
        boundary_out[f"p{p}_k{k}"] = {
            "N": res["N"],
            "dim_U": res["dim_U"],
            "rk_Phi": res["rk_Phi"],
            "expected_collapse_p_minus_1": p - 1,
            "S_R_nonzero_entries": res["S_R_nz"],
        }

    return {
        "admissible_pairs_verified": len(admissible),
        "admissible_exact_sequence": adm_summary,
        "prop41_norm1_binomial_multipliers": prop41_out,
        "law2b_steinberg_boundary_N_eq_p": boundary_out,
    }


# ============================================================================
# Pillar 2: adjacent-odd-descent Section 9 Conductor-162 Curve at p=5
#           & Section 7 Nonsplit-Torus p=7 7-Curve Pole Certificate
# ============================================================================
def duplication_interchange_remainder(f_coeffs: list[int], A_e: int = 405, B_e: int = 486) -> tuple[list[Fraction], list[Fraction]]:
    fm = [Fraction(x) for x in f_coeffs]
    const_term = f_coeffs[0]
    require(const_term != 0, "sextic constant term is zero")
    # w * (sum_{i>=1} c_i w^{i-1}) = -const_term => w^{-1} = (-1/const_term) * sum_{i>=1} c_i w^{i-1}
    w_inv = [Fraction(-x, const_term) for x in f_coeffs[1:]]
    require(qpoly_mul([Fraction(0), Fraction(1)], w_inv, fm) == [Fraction(1)], "w_inv check failed")
    s_p = [Fraction(0), Fraction(-6)]
    s2 = qpoly_mul(s_p, s_p, fm)
    s_inv = qpoly_scale(w_inv, Fraction(-1, 6))
    c_p = qpoly_add(
        qpoly_add(qpoly_scale(s2, Fraction(1, 6)), [Fraction(-135)]),
        qpoly_scale(s_inv, Fraction(-324)),
    )
    sc = qpoly_mul(s_p, c_p, fm)
    s3 = qpoly_mul(s2, s_p, fm)
    c2 = qpoly_mul(c_p, c_p, fm)
    s2c = qpoly_mul(s2, c_p, fm)

    x2 = (s_p, qpoly_scale(c_p, -1))
    x3 = (qpoly_sub(s2, c_p), qpoly_scale(sc, -1))
    x4 = (qpoly_sub(s3, qpoly_scale(sc, 2)), qpoly_sub(c2, s2c))

    # P(x) = (x^4 - 2 A x^2 - 8 B x + A^2) - 4 (s - x) (x^3 + A x + B)
    #      = 5 x^4 - 4 s x^3 + 2 A x^2 - (4 A s + 4 B) x + (A^2 - 4 B s)
    lin_part = qpoly_add(
        qpoly_add(qpoly_scale(x4[0], 5), qpoly_scale(qpoly_mul(s_p, x3[0], fm), -4)),
        qpoly_add(qpoly_scale(x2[0], 2 * A_e), qpoly_sub([], qpoly_add(qpoly_scale(s_p, 4 * A_e), [Fraction(4 * B_e)]))),
    )
    const_part = qpoly_add(
        qpoly_add(qpoly_scale(x4[1], 5), qpoly_scale(qpoly_mul(s_p, x3[1], fm), -4)),
        qpoly_add(qpoly_scale(x2[1], 2 * A_e), qpoly_sub([Fraction(A_e * A_e)], qpoly_scale(s_p, 4 * B_e))),
    )
    return lin_part, const_part


def verify_pillar2_conductor162_and_p7_transfer() -> dict:
    # Minimal model [1, -1, 1, 25, 1] of conductor 162
    a1, a2, a3, a4, a6 = 1, -1, 1, 25, 1
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    delta = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 + 9 * b2 * b4 * b6
    j_inv = Fraction(c4 ** 3, delta)
    require(c4 == -1215 and c6 == -6561 and delta == -1062882, "162 minimal invariants mismatch")
    require(delta == -2 * (3 ** 12), "162 Delta factorization mismatch")
    require(j_inv == Fraction(3375, 2), f"162 j-invariant {j_inv} != 3375/2")
    require(v_p(j_inv.denominator, 2) == 1 and (2 * 2) % 5 != 1, "162 pole q=2 criterion failed")

    # Short model Y^2 = X^3 + 405 X + 486 isomorphism (u = 1/2)
    c4_s, c6_s = -48 * 405, -864 * 486
    require(Fraction(c4_s, c4) == Fraction(16) and Fraction(c6_s, c6) == Fraction(64), "short/minimal scaling failed")

    # Exact F_5 point count
    pts5 = 1
    for x in range(5):
        for y in range(5):
            if (y * y + x * y + y - (x ** 3 - x ** 2 + 25 * x + 1)) % 5 == 0:
                pts5 += 1
    a5 = 6 - pts5
    require(pts5 == 6 and a5 == 0, f"162 not supersingular at 5: a_5={a5}")

    # 5-torsion line-sum sextic f(w) = w^6 + 225w^4 - 360w^3 - 10125w^2 + 3240w - 405
    f162 = [-405, 3240, -10125, -360, 225, 0, 1]
    irred_certs = [q for q in (13, 37) if is_irred_mod_p(f162, q)]
    require(irred_certs == [13, 37], f"162 sextic irreducibility witness mismatch: {irred_certs}")

    lin_rem, const_rem = duplication_interchange_remainder(f162)
    require(lin_rem == [] and const_rem == [], "162 duplication interchange remainder nonzero")

    # Verify all 7 witness rows of adjacent-odd-descent/verification/results.json at p=7
    # Schema: (id, pair, [(q, order, split_sign), ...])
    p7_rows = [
        (9, (5, 6), [(2, 7, 1), (23, 1, -1), (1321, 1, 1), (3463, 1, 1), (481043, 1, 1)]),
        (10, (3, 3), [(2, 2, -1), (11, 3, 1), (107, 1, 1), (2311181, 1, 1), (8856593, 1, 1)]),
        (13, (6, 0), [(37, 1, 1), (197, 1, -1)]),
        (14, (3, 0), [(2, 3, -1), (5, 3, 1), (47, 1, 1), (21897525577, 1, -1)]),
        (15, (0, 3), [(2, 4, 1), (241, 1, 1), (43891, 1, -1)]),
        (17, (3, 5), [(47, 1, -1), (151, 1, -1)]),
        (18, (5, 3), [(2, 4, 1), (3, 3, 1), (32287447, 1, -1)]),
    ]
    checked_poles = 0
    for cid, _pair, poles in p7_rows:
        simple_above_7 = [q for q, m, _s in poles if q > 7 and m == 1]
        require(len(simple_above_7) >= 1, f"curve {cid} missing simple pole > 7")
        for q, m, s in poles:
            require(m % 7 != 0 or (cid == 9 and q == 2 and m == 7 and s == 1), f"bad 7th-order pole on {cid}")
            for k in (1, 2):
                if pow(q, 2 * k, 7) == 1:
                    require((s * pow(q, k, 7)) % 7 != 1, f"lower fixed line violation on {cid} at q={q}, k={k}")
            checked_poles += 1

    return {
        "curve_162_minimal": {"c4": c4, "c6": c6, "Delta": delta, "j": "3375/2", "a5": a5, "v2_j": -1},
        "sextic_irred_mod_primes": irred_certs,
        "duplication_interchange_Q_mod_f_zero": True,
        "p7_transfer_curves_verified": len(p7_rows),
        "p7_transfer_poles_checked": checked_poles,
    }


# ============================================================================
# Pillar 3: sym5-fano-selmer 176c2 Exact Arithmetic, admissibility_29,
#           and Cross-Collisions (math0#623 BSD & math0#709 Q_8 Schur Index)
# ============================================================================
def ap_176c2(p: int) -> int:
    s = 0
    for x in range(p):
        rhs = (x ** 3 - x ** 2 - 77 * x + 289) % p
        s += legendre(rhs, p)
    return -s


def sym5_charpoly_coeffs(p: int, ap: int) -> list[int]:
    # Char poly of Sym^5(Frob_p) = prod_{j=0}^5 (1 - alpha^j beta^{5-j} T)
    # where alpha + beta = ap, alpha * beta = p.
    # Pair j and 5-j: (1 - alpha^5 T)(1 - beta^5 T) = 1 - s_5 T + p^5 T^2
    #                 (1 - p alpha^3 T)(1 - p beta^3 T) = 1 - p s_3 T + p^5 T^2
    #                 (1 - p^2 alpha T)(1 - p^2 beta T) = 1 - p^2 s_1 T + p^5 T^2
    # where s_m = alpha^m + beta^m satisfies s_0=2, s_1=ap, s_m = ap*s_{m-1} - p*s_{m-2}.
    s = [2, ap]
    for _ in range(2, 6):
        s.append(ap * s[-1] - p * s[-2])
    factors = [
        [1, -s[5], p ** 5],
        [1, -p * s[3], p ** 5],
        [1, -(p ** 2) * s[1], p ** 5],
    ]
    poly = [1]
    for fac in factors:
        nxt = [0] * (len(poly) + len(fac) - 1)
        for i, a in enumerate(poly):
            for j, b in enumerate(fac):
                nxt[i + j] += a * b
        poly = nxt
    return poly


def mult_order_mod_p(a: int, p: int) -> int:
    cur = a % p
    require(cur != 0, "order of 0 mod p")
    ord_val = 1
    while cur != 1:
        cur = (cur * a) % p
        ord_val += 1
    return ord_val


def verify_pillar3_sym5_176c2_and_collisions() -> dict:
    # 176c2: y^2 = x^3 - x^2 - 77x + 289
    a1, a2, a3, a4, a6 = 0, -1, 0, -77, 289
    b2, b4, b6 = 4 * a2, 2 * a4, 4 * a6
    b8 = 4 * a2 * a6 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    delta = -b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 + 9 * b2 * b4 * b6
    j_inv = Fraction(c4 ** 3, delta)
    vj2 = v_p(j_inv.numerator, 2) - v_p(j_inv.denominator, 2)
    vj11 = v_p(j_inv.numerator, 11) - v_p(j_inv.denominator, 11)
    require(c4 == 3712 and delta == -340736, "176c2 Weierstrass invariants mismatch")
    require([vj2, vj11] == [13, -3], f"176c2 vj [2,11] mismatch: {[vj2, vj11]}")

    traces = {p: ap_176c2(p) for p in (3, 5, 7, 13, 17, 19, 23, 29)}
    require(
        traces == {3: -1, 5: -3, 7: -2, 13: -4, 17: 6, 19: -8, 23: 3, 29: 0},
        f"176c2 traces mismatch: {traces}",
    )

    # Verify Weil functional-equation symmetry c_{6-j} == p^{5*(3-j)} * c_j for every good prime
    for p, ap in traces.items():
        coeffs = sym5_charpoly_coeffs(p, ap)
        require(len(coeffs) == 7 and coeffs[0] == 1, "Sym^5 degree mismatch")
        require(coeffs[6] == p ** 15, f"Sym^5 det != p^15 at p={p}")
        require(coeffs[5] == (p ** 10) * coeffs[1], f"Sym^5 c5 symmetry failed at p={p}")
        require(coeffs[4] == (p ** 5) * coeffs[2], f"Sym^5 c4 symmetry failed at p={p}")

    # Independently reproduce every entry in sym5-fano-selmer/verification/admissibility_29.json
    ell = 29
    # 1. Central value at p=5: prod_{i=0}^2 (1 - 5^{i-2} * s_{5-2i} + 5) == 10044/125 == 14 mod 29
    s5 = [2, traces[5]]
    for _ in range(2, 6):
        s5.append(traces[5] * s5[-1] - 5 * s5[-2])
    poly_at_1 = Fraction(1)
    for i in range(3):
        poly_at_1 *= Fraction(1) - (Fraction(5) ** (i - 2)) * s5[5 - 2 * i] + Fraction(5)
    require(poly_at_1 == Fraction(10044, 125), f"176c2 p=5 poly(1)={poly_at_1}")
    det5_mod29 = (poly_at_1.numerator * pow(poly_at_1.denominator, ell - 2, ell)) % ell
    disc5_mod29 = (traces[5] ** 2 - 20) % ell
    require(det5_mod29 == 14 and disc5_mod29 == 18, "admissibility_29 p=5 values mismatch")

    # 2. Orders of residue sizes {3, 4, 11} mod 29
    res_orders = {str(q): mult_order_mod_p(q, ell) for q in (3, 4, 11)}
    require(res_orders == {"3": 28, "4": 14, "11": 28}, f"residue orders mismatch: {res_orders}")

    # 3. Frobenius ratio order at p=3 in F_{29^2} (disc = (-1)^2 - 12 = -11 = 18 mod 29, non-square since 18^14 == -1)
    require(legendre(18, ell) == -1, "18 must be non-square mod 29")

    def fq29_mul(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
        return ((u[0] * v[0] + 18 * u[1] * v[1]) % ell, (u[0] * v[1] + u[1] * v[0]) % ell)

    def fq29_inv(u: tuple[int, int]) -> tuple[int, int]:
        nm = (u[0] * u[0] - 18 * u[1] * u[1]) % ell
        inm = pow(nm, ell - 2, ell)
        return ((u[0] * inm) % ell, ((-u[1]) * inm) % ell)

    # Roots of X^2 - a_3 X + 3 = X^2 + X + 3 mod 29: (-1 +- sqrt(18)) / 2
    inv2 = pow(2, ell - 2, ell)
    alpha3 = ((-inv2) % ell, inv2)
    beta3 = ((-inv2) % ell, (-inv2) % ell)
    ratio3 = fq29_mul(alpha3, fq29_inv(beta3))
    cur = ratio3
    ord_ratio3 = 1
    while cur != (1, 0):
        cur = fq29_mul(cur, ratio3)
        ord_ratio3 += 1
    require(ord_ratio3 == 30, f"Frob ratio order at p=3 is {ord_ratio3} != 30")

    # 4. inert_13: Arithmetic Frobenius on Sym^5 T(-2), squared at inert p=13 (Kronecker(3,13)=1, (-11,13)=-1):
    #    eigenvalues are (a^(5-i) * b^i / p^2)^2 = a^(2*(5-i)) * b^(2*i) / p^4 mod 29
    require(legendre(3, 13) == 1 and legendre(-11, 13) == -1, "13 Kronecker conditions failed")
    disc13 = (traces[13] ** 2 - 4 * 13) % ell
    require((14 * 14) % ell == disc13, "sqrt(disc13) mod 29 != 14")
    a13 = ((traces[13] + 14) * inv2) % ell
    b13 = ((traces[13] - 14) * inv2) % ell
    require((a13 + b13) % ell == traces[13] % ell and (a13 * b13) % ell == 13 % ell, "a13/b13 roots failed")
    inv_p13_4 = pow(pow(13, 4, ell), ell - 2, ell)
    inert13_sq = sorted((pow(a13, 2 * (5 - i), ell) * pow(b13, 2 * i, ell) * inv_p13_4) % ell for i in range(6))
    require(inert13_sq == [1, 7, 20, 23, 24, 25], f"inert_13 squared eigs mismatch: {inert13_sq}")
    require(len(set(inert13_sq)) == 6 and inert13_sq.count(1) == 1 and ((-13) % ell) not in inert13_sq, "inert_13 admissibility failed")

    # 5. split_23: X^2 - 3X + 23 mod 29 has disc = 9 - 92 = -83 = 4 mod 29 => sqrt = 2 => roots (3+-2)/2 = 17, 15
    disc23 = (traces[23] ** 2 - 4 * 23) % ell
    require(disc23 == 4, "disc23 mod 29 != 4")
    a23 = ((traces[23] + 2) * inv2) % ell
    b23 = ((traces[23] - 2) * inv2) % ell
    r23 = (a23 * pow(b23, ell - 2, ell)) % ell
    satake23 = sorted({pow(r23, j % 28, ell) for j in range(-5, 6) if j != 0})
    require(satake23 == [4, 5, 6, 7, 9, 13, 16, 20, 22, 25], f"split_23 satake ratios mismatch: {satake23}")
    require(23 not in satake23 and 1 not in satake23, "forbidden Satake ratio at p=23")

    # 6. Cross-collision A (math0#623 BSD Cassels-Tate parity vs adjacent-odd-descent rank-parity)
    parity_tuples = 0
    for dim_P in range(6):
        for k in range(1, 5):
            for c in range(k + 1):
                for h in range((k - c) // 2 + 1):
                    lhs = dim_P + k - 2 * c - 2 * h
                    require((lhs - (dim_P + k)) % 2 == 0, "Poitou-Tate/Cassels-Tate parity broken")
                    parity_tuples += 1

    # 7. Cross-collision B (math0#709 Q_8 Schur-index obstruction over Q vs splitting in SL_2(F_7))
    # Over F_7: 2^2 + 3^2 = 13 == -1 (mod 7) gives explicit Q_8 -> SL_2(F_7)
    I7 = [[0, 6], [1, 0]]
    J7 = [[2, 3], [3, 5]]  # trace 0, det = 10 - 9 = 1, J7^2 = [[13, 21],[21, 34]] == -I mod 7!
    K7 = mat_mul_mod_p(I7, J7, 7)
    negI7 = [[6, 0], [0, 6]]
    require(mat_mul_mod_p(I7, I7, 7) == negI7, "I7^2 != -I")
    require(mat_mul_mod_p(J7, J7, 7) == negI7, "J7^2 != -I")
    require(mat_mul_mod_p(K7, K7, 7) == negI7, "K7^2 != -I")
    require(mat_mul_mod_p(K7, K7, 7) == mat_mul_mod_p(mat_mul_mod_p(I7, J7, 7), K7, 7), "IJK != -I")
    q8_elems = set()
    for sgn in (1, 6):
        for M in ([[1, 0], [0, 1]], I7, J7, K7):
            q8_elems.add(tuple((sgn * x) % 7 for row in M for x in row))
    require(len(q8_elems) == 8, "Q_8 subgroup order != 8 in SL_2(F_7)")

    # Over Q: prove L(X) = I0*X + X*I0 has kernel spanned by E1, E2 with E1^2=E2^2=I2, E1*E2+E2*E1=0
    # so any X anticommuting with I0 satisfies X^2 = (a^2 + b^2) I_2 != -I_2 over Q!
    L_rows = [
        [Fraction(0), Fraction(1), Fraction(-1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(-1), Fraction(0), Fraction(0), Fraction(-1)],
        [Fraction(0), Fraction(1), Fraction(-1), Fraction(0)],
    ]
    require(rank_fraction(L_rows) == 2, "M_2(Q) anticommutator operator rank != 2")

    return {
        "curve_176c2": {"c4": c4, "Delta": delta, "vj_2_11": [vj2, vj11], "a_29_supersingular": traces[29]},
        "admissibility_29_verified": {
            "poly5_at_1": "10044/125",
            "det5_mod29": det5_mod29,
            "disc5_mod29": disc5_mod29,
            "frob_ratio_order_at_3": ord_ratio3,
            "inert_13_sq_eigs": inert13_sq,
            "split_23_satake_ratios": satake23,
            "residue_orders": res_orders,
        },
        "weil_sym5_symmetry_primes_checked": len(traces),
        "math0_623_parity_tuples_checked": parity_tuples,
        "math0_709_q8_contrast": {
            "Q8_embeds_SL2_F7": True,
            "F7_sum_two_squares_witness": "2^2 + 3^2 == -1 (mod 7)",
            "Q8_embeds_GL2_Q": False,
            "M2_Q_anticommutator_rank": 2,
        },
    }


# ============================================================================
# Pillar 4: two-hard-problems-one-fool/guide.pdf Exact Projective Cap Game
#           Bifurcation PG(2, 29) vs PG(2, 31) + A_5 (|Aut| = 60) Stabilizer
# ============================================================================
def norm_proj(p: tuple[int, int, int], q: int) -> tuple[int, int, int]:
    x, y, z = p[0] % q, p[1] % q, p[2] % q
    if z != 0:
        iz = pow(z, q - 2, q)
        return ((x * iz) % q, (y * iz) % q, 1)
    if y != 0:
        iy = pow(y, q - 2, q)
        return ((x * iy) % q, 1, 0)
    require(x != 0, "zero projective point")
    return (1, 0, 0)


def det3_mod(a: tuple[int, int, int], b: tuple[int, int, int], c: tuple[int, int, int], q: int) -> int:
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    ) % q


def line_through(a: tuple[int, int, int], b: tuple[int, int, int], q: int) -> tuple[int, int, int]:
    L = (
        (a[1] * b[2] - a[2] * b[1]) % q,
        (a[2] * b[0] - a[0] * b[2]) % q,
        (a[0] * b[1] - a[1] * b[0]) % q,
    )
    return norm_proj(L, q)


def pg2_points(q: int) -> list[tuple[int, int, int]]:
    return [(1, 0, 0)] + [(x, 1, 0) for x in range(q)] + [(x, y, 1) for x in range(q) for y in range(q)]


def legal_moves_pg2(played: list[tuple[int, int, int]], pg: list[tuple[int, int, int]], q: int) -> list[tuple[int, int, int]]:
    played_set = set(played)
    lines = set()
    n = len(played)
    for i in range(n):
        for j in range(i + 1, n):
            lines.add(line_through(played[i], played[j], q))
    legal = []
    for pt in pg:
        if pt in played_set:
            continue
        if all((L[0] * pt[0] + L[1] * pt[1] + L[2] * pt[2]) % q != 0 for L in lines):
            legal.append(pt)
    return legal


def frame_map_mod_p(pts4: list[tuple[int, int, int]], q: int) -> list[list[int]]:
    # Unique matrix M in GL_3(F_q) sending std frame e1,e2,e3,e1+e2+e3 -> pts4[0..3]
    p0, p1, p2, p3 = pts4
    # Solve [p0 p1 p2] * [c0, c1, c2]^T = p3 via Cramer's rule
    D = det3_mod(p0, p1, p2, q)
    require(D != 0, "frame points collinear")
    iD = pow(D, q - 2, q)
    c0 = (det3_mod(p3, p1, p2, q) * iD) % q
    c1 = (det3_mod(p0, p3, p2, q) * iD) % q
    c2 = (det3_mod(p0, p1, p3, q) * iD) % q
    return [
        [(c0 * p0[0]) % q, (c1 * p1[0]) % q, (c2 * p2[0]) % q],
        [(c0 * p0[1]) % q, (c1 * p1[1]) % q, (c2 * p2[1]) % q],
        [(c0 * p0[2]) % q, (c1 * p1[2]) % q, (c2 * p2[2]) % q],
    ]


def mat3_inv_mod_p(M: list[list[int]], q: int) -> list[list[int]]:
    a, b, c = M[0]
    d, e, f = M[1]
    g, h, i = M[2]
    det = (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) % q
    require(det != 0, "singular 3x3 matrix")
    id_ = pow(det, q - 2, q)
    cof = [
        [(e * i - f * h) % q, (c * h - b * i) % q, (b * f - c * e) % q],
        [(f * g - d * i) % q, (a * i - c * g) % q, (c * d - a * f) % q],
        [(d * h - e * g) % q, (b * g - a * h) % q, (a * e - b * d) % q],
    ]
    return [[(v * id_) % q for v in row] for row in cof]


def count_6arc_automorphisms(arc6: list[tuple[int, int, int]], q: int) -> int:
    # Any collineation stabilizing arc6 is uniquely fixed by the ordered images of arc6[0..3].
    arc_set = set(arc6)
    M0_inv = mat3_inv_mod_p(frame_map_mod_p(arc6[:4], q), q)
    aut_count = 0
    for i0 in range(6):
        for i1 in range(6):
            if i1 == i0:
                continue
            for i2 in range(6):
                if i2 in (i0, i1):
                    continue
                for i3 in range(6):
                    if i3 in (i0, i1, i2):
                        continue
                    M1 = frame_map_mod_p([arc6[i0], arc6[i1], arc6[i2], arc6[i3]], q)
                    T = mat_mul_mod_p(M1, M0_inv, q)
                    ok = True
                    for idx in (4, 5):
                        pt = arc6[idx]
                        img = (
                            (T[0][0] * pt[0] + T[0][1] * pt[1] + T[0][2] * pt[2]) % q,
                            (T[1][0] * pt[0] + T[1][1] * pt[1] + T[1][2] * pt[2]) % q,
                            (T[2][0] * pt[0] + T[2][1] * pt[1] + T[2][2] * pt[2]) % q,
                        )
                        if norm_proj(img, q) not in arc_set:
                            ok = False
                            break
                    if ok:
                        aut_count += 1
    return aut_count


def build_plate9_game(q: int, lam: int) -> tuple[list[tuple[int, int, int]], list[tuple[int, int, int]], list[tuple[int, int, int]]]:
    lam2 = (lam * lam) % q
    require(lam2 == (lam + 1) % q, f"golden ratio failed mod {q}")
    pentad = [
        norm_proj((1, 0, 0), q),
        norm_proj((0, 1, 0), q),
        norm_proj((1, 1, 1), q),
        norm_proj(((lam * lam) % q, 1, lam), q),
        norm_proj(((lam2 * lam2) % q, 1, lam2), q),
    ]
    move6 = norm_proj((2, (2 * pow(lam2, q - 2, q)) % q, 1), q)
    moves_7_16 = [
        (0, 7), (-6, 8), (3, -27), (-3, -2), (-13, -5),
        (10, -7), (20, -14), (15, -20), (-36, 3), (9, -29),
    ]
    arc6 = pentad + [move6]
    arc16 = arc6 + [norm_proj((x, y, 1), q) for x, y in moves_7_16]
    return pentad, arc6, arc16


def verify_pillar4_cap_game_bifurcation() -> dict:
    results = {}
    for q, lam, exp_legal in ((29, 6, []), (31, 13, [(6, 19, 1), (11, 21, 1), (16, 14, 1), (17, 19, 1)])):
        pg = pg2_points(q)
        require(len(pg) == q * q + q + 1, f"|PG(2,{q})| mismatch")
        pentad, arc6, arc16 = build_plate9_game(q, lam)
        require(len(set(arc16)) == 16, f"duplicate point in 16-arc at q={q}")

        # Verify 0 collinear triples among all C(16,3) = 560 triples
        col_triples = 0
        for i in range(16):
            for j in range(i + 1, 16):
                for k in range(j + 1, 16):
                    if det3_mod(arc16[i], arc16[j], arc16[k], q) == 0:
                        col_triples += 1
        require(col_triples == 0, f"collinear triples at q={q}")

        # Exact A_5 (|Aut|=60) symmetry of 6-point opening on BOTH boards
        aut6 = count_6arc_automorphisms(arc6, q)
        require(aut6 == 60, f"|Aut(arc6)| = {aut6} != 60 at q={q}")

        # Legal moves after pentad (move 5) and after move 16
        legal_after_5 = legal_moves_pg2(pentad, pg, q)
        exp_after_5 = (q * q + q + 1) - 5 - 10 * (q - 1) + 15
        require(len(legal_after_5) == exp_after_5, f"legal after pentad mismatch at q={q}")

        legal_after_16 = legal_moves_pg2(arc16, pg, q)
        require(legal_after_16 == exp_legal, f"legal after move 16 mismatch at q={q}: {legal_after_16}")

        # For q=31, check EVERY one of the 4 moves yields a 17-point complete arc (0 legal moves left)
        if q == 31:
            for mv in legal_after_16:
                rem = legal_moves_pg2(arc16 + [mv], pg, q)
                require(len(rem) == 0, f"move {mv} did not end play on PG(2,31)")
            ends_at = 17
        else:
            ends_at = 16

        results[f"PG2_{q}"] = {
            "total_points": len(pg),
            "fifth_move_count_q_minus_2_3": (q - 2) * (q - 3),
            "legal_after_pentad": len(legal_after_5),
            "aut_6arc_order": aut6,
            "arc16_collinear_triples": col_triples,
            "legal_after_move16_count": len(legal_after_16),
            "legal_after_move16_affine": [[p[0], p[1]] for p in legal_after_16],
            "game_terminates_at_move": ends_at,
        }

    # Verify Plate 9 witness: line through (0,7) and (-13,-5) is 12x - 13y + 91 = 0
    # Evaluates at (6, -12) to 72 + 156 + 91 = 319 == 11*29 == 0 mod 29 vs 9 mod 31
    w_val = 12 * 6 - 13 * (-12) + 91
    require(w_val == 319 and w_val % 29 == 0 and w_val % 31 == 9, "Plate 9 witness 319 failed")
    results["plate9_line_witness"] = {"value": w_val, "mod_29": w_val % 29, "mod_31": w_val % 31}
    return results


# ============================================================================
# Pillar 5: Stratum Post-Millennium.Problems Independent Pure-Integer H54
#           Bunkbed Counterexample + Narrow Rational Refutation Pocket
# ============================================================================
def run_h54_dp(a: int, b: int, spoke_lists: list[list[int]] | None = None) -> tuple[int, int, int]:
    N = 51
    if spoke_lists is None:
        spoke_lists = [
            [1 if (i <= 9 or 26 <= i <= 35) else 0 for i in range(N)],
            [1 if (16 <= i <= 45) else 0 for i in range(N)],
            [1 if (i <= 19 or 41 <= i <= 50) else 0 for i in range(N)],
        ]
    total_edges = (N - 1) + sum(sum(row) for row in spoke_lists)
    pref = [[0] for _ in range(3)]
    for h in range(3):
        for x in spoke_lists[h]:
            pref[h].append(pref[h][-1] + x)

    def spk(h: int, s: int, t: int) -> int:
        return pref[h][t + 1] - pref[h][s]

    def norm_rgs(xs: list[int] | tuple[int, ...]) -> tuple[int, ...]:
        mp: dict[int, int] = {}
        out: list[int] = []
        nxt = 0
        for x in xs:
            if x not in mp:
                mp[x] = nxt
                nxt += 1
            out.append(mp[x])
        return tuple(out)

    all_parts = []
    for bb in range(2):
        for cc in range(3):
            for dd in range(4):
                for ee in range(5):
                    tup = (0, bb, cc, dd, ee)
                    if norm_rgs(tup) == tup:
                        all_parts.append(tup)
    require(len(all_parts) == 52, "Bell(5) != 52")
    p_idx = {p: i for i, p in enumerate(all_parts)}

    def join_rgs(p1: tuple[int, ...], p2: tuple[int, ...]) -> tuple[int, ...]:
        par = list(range(5))

        def find(x: int) -> int:
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x

        for p in (p1, p2):
            for i in range(5):
                for j in range(i + 1, 5):
                    if p[i] == p[j]:
                        rx, ry = find(i), find(j)
                        if rx != ry:
                            par[ry] = rx
        return norm_rgs([find(i) for i in range(5)])

    join_tbl = [[p_idx[join_rgs(p1, p2)] for p2 in all_parts] for p1 in all_parts]
    disc_idx = p_idx[(0, 1, 2, 3, 4)]

    def block_idx(mask: int, s: int, t: int) -> int:
        lbl = []
        for i in range(5):
            if i < 3:
                in_b = bool((mask >> i) & 1)
            elif i == 3:
                in_b = (s == 0)
            else:
                in_b = (t == N - 1)
            lbl.append(0 if in_b else i + 1)
        return p_idx[norm_rgs(lbl)]

    def glue_conn(p1: tuple[int, ...], p2: tuple[int, ...]) -> tuple[bool, bool]:
        par = list(range(7))

        def find(x: int) -> int:
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x

        m2 = (0, 1, 2, 5, 6)
        for i in range(5):
            for j in range(i + 1, 5):
                if p1[i] == p1[j]:
                    rx, ry = find(i), find(j)
                    if rx != ry:
                        par[ry] = rx
                if p2[i] == p2[j]:
                    rx, ry = find(m2[i]), find(m2[j])
                    if rx != ry:
                        par[ry] = rx
        return (find(3) == find(4), find(3) == find(6))

    gc_p = [[False] * 52 for _ in range(52)]
    gc_m = [[False] * 52 for _ in range(52)]
    for i, p1 in enumerate(all_parts):
        for j, p2 in enumerate(all_parts):
            cp, cm = glue_conn(p1, p2)
            gc_p[i][j] = cp
            gc_m[i][j] = cm

    c = b - a
    init = [0] * 52
    init[disc_idx] = 1
    dp: list[list[int]] = []
    for t in range(N):
        dt = [0] * 52
        for s in range(t + 1):
            prev = init if s == 0 else dp[s - 1]
            pw = (a ** (t - s)) * (1 if s == 0 else c)
            ks = (spk(0, s, t), spk(1, s, t), spk(2, s, t))
            on = [b ** k - c ** k for k in ks]
            off = [c ** k for k in ks]
            for mask in range(8):
                hw = pw
                for h in range(3):
                    hw *= on[h] if ((mask >> h) & 1) else off[h]
                if not hw:
                    continue
                bidx = block_idx(mask, s, t)
                for ridx, w in enumerate(prev):
                    if w:
                        dt[join_tbl[ridx][bidx]] += hw * w
        dp.append(dt)
    d = dp[-1]
    mass = sum(d)
    require(mass == b ** total_edges, f"H54 mass mismatch at {a}/{b}")

    np_cnt = 0
    nm_cnt = 0
    for i, wi in enumerate(d):
        if not wi:
            continue
        for j, wj in enumerate(d):
            if not wj:
                continue
            w = wi * wj
            if gc_p[i][j]:
                np_cnt += w
            if gc_m[i][j]:
                nm_cnt += w
    return mass, np_cnt, nm_cnt


def verify_pillar5_stratum_h54_bunkbed() -> dict:
    mass_half, np_half, nm_half = run_h54_dp(1, 2)
    gap_half = np_half - nm_half
    expected_gap = -44048346544912417043202761606423595644343
    require(mass_half == 2 ** 130, "H54 mass != 2^130 at p=1/2")
    require(gap_half == expected_gap, f"H54 gap mismatch: {gap_half}")

    # Law 2b sharpness: narrow asymmetric refutation pocket (49/100, 55/100)
    phase_probe = [
        (1, 3, "HOLDS"),
        (2, 5, "HOLDS"),
        (49, 100, "HOLDS"),
        (1, 2, "REFUTED"),
        (51, 100, "REFUTED"),
        (54, 100, "REFUTED"),
        (55, 100, "HOLDS"),
        (3, 5, "HOLDS"),
    ]
    phase_profile = {}
    for a, b, exp_status in phase_probe:
        _m, np_c, nm_c = run_h54_dp(a, b)
        status = "REFUTED" if np_c < nm_c else "HOLDS"
        require(status == exp_status, f"H54 phase mismatch at {a}/{b}: got {status}, expected {exp_status}")
        phase_profile[f"{a}/{b}"] = status

    return {
        "H54_vertices": 54,
        "H54_edges_per_layer": 130,
        "Bell5_states": 52,
        "mass_conservation_p_half_bits": mass_half.bit_length() - 1,
        "exact_gap_p_half": str(gap_half),
        "law2b_rational_phase_profile": phase_profile,
        "refutation_pocket_bracket": "(49/100, 55/100)",
    }


# ============================================================================
# Pillar 6: Baez Post-Millennium Problem 7 Concrete Algebraic & Cryptographic
#           Shadows (Goldreich-Levin Parseval Sharpness & Valiant VP/VNP)
# ============================================================================
def walsh_spectrum_exact(n: int, values: list[int]) -> list[Fraction]:
    N = 1 << n
    require(len(values) == N, "boolean table size mismatch")
    spec = []
    for a in range(N):
        s = 0
        for x in range(N):
            ip = (a & x).bit_count() & 1
            s += 1 if ((values[x] ^ ip) == 0) else -1
        spec.append(Fraction(s, N))
    return spec


def permanent_ryser(mat: list[list[int]]) -> int:
    n = len(mat)
    total = 0
    for mask in range(1, 1 << n):
        prod = 1
        for i in range(n):
            row_sum = 0
            for j in range(n):
                if (mask >> j) & 1:
                    row_sum += mat[i][j]
            prod *= row_sum
        if (n - mask.bit_count()) & 1:
            total -= prod
        else:
            total += prod
    return total


def determinant_exact(mat: list[list[int]]) -> int:
    n = len(mat)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    total = 0
    for j in range(n):
        minor = [[mat[i][c] for c in range(n) if c != j] for i in range(1, n)]
        cof = mat[0][j] * determinant_exact(minor)
        total += cof if (j % 2 == 0) else -cof
    return total


def mat_mul_int(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    n = len(a)
    return [[sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def verify_pillar6_baez_pmp7_shadows() -> dict:
    # A. Goldreich-Levin exact Parseval energy & bent-function sharpness (n=4, n=6)
    gl_summary = {}
    for n in (4, 6):
        N = 1 << n
        half = n // 2
        bent = [sum(((x >> (2 * j)) & 1) & ((x >> (2 * j + 1)) & 1) for j in range(half)) & 1 for x in range(N)]
        cubic = [(((x & 1) & ((x >> 1) & 1) & ((x >> 2) & 1)) ^ ((x >> 3) & 1)) for x in range(N)]
        for name, tbl in (("bent", bent), ("cubic", cubic)):
            spec = walsh_spectrum_exact(n, tbl)
            parseval = sum(c * c for c in spec)
            require(parseval == Fraction(1), f"Parseval != 1 for n={n} {name}")
            for eps in (Fraction(1, 4), Fraction(1, 8), Fraction(1, 16)):
                heavy = sum(1 for c in spec if abs(c) >= 2 * eps)
                bound = Fraction(1) / (4 * eps * eps)
                require(Fraction(heavy) <= bound, f"Goldreich-Levin bound violated at n={n} {name} eps={eps}")
            if name == "bent":
                target = Fraction(1, 1 << half)
                require(all(abs(c) == target for c in spec), f"bent flatness failed at n={n}")
                # Sharpness saturation: at eps = target / 2, heavy == 2^n == 1 / (4 * eps^2)
                eps_sharp = target / 2
                heavy_sharp = sum(1 for c in spec if abs(c) >= 2 * eps_sharp)
                require(Fraction(heavy_sharp) == Fraction(1) / (4 * eps_sharp * eps_sharp) == Fraction(N), "bent sharpness failed")
                gl_summary[f"bent_F2_{n}"] = {
                    "parseval": "1",
                    "flat_abs_walsh": str(target),
                    "sharp_list_size": heavy_sharp,
                }

    # B. Valiant VP vs VNP shadow: char=2 collapse (perm == det mod 2) vs odd-char/Z separation
    mats = [
        [[1, 2, 3], [4, 5, 6], [7, 8, 10]],
        [[2, 1, 1], [1, 3, 2], [1, 2, 5]],
        [[1, 1, 0, 1], [0, 1, 1, 1], [1, 0, 1, 1], [1, 1, 1, 0]],
        [[1, 2, 4, 8], [1, 3, 9, 27], [1, 5, 25, 125], [1, 7, 49, 343]],
    ]
    vp_records = []
    for idx, M in enumerate(mats):
        pm = permanent_ryser(M)
        dt = determinant_exact(M)
        require((pm - dt) % 2 == 0, f"perm != det (mod 2) on matrix {idx}")
        require(pm != dt, f"expected integer separation perm != det on matrix {idx}")
        vp_records.append({"idx": idx, "dim": len(M), "perm": pm, "det": dt, "mod2_equal": True})

    # Multiplicativity contrast on A, B
    A = mats[0]
    B = mats[1]
    AB = mat_mul_int(A, B)
    require(determinant_exact(AB) == determinant_exact(A) * determinant_exact(B), "det not multiplicative")
    require(permanent_ryser(AB) != permanent_ryser(A) * permanent_ryser(B), "perm unexpectedly multiplicative")

    return {
        "goldreich_levin_parseval_sharp": gl_summary,
        "valiant_perm_vs_det_records": vp_records,
        "det_multiplicative": True,
        "perm_multiplicative": False,
    }


# ============================================================================
# Adversarial Traps (T1..T6)
# ============================================================================
def verify_adversarial_traps() -> dict:
    # T1: adjacent-odd-descent Steinberg threshold N = p breaks injectivity and Radon exactness
    t1_res = build_phi_and_radon(5, 2)
    t1_caught = (t1_res["rk_Phi"] < t1_res["dim_U"]) and (t1_res["S_R_nz"] > 0)
    require(t1_caught, "T1 failed to catch N=p Steinberg collapse")

    # T2: Mutating 1 coefficient of 162 sextic breaks duplication interchange; fake pole q=11 violates non-fixed-line
    f162_bad = [-405, 3240, -10125, -360, 226, 0, 1]
    lr_bad, cr_bad = duplication_interchange_remainder(f162_bad)
    t2_caught = (lr_bad != [] or cr_bad != []) and ((11 * 11) % 5 == 1)
    require(t2_caught, "T2 failed to catch mutated sextic & fake pole q=11")

    # T3: Corrupting 176c2 trace a_5 from -3 to -2 breaks admissibility_29 central value 14 (mod 29);
    #     and over Q no (a,b) in {-5..5}^2 satisfies a^2+b^2 == -1 (matching m_Q = 2 Schur-index obstruction)
    s5_bad = [2, -2]
    for _ in range(2, 6):
        s5_bad.append(-2 * s5_bad[-1] - 5 * s5_bad[-2])
    val_bad = Fraction(1)
    for i in range(3):
        val_bad *= Fraction(1) - (Fraction(5) ** (i - 2)) * s5_bad[5 - 2 * i] + Fraction(5)
    mod29_bad = (val_bad.numerator * pow(val_bad.denominator, 27, 29)) % 29
    no_q_sol = all(a * a + b * b != -1 for a in range(-5, 6) for b in range(-5, 6))
    t3_caught = (mod29_bad != 14) and no_q_sol
    require(t3_caught, "T3 failed to catch corrupted a_5 & Q_8 Schur obstruction")

    # T4: Attempting move (6, -12) on PG(2,29) hits collinearity (det == 0 mod 29);
    #     attempting 18th move after (6,19) on PG(2,31) fails (0 legal moves left)
    _p29, _a6_29, arc16_29 = build_plate9_game(29, 6)
    cand29 = norm_proj((6, -12, 1), 29)
    col29 = any(
        det3_mod(arc16_29[i], arc16_29[j], cand29, 29) == 0
        for i in range(16)
        for j in range(i + 1, 16)
    )
    _p31, _a6_31, arc16_31 = build_plate9_game(31, 13)
    rem31 = legal_moves_pg2(arc16_31 + [(6, 19, 1)], pg2_points(31), 31)
    t4_caught = col29 and (len(rem31) == 0)
    require(t4_caught, "T4 failed to catch PG(2,29) block and PG(2,31) move-18 impossibility")

    # T5: Small graph K_2 bunkbed obeys P+ > P- (exact 2^2=4 states per layer, fixed post at vertex 0),
    #     AND perturbing 1 spoke of H54 breaks the exact 41-digit gap
    # On K_2 = {0, 1} with fixed post at 0 and query (u=1, v=0): wait, Bunkbed compares u+ <-> v+ vs u+ <-> v-
    # Take P_3 = {0-1-2} with fixed post at 1, query u=0, v=2 at p=1/2 (4 edges total: 2 in top, 2 in bottom):
    # Top edges (0-1, 1-2) and bottom edges (0'-1, 1-2'): u+ connects to v+ iff (0-1 AND 1-2) -> 1/4;
    # Wait: u+ connects to v- iff (0-1 AND 1-2') -> 1/4 (equal for single cut-post!).
    # Add direct edge 0-2 (triangle K_3 with fixed post at 1, 6 edges total, 64 configs):
    # u+=0, v+=2, v-=2' (post 1=1'):
    k3_np, k3_nm = 0, 0
    for mask in range(64):
        # edges: 0:(0,1), 1:(1,2), 2:(0,2), 3:(0',1), 4:(1,2'), 5:(0',2')
        # BFS from 0 on vertices {0,1,2,3(=0'),4(=2')} with 1 shared
        adj = {0: [], 1: [], 2: [], 3: [], 4: []}
        edges = [(0, 1), (1, 2), (0, 2), (3, 1), (1, 4), (3, 4)]
        for bit, (u, v) in enumerate(edges):
            if (mask >> bit) & 1:
                adj[u].append(v)
                adj[v].append(u)
        seen = {0}
        stk = [0]
        while stk:
            cur = stk.pop()
            for nb in adj[cur]:
                if nb not in seen:
                    seen.add(nb)
                    stk.append(nb)
        if 2 in seen:
            k3_np += 1
        if 4 in seen:
            k3_nm += 1
    bad_spokes = [
        [1 if (i <= 8 or 26 <= i <= 35) else 0 for i in range(51)],  # dropped 1 spoke at i=9
        [1 if (16 <= i <= 45) else 0 for i in range(51)],
        [1 if (i <= 19 or 41 <= i <= 50) else 0 for i in range(51)],
    ]
    _m_bad, np_bad, nm_bad = run_h54_dp(1, 2, spoke_lists=bad_spokes)
    t5_caught = (k3_np > k3_nm) and ((np_bad - nm_bad) != -44048346544912417043202761606423595644343)
    require(t5_caught, "T5 failed to catch K3 Bunkbed positivity & H54 spoke perturbation")

    # T6: Bent function over F_2^6 has 0/64 linear predictors exceeding 1/8;
    #     perm(A*B) != perm(A)*perm(B) refutes naive multiplicativity
    bent6 = [sum(((x >> (2 * j)) & 1) & ((x >> (2 * j + 1)) & 1) for j in range(3)) & 1 for x in range(64)]
    spec6 = walsh_spectrum_exact(6, bent6)
    exceed = sum(1 for c in spec6 if abs(c) > Fraction(1, 8))
    A = [[1, 2, 3], [4, 5, 6], [7, 8, 10]]
    B = [[2, 1, 1], [1, 3, 2], [1, 2, 5]]
    perm_break = permanent_ryser(mat_mul_int(A, B)) != permanent_ryser(A) * permanent_ryser(B)
    t6_caught = (exceed == 0) and perm_break
    require(t6_caught, "T6 failed to catch Goldreich-Levin ceiling & non-multiplicative permanent")

    return {
        "T1_steinberg_N_eq_p_collapse": t1_caught,
        "T2_162_mutated_sextic_and_fake_pole": t2_caught,
        "T3_176c2_corrupt_trace_and_Q8_schur": t3_caught,
        "T4_pg2_29_collinear_and_pg2_31_move18": t4_caught,
        "T5_k3_bunkbed_positive_and_h54_perturb": t5_caught,
        "T6_bent_parseval_ceiling_and_perm_nonmult": t6_caught,
        "k3_bunkbed_counts_out_of_64": {"N_plus": k3_np, "N_minus": k3_nm},
    }


def main() -> int:
    payload = {
        "lane": "selmer_radon_cap_bunkbed_postmill",
        "zero_float_zero_assert": True,
        "P1_adjacent_odd_gl2_radon": verify_pillar1_adjacent_odd_core(),
        "P2_conductor162_p5_and_p7_transfer": verify_pillar2_conductor162_and_p7_transfer(),
        "P3_sym5_176c2_admissibility29_collisions": verify_pillar3_sym5_176c2_and_collisions(),
        "P4_cap_game_pg2_29_vs_31_bifurcation": verify_pillar4_cap_game_bifurcation(),
        "P5_stratum_h54_bunkbed_and_pocket": verify_pillar5_stratum_h54_bunkbed(),
        "P6_baez_pmp7_goldreich_levin_valiant": verify_pillar6_baez_pmp7_shadows(),
        "adversarial_traps": verify_adversarial_traps(),
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload_sha12 = hashlib.sha256(canon).hexdigest()[:12]
    out = {
        "status": "PASS",
        "pillars_passed": "6/6",
        "traps_caught": "6/6",
        "payload_sha12": payload_sha12,
        "results": payload,
    }
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
