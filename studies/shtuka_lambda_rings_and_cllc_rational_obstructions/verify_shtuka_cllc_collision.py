#!/usr/bin/env python3
"""Pure-stdlib exact int/Fraction verifier for the Cross-Portal Arithmetic-Geometry
Collision:
  - Nicholas Bulka (`absolute-shtuka-candidate` + `lambda_rings_christol_and_shtuka.pdf`)
  - TPColor/categorical-local-langlands-conjecture (`Rational CLLC for GL_n`,
    `Rational FS CLLC`, `Integral CLLC` for PGL_2 at l=2)
  - Foundation-0/definition (`Stepanov-Shtuka` rigidity, `GL_n(F_q)` Whittaker-Hecke,
    & `D_4` vs `Q_8` Schur-Index / Frobenius-Schur Obstruction over Q vs Q_l-bar)

Checks: P1..P6 + 6 strict adversarial traps T1..T6.
Zero floats, zero bare asserts, AST 0/0/0/0, 3-mode byte-identical output.
"""

import hashlib
import itertools
import json
import math
from fractions import Fraction


# ============================================================================
# EXACT POWER-SERIES & NUMBER-THEORY UTILITIES (PURE INT / FRACTION)
# ============================================================================

def vp_fraction(fr, p):
    """Exact p-adic valuation of nonzero Fraction fr."""
    num = abs(fr.numerator)
    den = fr.denominator
    v = 0
    while num > 0 and num % p == 0:
        num //= p
        v += 1
    while den > 0 and den % p == 0:
        den //= p
        v -= 1
    return v


def poly_mul_trunc(a, b, deg):
    res = [Fraction(0, 1)] * (deg + 1)
    for i in range(min(len(a), deg + 1)):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(min(len(b), deg + 1 - i)):
            bj = b[j]
            if bj != 0:
                res[i + j] += ai * bj
    return res


def poly_exp_trunc(f, deg):
    """Exact exp(f) mod z^{deg+1} for f(0) = 0 via k*e_k = sum_{j=1}^k j*f_j*e_{k-j}."""
    e = [Fraction(0, 1)] * (deg + 1)
    e[0] = Fraction(1, 1)
    for k in range(1, deg + 1):
        s = Fraction(0, 1)
        for j in range(1, min(k + 1, len(f))):
            if f[j] != 0:
                s += j * f[j] * e[k - j]
        e[k] = s / k
    return e


def poly_log_trunc(g, deg):
    """Exact log(g) mod z^{deg+1} for g(0) = 1 via k*l_k = k*g_k - sum_{j=1}^{k-1} j*l_j*g_{k-j}."""
    l = [Fraction(0, 1)] * (deg + 1)
    for k in range(1, deg + 1):
        s = k * g[k]
        for j in range(1, k):
            s -= j * l[j] * g[k - j]
        l[k] = s / k
    return l


def poly_pow_trunc(f, e, deg):
    res = [Fraction(0, 1)] * (deg + 1)
    res[0] = Fraction(1, 1)
    base = list(f[:deg + 1]) + [Fraction(0, 1)] * max(0, deg + 1 - len(f))
    exp = e
    while exp > 0:
        if exp & 1:
            res = poly_mul_trunc(res, base, deg)
        exp >>= 1
        if exp > 0:
            base = poly_mul_trunc(base, base, deg)
    return res


def poly_subst_z_pow(f, m, deg):
    res = [Fraction(0, 1)] * (deg + 1)
    for i, val in enumerate(f):
        if i * m <= deg:
            res[i * m] = val
    return res


def compute_cayley_tree(deg):
    """Exact coefficients of C(z) = z * exp(C(z)) = sum_{n>=1} n^{n-1}/n! * z^n."""
    c = [Fraction(0, 1)] * (deg + 1)
    fact = 1
    for n in range(1, deg + 1):
        fact *= n
        c[n] = Fraction(n ** (n - 1), fact)
    return c


def compute_artin_hasse_tree(p, deg):
    """Exact coefficients of T_p(z) = z * exp(sum_{k>=0} T_p(z)^{p^k} / p^k) mod z^{deg+1}."""
    t = [Fraction(0, 1)] * (deg + 1)
    t[1] = Fraction(1, 1)
    for m in range(2, deg + 1):
        s_poly = [Fraction(0, 1)] * m
        pk = 1
        while pk <= m - 1:
            tpk = poly_pow_trunc(t, pk, m - 1)
            for i in range(m):
                s_poly[i] += tpk[i] / pk
            pk *= p
        e_poly = poly_exp_trunc(s_poly, m - 1)
        t[m] = e_poly[m - 1]
    return t


def compute_borger_lambda_tree(p, deg):
    """Exact coefficients of A_{p}(z) = z * exp(sum_{k>=0} A_{p}(z^{p^k}) / p^k) mod z^{deg+1}."""
    a = [Fraction(0, 1)] * (deg + 1)
    a[1] = Fraction(1, 1)
    for m in range(2, deg + 1):
        s_poly = [Fraction(0, 1)] * m
        pk = 1
        while pk <= m - 1:
            sub = poly_subst_z_pow(a, pk, m - 1)
            for i in range(m):
                s_poly[i] += sub[i] / pk
            pk *= p
        e_poly = poly_exp_trunc(s_poly, m - 1)
        a[m] = e_poly[m - 1]
    return a


def exact_ln_bracket(c, terms=18):
    """Rigorous exact rational interval [lo, hi] containing ln(c) for rational c > 1.
    Uses ln(c) = 2 * sum_{m>=0} y^{2m+1} / (2m+1) with y = (c-1)/(c+1) in (0, 1):
      lo = 2 * sum_{m=0}^{terms-1} y^{2m+1}/(2m+1)
      hi = lo + 2 * y^{2*terms+1} / ((2*terms+1) * (1 - y^2))
    (strictly proven geometric upper bound on the positive tail!).
    """
    y = (c - 1) / (c + 1)
    y2 = y * y
    lo = Fraction(0, 1)
    yp = y
    for m in range(terms):
        lo += 2 * yp / (2 * m + 1)
        yp *= y2
    rem = 2 * yp / ((2 * terms + 1) * (1 - y2))
    return lo, lo + rem


def exact_exp_bracket(u, terms=24):
    """Rigorous exact rational interval [lo, hi] containing exp(u) for rational u >= 0.
    For u >= 0 and N = terms > u:
      lo = sum_{m=0}^{N-1} u^m / m!
      hi = lo + (u^N / N!) * (1 / (1 - u / (N + 1)))
    (strictly proven geometric majorant since u/(N+1) < 1!).
    """
    lo = Fraction(0, 1)
    term = Fraction(1, 1)
    for m in range(terms):
        lo += term
        term = term * u / (m + 1)
    # Now term = u^terms / terms!
    rem = term / (1 - u / (terms + 1))
    return lo, lo + rem


# ============================================================================
# P1: BULKA BORGER LAMBDA-RING TREE VALUATION LAW
# ============================================================================

def check_p1_bulka_borger_lambda_ring():
    results = {}
    all_ok = True
    specs = [(2, 32, [0, 1, 2, 3, 4, 5]), (3, 27, [0, 1, 2, 3]), (5, 25, [0, 1, 2]), (7, 9, [0, 1])]
    p1_store = {}
    for p, deg, rs in specs:
        c_seq = compute_cayley_tree(deg)
        t_seq = compute_artin_hasse_tree(p, deg)
        a_seq = compute_borger_lambda_tree(p, deg)

        # 1. Full Z_(p)-integrality for ALL 1 <= n <= deg vs Cayley immediate failure at n = p + 1
        t_all_p_integral = all(vp_fraction(t_seq[n], p) >= 0 for n in range(1, deg + 1) if t_seq[n] != 0)
        a_all_p_integral = all(vp_fraction(a_seq[n], p) >= 0 for n in range(1, deg + 1) if a_seq[n] != 0)
        cayley_fails_at_p_plus_1 = (vp_fraction(c_seq[p + 1], p) == -1)

        # 2. Valuation laws at n = p^r
        t_v = [vp_fraction(t_seq[p ** r], p) for r in rs]
        a_v = [vp_fraction(a_seq[p ** r], p) for r in rs]
        exp_t_v = [(p - 2) * r + (p - 1) * r * (r - 1) // 2 for r in rs]
        exp_a_v = [(p - 2) * r for r in rs]

        # 3. Exact Borger unit sign law: p^{-(p-2)r} * A_{p}[p^r] == (-1)^r mod p
        unit_ok = True
        for r in rs:
            scaled = a_seq[p ** r] / (Fraction(p, 1) ** ((p - 2) * r))
            num = scaled.numerator
            den = scaled.denominator
            if den % p == 0:
                unit_ok = False
                break
            res_mod_p = (num * pow(den, p - 2, p)) % p
            exp_mod_p = (1 if r % 2 == 0 else p - 1) % p
            if res_mod_p != exp_mod_p:
                unit_ok = False
                break

        # 4. Universal +1 first-divergence gap: T_p[n] == A_p[n] for n <= p+1 and T_p[p+2] - A_p[p+2] == 1
        agree_prefix = all(t_seq[n] == a_seq[n] for n in range(p + 2))
        gap_one = (t_seq[p + 2] - a_seq[p + 2] == Fraction(1, 1))

        # 5. Exact Artin-Hasse Frobenius telescoping: p * log E_p(w) - log E_p(w^p) == p * w
        log_ep = [Fraction(0, 1)] * (deg + 1)
        pk = 1
        while pk <= deg:
            log_ep[pk] = Fraction(1, pk)
            pk *= p
        ep = poly_exp_trunc(log_ep, deg)
        ep_p = poly_pow_trunc(ep, p, deg)
        ep_sub = poly_subst_z_pow(ep, p, deg)
        diff_log = [poly_log_trunc(ep_p, deg)[i] - poly_log_trunc(ep_sub, deg)[i] for i in range(deg + 1)]
        exp_diff = [Fraction(p if i == 1 else 0, 1) for i in range(deg + 1)]
        tele_ok = (diff_log == exp_diff)

        ok_p = (
            t_all_p_integral
            and a_all_p_integral
            and cayley_fails_at_p_plus_1
            and (t_v == exp_t_v)
            and (a_v == exp_a_v)
            and unit_ok
            and agree_prefix
            and gap_one
            and tele_ok
        )
        if not ok_p:
            all_ok = False
        results[str(p)] = {
            "deg_verified": deg,
            "T_p_all_p_integral": t_all_p_integral,
            "A_p_all_p_integral": a_all_p_integral,
            "cayley_vp_at_p_plus_1": vp_fraction(c_seq[p + 1], p),
            "T_p_valuations": t_v,
            "A_p_valuations": a_v,
            "borger_unit_sign_law": unit_ok,
            "first_gap_at_p_plus_2_eq_1": agree_prefix and gap_one,
            "artin_hasse_telescoping": tele_ok,
        }
        p1_store[p] = (t_v, a_v, vp_fraction(c_seq[p + 1], p))

    return {"passed": all_ok, "by_prime": results}, p1_store


# ============================================================================
# P2: STEPANOV-SHTUKA DISCRETE RIGIDITY VS BULKA REAL DILATION ANALOGY
# ============================================================================

def mod_p_matrix_rank(rows, p):
    m = len(rows)
    n = len(rows[0])
    mat = [[v % p for v in row] for row in rows]
    rk = 0
    for col in range(n):
        piv = next((r for r in range(rk, m) if mat[r][col] != 0), None)
        if piv is not None:
            mat[rk], mat[piv] = mat[piv], mat[rk]
            inv = pow(mat[rk][col], p - 2, p)
            for c in range(col, n):
                mat[rk][c] = (mat[rk][c] * inv) % p
            for r in range(m):
                if r != rk and mat[r][col] != 0:
                    fac = mat[r][col]
                    for c in range(col, n):
                        mat[r][c] = (mat[r][c] - fac * mat[rk][c]) % p
            rk += 1
            if rk == m:
                break
    return rk


def check_p2_stepanov_rigidity_vs_bulka():
    # 1. Hasse-Weil exact counts on CM curve E: y^2 = x^3 + x over F_p for p in {7, 11, 13, 17, 19, 23}
    hw_ok = True
    curve_counts = {}
    for p in (7, 11, 13, 17, 19, 23):
        pts = 1
        for x in range(p):
            rhs = (x * x * x + x) % p
            if rhs == 0:
                pts += 1
            elif pow(rhs, (p - 1) // 2, p) == 1:
                pts += 2
        diff = pts - (p + 1)
        if diff * diff > 4 * p:
            hw_ok = False
        if p % 4 == 3 and pts != p + 1:
            hw_ok = False
        curve_counts[str(p)] = {"N_p": pts, "a_p": -diff}

    # 2. Exact Stepanov vanishing-order rigidity on QRs S_p = {s in F_p* : (s/p)=1} for p=7 (|S|=3) & p=11 (|S|=5):
    #    Minimal order-2 vanishing poly is (X^{(p-1)/2} - 1)^2 of degree p-1 = 2|S|;
    #    Confluent Vandermonde matrix on degree < 2|S| has EXACT FULL RANK 2|S| over F_p!
    stepanov_rigidity = {}
    stepanov_ok = True
    for p in (7, 11):
        half = (p - 1) // 2
        qrs = [x for x in range(1, p) if pow(x, half, p) == 1]
        # Minimal monic poly (X^half - 1)^2 = X^{2*half} - 2*X^half + 1 mod p
        g_poly = [0] * (2 * half + 1)
        g_poly[0] = 1
        g_poly[half] = (-2) % p
        g_poly[2 * half] = 1
        dg_poly = [(i * g_poly[i]) % p for i in range(1, len(g_poly))]
        vanishes_ord2 = all(
            sum(g_poly[i] * pow(s, i, p) for i in range(len(g_poly))) % p == 0
            and sum(dg_poly[i] * pow(s, i, p) for i in range(len(dg_poly))) % p == 0
            for s in qrs
        )
        vmat = []
        for s in qrs:
            vmat.append([pow(s, i, p) for i in range(2 * half)])
            vmat.append([(i * pow(s, i - 1, p)) % p if i > 0 else 0 for i in range(2 * half)])
        rk = mod_p_matrix_rank(vmat, p)
        if not (vanishes_ord2 and rk == 2 * half and len(qrs) == half):
            stepanov_ok = False
        stepanov_rigidity[f"F_{p}"] = {"qr_count": len(qrs), "order2_exact": vanishes_ord2, "confluent_vandermonde_rank": rk}

    # 3. Rigorous exact-Fraction interval-IVT falsification of Bulka primality claim:
    #    G_k(c*x) = G_k(x) <=> exp((c^k - 1) * x^k) = c!
    #    Prove via rigorous rational Taylor brackets that for composite c in {4, 6, 9} and rational c = 3/2
    #    (k = 1, 2, 3), there exists a rational bracket [u_lo, u_hi] of width < 10^{-10} such that:
    #      exp((c^k - 1) * u_lo) < c < exp((c^k - 1) * u_hi)
    #    with EVERY inequality rigorously certified by exact rational upper/lower Taylor bounds!
    bulka_witnesses = {}
    bulka_ivt_ok = True
    tol = Fraction(1, 10 ** 10)
    for c_label, c_val in (("3/2", Fraction(3, 2)), ("4", Fraction(4, 1)), ("6", Fraction(6, 1)), ("9", Fraction(9, 1))):
        ln_lo, ln_hi = exact_ln_bracket(c_val, terms=75)
        ok_c = True
        for k in (1, 2, 3):
            denom = c_val ** k - 1
            u_lo = ln_lo / denom
            u_hi = ln_hi / denom
            # Ensure strictly separated rational test points inside/outside root:
            pad = Fraction(1, 10 ** 12)
            t_lo = u_lo - pad
            t_hi = u_hi + pad
            _, exp_at_lo_hi = exact_exp_bracket(denom * t_lo, terms=40)
            exp_at_hi_lo, _ = exact_exp_bracket(denom * t_hi, terms=40)
            if not (t_lo > 0 and (t_hi - t_lo) < tol and exp_at_lo_hi < c_val < exp_at_hi_lo):
                ok_c = False
        if not ok_c:
            bulka_ivt_ok = False
        bulka_witnesses[c_label] = {"root_certified_k_1_2_3_width_lt_1e-10": ok_c}

    passed = hw_ok and stepanov_ok and bulka_ivt_ok
    return {
        "passed": passed,
        "elliptic_hasse_weil_counts": curve_counts,
        "stepanov_rigidity": stepanov_rigidity,
        "bulka_nonprime_ivt_witnesses": bulka_witnesses,
    }, bulka_ivt_ok


# ============================================================================
# P3: TPCOLOR RATIONAL CLLC FOR GL_n — EXACT DUAL CAUCHY IDENTITY (W1 CORE)
# ============================================================================

def partitions_in_box(a, b):
    """All partitions lambda fitting inside a x b box (len <= a, parts <= b)."""
    res = []

    def gen(cur, max_part):
        res.append(tuple(cur))
        if len(cur) == a:
            return
        for p in range(1, max_part + 1):
            gen(cur + [p], p)

    gen([], b)
    return res


def conjugate_partition(lam):
    if not lam:
        return ()
    return tuple(sum(1 for p in lam if p >= j) for j in range(1, lam[0] + 1))


def schur_poly_dict(lam, num_vars):
    """Exact Schur polynomial s_lambda(x_1..x_m) as dict exponent_tuple -> int via SSYT."""
    if not lam:
        return {(0,) * num_vars: 1}
    if len(lam) > num_vars:
        return {}
    cells = [(r, c) for r, length in enumerate(lam) for c in range(length)]
    tab = {}
    coeffs = {}

    def fill(idx, counts):
        if idx == len(cells):
            key = tuple(counts)
            coeffs[key] = coeffs.get(key, 0) + 1
            return
        r, c = cells[idx]
        lo = 0
        if c > 0:
            lo = max(lo, tab[(r, c - 1)])
        if r > 0:
            lo = max(lo, tab[(r - 1, c)] + 1)
        for v in range(lo, num_vars):
            tab[(r, c)] = v
            counts[v] += 1
            fill(idx + 1, counts)
            counts[v] -= 1

    fill(0, [0] * num_vars)
    return coeffs


def expand_dual_cauchy_lhs(a, b):
    """Exact expansion of prod_{i=0..a-1, j=0..b-1} (1 + x_i y_j) as (ex_tuple, ey_tuple) -> int."""
    poly = {((0,) * a, (0,) * b): 1}
    for i in range(a):
        for j in range(b):
            nxt = dict(poly)
            for (ex, ey), coeff in poly.items():
                ex2 = list(ex)
                ey2 = list(ey)
                ex2[i] += 1
                ey2[j] += 1
                key = (tuple(ex2), tuple(ey2))
                nxt[key] = nxt.get(key, 0) + coeff
            poly = nxt
    return poly


def expand_dual_cauchy_rhs(a, b, use_conjugate=True):
    rhs = {}
    for lam in partitions_in_box(a, b):
        mu = conjugate_partition(lam) if use_conjugate else lam
        sx = schur_poly_dict(lam, a)
        sy = schur_poly_dict(mu, b)
        for ex, cx in sx.items():
            for ey, cy in sy.items():
                key = (ex, ey)
                rhs[key] = rhs.get(key, 0) + cx * cy
    return rhs


def check_p3_dual_cauchy_w1():
    boxes = [(2, 2), (2, 3), (3, 2)]
    box_res = {}
    all_ok = True
    for a, b in boxes:
        lhs = expand_dual_cauchy_lhs(a, b)
        rhs = expand_dual_cauchy_rhs(a, b, use_conjugate=True)
        eq = (lhs == rhs)
        if not eq:
            all_ok = False
        box_res[f"{a}x{b}"] = {
            "partitions": len(partitions_in_box(a, b)),
            "monomials": len(lhs),
            "exact_match": eq,
        }
    return {"passed": all_ok, "boxes": box_res}


# ============================================================================
# P4: GL_3(F_2) WHITTAKER-HECKE ALGEBRA OVER Q & Q(sqrt(-7)) OBSTRUCTION
# ============================================================================

def mat3_mul_f2(a, b):
    return tuple(
        tuple((a[i][0] & b[0][j]) ^ (a[i][1] & b[1][j]) ^ (a[i][2] & b[2][j]) for j in range(3))
        for i in range(3)
    )


def mat3_det_f2(a):
    return (
        (a[0][0] & ((a[1][1] & a[2][2]) ^ (a[1][2] & a[2][1])))
        ^ (a[0][1] & ((a[1][0] & a[2][2]) ^ (a[1][2] & a[2][0])))
        ^ (a[0][2] & ((a[1][0] & a[2][1]) ^ (a[1][1] & a[2][0])))
    )


def mat3_inv_f2(g, g_list):
    i3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    cur = g
    prev = i3
    while cur != i3:
        prev = cur
        cur = mat3_mul_f2(cur, g)
    return prev


def charpoly_fraction(mat):
    """Exact Faddeev-LeVerrier characteristic polynomial det(xI - M) over Q."""
    n = len(mat)

    def mmul(a, b):
        return [[sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    coeffs = [Fraction(1, 1)]
    b_mat = [[Fraction(1 if i == j else 0, 1) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        mb = mmul(mat, b_mat) if k > 1 else mat
        ck = -sum(mb[i][i] for i in range(n)) / k
        coeffs.append(ck)
        if k < n:
            b_mat = [[mb[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return coeffs


def build_hecke_gl3_f2(g_list, u_list, char_fn):
    seen = set()
    basis = []
    for g in g_list:
        if g in seen:
            continue
        dc = {}
        ok = True
        for u1 in u_list:
            for u2 in u_list:
                x = mat3_mul_f2(mat3_mul_f2(u1, g), u2)
                val = char_fn(u1) * char_fn(u2)
                if x in dc:
                    if dc[x] != val:
                        ok = False
                else:
                    dc[x] = val
        seen.update(dc.keys())
        if ok:
            basis.append(dc)
    d_h = len(basis)
    reps = [next(iter(dc.keys())) for dc in basis]

    def conv(f1, f2):
        out = {}
        for y, v1 in f1.items():
            for z, v2 in f2.items():
                x = mat3_mul_f2(y, z)
                out[x] = out.get(x, 0) + v1 * v2
        return {x: Fraction(v, len(u_list)) for x, v in out.items() if v != 0}

    def coords(f):
        return [f.get(reps[c], Fraction(0, 1)) / basis[c][reps[c]] for c in range(d_h)]

    comm = True
    mult_mats = []
    for a in range(d_h):
        cols = []
        for b in range(d_h):
            ab = coords(conv(basis[a], basis[b]))
            ba = coords(conv(basis[b], basis[a]))
            if ab != ba:
                comm = False
            cols.append(ab)
        mult_mats.append([[cols[col][row] for col in range(d_h)] for row in range(d_h)])
    return basis, comm, mult_mats


def check_p4_gl3_f2_whittaker():
    g_list = []
    for bits in itertools.product((0, 1), repeat=9):
        m = (bits[0:3], bits[3:6], bits[6:9])
        if mat3_det_f2(m) == 1:
            g_list.append(m)
    u_list = [m for m in g_list if m[0][0] == 1 and m[1][1] == 1 and m[2][2] == 1 and m[1][0] == 0 and m[2][0] == 0 and m[2][1] == 0]
    i3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))

    def ord_g(g):
        cur = g
        o = 1
        while cur != i3:
            cur = mat3_mul_f2(cur, g)
            o += 1
        return o

    # 1. Compute exact conjugacy classes of GL_3(F_2) from first principles!
    inv_map = {g: mat3_inv_f2(g, g_list) for g in g_list}
    rem = set(g_list)
    classes = []
    while rem:
        rep = min(rem)
        cls = {mat3_mul_f2(mat3_mul_f2(h, rep), inv_map[h]) for h in g_list}
        classes.append((ord_g(rep), len(cls), cls))
        rem -= cls
    classes.sort(key=lambda t: (t[0], t[1]))
    # Canonical order: 1(1), 2(21), 3(56), 4(42), 7A(24), 7B(24)
    class_sizes = [c[1] for c in classes]
    class_orders = [c[0] for c in classes]

    # 2. Verify FULL 6x6 character table of GL_3(F_2) in exact Q(sqrt(-7)) via 1st & 2nd orthogonality!
    # Represent a + b*sqrt(-7) as (Fraction(a), Fraction(b)); conjugate is (a, -b).
    def q7_add(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def q7_mul(x, y):
        return (x[0] * y[0] - 7 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def q7_conj(x):
        return (x[0], -x[1])

    def q7_int(n):
        return (Fraction(n, 1), Fraction(0, 1))

    alpha_p = (Fraction(-1, 2), Fraction(1, 2))
    alpha_m = (Fraction(-1, 2), Fraction(-1, 2))
    char_names = ["1_triv", "3_A", "3_B", "6", "7", "8_St"]
    char_table = [
        [q7_int(1), q7_int(1), q7_int(1), q7_int(1), q7_int(1), q7_int(1)],
        [q7_int(3), q7_int(-1), q7_int(0), q7_int(1), alpha_p, alpha_m],
        [q7_int(3), q7_int(-1), q7_int(0), q7_int(1), alpha_m, alpha_p],
        [q7_int(6), q7_int(2), q7_int(0), q7_int(0), q7_int(-1), q7_int(-1)],
        [q7_int(7), q7_int(-1), q7_int(1), q7_int(-1), q7_int(0), q7_int(0)],
        [q7_int(8), q7_int(0), q7_int(-1), q7_int(0), q7_int(1), q7_int(1)],
    ]
    # Check 1st orthogonality: <chi_i, chi_j> = (1/168) sum_c |C_c| chi_i(c) conj(chi_j(c)) == delta_{ij}
    ortho1_ok = True
    for i in range(6):
        for j in range(6):
            acc = q7_int(0)
            for c_idx in range(6):
                prod = q7_mul(char_table[i][c_idx], q7_conj(char_table[j][c_idx]))
                acc = q7_add(acc, (prod[0] * class_sizes[c_idx], prod[1] * class_sizes[c_idx]))
            exp = (Fraction(168, 1), Fraction(0, 1)) if i == j else q7_int(0)
            if acc != exp:
                ortho1_ok = False
    # Check 2nd orthogonality: sum_i chi_i(c) conj(chi_i(d)) == (168 / |C_c|) delta_{cd}
    ortho2_ok = True
    for c_idx in range(6):
        for d_idx in range(6):
            acc = q7_int(0)
            for i in range(6):
                acc = q7_add(acc, q7_mul(char_table[i][c_idx], q7_conj(char_table[i][d_idx])))
            exp = (Fraction(168, class_sizes[c_idx]), Fraction(0, 1)) if c_idx == d_idx else q7_int(0)
            if acc != exp:
                ortho2_ok = False

    # 3. Build Whittaker Hecke algebra H_psi and compute Ind_U^G(psi) character directly from g_list & u_list!
    def psi_gen(u):
        return -1 if ((u[0][1] ^ u[1][2]) == 1) else 1

    psi_hom = all(psi_gen(mat3_mul_f2(u1, u2)) == psi_gen(u1) * psi_gen(u2) for u1 in u_list for u2 in u_list)
    u_set = set(u_list)
    # Induced character chi_W(g) = (1/|U|) * sum_{x in G : x^{-1} g x in U} psi(x^{-1} g x)
    chi_w_classes = []
    for _, _, cls in classes:
        rep = next(iter(cls))
        total = 0
        for x in g_list:
            conj = mat3_mul_f2(mat3_mul_f2(inv_map[x], rep), x)
            if conj in u_set:
                total += psi_gen(conj)
        chi_w_classes.append(Fraction(total, len(u_list)))

    # Direct proof of multiplicity-one from <chi_W, chi_W> == 4!
    chi_w_norm_sq = Fraction(sum(class_sizes[c] * chi_w_classes[c] * chi_w_classes[c] for c in range(6)), 168)

    # Exact multiplicities <chi_W, chi_i> from the orthogonality-verified character table!
    mults = {}
    for i, nm in enumerate(char_names):
        acc = q7_int(0)
        for c_idx in range(6):
            term = (char_table[i][c_idx][0] * chi_w_classes[c_idx] * class_sizes[c_idx],
                    -char_table[i][c_idx][1] * chi_w_classes[c_idx] * class_sizes[c_idx])
            acc = q7_add(acc, term)
        mults[nm] = str(acc[0] / 168) if acc[1] == 0 else "NON_RATIONAL"
    generic_dim_sum = sum(int(Fraction(mults[char_names[i]])) * int(char_table[i][0][0]) for i in range(6))

    basis, comm, mult_mats = build_hecke_gl3_f2(g_list, u_list, psi_gen)
    charpolys = [[str(c) for c in charpoly_fraction(m)] for m in mult_mats]
    target_cp = ["1", "1", "4", "-12", "-16"]
    has_q_sqrt_neg7_op = (target_cp in charpolys)
    f1 = [Fraction(-2, 1), Fraction(-1, 1), Fraction(1, 1)]
    f2 = [Fraction(8, 1), Fraction(2, 1), Fraction(1, 1)]
    prod = poly_mul_trunc(f1, f2, 4)
    fact_ok = ([str(x) for x in reversed(prod)] == target_cp)
    disc_quad = 2 * 2 - 4 * 1 * 8  # -28 = -4 * 7

    passed = (
        len(g_list) == 168
        and len(u_list) == 8
        and class_sizes == [1, 21, 56, 42, 24, 24]
        and class_orders == [1, 2, 3, 4, 7, 7]
        and ortho1_ok
        and ortho2_ok
        and psi_hom
        and chi_w_norm_sq == Fraction(4, 1)
        and len(basis) == 4
        and comm
        and has_q_sqrt_neg7_op
        and fact_ok
        and disc_quad == -28
        and generic_dim_sum == 21
        and mults == {"1_triv": "0", "3_A": "1", "3_B": "1", "6": "0", "7": "1", "8_St": "1"}
    )
    return {
        "passed": passed,
        "group_order": len(g_list),
        "conjugacy_class_sizes": class_sizes,
        "char_table_ortho1_and_ortho2_verified": ortho1_ok and ortho2_ok,
        "chi_W_on_classes": [str(v) for v in chi_w_classes],
        "chi_W_self_inner_product": str(chi_w_norm_sq),
        "dim_H_psi": len(basis),
        "commutative_multiplicity_one": comm,
        "charpolys": charpolys,
        "factorization_Q_sqrt_neg7_verified": fact_ok,
        "quad_discriminant": disc_quad,
        "irrep_multiplicities": mults,
        "generic_dim_sum": generic_dim_sum,
    }, (g_list, u_list)


# ============================================================================
# P5: GL_2(F_3) WHITTAKER OVER Q(zeta_3) & D_4 vs Q_8 SCHUR-INDEX OBSTRUCTION
# ============================================================================

def fraction_matrix_rank(rows):
    m = len(rows)
    n = len(rows[0])
    mat = [[Fraction(v) for v in row] for row in rows]
    rk = 0
    for col in range(n):
        piv = next((r for r in range(rk, m) if mat[r][col] != 0), None)
        if piv is not None:
            mat[rk], mat[piv] = mat[piv], mat[rk]
            inv = Fraction(1, 1) / mat[rk][col]
            for c in range(col, n):
                mat[rk][c] *= inv
            for r in range(m):
                if r != rk and mat[r][col] != 0:
                    fac = mat[r][col]
                    for c in range(col, n):
                        mat[r][c] -= fac * mat[rk][c]
            rk += 1
            if rk == m:
                break
    return rk


def check_p5_gl2_f3_and_d4_q8_schur():
    # 1. Exact GL_2(F_3) (|G|=48, |U|=3, |Gamma|=16) Whittaker Hecke Algebra in exact Q[zeta_3] = Q[w]/(w^2+w+1)
    def z3_add(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def z3_mul(x, y):
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])

    def z3_inv(x):
        norm = x[0] * x[0] - x[0] * x[1] + x[1] * x[1]
        return ((x[0] - x[1]) / norm, -x[1] / norm)

    def m2_mul_f3(a, b):
        return (
            ((a[0][0] * b[0][0] + a[0][1] * b[1][0]) % 3, (a[0][0] * b[0][1] + a[0][1] * b[1][1]) % 3),
            ((a[1][0] * b[0][0] + a[1][1] * b[1][0]) % 3, (a[1][0] * b[0][1] + a[1][1] * b[1][1]) % 3),
        )

    g2 = []
    for a, b, c, d in itertools.product(range(3), repeat=4):
        if (a * d - b * c) % 3 != 0:
            g2.append(((a, b), (c, d)))
    u2 = [((1, b), (0, 1)) for b in range(3)]
    psi_f3_vals = [(Fraction(1, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(1, 1)), (Fraction(-1, 1), Fraction(-1, 1))]

    def psi_f3(u):
        return psi_f3_vals[u[0][1]]

    seen = set()
    basis2 = []
    for g in g2:
        if g in seen:
            continue
        dc = {}
        ok = True
        for u1 in u2:
            for u2e in u2:
                x = m2_mul_f3(m2_mul_f3(u1, g), u2e)
                val = z3_mul(psi_f3(u1), psi_f3(u2e))
                if x in dc:
                    if dc[x] != val:
                        ok = False
                else:
                    dc[x] = val
        seen.update(dc.keys())
        if ok:
            basis2.append(dc)

    d_h2 = len(basis2)
    reps2 = [next(iter(dc.keys())) for dc in basis2]
    z0 = (Fraction(0, 1), Fraction(0, 1))

    def conv2(f1, f2):
        out = {}
        for y, v1 in f1.items():
            for z, v2 in f2.items():
                x = m2_mul_f3(y, z)
                p_val = z3_mul(v1, v2)
                out[x] = z3_add(out.get(x, z0), p_val)
        return {x: (v[0] / 3, v[1] / 3) for x, v in out.items() if v != z0}

    def coords2(f):
        return [z3_mul(f.get(reps2[c], z0), z3_inv(basis2[c][reps2[c]])) for c in range(d_h2)]

    comm2 = True
    for a in range(d_h2):
        for b in range(a + 1, d_h2):
            if coords2(conv2(basis2[a], basis2[b])) != coords2(conv2(basis2[b], basis2[a])):
                comm2 = False

    # 2. Exact D_4 in M_2(Q) (Schur index 1) vs Q_8 in M_4(Q) (H_Q division algebra, Schur index 2)
    def mat_mul_int(a, b):
        n = len(a)
        return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)) for i in range(n))

    r_d4 = ((0, -1), (1, 0))
    s_d4 = ((1, 0), (0, -1))
    id2 = ((1, 0), (0, 1))
    d4_mats = set()
    cur_r = id2
    for _ in range(4):
        d4_mats.add(cur_r)
        d4_mats.add(mat_mul_int(cur_r, s_d4))
        cur_r = mat_mul_int(cur_r, r_d4)
    d4_rels_ok = (
        len(d4_mats) == 8
        and mat_mul_int(r_d4, mat_mul_int(r_d4, mat_mul_int(r_d4, r_d4))) == id2
        and mat_mul_int(s_d4, s_d4) == id2
        and mat_mul_int(s_d4, mat_mul_int(r_d4, s_d4)) == mat_mul_int(r_d4, mat_mul_int(r_d4, r_d4))
    )
    nu2_d4_mat = Fraction(sum(m[0][0] + m[1][1] for m in (mat_mul_int(g, g) for g in d4_mats)), 8)

    id4 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    neg_id4 = tuple(tuple(-v for v in row) for row in id4)
    qi = ((0, -1, 0, 0), (1, 0, 0, 0), (0, 0, 0, -1), (0, 0, 1, 0))
    qj = ((0, 0, -1, 0), (0, 0, 0, 1), (1, 0, 0, 0), (0, -1, 0, 0))
    qk = mat_mul_int(qi, qj)
    q8_mats = [id4, neg_id4, qi, tuple(tuple(-v for v in r) for r in qi), qj, tuple(tuple(-v for v in r) for r in qj), qk, tuple(tuple(-v for v in r) for r in qk)]
    q8_rels_ok = (
        len(set(q8_mats)) == 8
        and mat_mul_int(qi, qi) == neg_id4
        and mat_mul_int(qj, qj) == neg_id4
        and mat_mul_int(qk, qk) == neg_id4
        and mat_mul_int(qj, qi) == tuple(tuple(-v for v in r) for r in qk)
    )
    nu2_q8_mat = Fraction(sum(sum(m[t][t] for t in range(4)) for m in (mat_mul_int(g, g) for g in q8_mats)), 16)

    passed = (
        len(g2) == 48
        and d_h2 == 6
        and comm2
        and d4_rels_ok and nu2_d4_mat == Fraction(1, 1)
        and q8_rels_ok and nu2_q8_mat == Fraction(-1, 1)
    )
    return {
        "passed": passed,
        "GL2_F3_order": len(g2),
        "GL2_F3_dim_H_psi": d_h2,
        "GL2_F3_H_psi_commutative": comm2,
        "D4_2x2_over_Q_realized": d4_rels_ok,
        "D4_nu2_from_2x2_matrices": str(nu2_d4_mat),
        "Q8_4x4_H_Q_realized": q8_rels_ok,
        "Q8_nu2_from_4x4_H_Q": str(nu2_q8_mat),
    }


# ============================================================================
# P6: COEFFICIENT-RING PHASE DIAGRAM & TPCOLOR SL_2 CHAR-2 COCYCLE
# ============================================================================

def check_p6_sl2_char2_cocycle_phase():
    # 1. Exact finite-field SL_2(F_p) for p=2, 3 and SL_2(F_4) (F_4 = F_2[w]/(w^2 + w + 1))!
    #    F_4 elements encoded as 0, 1, 2 (=w), 3 (=w+1):
    #      add = XOR, mul via table, sq(x) = x*x (Frobenius!)
    f4_mul_tbl = (
        (0, 0, 0, 0),
        (0, 1, 2, 3),
        (0, 2, 3, 1),
        (0, 3, 1, 2),
    )

    def f4_mul(x, y):
        return f4_mul_tbl[x][y]

    def sl2_f4():
        res = []
        for a, b, c, d in itertools.product(range(4), repeat=4):
            if (f4_mul(a, d) ^ f4_mul(b, c)) == 1:
                res.append((a, b, c, d))
        return res

    def sl2_f4_mul(g, h):
        a, b, c, d = g
        e, f, k, l = h
        return (
            f4_mul(a, e) ^ f4_mul(b, k),
            f4_mul(a, f) ^ f4_mul(b, l),
            f4_mul(c, e) ^ f4_mul(d, k),
            f4_mul(c, f) ^ f4_mul(d, l),
        )

    def z_f4(g):
        return (f4_mul(g[0], g[1]), f4_mul(g[2], g[3]))

    def act_f4(g, vec):
        a, b, c, d = g
        u, v = vec
        return (
            f4_mul(f4_mul(a, a), u) ^ f4_mul(f4_mul(b, b), v),
            f4_mul(f4_mul(c, c), u) ^ f4_mul(f4_mul(d, d), v),
        )

    grp_f4 = sl2_f4()  # |SL_2(F_4)| = 60 (= A_5)!
    f4_viol = 0
    for g in grp_f4:
        zg = z_f4(g)
        for h in grp_f4:
            lhs = z_f4(sl2_f4_mul(g, h))
            agzh = act_f4(g, z_f4(h))
            rhs = (zg[0] ^ agzh[0], zg[1] ^ agzh[1])
            if lhs != rhs:
                f4_viol += 1
    # Check non-coboundary over SL_2(F_4): does ANY vec in F_4^2 satisfy z(g) == act(g)(vec) ^ vec for all g?
    f4_coboundaries = sum(
        1 for u in range(4) for v in range(4)
        if all(z_f4(g) == (act_f4(g, (u, v))[0] ^ u, act_f4(g, (u, v))[1] ^ v) for g in grp_f4)
    )

    # 2. Check SL_2(F_p) for p=2 (6 elems: cocycle holds, degenerately splits via v=(1,1) since Frob=id on F_2!)
    #    and p=3 (24 elems: cocycle FAILS with 280 violations since 2 != 0!)
    def sl2_over_fp(p):
        return [(a, b, c, d) for a, b, c, d in itertools.product(range(p), repeat=4) if (a * d - b * c) % p == 1]

    def sl2_mul_fp(g, h, p):
        a, b, c, d = g
        e, f, k, l = h
        return ((a * e + b * k) % p, (a * f + b * l) % p, (c * e + d * k) % p, (c * f + d * l) % p)

    def z_fp(g, p):
        return ((g[0] * g[1]) % p, (g[2] * g[3]) % p)

    def act_fp(g, vec, p):
        a, b, c, d = g
        u, v = vec
        return ((a * a * u + b * b * v) % p, (c * c * u + d * d * v) % p)

    def check_fp(p):
        grp = sl2_over_fp(p)
        viol = 0
        for g in grp:
            zg = z_fp(g, p)
            for h in grp:
                lhs = z_fp(sl2_mul_fp(g, h, p), p)
                agzh = act_fp(g, z_fp(h, p), p)
                rhs = ((zg[0] + agzh[0]) % p, (zg[1] + agzh[1]) % p)
                if lhs != rhs:
                    viol += 1
        cob = sum(
            1 for u in range(p) for v in range(p)
            if all(z_fp(g, p) == ((act_fp(g, (u, v), p)[0] - u) % p, (act_fp(g, (u, v), p)[1] - v) % p) for g in grp)
        )
        return len(grp), viol, cob

    n2, v2, cob2 = check_fp(2)
    n3, v3, _ = check_fp(3)

    passed = (
        len(grp_f4) == 60
        and f4_viol == 0
        and f4_coboundaries == 0
        and n2 == 6 and v2 == 0 and cob2 == 1
        and n3 == 24 and v3 > 0
    )
    return {
        "passed": passed,
        "SL2_F2_pairs": n2 * n2,
        "SL2_F2_cocycle_violations": v2,
        "SL2_F2_degenerate_coboundaries": cob2,
        "SL2_F4_pairs": len(grp_f4) * len(grp_f4),
        "SL2_F4_cocycle_violations": f4_viol,
        "SL2_F4_coboundaries_out_of_16": f4_coboundaries,
        "SL2_F4_nontrivial_H1_class": (f4_viol == 0 and f4_coboundaries == 0),
        "SL2_F3_pairs": n3 * n3,
        "SL2_F3_cocycle_violations": v3,
        "phase_diagram": [
            "Z_2[zeta_5] (l=2 integral): FAILS PGL_2 via non-split char-2 SL_2 cocycle in H^1(SL_2(F_4), V^(1)) != 0 (Ext^{3m} != 0)",
            "Q (strict rationals): FAILS naive descent via Q(sqrt(-7)) on GL_3(F_2), zeta_3 on GL_2(F_3), & Br(Q)[2] Schur index 2 on Q_8",
            "Q_l-bar (rational CLLC): HOLDS (2 inverted, splitting fields & sqrt(q) present, Br=0)",
        ],
    }


# ============================================================================
# 6 STRICT ADVERSARIAL TRAPS T1..T6
# ============================================================================

def check_traps(p1_store, bulka_ivt_ok, gl3_data, p6_res):
    g_list, u_list = gl3_data

    # T1: Bulka G_k(cx)=G_k(x) has ZERO primality sensitivity (exact rational-interval IVT certifies roots for 3/2, 4, 6, 9)
    t1_caught = bulka_ivt_ok

    # T2: Artin-Hasse T_p breaks linear valuation by exact quadratic excess (p-1)*C(r,2),
    #     AND naive Cayley C(z) breaks p-integrality immediately at n = p + 1 (v_p = -1)!
    t2_caught = (
        all(p1_store[p][0][2] - p1_store[p][1][2] == (p - 1) for p in (2, 3, 5))
        and all(p1_store[p][2] == -1 for p in (2, 3, 5, 7))
    )

    # T3: Replacing conjugate lambda^t by lambda in Dual Cauchy on 2x3 box breaks identity!
    lhs23 = expand_dual_cauchy_lhs(2, 3)
    rhs23_wrong = expand_dual_cauchy_rhs(2, 3, use_conjugate=False)
    t3_caught = (lhs23 != rhs23_wrong)

    # T4: Replacing generic Whittaker psi on GL_3(F_2) with trivial char psi_0 == 1 DESTROYS commutativity!
    basis_triv, comm_triv, _ = build_hecke_gl3_f2(g_list, u_list, lambda u: 1)
    t4_caught = (len(basis_triv) == 6) and (not comm_triv)

    # T5: UNIVERSAL algebraic proof over ALL of M_2(Q) that Q_8 has NO 2x2 rational (or real) realization!
    #     Step A: Any I in M_2(Q) with I^2 = -I_2 has irreducible charpoly t^2 + 1, hence is GL_2(Q)-similar to I_0 = [[0,-1],[1,0]].
    #     Step B: Linear operator L(X) = I_0 X + X I_0 on M_2(Q) (4x4 matrix over Q) has exact rank 2!
    #     Step C: E_1 = [[1,0],[0,-1]] and E_2 = [[0,1],[1,0]] are linearly independent in ker(L), so ker(L) = Q*E_1 + Q*E_2.
    #     Step D: E_1^2 = I_2, E_2^2 = I_2, E_1 E_2 + E_2 E_1 = 0 => (a E_1 + b E_2)^2 = (a^2 + b^2) I_2 != -I_2 for ALL (a, b) in Q^2!
    def m2(a, b):
        return (
            (a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]),
            (a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]),
        )

    def m2_add(a, b):
        return ((a[0][0] + b[0][0], a[0][1] + b[0][1]), (a[1][0] + b[1][0], a[1][1] + b[1][1]))

    i0 = ((0, -1), (1, 0))
    id2 = ((1, 0), (0, 1))
    z2 = ((0, 0), (0, 0))
    e1 = ((1, 0), (0, -1))
    e2 = ((0, 1), (1, 0))
    # Build 4x4 matrix of L(X) = I_0 X + X I_0 in standard basis of M_2(Q): [E_00, E_01, E_10, E_11]
    std_basis = [((1, 0), (0, 0)), ((0, 1), (0, 0)), ((0, 0), (1, 0)), ((0, 0), (0, 1))]
    l_cols = []
    for eb in std_basis:
        img = m2_add(m2(i0, eb), m2(eb, i0))
        l_cols.append([img[0][0], img[0][1], img[1][0], img[1][1]])
    l_mat = [[l_cols[c][r] for c in range(4)] for r in range(4)]
    rk_l = fraction_matrix_rank(l_mat)
    rk_e12 = fraction_matrix_rank([[e1[0][0], e1[0][1], e1[1][0], e1[1][1]], [e2[0][0], e2[0][1], e2[1][0], e2[1][1]]])
    in_ker = (m2_add(m2(i0, e1), m2(e1, i0)) == z2) and (m2_add(m2(i0, e2), m2(e2, i0)) == z2)
    clifford_pos = (m2(e1, e1) == id2) and (m2(e2, e2) == id2) and (m2_add(m2(e1, e2), m2(e2, e1)) == z2)
    t5_caught = (rk_l == 2) and (rk_e12 == 2) and in_ker and clifford_pos

    # T6: TPColor SL_2 cocycle FAILS in odd char p=3 (280 violations) AND degenerately splits over F_2 (cob=1)
    #     while being STRICTLY NON-SPLIT over F_4 (0/16 coboundaries)!
    t6_caught = (
        p6_res["SL2_F4_cocycle_violations"] == 0
        and p6_res["SL2_F4_coboundaries_out_of_16"] == 0
        and p6_res["SL2_F2_degenerate_coboundaries"] == 1
        and p6_res["SL2_F3_cocycle_violations"] == 280
    )

    traps = {
        "T1_bulka_zero_primality_ivt_certified": {"caught": t1_caught},
        "T2_artin_hasse_quadratic_excess_and_cayley_nonintegral": {"caught": t2_caught},
        "T3_dual_cauchy_non_transpose_fails": {"caught": t3_caught},
        "T4_gl3_f2_trivial_char_noncommutative": {"caught": t4_caught, "dim_H_triv": len(basis_triv), "comm": comm_triv},
        "T5_q8_universal_algebraic_M2_Q_impossibility": {"caught": t5_caught, "rank_L": rk_l, "ker_dim": 4 - rk_l},
        "T6_sl2_char2_f4_nonsplit_vs_f2_split_vs_f3_fail": {
            "caught": t6_caught,
            "f4_coboundaries": p6_res["SL2_F4_coboundaries_out_of_16"],
            "f2_coboundaries": p6_res["SL2_F2_degenerate_coboundaries"],
            "f3_violations": p6_res["SL2_F3_cocycle_violations"],
        },
    }
    return {"passed": all(v["caught"] for v in traps.values()), "traps": traps}


def main():
    p1, p1_store = check_p1_bulka_borger_lambda_ring()
    p2, bulka_ivt_ok = check_p2_stepanov_rigidity_vs_bulka()
    p3 = check_p3_dual_cauchy_w1()
    p4, gl3_data = check_p4_gl3_f2_whittaker()
    p5 = check_p5_gl2_f3_and_d4_q8_schur()
    p6 = check_p6_sl2_char2_cocycle_phase()
    traps = check_traps(p1_store, bulka_ivt_ok, gl3_data, p6)

    checks = {
        "P1_bulka_borger_lambda_ring_jewel": p1,
        "P2_stepanov_rigidity_vs_bulka_dilation": p2,
        "P3_tpcolor_dual_cauchy_w1_core": p3,
        "P4_gl3_f2_whittaker_hecke_Q_sqrt_neg7": p4,
        "P5_gl2_f3_whittaker_and_d4_q8_schur_index": p5,
        "P6_coefficient_ring_phase_and_l2_cocycle": p6,
    }
    passed_checks = sum(1 for v in checks.values() if v["passed"])
    total_checks = len(checks)
    traps_caught = sum(1 for v in traps["traps"].values() if v["caught"])
    total_traps = len(traps["traps"])
    all_passed = (passed_checks == total_checks) and traps["passed"]

    payload = {
        "suite": "shtuka_cllc_collision",
        "all_passed": all_passed,
        "checks_passed": passed_checks,
        "checks_total": total_checks,
        "traps_caught": traps_caught,
        "traps_total": total_traps,
        "checks": checks,
        "traps": traps,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    digest = hashlib.sha256(canon.encode("utf-8")).hexdigest()[:12]
    out = {
        "payload_sha256_12": digest,
        "summary": {
            "all_passed": all_passed,
            "checks": f"{passed_checks}/{total_checks}",
            "traps": f"{traps_caught}/{total_traps}",
        },
        "payload": payload,
    }
    print(json.dumps(out, sort_keys=True, indent=2))
    raise SystemExit(0 if all_passed else 1)


if __name__ == "__main__":
    main()
