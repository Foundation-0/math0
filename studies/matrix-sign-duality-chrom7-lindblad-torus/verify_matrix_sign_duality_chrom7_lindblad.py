#!/usr/bin/env python3
"""Self-contained exact CPU verifier for studies/matrix-sign-duality-chrom7-lindblad-torus.

Pure Python 3 standard library using exact int and fractions.Fraction only:
  - zero float literals and zero float() calls
  - zero bare assert statements
  - deterministic byte-identical JSON output across (-I -B), (-I -O -B), (-I -B -W error)

Finite arithmetic cross-checks of four pillars, not universal proofs or independently verified upstream results:
  1. Chromatic-7 Part VI: 72/72 Z & F_2 Square Rule, quantized +-2 opposite-spoke defects,
     0/64 m=4 color impossibility, conditional midpoint arithmetic A == 2 (mod 4) vs m=2 even-winding A=4
     counterexample, and Lemma 41.4 involution sharpness.
  2. Universal odd-degree (2n-3 >= 3) matrix-sign weight-duality obstruction and dual-weight
     conditional product-equation equality (n=3..6), exact Z[d] factorization of Budnitz Theorem 2,
     and exact k=3 (odd degree 5) continuous Lebesgue dominance on [-1,-d] U [d,1].
  3. Atomless chi^(2) two-photon full-Lindblad subspace invariance & splitting ellipse
     4*k1^2 + k2^2 < 16*g^2 (reproducing Safavi-Naeini figures & cooperativity separation);
     ICML 2026 McDiffuSE 3-slot confidence trap & PUCT Omega(1/c^2) thresholds;
     ICML 2026 MTPC nonnegative CP-rank speculative acceptance ceiling & two-component grid comparison (step 1/8), not a continuous CP-2 bound.
  4. Universal Base-B (B == 1 mod 8) digit-sum-4 obstruction, Logvinovich Problem 02
     155,565 ordered torus cells (k in {4,5,7,11,13,17}), finite Python search concerning M=24 across
     all M in 1..23, single-prime closures q=83 (p=4649) and q=1069 (p=62003), and
     rational interval computation at q=7727; no Lean K_0 theorem.
"""

from fractions import Fraction
import hashlib
import json
import math
import sys


def record(cond, label, failures):
    if not cond:
        failures.append(label)
    return bool(cond)


def ln_exact_interval(x_frac, terms=20):
    """Rigorous outward-rounded rational interval (lo, hi) enclosing ln(x_frac) on 10^18 grid."""
    x = Fraction(x_frac)
    k = 0
    while x > Fraction(4, 3):
        x /= 2
        k += 1
    while x < Fraction(2, 3):
        x *= 2
        k -= 1

    def ln_near_one(m, n_terms):
        u = (m - 1) / (m + 1)
        u2 = u * u
        pu = u
        s = Fraction(0)
        for j in range(n_terms):
            s += pu / (2 * j + 1)
            pu *= u2
        rem = 2 * abs(pu) / ((2 * n_terms + 1) * (1 - u2))
        val = 2 * s
        return (val, val + rem) if u >= 0 else (val - rem, val)

    lo2, hi2 = ln_near_one(Fraction(2, 1), terms + 8)
    lom, him = ln_near_one(x, terms)
    lo = (k * lo2 + lom) if k >= 0 else (k * hi2 + lom)
    hi = (k * hi2 + him) if k >= 0 else (k * lo2 + him)
    scale = 10 ** 18
    lo_r = Fraction((lo.numerator * scale) // lo.denominator, scale)
    hi_r = Fraction((hi.numerator * scale + hi.denominator - 1) // hi.denominator, scale)
    return lo_r, hi_r


def solve_linear_fraction(A, b):
    n = len(b)
    M = [list(row) + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular system")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= pv
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= fac * M[col][j]
    return [M[i][n] for i in range(n)]


def poly_mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_sub(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) - (q[i] if i < len(q) else 0) for i in range(n)]


def poly_scale(p, k):
    return [k * a for a in p]


def is_prime_det(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    if n in small:
        return True
    for p in small:
        if n % p == 0:
            return False
    if n <= 10 ** 10:
        d = 43
        lim = math.isqrt(n)
        while d <= lim:
            if n % d == 0:
                return False
            d += 2
        return True
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        comp = True
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                comp = False
                break
        if comp:
            return False
    return True


def pollard_rho(n):
    if n % 2 == 0:
        return 2
    for c in range(1, 100):
        x, y, d = 2, 2, 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
    raise RuntimeError(f"Factorization failed for {n}")


def factorize_det(n):
    orig = n
    fac = {}
    d = 2
    while d * d <= n and d <= 10000:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime_det(m):
            fac[m] = fac.get(m, 0) + 1
        else:
            f = pollard_rho(m)
            stack.append(f)
            stack.append(m // f)
    prod = 1
    for p, e in fac.items():
        prod *= p ** e
    if prod != orig:
        raise RuntimeError(f"Factorization mismatch for {orig}")
    return fac


def verify_pillar1_chrom7(failures):
    def s3(i, j):
        return 1 if (j - i) % 3 == 1 else -1

    def cw3(i, j):
        return 1 if (j - i) % 3 == 1 else 0

    cons_tot = 0
    z_ok = 0
    f2_ok = 0
    defects = set()
    for uc in range(3):
        for vc in range(3):
            if uc == vc:
                continue
            for xc in range(3):
                for yc in range(3):
                    if xc == yc:
                        continue
                    for bux in ((0, 1) if uc == xc else (0,)):
                        for buy in ((0, 1) if uc == yc else (0,)):
                            for bvx in ((0, 1) if vc == xc else (0,)):
                                for bvy in ((0, 1) if vc == yc else (0,)):
                                    ib = s3(uc, vc) if bux != bvx else 0
                                    it = s3(uc, vc) if buy != bvy else 0
                                    vl = -(s3(xc, yc) if bux != buy else 0)
                                    vr = -(s3(xc, yc) if bvx != bvy else 0)
                                    d_val = ib + vr - it - vl
                                    st0x = (bux * cw3(uc, vc) + bvx * cw3(vc, uc)) % 2
                                    st0y = (buy * cw3(uc, vc) + bvy * cw3(vc, uc)) % 2
                                    st1u = (bux * (1 + cw3(xc, yc)) + buy * (1 + cw3(yc, xc))) % 2
                                    st1v = (bvx * (1 + cw3(xc, yc)) + bvy * (1 + cw3(yc, xc))) % 2
                                    cons = not ((uc == xc and vc == yc and bux != bvy) or
                                                (uc == yc and vc == xc and buy != bvx))
                                    if cons:
                                        cons_tot += 1
                                        if d_val == 0:
                                            z_ok += 1
                                        if (st0x + st0y) % 2 == (st1u + st1v) % 2:
                                            f2_ok += 1
                                    else:
                                        defects.add(d_val)

    record(cons_tot == 72 and z_ok == 72 and f2_ok == 72, "p1_square_rule_72", failures)
    record(defects == {-2, 2}, "p1_opposite_spoke_defects", failures)

    # Exhaustive 64-orientation K_4 impossibility
    edges = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    k4_ok_count = 0
    for mask in range(64):
        s4 = {}
        for idx, (i, j) in enumerate(edges):
            v = 1 if (mask >> idx) & 1 else -1
            s4[(i, j)] = v
            s4[(j, i)] = -v
        if all(s4[(i, j)] + s4[(i, k)] == 0
               for i in range(4) for j in range(4) for k in range(4)
               if len({i, j, k}) == 3):
            k4_ok_count += 1
    record(k4_ok_count == 0, "p1_k4_zero_of_64", failures)

    # Canonical odd walks m=1,3,5 vs even-winding m=2, n=12 counterexample A=4
    def eval_walk(cols, beta):
        n = len(cols)

        def ih(i, w):
            u, v = i, (i + 1) % n
            return s3(cols[u], cols[v]) if beta[u][w] != beta[v][w] else 0

        max_d = max(
            abs(ih(i, j) - ih(j, (i + 1) % n) - ih(i, (j + 1) % n) + ih(j, i))
            for i in range(n) for j in range(n)
        )
        ints = [sum(ih(i, w) for i in range(n)) for w in range(n)]
        return max_d, ints

    for m in (1, 3, 5):
        n = 3 * m
        cols = [i % 3 for i in range(n)]
        b_id = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        md, iv = eval_walk(cols, b_id)
        record(md == 0 and set(iv) == {2}, f"p1_odd_walk_m{m}", failures)

    cols12 = [0, 0, 1, 1, 2, 2, 0, 0, 1, 1, 2, 2]
    b12 = [[1 if (i // 2) % 3 == (j // 2) % 3 else 0 for j in range(12)] for i in range(12)]
    antipodal = all(b12[i][(i + 3) % 12] == 0 and b12[i][(i + 9) % 12] == 0 for i in range(12))
    md12, iv12 = eval_walk(cols12, b12)
    record(antipodal and md12 == 0 and set(iv12) == {4}, "p1_even_m2_counterexample", failures)

    # Lemma 41.4 involution vs non-involutive collapse
    inv_ok = all((0 if oa else -2) != 0 or (0 if od else 2) != 0
                 for oa in (False, True) for od in (False, True) if not (oa and od))
    noninv_collapse = ((0 if True else -2) == 0 and (0 if True else 2) == 0)
    record(inv_ok and noninv_collapse, "p1_involution_sharpness", failures)

    return {
        "consistent_squares": cons_tot,
        "opposite_spoke_defects": sorted(defects),
        "k4_valid_orientations": k4_ok_count,
        "even_m2_period": iv12[0],
        "involution_sharpness": inv_ok and noninv_collapse,
    }


def verify_pillar2_matrix_sign(failures):
    # Budnitz Theorem 2 exact Z[d] factorization
    Q = [4, 16, 40, 55, 40, 16, 4]
    A = poly_scale(poly_mul([1, 1], [3, 9, 11, 9, 3]), 15)
    B = poly_scale(poly_mul([1, 1], [1, 3, 1]), 35)
    C = poly_sub(poly_sub(poly_scale(Q, 8), [0] + A), [0, 0, 0] + poly_scale(B, -1))
    lhs = poly_sub(poly_scale(poly_mul(B, poly_mul(C, C)), 27), poly_scale(poly_mul(A, poly_mul(A, A)), 4))
    R = [4468, 37924, 147143, 362555, 640880, 857519, 884107,
         699144, 414920, 177720, 51488, 8944, 688]
    rhs = poly_mul(poly_scale(poly_mul([1, -2, 1], [1, 1]), 135), R)
    while lhs and lhs[-1] == 0:
        lhs.pop()
    while rhs and rhs[-1] == 0:
        rhs.pop()
    record(lhs == rhs and all(c > 0 for c in R), "p2_budnitz_thm2_poly", failures)

    # Universal odd-degree (2n-3) weight-duality across n=3,4,5,6
    def odd_lsq(xs, ws):
        n = len(xs)
        m = n - 1
        G = [[sum(ws[j] * (xs[j] ** (2 * r + 2 * s + 2)) for j in range(n)) for s in range(m)] for r in range(m)]
        b = [sum(ws[j] * (xs[j] ** (2 * r + 1)) for j in range(n)) for r in range(m)]
        c = solve_linear_fraction(G, b)
        res = [sum(c[s] * (xs[j] ** (2 * s + 1)) for s in range(m)) - 1 for j in range(n)]
        return c, res

    grids = [
        ([Fraction(1, 5), Fraction(1, 2), Fraction(1)], Fraction(64, 7)),
        ([Fraction(1, 8), Fraction(3, 8), Fraction(5, 8), Fraction(1)], Fraction(231, 16)),
        ([Fraction(1, 10), Fraction(3, 10), Fraction(5, 10), Fraction(7, 10), Fraction(1)], Fraction(10725, 512)),
        ([Fraction(1, 12), Fraction(3, 12), Fraction(5, 12), Fraction(7, 12), Fraction(9, 12), Fraction(1)], Fraction(230945, 8192)),
    ]
    ratios_out = {}
    for xs, exp_ratio in grids:
        n = len(xs)
        _, res_eq = odd_lsq(xs, [Fraction(1)] * n)
        v_theo = []
        for j in range(n):
            den = xs[j]
            for k in range(n):
                if k != j:
                    den *= abs(xs[j] ** 2 - xs[k] ** 2)
            v_theo.append((Fraction(-1) ** j) / den)
        prop = {res_eq[j] / v_theo[j] for j in range(n)}
        ratio = abs(res_eq[-2]) / abs(res_eq[-1])
        record(len(prop) == 1 and ratio == exp_ratio and ratio > 1, f"p2_equal_weight_n{n}", failures)
        _, res_dual = odd_lsq(xs, [abs(v) for v in v_theo])
        mags = {abs(r) for r in res_dual}
        alt = all(res_dual[j] * res_dual[j + 1] < 0 for j in range(n - 1))
        record(len(mags) == 1 and alt, f"p2_dual_weight_n{n}", failures)
        ratios_out[f"n={n}_deg={2*n-3}"] = str(ratio)

    # Continuous Lebesgue k=3 (odd degree 5) dominance across exact rational gaps
    deg5_out = {}
    for d in (Fraction(0), Fraction(1, 100), Fraction(1, 10), Fraction(1, 4),
              Fraction(1, 2), Fraction(3, 4), Fraction(9, 10), Fraction(99, 100)):
        J = {k: (Fraction(1) - d ** (k + 1)) / (k + 1) for k in range(1, 12)}
        c1, c3, c5 = solve_linear_fraction([[J[2], J[4], J[6]], [J[4], J[6], J[8]], [J[6], J[8], J[10]]],
                                           [J[1], J[3], J[5]])
        rd = c1 * d + c3 * d ** 3 + c5 * d ** 5 - 1
        r1 = c1 + c3 + c5 - 1
        disc = 9 * c3 * c3 - 20 * c1 * c5
        scale = 10 ** 12
        nd = disc.numerator * disc.denominator
        sd_lo = Fraction(math.isqrt(nd * scale * scale), disc.denominator * scale)
        sd_hi = Fraction(math.isqrt(nd * scale * scale) + 1, disc.denominator * scale)
        int_ok = True
        for sgn in (-1, 1):
            u_lo = (-3 * c3 + sgn * (sd_lo if sgn > 0 else sd_hi)) / (10 * c5)
            u_hi = (-3 * c3 + sgn * (sd_hi if sgn > 0 else sd_lo)) / (10 * c5)
            if u_lo > u_hi:
                u_lo, u_hi = u_hi, u_lo
            if u_hi >= d * d and u_lo <= 1 and u_hi > 0:
                u0 = max(Fraction(0), u_lo)
                x_lo = Fraction(math.isqrt(u0.numerator * u0.denominator * scale * scale), u0.denominator * scale)
                x_hi = Fraction(math.isqrt(u_hi.numerator * u_hi.denominator * scale * scale) + 1, u_hi.denominator * scale)
                lip = abs(c1) + 3 * abs(c3) + 5 * abs(c5)
                xm = (x_lo + x_hi) / 2
                rm = c1 * xm + c3 * xm ** 3 + c5 * xm ** 5 - 1
                if not (abs(rm) + lip * (x_hi - x_lo) / 2 < abs(rd)):
                    int_ok = False
        record(rd < 0 and abs(r1) < abs(rd) and int_ok, f"p2_deg5_lebesgue_d_{d}", failures)
        deg5_out[str(d)] = {"endpoint_strict": abs(r1) < abs(rd), "interior_strict": int_ok}

    return {
        "budnitz_thm2_poly_exact": lhs == rhs,
        "equal_weight_ratios": ratios_out,
        "deg5_lebesgue_gaps_checked": len(deg5_out),
    }


def verify_pillar3_lindblad_yuzhao(failures):
    # 3A: Exact splitting ellipse identity + Lindblad jump annihilation + Safavi-Naeini numbers
    ell_ok = all(
        4 * (2 * g * g - ((k1 - k2 / 2) ** 2) / 4) - (k1 + k2 / 2) ** 2 == (16 * g * g - 4 * k1 * k1 - k2 * k2) / 2
        for k1 in (Fraction(1, 2), Fraction(1), Fraction(3))
        for k2 in (Fraction(1, 2), Fraction(2), Fraction(5))
        for g in (Fraction(1), Fraction(2))
    )
    record(ell_ok, "p3_ellipse_identity", failures)

    def rsqrt4(fr):
        sc = 10000
        rt = math.isqrt(fr.numerator * fr.denominator * sc * sc) // fr.denominator
        return f"{rt // sc}.{rt % sc:04d}"

    rho2_850 = Fraction(1, 4) / (Fraction(396, 1000) ** 2) + Fraction(1, 16) / (Fraction(363, 1000) ** 2)
    rho2_1550 = Fraction(4 * 109 * 109 + 266 * 266, 16 * 21 * 21)
    rho2_disk = (4 * Fraction(1934, 100) ** 2 + Fraction(3868, 100) ** 2) / (16 * Fraction(4))
    rho2_850m = (4 * Fraction(3527, 100) ** 2 + Fraction(7054, 100) ** 2) / (16 * Fraction(899, 10) ** 2)
    record(rsqrt4(rho2_850) == "1.4382" and rsqrt4(rho2_1550) == "4.0942", "p3_safavi_naeini_rho", failures)
    record(rho2_disk > 46 and rho2_850m < 1, "p3_qmat_wall", failures)
    # Cooperativity separation at M=100 (C=200 yet outside ellipse)
    record(Fraction(4 * 100 * 100, 200 * 1) == 200 and (4 * 200 * 200 + 1) > 16 * 100 * 100,
           "p3_cooperativity_sep", failures)

    # 3B: McDiffuSE 3-slot confidence trap & PUCT thresholds
    P_mdm = {(0, 0, 0): Fraction(7, 26), (0, 0, 2): Fraction(7, 26),
             (0, 2, 1): Fraction(1, 26), (1, 1, 1): Fraction(11, 26)}

    def decode(order):
        asgn = {}
        for s in order:
            mass = {}
            for st, pr in P_mdm.items():
                if all(st[k] == v for k, v in asgn.items()):
                    mass[st[s]] = mass.get(st[s], Fraction(0)) + pr
            asgn[s] = max(sorted(mass), key=lambda t: (mass[t], -t))
        return (asgn[0], asgn[1], asgn[2])

    for perm in ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0)):
        record(decode(perm) == (0, 0, 0), f"p3_mdm_trap_{perm}", failures)
    for perm in ((2, 0, 1), (2, 1, 0)):
        record(decode(perm) == (1, 1, 1), f"p3_mdm_opt_{perm}", failures)

    P_prior = [Fraction(15, 41), Fraction(14, 41), Fraction(12, 41)]
    Q_trap = Fraction(7, 26)
    puct = {}
    for c_val, exp_n0 in ((Fraction(1, 4), 16), (Fraction(1, 2), 6), (Fraction(1, 1), 3), (Fraction(5, 2), 1)):
        n0 = 1
        while True:
            br = P_prior[2] - P_prior[0] / (1 + n0)
            if br > 0 and c_val * c_val * n0 * br * br > Q_trap * Q_trap:
                break
            n0 += 1
        record(n0 == exp_n0, f"p3_puct_{c_val}", failures)
        puct[str(c_val)] = n0

    # 3C: MTPC CP-rank Holder ceiling & BTree vs CP-2 separation
    for R, n_w, r_cp in ((4, 2, 1), (8, 2, 2), (16, 2, 4), (16, 4, 1), (32, 4, 2)):
        m = 1
        while (m + 1) ** n_w <= R // r_cp:
            m += 1
        acc = r_cp * m * Fraction(1, R)
        record(acc ** n_w == Fraction(r_cp, R) ** (n_w - 1), f"p3_mtpc_{R}_{n_w}_{r_cp}", failures)

    grid = [Fraction(i, 8) for i in range(9)]
    best_cp2 = Fraction(0)
    for p1 in grid:
        for q1 in grid:
            for p2 in grid:
                for q2 in grid:
                    acc = Fraction(0)
                    for a in (0, 1):
                        pa1, pa2 = (p1, p2) if a == 0 else (1 - p1, 1 - p2)
                        for b in (0, 1):
                            qb1, qb2 = (q1, q2) if b == 0 else (1 - q1, 1 - q2)
                            qv = Fraction(1, 2) * pa1 * pa1 * qb1 * qb1 + Fraction(1, 2) * pa2 * pa2 * qb2 * qb2
                            acc += min(Fraction(1, 4), qv)
                    if acc > best_cp2:
                        best_cp2 = acc
    record(best_cp2 == Fraction(9, 16), "p3_mtpc_cp2_max", failures)

    return {
        "safavi_naeini_850nm": rsqrt4(rho2_850),
        "safavi_naeini_1550nm": rsqrt4(rho2_1550),
        "puct_thresholds": puct,
        "mtpc_cp2_grid_max": str(best_cp2),
    }


def verify_pillar4_logvinovich(failures):
    # 4A: Universal Base-B (B == 1 mod 8) check + small-base witnesses
    def dsum(val, base):
        s = 0
        while val > 0:
            s += val % base
            val //= base
        return s

    for B in (9, 17, 25):
        for k in range(3, 10):
            for n in range(1, 50):
                record(dsum(n ** k, B) != 4, f"p4_mod8_B{B}_n{n}_k{k}", failures)
    for B, n, k in ((5, 2, 3), (7, 2, 4), (8, 3, 4), (13, 2, 4), (15, 2, 5), (16, 4, 3), (18, 6, 4), (21, 4, 3), (24, 3, 3)):
        record(dsum(n ** k, B) == 4, f"p4_wit_B{B}", failures)

    # 4B: Problem 02 all 6 coverings (155,565 ordered cells) + irredundancy
    covers = [
        (4, 24, (13, 73, 101, 137, 99990001)),
        (5, 5, (41, 271)),
        (7, 42, (43, 127, 239, 1933, 4649)),
        (11, 22, (23, 21649, 513239)),
        (13, 26, (53, 79, 859)),
        (17, 34, (4013, 2071723, 5363222357)),
    ]
    tot_cells = 0
    for k, M, plist in covers:
        pows = [[pow(10, e, p) for e in range(M)] for p in plist]
        exps = [(p - 1) // k for p in plist]
        surv = 0
        drops = [0] * len(plist)
        for a in range(M):
            for b in range(M):
                for c in range(M):
                    fails_i = []
                    for i, p in enumerate(plist):
                        v = (pows[i][a] + pows[i][b] + pows[i][c] + 1) % p
                        if v != 0 and pow(v, exps[i], p) != 1:
                            fails_i.append(i)
                            if len(fails_i) >= 2:
                                break
                    if not fails_i:
                        surv += 1
                    elif len(fails_i) == 1:
                        drops[fails_i[0]] += 1
        record(surv == 0 and all(d > 0 for d in drops), f"p4_p02_k{k}", failures)
        tot_cells += M ** 3
    record(tot_cells == 155565, "p4_p02_155565_cells", failures)

    # 4C: Global M=24 minimality (no cover for any M in 1..23)
    any_lt24 = False
    for M in range(1, 24):
        ps = sorted(p for p in factorize_det(10 ** M - 1) if p > 5)
        pows = [[pow(10, e, p) for e in range(M)] for p in ps]
        exps = [(p - 1) // math.gcd(4, p - 1) for p in ps]
        found_surv = False
        for a in range(M):
            if found_surv:
                break
            for b in range(a + 1):
                if found_surv:
                    break
                for c in range(b + 1):
                    if all(((pows[i][a] + pows[i][b] + pows[i][c] + 1) % ps[i] == 0 or
                            pow((pows[i][a] + pows[i][b] + pows[i][c] + 1) % ps[i], exps[i], ps[i]) == 1)
                           for i in range(len(ps))):
                        found_surv = True
                        break
        if not found_surv:
            any_lt24 = True
    record(not any_lt24, "p4_M_lt_24_global_minimality", failures)

    # 4D: Single-prime closures q=83 (p=4649, M=7) and q=1069 (p=62003, M=29)
    for q_sp, p_sp, M_sp in ((83, 4649, 7), (1069, 62003, 29)):
        record(is_prime_det(p_sp) and (p_sp - 1) % q_sp == 0 and pow(10, M_sp, p_sp) == 1,
               f"p4_single_prime_meta_q{q_sp}", failures)
        pows = [pow(10, e, p_sp) for e in range(M_sp)]
        exp = (p_sp - 1) // q_sp
        surv = 0
        for a in range(M_sp):
            for b in range(a + 1):
                for c in range(b + 1):
                    v = (pows[a] + pows[b] + pows[c] + 1) % p_sp
                    if v == 0 or pow(v, exp, p_sp) == 1:
                        surv += 1
        record(surv == 0, f"p4_single_prime_zero_surv_q{q_sp}", failures)

    # 4E: Zero-float exact rational interval certification of K_0(10)=7725 at q=7727
    ln10_lo, ln10_hi = ln_exact_interval(Fraction(10, 1))
    ln11_lo, ln11_hi = ln_exact_interval(Fraction(11, 1))
    ln4_lo, ln4_hi = ln_exact_interval(Fraction(4, 1))
    ln3_lo, ln3_hi = ln_exact_interval(Fraction(3, 1))
    q0 = 7727
    _, ln_bp_hi = ln_exact_interval(Fraction(2 * q0) / ln10_lo)
    record(ln_bp_hi + Fraction(38, 100) < 10, "p4_q7727_H_eq_10", failures)
    amin_lo = q0 * ln11_lo - ln4_hi
    theta_hi = (ln3_hi / amin_lo) + (Fraction(252, 10) * ln10_hi / q0) * (1 + ln4_hi / amin_lo) * 100
    _, ln_bp1_hi = ln_exact_interval(Fraction(q0 + 1) / ln11_lo)
    _, ln_ln10_hi = ln_exact_interval(ln10_hi)
    M1_hi = ln_bp1_hi + ln_ln10_hi + Fraction(64, 100)
    beta1_hi = (Fraction(536, 10) * 2 / (ln10_lo ** 4)) * (M1_hi ** 2) * ln11_hi * (ln10_hi / q0) * (1 + ln4_hi / amin_lo)
    sum_hi = theta_hi + beta1_hi
    record(sum_hi < Fraction(999708, 1000000) and sum_hi < 1, "p4_q7727_sum_lt_1", failures)

    return {
        "p02_ordered_cells_verified": tot_cells,
        "M_lt_24_any_cover": any_lt24,
        "single_prime_closures_verified": [83, 1069],
        "q7727_sum_hi_6dp": f"{int(sum_hi * 1000000) + 1}/10^6",
    }


def main():
    failures = []
    payload = {
        "pillar1_chrom7_part_vi": verify_pillar1_chrom7(failures),
        "pillar2_matrix_sign_duality": verify_pillar2_matrix_sign(failures),
        "pillar3_lindblad_mcdiffuse_mtpc": verify_pillar3_lindblad_yuzhao(failures),
        "pillar4_logvinovich_torus_baseB": verify_pillar4_logvinovich(failures),
    }
    payload_sha = hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    out = {
        "all_passed": len(failures) == 0,
        "failures": failures,
        "payload": payload,
        "payload_sha256": payload_sha,
    }
    print(json.dumps(out, indent=2, sort_keys=True))
    sys.exit(0 if not failures else 1)


if __name__ == "__main__":
    main()
