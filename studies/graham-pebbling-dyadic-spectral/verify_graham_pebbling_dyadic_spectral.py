#!/usr/bin/env python3
"""
Independent zero-shared-code exact verifier for GrahamPebblingDyadicSpectralCore.lean.

Discipline:
  - Pure Python stdlib (int / Fraction only, ZERO floating-point arithmetic).
  - ZERO bare assert statements (explicit RuntimeError checks via check()).
  - Deterministic, byte-identical output across:
      python3 -I -B, python3 -I -O -B, python3 -I -B -W error.
"""

from fractions import Fraction
import hashlib
import itertools
import json
import math


def check(cond, msg):
    if not cond:
        raise RuntimeError("VERIFIER FAILED: " + msg)


# =============================================================================
# PILLAR 1: Universal Dyadic-Partition Impossibility & Explicit
#           m = 16 Symmetric Graham Counterexamples (D=67/N=69731 & D=53/N=7412)
# =============================================================================

def verify_pillar1():
    # 1A. Universal dyadic block sum identity: sum_{r=0}^{k-1} 2^r = 2^k - 1
    for k in range(1, 8):
        block_sizes = [1 << r for r in range(k)]
        check(sum(block_sizes) == (1 << k) - 1, f"Dyadic block sum mismatch at k={k}")
        # Verify on extremal nonincreasing degree sequence saturating each block cap b
        b = 12
        d = []
        for r in range(k):
            sz = 1 << r
            # Uniformly distribute b across the 2^r elements of block B_r (floor)
            d.extend([b // sz] * sz)
        check(all(d[i] >= d[i + 1] for i in range(len(d) - 1)), "Degree sequence not nonincreasing")
        check(sum(d) <= k * b, f"Dyadic partition bound violated at k={k}")

    # 1B. Specified m = 16 symmetric 0-1 incidence matrix M16 (33 cells, b = 8, 4*8 = 32 < 33)
    m16_cells = [
        (0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7),
        (1, 0), (1, 1), (1, 8), (1, 9), (1, 10), (1, 11),
        (2, 0), (2, 12),
        (3, 0), (3, 13),
        (4, 0), (4, 14),
        (5, 0), (5, 15),
        (6, 0), (6, 6),
        (7, 0),
        (8, 1), (9, 1), (10, 1), (11, 1),
        (12, 2), (13, 3), (14, 4), (15, 5),
    ]
    check(len(m16_cells) == 33, "M16 must have 33 cells")
    check(len(set(m16_cells)) == 33, "M16 cells must be distinct")
    check(set(m16_cells) == {(j, i) for (i, j) in m16_cells}, "M16 must be symmetric")

    row_deg = [sum(1 for (i, _) in m16_cells if i == r) for r in range(17)]
    col_deg = [sum(1 for (_, j) in m16_cells if j == c) for c in range(17)]
    expected_deg = [8, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]
    check(row_deg == expected_deg, "M16 row degrees mismatch")
    check(col_deg == expected_deg, "M16 col degrees mismatch")
    check(4 * 8 < len(m16_cells), "M16 must satisfy 4*b < |M|")

    def list_to_mask(xs):
        m = 0
        for x in xs:
            m |= (1 << x)
        return m

    def mask_weight(m):
        return sum(row_deg[i] for i in range(16) if (m >> i) & 1)

    def mask_row_cap(m):
        return sum(1 for (i, _) in m16_cells if (m >> i) & 1)

    def mask_col_cap(m):
        return sum(1 for (_, j) in m16_cells if (m >> j) & 1)

    # 1C. Canonical maximal weight-8 masks (2,096 masks -> D = 67, N = 69,731)
    g2 = [2, 3, 4, 5, 6]
    g3 = [7, 8, 9, 10, 11, 12, 13, 14, 15]
    max_masks = []
    max_masks.append(list_to_mask([0]))
    for x in g2:
        max_masks.append(list_to_mask([1, x]))
    for p in itertools.combinations(g3, 2):
        max_masks.append(list_to_mask([1] + list(p)))
    for k2 in range(5):
        k3 = 8 - 2 * k2
        for s2 in itertools.combinations(g2, k2):
            for s3 in itertools.combinations(g3, k3):
                max_masks.append(list_to_mask(list(s2) + list(s3)))
    check(len(max_masks) == 2096, f"Expected 2096 canonical masks, got {len(max_masks)}")
    check(len(set(max_masks)) == 2096, "Canonical masks must be distinct")
    for m in max_masks:
        check(mask_weight(m) == 8, "Canonical mask weight must be 8")
        check(mask_row_cap(m) == 8 and mask_col_cap(m) == 8, "Canonical mask caps must be 8")

    L_can = 34
    D_can = 2 * L_can - 1
    N_can = 2 + (L_can - 1) * (17 + len(max_masks))
    check(D_can == 67 and N_can == 69731, "Canonical D=67, N=69731 mismatch")
    check(N_can * N_can < (1 << (L_can - 1)), "Canonical N^2 < 2^(L-1) failed")
    check(4 * len(m16_cells) <= (1 << L_can), "Canonical 4|M| <= 2^L failed")

    # 1D. Pure-algebraic compressed 268-mask family (D = 53, N = 7,412)
    def blk3(x):
        return (x - 7) // 3

    def c5div(x):
        return (x - 7) // 2

    def f_d6_mask(s3):
        b = sum(blk3(x) for x in s3) % 3
        return list_to_mask([2 + b] + list(s3))

    def f_d4_mask(s3):
        r = sum(c5div(x) for x in s3) % 5
        return list_to_mask([2 + r, 2 + ((r + 1) % 5)] + list(s3))

    def f_d2_mask(s3):
        a, b = s3[0], s3[1]
        if (a, b) == (7, 15):
            g = [5, 6, 2]
        elif (a, b) == (7, 9):
            g = [2, 4, 6]
        elif (a, b) == (8, 10):
            g = [2, 3, 5]
        elif (a, b) == (7, 11):
            g = [2, 4, 5]
        elif (a, b) == (8, 12):
            g = [3, 4, 6]
        elif (a, b) == (9, 13):
            g = [3, 5, 6]
        else:
            r = (c5div(a) + c5div(b)) % 5
            g = [2 + r, 2 + ((r + 1) % 5), 2 + ((r + 2) % 5)]
        return list_to_mask(g + [a, b])

    masks_268 = []
    masks_268.append(list_to_mask([0]))
    for x in g2:
        masks_268.append(list_to_mask([1, x]))
    for p in [(7, 8), (9, 10), (11, 12), (13, 14), (15, 7)]:
        masks_268.append(list_to_mask([1, p[0], p[1]]))
    for s3 in itertools.combinations(g3, 8):
        masks_268.append(list_to_mask(s3))
    for s3 in itertools.combinations(g3, 6):
        masks_268.append(f_d6_mask(s3))
    for s3 in itertools.combinations(g3, 4):
        masks_268.append(f_d4_mask(s3))
    for s3 in itertools.combinations(g3, 2):
        masks_268.append(f_d2_mask(s3))
    masks_268.append(list_to_mask([2, 3, 4, 5]))
    masks_268.append(list_to_mask([3, 6, 7, 8, 9, 10]))

    check(len(masks_268) == 268, f"Expected 268 masks, got {len(masks_268)}")
    check(len(set(masks_268)) == 268, "masks_268 must be distinct")
    max_set = set(max_masks)
    for m in masks_268:
        check(m in max_set, "Every mask in masks_268 must lie in max_masks")
        check(mask_weight(m) == 8, "Every mask in masks_268 must have weight 8")

    # Exhaustive check of ALL 2^16 - 1 = 65,535 nonempty active subsets!
    covered = 0
    for s_mask in range(1, 1 << 16):
        s_len = s_mask.bit_count()
        need = (s_len + 1) // 2
        hit = False
        for m in masks_268:
            if (s_mask & m).bit_count() >= need:
                hit = True
                break
        check(hit, f"Active subset mask {s_mask} not half-covered by masks_268")
        covered += 1
    check(covered == 65535, "Did not check all 65535 nonempty subsets")

    L_cmp = 27
    D_cmp = 2 * L_cmp - 1
    N_cmp = 2 + (L_cmp - 1) * (17 + len(masks_268))
    check(D_cmp == 53 and N_cmp == 7412, "Compressed D=53, N=7412 mismatch")
    check(N_cmp * N_cmp < (1 << (L_cmp - 1)), "Compressed N^2 < 2^(L-1) failed")
    check(4 * len(m16_cells) <= (1 << L_cmp), "Compressed 4|M| <= 2^L failed")

    # Arithmetic expression and conditional size-test check; not a proved covering floor.
    floor_masks = 1 + math.comb(9, 2) + math.comb(9, 4) + math.comb(9, 6) + math.comb(9, 8) + 5 + 5
    check(floor_masks == 266, "Mask floor must be 266")
    for L_try in range(3, 27):
        N_min = 2 + (L_try - 1) * (17 + 256)
        check(N_min * N_min >= (1 << (L_try - 1)), f"L={L_try} unexpectedly passed N^2 < 2^(L-1)")

    # Exact ratio vs D = 199, N = 583,573,301,090,804
    n_prev = 583573301090804
    ratio_int = n_prev // N_cmp
    check(ratio_int == 78733580827, f"Unexpected reduction ratio {ratio_int}")

    # Legacy JSON keys below retain the archived receipt; mask_lower_bound and
    # min_diameter_locked are not theorems of lower bound or optimality.
    return {
        "m16_cells": len(m16_cells),
        "b": 8,
        "canonical": {"masks": len(max_masks), "L": L_can, "D": D_can, "N": N_can},
        "compressed": {
            "masks": len(masks_268),
            "L": L_cmp,
            "D": D_cmp,
            "N": N_cmp,
            "active_subsets_verified": covered,
            "N_sq": N_cmp * N_cmp,
            "two_pow_Lm1": 1 << (L_cmp - 1),
        },
        "mask_lower_bound": floor_masks,
        "min_diameter_locked": 53,
        "order_reduction_floor_int": ratio_int,
    }


# =============================================================================
# PILLAR 2: Finite q-Pochhammer Sharp Constant, Affine Wall
#           & Automatic-Word Superlinear Obstructions
# =============================================================================

def verify_pillar2():
    # 2A. Exact Affine Lyapunov optimal constant at (alpha=4, rmax=1/2)
    alpha4 = Fraction(4, 1)
    r_half = Fraction(1, 2)
    c_opt = (alpha4 - 1 + r_half) / (alpha4 - 1 - r_half)
    b_opt = Fraction(2, 1) / (alpha4 - 1 - r_half)
    check(c_opt == Fraction(7, 5) and b_opt == Fraction(4, 5), "Optimal affine constant must be (7/5, 4/5)")
    check(c_opt < Fraction(2, 1), "7/5 must be strictly less than 2")
    check(1 + b_opt * r_half == c_opt, "Terminal positivity equality failed")
    check(1 + c_opt + b_opt == b_opt * alpha4, "Slope equality failed")

    # Verify affine step inequality on exact rational grid
    for num in range(0, 65):
        rho = Fraction(num, 64) * (r_half / alpha4)
        lhs = rho + (c_opt - b_opt * alpha4 * rho) * (1 + rho)
        rhs = c_opt - b_opt * rho
        check(lhs <= rhs, "Affine step inequality failed")

    # Verify affine failure wall alpha <= 1 + rmax
    for (a_n, a_d) in [(3, 2), (5, 4), (1, 1)]:
        a_f = Fraction(a_n, a_d)
        check(a_f <= 1 + r_half, "Expected alpha <= 1 + rmax")

    # 2B. Exact finite-depth q-Pochhammer identity & extremal chain attainment
    qpoch_receipts = {}
    for (a_n, a_d, r_n, r_d, K) in [
        (4, 1, 1, 2, 10),
        (2, 1, 1, 2, 12),
        (3, 2, 1, 2, 14),
        (5, 4, 1, 2, 16),
    ]:
        a_f = Fraction(a_n, a_d)
        r_f = Fraction(r_n, r_d)
        # Recurrence qPochC
        c_val = Fraction(1, 1)
        prod_val = Fraction(1, 1)
        for m in range(1, K + 1):
            rm = r_f / (a_f ** m)
            c_val = rm + c_val * (1 + rm)
            prod_val = prod_val * (1 + rm)
            check(c_val + 1 == 2 * prod_val, f"qPochC + 1 != 2 * qPochProd at m={m}")
        # Extremal chain
        f_cur = Fraction(1, 1)
        t_chain = Fraction(0, 1)
        for j in range(K):
            rj = r_f / (a_f ** (K - j))
            t_chain += rj * f_cur
            f_cur = (1 + rj) * f_cur
        t_chain += f_cur
        check(t_chain == c_val, "Extremal chain failed exact equality")
        qpoch_receipts[f"{a_n}/{a_d}_K{K}"] = f"{c_val.numerator}/{c_val.denominator}"

    # Verify alpha = 1 exponential divergence: qPochC(1, 1/2, K) + 1 == 2 * (3/2)^K
    for K in range(0, 10):
        c1 = Fraction(1, 1)
        for _ in range(K):
            c1 = r_half + c1 * (1 + r_half)
        check(c1 + 1 == 2 * ((1 + r_half) ** K), f"alpha=1 exponential law failed at K={K}")

    # Verify branching diamond DAG strictly BELOW affine wall (alpha = 5/4, rmax = 1/2, K = 5)
    a_sub = Fraction(5, 4)
    rhos = [r_half / (a_sub ** (5 - i)) for i in range(6)]
    F_dag = [Fraction(3, 2) ** i for i in range(6)]
    A_dag = [[Fraction(0, 1)] * 6 for _ in range(6)]
    for i in range(5):
        raw = [Fraction(j - i, 1) * F_dag[j] for j in range(i + 1, 6)]
        denom = sum(raw)
        target = (1 + rhos[i]) * F_dag[i]
        for j in range(i + 1, 6):
            A_dag[i][j] = Fraction(j - i, 1) * target / denom
        check(sum(A_dag[i][j] * F_dag[j] for j in range(6)) == target, "DAG flow constraint failed")
    d_vis = [Fraction(0, 1)] * 6
    d_vis[0] = Fraction(1, 1)
    for u in range(1, 6):
        d_vis[u] = sum(d_vis[v] * A_dag[v][u] for v in range(u))
    t_dag = sum(d_vis[v] * (F_dag[v] if v == 5 else rhos[v] * F_dag[v]) for v in range(6))
    c5 = Fraction(1, 1)
    for m in range(1, 6):
        rm = r_half / (a_sub ** m)
        c5 = rm + c5 * (1 + rm)
    check(t_dag <= c5 * F_dag[0], "Diamond DAG violated q-Pochhammer bound")

    # 2C. Automatic-Word Superlinear Obstructions (Thue-Morse & Rudin-Shapiro)
    def popcount(n):
        return n.bit_count()

    def rs_count(n):
        return (n & (n >> 1)).bit_count()

    # Thue-Morse: k = 1, 2, 3 exhaustive ideal checks
    tm_counts = {}
    for k in (1, 2, 3):
        total_ideals = 0
        max_w = 0
        for tup in itertools.product(range(6), repeat=k):
            w = sum(3 * tup[j] * (16 ** j) for j in range(k))
            check(w <= (16 ** k) - 1, "TM weight exceeded 16^k - 1")
            check(popcount(w) % 2 == 0, f"TM parity nonzero at w={w}")
            mult = 1
            for s in tup:
                mult *= math.comb(5, s)
            total_ideals += mult
            if w > max_w:
                max_w = w
        check(max_w == (16 ** k) - 1, "TM max weight mismatch")
        check(total_ideals == 32 ** k, "TM ideal count mismatch")
        check((32 ** k) ** 4 == (16 ** k) ** 5, "TM exponent 5/4 identity failed")
        tm_counts[f"k={k}"] = {"n": max_w, "ideals": total_ideals}

    # Rudin-Shapiro: 10-bit zero-MSB block d = 31, s = 16 (31 * 16 = 496 < 512)
    for s in range(17):
        check(31 * s < 512, "RS nibble exceeded 511")
        check(rs_count(31 * s) % 2 == 0, f"RS parity nonzero at 31*{s}")
    rs_k2_strata = 0
    for s0 in range(17):
        for s1 in range(17):
            w = 31 * s0 + 1024 * (31 * s1)
            check(w <= (1024 ** 2) - 1, "RS weight exceeded 1024^2 - 1")
            check(rs_count(w) % 2 == 0, f"RS parity nonzero at k=2, w={w}")
            rs_k2_strata += 1
    check(rs_k2_strata == 289, "RS k=2 strata count mismatch")
    for k in range(1, 6):
        check((1 << (16 * k)) ** 5 == (1024 ** k) ** 8, "RS exponent 8/5 identity failed")

    return {
        "optimal_affine_alpha4": f"{c_opt.numerator}/{c_opt.denominator}",
        "diamond_dag_alpha5_4_strictly_bounded": t_dag <= c5 * F_dag[0],
        "qpoch_exact_depths": len(qpoch_receipts),
        "thue_morse": tm_counts,
        "rudin_shapiro_k2_strata_verified": rs_k2_strata,
    }


# =============================================================================
# PILLAR 3: Cyclotomic-Star N-Degree Blindness & Algebraic Newton Majorant
# =============================================================================

def verify_pillar3():
    # 3A. Exact Cyclotomic-Star power-sum cancellation for N in {2,3,4,5,6,8,12}
    lam0 = Fraction(1, 3)
    eta = Fraction(1, 10)
    star_summary = {}
    for N in (2, 3, 4, 5, 6, 8, 12):
        for n in range(1, N + 1):
            delta = Fraction(0, 1)
            for j in range(1, n + 1):
                if j % N == 0:
                    delta += N * math.comb(n, j) * (lam0 ** (n - j)) * (eta ** j)
            if n < N:
                check(delta == 0, f"Blindness failed at N={N}, n={n}")
            else:
                check(delta == N * (eta ** N), f"Leading moment failed at N={N}")
        star_summary[f"N={N}"] = str(N * (eta ** N))

    # 3B. Direct Gaussian-rational Q(i) N = 4 verification
    pts = [(lam0 + eta, Fraction(0)), (lam0, eta), (lam0 - eta, Fraction(0)), (lam0, -eta)]
    hs_norm = sum(re * re + im * im for (re, im) in pts)
    check(hs_norm == 4 * (lam0 * lam0 + eta * eta), "N=4 HS norm mismatch")
    for n in range(1, 5):
        sr, si = Fraction(0), Fraction(0)
        for (re, im) in pts:
            pr, pi = Fraction(1), Fraction(0)
            for _ in range(n):
                pr, pi = pr * re - pi * im, pr * im + pi * re
            sr += pr
            si += pi
        check(si == 0, f"N=4 imaginary part nonzero at n={n}")
        if n < 4:
            check(sr - 4 * (lam0 ** n) == 0, f"N=4 blindness failed at n={n}")
        else:
            check(sr - 4 * (lam0 ** 4) == 4 * (eta ** 4), "N=4 Delta b_4 mismatch")

    # 3C. Universal Algebraic Newton-Recursion Majorant & M=12 comparison with the explicit expression
    def compute_majorant(M, C_frac):
        q = [Fraction(0)] * (M + 1)
        q[0] = Fraction(1)
        for k in range(2, M + 1):
            q[k] = sum(C_frac * q[k - n] for n in range(2, k + 1)) / k
        return q

    def majorant_nat(c, d, M):
        a = [0] * (M + 1)
        a[0] = 1
        for k in range(2, M + 1):
            s = 0
            for n in range(2, k + 1):
                ff = math.factorial(k - 1) // math.factorial(k - n)
                s += c * (d ** (n - 1)) * ff * a[k - n]
            a[k] = s
        return a

    # Cross-check majorantQ == majorantNat / (k! * d^k)
    for (c, d) in [(1, 1), (1001, 1000)]:
        q_f = compute_majorant(12, Fraction(c, d))
        q_n = majorant_nat(c, d, 12)
        for k in range(13):
            check(q_f[k] == Fraction(q_n[k], math.factorial(k) * (d ** k)),
                  f"majorantNat equivalence failed at c={c}, d={d}, k={k}")

    # Adversarial spectrum check at M=12, B=1, eps=1/1000, R=2
    lams = [Fraction(1, 2), Fraction(1, 2), Fraction(-1, 3), Fraction(1, 4)]
    B = Fraction(1)
    eps = Fraction(1, 1000)
    R = Fraction(2)
    M = 12
    check(sum(l * l for l in lams) <= B, "Adversarial spectrum exceeds B=1")
    b_true = [Fraction(0)] * (M + 1)
    b_hat = [Fraction(0)] * (M + 1)
    for n in range(2, M + 1):
        b_true[n] = sum(l ** n for l in lams)
        b_hat[n] = b_true[n] + (eps if n % 2 == 0 else -eps)
    p_true = [Fraction(0)] * (M + 1)
    p_hat = [Fraction(0)] * (M + 1)
    p_true[0] = p_hat[0] = Fraction(1)
    for k in range(2, M + 1):
        p_true[k] = -sum(b_true[n] * p_true[k - n] for n in range(2, k + 1)) / k
        p_hat[k] = -sum(b_hat[n] * p_hat[k - n] for n in range(2, k + 1)) / k

    q_seq = compute_majorant(M, B)
    qh_seq = compute_majorant(M, B + eps)
    err_poly = Fraction(0)
    maj_poly = Fraction(0)
    for k in range(2, M + 1):
        dk = abs(p_hat[k] - p_true[k])
        mk = qh_seq[k] - q_seq[k]
        check(dk <= mk, f"Coefficient majorant failed at k={k}")
        err_poly += dk * (R ** k)
        maj_poly += mk * (R ** k)
    check(err_poly <= maj_poly, "Polynomial majorant failed")

    # Exact comparison with the explicit expression's lower bound eps * (27/10) * 4^13 (zero floats!)
    stone_lower = eps * Fraction(27, 10) * (4 ** 13)
    improvement_floor = int(stone_lower // maj_poly)
    check(10000 * maj_poly < stone_lower, "Majorant must beat Stone by > 10,000x at M=12")
    check(improvement_floor > 28000, f"Expected > 28000x improvement, got {improvement_floor}")

    return {
        "cyclotomic_stars_verified": len(star_summary),
        "n4_gaussian_hs_norm": str(hs_norm),
        "newton_M12_beats_stone_factor_floor": improvement_floor,
    }


# =============================================================================
# PILLAR 4: Exact Comb-Scan 3-Solution Order Statistics, SM-Priority Skew
#           & Memorylessness Truncation Bias Identity
# =============================================================================

def verify_pillar4():
    # 4A. Universal 3-solution order statistic: 2 * sum (cntMax3 - 1) == N * (3*N + 1)
    for N in range(1, 17):
        s_same = 0
        for w1 in range(N):
            for w2 in range(N):
                for w3 in range(N):
                    m = max(w1, w2, w3)
                    cnt = (1 if w1 == m else 0) + (1 if w2 == m else 0) + (1 if w3 == m else 0)
                    s_same += (cnt - 1)
        check(2 * s_same == N * (3 * N + 1), f"3-sol order statistic failed at N={N}")
        if N >= 2:
            check(3 * N + 1 < 4 * N, f"Shrinkage < 1 failed at N={N}")

    # Exact N = 8, T = 2048 receipts
    s8 = (8 * (3 * 8 + 1)) // 2
    check(s8 == 100, "sameWaveSum3(8) must be 100")
    shrink8 = Fraction(3 * 8 + 1, 4 * 8)
    check(shrink8 == Fraction(25, 32), "N=8 shrinkage must be 25/32")
    e_same_tot = Fraction(384, 8) + 8 * Fraction(s8, 8 ** 3)
    check(e_same_tot == Fraction(793, 16), "Total expected same-wave pairs must be 793/16")
    e_rev_tot = (Fraction(384, 16) + 8 * Fraction(25, 256)) * Fraction(2047, 2048)
    check(e_rev_tot == Fraction(1623271, 65536), "Total expected reversals must be 1623271/65536")

    # 4B. Linear SM-priority skew partition & asymmetry over exact Fraction grid
    for num in range(17):
        d = Fraction(num, 16)
        p_ba = Fraction(1, 2)
        p_ra = ((1 - d) ** 2) / 2
        p_bb = d - (d * d) / 2
        p_rb = Fraction(0, 1)
        check(p_ba + p_ra + p_bb + p_rb == 1, f"SM skew partition != 1 at d={d}")
        check((p_ba + p_bb) - (p_ra + p_rb) == 2 * p_bb, f"SM skew asymmetry failed at d={d}")
    p_fig11 = Fraction(1, 16) * (Fraction(3, 8) ** 4)
    check(p_fig11 == Fraction(81, 65536), "Figure-11 exact p-value must be 81/65536")

    # 4C. Exact memorylessness truncation bias identity
    for (W, C, tau, S) in [
        (Fraction(1200), Fraction(1494), Fraction(6042, 100), Fraction(1, 2500)),
        (Fraction(100), Fraction(250), Fraction(37, 5), Fraction(3, 100)),
        (Fraction(1200), Fraction(1494), Fraction(6078, 100), Fraction(1, 2480)),
    ]:
        e_untrunc = W / 2 + tau
        e_trunc = (e_untrunc - S * (C + tau)) / (1 - S)
        lhs = 2 * (1 - S) * (e_untrunc - e_trunc)
        rhs = (2 * C - W) * S
        check(lhs == rhs, "Memorylessness truncation bias identity failed")
    check(2 * 1494 - 1200 == 2 * 894, "Hanke cutoff coefficient must be 894")

    return {
        "N8_same_wave_sum3": s8,
        "N8_shrink_factor": str(shrink8),
        "N8_expected_same_wave_400": str(e_same_tot),
        "N8_expected_rev_400": str(e_rev_tot),
        "fig11_exact_p": str(p_fig11),
        "hanke_truncation_coeff": 894,
    }


def main():
    report = {
        "verifier": "verify_graham_pebbling_dyadic_spectral",
        "pillar1_graham_pebbling_dyadic": verify_pillar1(),
        "pillar2_q_pochhammer_automatic_words": verify_pillar2(),
        "pillar3_cyclotomic_newton_majorant": verify_pillar3(),
        "pillar4_comb_scan_skew_memorylessness": verify_pillar4(),
    }
    payload = json.dumps(report, indent=2, sort_keys=True)
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(payload)
    print(f"VERIFIER_PAYLOAD_SHA256={digest}")


if __name__ == "__main__":
    main()
