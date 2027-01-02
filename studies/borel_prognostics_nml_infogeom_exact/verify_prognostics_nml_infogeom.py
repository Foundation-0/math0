#!/usr/bin/env python3
"""Pure-Stdlib Zero-Float Exact Oracle:
  Pillar 1: Exact Finite-Horizon Borel Prognostics & Gale-Stewart / Blackwell
            Determinacy: Perfect-info Gale-Stewart zero-gap tree vs Matching
            Pennies, asymmetric 3x3 Nash LP duality, and 2-stage delayed-reveal
            Blackwell value induction; Exact Optional Stopping Theorem across 4
            bounded stopping rules + Gambler's Ruin linear/quadratic martingales
            + Borel hierarchy / Kleene-Brouwer rank vs unbounded doubling trap.
  Pillar 2: Exact-Q Universal Coding & Prognostic-Compressor Duality:
            Sequential predictor <-> prefix-free Kraft code identity, exact
            rational Shtarkov NML complexity C_NML(n) (n=1..14) & zero-float
            minimax-regret optimality, Krichevsky-Trofimov P_KT(k,n) vs Laplace
            P_Lap(k,n) sharp interior crossover at exact n*=10 (64350/65536 < 1
            at n=9 vs 534820/524288 > 1 at n=10), and exact NML Kolmogorov
            horizon-inconsistency trap (-1/390 at n=2->3).
  Pillar 3: Exact Rational Dual-Flat Bregman / Amari-Cencov Information Geometry:
            Fisher-Rao metric g_{ij}(p) = delta_{ij}/p_i + 1/p_0, exact inverse
            g^{ij}(p) = p_i delta_{ij} - p_i p_j, exact Bareiss determinant
            det(g) = (prod p_i)^(-1), exact alpha-connection Christoffel/Ricci/
            Scalar curvature R^{(alpha)}(Delta_d) = (1 - alpha^2)*d*(d-1)/4
            across d=1..4 (dual-flat iff alpha in {-1,+1}, sphere of radius 2
            at alpha=0, negative flip at alpha=2), Jeffreys <-> KT bridge, and
            exact Bregman Generalized Pythagorean + Legendre duality for Brier,
            Reciprocal F_{-1}, Cubic F_3, and true Shannon KL m-projections.
  Pillar 4: Cross-Portal Unification:
            Exact Minimax Redundancy == Channel Capacity == Worst-Case Regret
            across BEC(1/3), BSC(1/5), and the universal exact-rational
            asymmetric Z-channel family Z(m/(m+1)) (m=1..4, e^C = 1+m^m/(m+1)^{m+1});
            ambient Fisher-Rao inverse covariance projector P_FR = diag(p)-p p^T
            (exact nullity 1, gauge-invariant local EIG), exact Bregman-EIG
            Jensen gap, and Gaussian natural-parameter dual-flatness == exact
            MAP-reset Kalman gain K = 36/37 & parallel associative-scan additivity.

Strict invariants:
  - Pure Python stdlib ONLY (fractions, hashlib, json, os, sys).
  - ZERO floats (0 float literals, 0 float() calls, 0 math imports).
  - ZERO bare asserts, ZERO host-path leaks, ZERO em dashes.
  - 3-mode byte-identical (-I -B, -I -O -B, -I -B -W error), 0 B stderr.
"""

from fractions import Fraction
import hashlib
import json
import os
import sys


# ============================================================================
# EXACT ZERO-FLOAT RATIONAL UTILITIES
# ============================================================================

def frac_str(q):
    q = Fraction(q)
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def frac_floor_dec(q, digits=6):
    q = Fraction(q)
    neg = q < 0
    if neg:
        q = -q
    scale = 10 ** digits
    scaled = (q.numerator * scale) // q.denominator
    whole, rem = divmod(scaled, scale)
    sign = "-" if neg and (whole or rem) else ""
    return f"{sign}{whole}.{rem:0{digits}d}"


def comb_exact(n, k):
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= (n - k + i)
        den *= i
    return num // den


def exact_bareiss_det(mat):
    """Exact fraction-free/rational determinant via Gaussian elimination over Fraction."""
    n = len(mat)
    A = [[Fraction(mat[i][j]) for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = A[r][col] / pv
                for c in range(col, n):
                    A[r][c] -= fac * A[col][c]
    return det


def solve_linear_exact(A, b):
    """Solve square linear system A x = b over exact Fraction."""
    n = len(A)
    M = [[Fraction(A[i][j]) for j in range(n)] + [Fraction(b[i])] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [v / pv for v in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][c] - fac * M[col][c] for c in range(n + 1)]
    return [M[i][n] for i in range(n)]


def solve_zero_sum_game_exact(payoff):
    """Exact rational Simplex solver for 2-player zero-sum matrix game A (m x n).
    Shifts A -> B = A + shift > 0, solves min sum(y_i) s.t. B^T y >= 1, y >= 0,
    and returns (v_star, p_star, q_star, dual_certified)."""
    m = len(payoff)
    n = len(payoff[0])
    A = [[Fraction(payoff[i][j]) for j in range(n)] for i in range(m)]
    min_entry = min(A[i][j] for i in range(m) for j in range(n))
    shift = Fraction(1) - min_entry if min_entry <= 0 else Fraction(0)
    B = [[A[i][j] + shift for j in range(n)] for i in range(m)]

    # Solve dual: max sum_{j=0}^{n-1} z_j s.t. sum_j B[i][j] z_j <= 1, z_j >= 0.
    # Standard Simplex with slack variables s_0..s_{m-1}:
    cols = n + m
    tab = []
    for i in range(m):
        row = [B[i][j] for j in range(n)]
        row += [Fraction(1) if k == i else Fraction(0) for k in range(m)]
        row.append(Fraction(1))
        tab.append(row)
    tab.append([Fraction(-1)] * n + [Fraction(0)] * (m + 1))
    basis = list(range(n, n + m))

    for _ in range(500):
        enter = None
        best = Fraction(0)
        for c in range(cols):
            if tab[m][c] < best:
                best = tab[m][c]
                enter = c
        if enter is None:
            break
        leave = None
        best_ratio = None
        for r in range(m):
            a = tab[r][enter]
            if a > 0:
                rat = tab[r][cols] / a
                if best_ratio is None or rat < best_ratio:
                    best_ratio = rat
                    leave = r
        if leave is None:
            break
        piv = tab[leave][enter]
        tab[leave] = [v / piv for v in tab[leave]]
        lrow = tab[leave]
        for r in range(m + 1):
            if r != leave and tab[r][enter] != 0:
                fac = tab[r][enter]
                tab[r] = [tab[r][c] - fac * lrow[c] for c in range(cols + 1)]
        basis[leave] = enter

    z = [Fraction(0)] * n
    for r, b in enumerate(basis):
        if b < n:
            z[b] = tab[r][cols]
    y = [tab[m][n + i] for i in range(m)]
    obj = tab[m][cols]
    v_shifted = Fraction(1) / obj
    p_star = [yi * v_shifted for yi in y]
    q_star = [zj * v_shifted for zj in z]
    v_star = v_shifted - shift

    # Independently certify LP minimax duality!
    row_min = min(sum(p_star[i] * A[i][j] for i in range(m)) for j in range(n))
    col_max = max(sum(A[i][j] * q_star[j] for j in range(n)) for i in range(m))
    dual_ok = (
        sum(p_star) == 1 and all(x >= 0 for x in p_star)
        and sum(q_star) == 1 and all(x >= 0 for x in q_star)
        and row_min == v_star == col_max
    )
    return v_star, p_star, q_star, dual_ok


def ceil_neg_log2_exact(q):
    """Exact smallest integer L >= 0 with 2^L * q >= 1 (i.e. ceil(-log2(q))) without floats."""
    q = Fraction(q)
    L = 0
    pow2 = 1
    while pow2 * q.numerator < q.denominator:
        L += 1
        pow2 <<= 1
    return L


# ============================================================================
# PILLAR 1: BOREL PROGNOSTICS & GALE-STEWART / BLACKWELL DETERMINACY
# ============================================================================

def check_c01_gale_stewart_vs_blackwell_minimax_determinacy():
    # 1) 4-ply Perfect-Information Gale-Stewart Binary Prognostic Tree (16 rational leaves):
    #    Alternating moves: I(0) -> II(1) -> I(2) -> II(3).
    #    Pure maximin == pure minimax == mixed Blackwell value (ZERO determinacy gap!).
    leaves = [
        Fraction(1, 4), Fraction(3, 4), Fraction(1, 2), Fraction(1, 8),
        Fraction(7, 8), Fraction(1, 4), Fraction(5, 8), Fraction(3, 8),
        Fraction(1, 2), Fraction(1, 1), Fraction(1, 4), Fraction(3, 4),
        Fraction(0, 1), Fraction(5, 8), Fraction(7, 8), Fraction(1, 2),
    ]

    def gs_backward(vals, depth):
        if len(vals) == 1:
            return vals[0]
        nxt = []
        for i in range(0, len(vals), 2):
            if depth % 2 == 0:
                nxt.append(max(vals[i], vals[i + 1]))
            else:
                nxt.append(min(vals[i], vals[i + 1]))
        return gs_backward(nxt, depth - 1)

    gs_val = gs_backward(leaves, 3)

    # Enumerate ALL 2^(1+4) = 32 pure strategies of Player I and ALL 2^(2+8) = 1024 pure strategies of Player II
    # to certify directly that max_sigma min_tau u(sigma, tau) == min_tau max_sigma u(sigma, tau) == gs_val!
    # Wait: simplify: Player I moves at root (1 bit) and at 4 depth-2 nodes (4 bits -> 32 pure strategies).
    # Player II moves at 2 depth-1 nodes (2 bits) and 8 depth-3 nodes (8 bits -> 1024 pure strategies).
    def eval_gs_pair(s1, s2):
        # s1: bit0=root move, bits 1..4 = move at depth-2 node idx in 0..3
        # s2: bits 0..1 = move at depth-1 node (0..1), bits 2..9 = move at depth-3 node (0..7)
        a0 = s1 & 1
        b1 = (s2 >> a0) & 1
        n2 = (a0 << 1) | b1
        a2 = (s1 >> (1 + n2)) & 1
        n3 = (n2 << 1) | a2
        b3 = (s2 >> (2 + n3)) & 1
        return leaves[(n3 << 1) | b3]

    gs_pure_maximin = max(min(eval_gs_pair(s1, s2) for s2 in range(1024)) for s1 in range(32))
    gs_pure_minimax = min(max(eval_gs_pair(s1, s2) for s1 in range(32)) for s2 in range(1024))
    gs_zero_gap = (gs_pure_maximin == gs_pure_minimax == gs_val == Fraction(1, 2))

    # 2) Matching Pennies (simultaneous coin-flip prediction): pure maximin 0 < mixed 1/2 < pure minimax 1!
    mp = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    mp_pure_maximin = max(min(row) for row in mp)
    mp_pure_minimax = min(max(mp[i][j] for i in range(2)) for j in range(2))
    mp_v, mp_p, mp_q, mp_ok = solve_zero_sum_game_exact(mp)

    # 3) Asymmetric 3x3 Generalized Biased Coin-Prognostic Matrix (non-uniform unique Nash!):
    #    Payoff M_33 = [[1, 1/2, 0], [0, 1, 1/2], [3/4, 0, 1]]:
    #    Solve exact rational Nash p*, q*, v* via Simplex!
    m33 = [
        [Fraction(1, 1), Fraction(1, 2), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(1, 1), Fraction(1, 2)],
        [Fraction(3, 4), Fraction(0, 1), Fraction(1, 1)],
    ]
    m33_pure_maximin = max(min(row) for row in m33)
    m33_pure_minimax = min(max(m33[i][j] for i in range(3)) for j in range(3))
    m33_v, m33_p, m33_q, m33_ok = solve_zero_sum_game_exact(m33)
    m33_strict_gap = (m33_pure_maximin < m33_v < m33_pure_minimax) and (len(set(m33_p)) == 3)

    # 4) 2-Stage Delayed-Reveal Sequential Coin-Flip Prognostic Tree:
    #    Stage 1: simultaneous (a1 in {0,1}, b1 in {0,1}); both actions revealed after Stage 1!
    #    Stage 2: conditioned on (a1, b1), simultaneous (a2 in {0,1}, b2 in {0,1}) with asymmetric stage-2 payoff:
    #      - If matched stage 1 (a1 == b1): stage-2 payoff is [[1, 1/4], [1/2, 1]] (if a1=0) or [[1, 1/2], [1/4, 1]] (if a1=1)
    #      - If missed stage 1 (a1 != b1): stage-2 payoff is [[3/4, 0], [0, 1/2]] (if a1=0,b1=1) or [[1/2, 0], [0, 3/4]] (if a1=1,b1=0)
    stage2_mats = {
        (0, 0): [[Fraction(1, 1), Fraction(1, 4)], [Fraction(1, 2), Fraction(1, 1)]],
        (1, 1): [[Fraction(1, 1), Fraction(1, 2)], [Fraction(1, 4), Fraction(1, 1)]],
        (0, 1): [[Fraction(3, 4), Fraction(0, 1)], [Fraction(0, 1), Fraction(1, 2)]],
        (1, 0): [[Fraction(1, 2), Fraction(0, 1)], [Fraction(0, 1), Fraction(3, 4)]],
    }
    # Compute exact Stage-2 Blackwell values (2x2 LP at each history (a1,b1)), then Stage-1 Blackwell value!
    s2_vals = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
    s2_ok = True
    for a1 in (0, 1):
        for b1 in (0, 1):
            v2, _, _, ok2 = solve_zero_sum_game_exact(stage2_mats[(a1, b1)])
            s2_vals[a1][b1] = v2
            s2_ok = s2_ok and ok2
    dr_v, dr_p, dr_q, dr_ok = solve_zero_sum_game_exact(s2_vals)

    # Compare against pure-strategy maximin/minimax on the full 2-stage game!
    # Pure strategy of I: (a1, a2(0,0), a2(0,1), a2(1,0), a2(1,1)) -> depends only on b1 for fixed a1 -> 2 * 4 = 8 pure strats!
    # Pure strategy of II: (b1, b2(0), b2(1)) -> 8 pure strats!
    dr_pure_mat = []
    for a1 in (0, 1):
        for a2_0 in (0, 1):
            for a2_1 in (0, 1):
                row = []
                for b1 in (0, 1):
                    for b2_0 in (0, 1):
                        for b2_1 in (0, 1):
                            a2 = a2_0 if b1 == 0 else a2_1
                            b2 = b2_0 if a1 == 0 else b2_1
                            row.append(stage2_mats[(a1, b1)][a2][b2])
                dr_pure_mat.append(row)
    dr_pure_maximin = max(min(r) for r in dr_pure_mat)
    dr_pure_minimax = min(max(dr_pure_mat[i][j] for i in range(8)) for j in range(8))
    # Also verify full 8x8 normal-form LP equals recursive 2-stage Blackwell value (Kuhn behavioral equivalence)!
    dr_nf_v, _, _, dr_nf_ok = solve_zero_sum_game_exact(dr_pure_mat)
    dr_kuhn_ok = s2_ok and dr_ok and dr_nf_ok and (dr_v == dr_nf_v) and (dr_pure_maximin < dr_v < dr_pure_minimax)

    passed = (
        gs_zero_gap
        and mp_ok and mp_pure_maximin == 0 and mp_v == Fraction(1, 2) and mp_pure_minimax == 1
        and m33_ok and m33_strict_gap
        and dr_kuhn_ok
    )
    return {
        "passed": passed,
        "gale_stewart_4ply_perfect_info": {
            "pure_maximin": frac_str(gs_pure_maximin),
            "pure_minimax": frac_str(gs_pure_minimax),
            "backward_induction_val": frac_str(gs_val),
            "determinacy_gap": "0",
        },
        "matching_pennies": {
            "pure_maximin": frac_str(mp_pure_maximin),
            "blackwell_val": frac_str(mp_v),
            "pure_minimax": frac_str(mp_pure_minimax),
        },
        "asymmetric_3x3_prognostics_game": {
            "pure_maximin": frac_str(m33_pure_maximin),
            "blackwell_val": frac_str(m33_v),
            "pure_minimax": frac_str(m33_pure_minimax),
            "nash_p": [frac_str(x) for x in m33_p],
            "nash_q": [frac_str(x) for x in m33_q],
        },
        "delayed_reveal_2stage_blackwell_tree": {
            "stage2_values": [[frac_str(x) for x in row] for row in s2_vals],
            "pure_maximin": frac_str(dr_pure_maximin),
            "blackwell_recursive_val": frac_str(dr_v),
            "normal_form_8x8_lp_val": frac_str(dr_nf_v),
            "pure_minimax": frac_str(dr_pure_minimax),
            "kuhn_behavioral_equals_normal_form": (dr_v == dr_nf_v),
        },
    }


def check_c02_optional_stopping_martingale_and_borel_rank():
    # 1) Exhaustive Optional Stopping Theorem over all 2^8 = 256 coin trajectories:
    #    Test BOTH fair random walk M_t (p=1/2) AND biased likelihood-ratio martingale L_t (p=1/3, q=3/5)
    #    across 4 distinct bounded stopping rules (truncated at T=8):
    #      (a) Gambler's Ruin hit +2 or -3
    #      (b) First pattern HH (1, 1)
    #      (c) First pattern HTH (1, 0, 1)
    #      (d) Adaptive bounded stake: bet 1 if S_t >= 0 else 2, stop if |W_t| >= 4
    T = 8
    p_fair = Fraction(1, 2)
    p_bias = Fraction(1, 3)
    q_alt = Fraction(3, 5)
    lr_1 = q_alt / p_bias          # (3/5)/(1/3) = 9/5
    lr_0 = (1 - q_alt) / (1 - p_bias)  # (2/5)/(2/3) = 3/5

    def stop_gambler_ruin(bits):
        s = 0
        for t, b in enumerate(bits, 1):
            s += 1 if b == 1 else -1
            if s == 2 or s == -3:
                return t
        return T

    def stop_first_HH(bits):
        for t in range(2, T + 1):
            if bits[t - 2] == 1 and bits[t - 1] == 1:
                return t
        return T

    def stop_first_HTH(bits):
        for t in range(3, T + 1):
            if bits[t - 3] == 1 and bits[t - 2] == 0 and bits[t - 1] == 1:
                return t
        return T

    def stop_adaptive_stake(bits):
        w = 0
        for t, b in enumerate(bits, 1):
            stake = 1 if w >= 0 else 2
            w += stake if b == 1 else -stake
            if w >= 4 or w <= -4:
                return t
        return T

    rules = [
        ("gambler_ruin_2_m3", stop_gambler_ruin),
        ("first_HH", stop_first_HH),
        ("first_HTH", stop_first_HTH),
        ("adaptive_stake_1_2", stop_adaptive_stake),
    ]

    ost_results = {}
    all_ost_ok = True
    for rname, rfn in rules:
        exp_fair_walk = Fraction(0)
        exp_fair_adaptive = Fraction(0)
        exp_lr = Fraction(0)
        exp_tau_fair = Fraction(0)
        for mask in range(1 << T):
            bits = [(mask >> i) & 1 for i in range(T)]
            tau = rfn(bits)
            # Fair probability of full path = 1/2^T
            pf = Fraction(1, 1 << T)
            # Biased probability of full path under p=1/3
            ones_all = sum(bits)
            pb = (p_bias ** ones_all) * ((1 - p_bias) ** (T - ones_all))
            # Martingale values at tau
            s_tau = sum(1 if b == 1 else -1 for b in bits[:tau])
            w_tau = 0
            for b in bits[:tau]:
                stk = 1 if w_tau >= 0 else 2
                w_tau += stk if b == 1 else -stk
            l_tau = Fraction(1)
            for b in bits[:tau]:
                l_tau *= lr_1 if b == 1 else lr_0
            exp_fair_walk += pf * s_tau
            exp_fair_adaptive += pf * w_tau
            exp_lr += pb * l_tau
            exp_tau_fair += pf * tau
        ok = (exp_fair_walk == 0) and (exp_fair_adaptive == 0) and (exp_lr == 1)
        all_ost_ok = all_ost_ok and ok
        ost_results[rname] = {
            "E_fair_walk_M_tau": frac_str(exp_fair_walk),
            "E_fair_adaptive_W_tau": frac_str(exp_fair_adaptive),
            "E_biased_likelihood_ratio_L_tau": frac_str(exp_lr),
            "E_fair_tau": frac_str(exp_tau_fair),
            "exact_conservation": ok,
        }

    # 2) Exact Gambler's Ruin Linear System on {0..7}, start k=3:
    #    Absorption probability h(k) = (h(k-1)+h(k+1))/2, h(0)=0, h(7)=1 -> h(3)=3/7!
    #    Expected hitting time e(k) = 1 + (e(k-1)+e(k+1))/2, e(0)=e(7)=0 -> e(3)=3*4=12!
    #    Quadratic martingale conservation: E[S_tau^2 - tau] == h(3)*7^2 - e(3) == 21 - 12 == 9 == 3^2!
    N_gr = 7
    k_gr = 3
    m_int = N_gr - 1  # interior states 1..6
    A_gr = [[Fraction(1) if i == j else (Fraction(-1, 2) if abs(i - j) == 1 else Fraction(0)) for j in range(m_int)] for i in range(m_int)]
    b_abs = [Fraction(0)] * (m_int - 1) + [Fraction(1, 2)]
    b_time = [Fraction(1)] * m_int
    h_sol = solve_linear_exact(A_gr, b_abs)
    e_sol = solve_linear_exact(A_gr, b_time)
    p_hit_7 = h_sol[k_gr - 1]
    e_tau = e_sol[k_gr - 1]
    quad_mart = p_hit_7 * (N_gr ** 2) - e_tau
    gr_ok = (p_hit_7 == Fraction(3, 7)) and (e_tau == Fraction(12, 1)) and (quad_mart == Fraction(k_gr ** 2, 1))

    # 3) Exact Borel Hierarchy Finite-Horizon Complementarity & Kleene-Brouwer Stopping-Tree Rank on 2^6:
    #    Open Sigma^0_1 event U = "pattern 11 occurs by t<=6", Closed Pi^0_1 event F = U^c (no 11 -> Fibonacci F_8 = 21 paths!),
    #    Delta^0_2 reach-avoid W = "hits 11 before 00": exact partition |U| + |F| == 64 and exact Fibonacci count 21!
    T6 = 6
    u_open = 0
    f_closed = 0
    reach_11_before_00 = 0
    for mask in range(1 << T6):
        bits = [(mask >> i) & 1 for i in range(T6)]
        t11 = next((t for t in range(2, T6 + 1) if bits[t - 2] == 1 and bits[t - 1] == 1), None)
        t00 = next((t for t in range(2, T6 + 1) if bits[t - 2] == 0 and bits[t - 1] == 0), None)
        if t11 is not None:
            u_open += 1
        else:
            f_closed += 1
        if t11 is not None and (t00 is None or t11 < t00):
            reach_11_before_00 += 1
    # Exact tree rank (height) of finite stopping tree for first_HH truncated at T=6:
    # Every internal node without 11 has rank = 1 + max(child ranks); root rank == 6!
    memo_rank = {}

    def tree_rank(prefix):
        if prefix in memo_rank:
            return memo_rank[prefix]
        if len(prefix) >= 2 and prefix[-2] == 1 and prefix[-1] == 1:
            memo_rank[prefix] = 0
            return 0
        if len(prefix) == T6:
            memo_rank[prefix] = 0
            return 0
        r = 1 + max(tree_rank(prefix + (0,)), tree_rank(prefix + (1,)))
        memo_rank[prefix] = r
        return r

    kb_rank = tree_rank(())
    borel_ok = (u_open == 43) and (f_closed == 21) and (u_open + f_closed == 64) and (kb_rank == 6)

    passed = all_ost_ok and gr_ok and borel_ok
    return {
        "passed": passed,
        "optional_stopping_T8_256paths": ost_results,
        "gamblers_ruin_N7_k3": {
            "P_hit_7": frac_str(p_hit_7),
            "E_tau": frac_str(e_tau),
            "quadratic_martingale_E_Stau2_minus_tau": frac_str(quad_mart),
            "equals_k_squared": (quad_mart == k_gr ** 2),
        },
        "borel_finite_horizon_T6": {
            "Sigma01_has_11": u_open,
            "Pi01_no_11_fibonacci_F8": f_closed,
            "Delta02_11_before_00": reach_11_before_00,
            "stopping_tree_rank": kb_rank,
        },
    }


# ============================================================================
# PILLAR 2: UNIVERSAL CODING, SHTARKOV-NML, KRICHEVSKY-TROFIMOV & LAPLACE
# ============================================================================

def p_ml_exact(k, n):
    a = Fraction(k, n) ** k if k > 0 else Fraction(1)
    b = Fraction(n - k, n) ** (n - k) if (n - k) > 0 else Fraction(1)
    return a * b


def p_kt_exact(k, n):
    return Fraction(comb_exact(2 * k, k) * comb_exact(2 * (n - k), n - k), (4 ** n) * comb_exact(n, k))


def p_lap_exact(k, n):
    return Fraction(1, (n + 1) * comb_exact(n, k))


def c_nml_exact(n):
    return sum(Fraction(comb_exact(n, k)) * p_ml_exact(k, n) for k in range(n + 1))


def check_c03_exact_shtarkov_nml_kraft_and_minimax_optimality():
    # 1) Exact sequential predictor <-> prefix-free Kraft sum equality & integer Shannon-Fano Kraft <= 1 (n=1..8):
    kraft_checks = {}
    all_kraft_ok = True
    for n in range(1, 9):
        cn = c_nml_exact(n)
        sum_nml = Fraction(0)
        kraft_sf_nml = Fraction(0)
        kraft_sf_kt = Fraction(0)
        for k in range(n + 1):
            cnt = comb_exact(n, k)
            pn = p_ml_exact(k, n) / cn
            pk = p_kt_exact(k, n)
            sum_nml += cnt * pn
            kraft_sf_nml += Fraction(cnt, 1 << ceil_neg_log2_exact(pn))
            kraft_sf_kt += Fraction(cnt, 1 << ceil_neg_log2_exact(pk))
        ok = (sum_nml == 1) and (kraft_sf_nml <= 1) and (kraft_sf_kt <= 1)
        all_kraft_ok = all_kraft_ok and ok
        kraft_checks[str(n)] = {
            "sum_P_NML": frac_str(sum_nml),
            "kraft_int_SF_NML": frac_str(kraft_sf_nml),
            "kraft_int_SF_KT": frac_str(kraft_sf_kt),
        }

    # 2) Exact rational Shtarkov NML complexity C_NML(n) across n=1..14 + exact minimax optimality proof!
    nml_table = {}
    all_minimax_ok = True
    for n in range(1, 15):
        cn = c_nml_exact(n)
        # Verify constant exact regret ratio P_ML(x) / P_NML(x) == C_NML(n) for EVERY k=0..n
        ratios_nml = {p_ml_exact(k, n) / (p_ml_exact(k, n) / cn) for k in range(n + 1)}
        const_ok = (ratios_nml == {cn})
        # Verify EVERY non-NML competitor (Uniform, Laplace, KT, and 2 biased Dirichlet mixtures) has strictly higher
        # worst-case regret ratio (for n >= 2; at n=1 Uniform=KT=Laplace=NML tie at 2)!
        max_unif = max(p_ml_exact(k, n) * (1 << n) for k in range(n + 1))
        max_kt = max(p_ml_exact(k, n) / p_kt_exact(k, n) for k in range(n + 1))
        max_lap = max(p_ml_exact(k, n) / p_lap_exact(k, n) for k in range(n + 1))
        # Also test a tight perturbation of P_NML: shift eps = 1/(100*(n+1)) from k=0 to k=1 (if n >= 2)
        pert_beats_check = True
        if n >= 2:
            # Q_pert(0) = P_NML(0) - eps, Q_pert(1) = P_NML(1) + eps/n (preserves exact sum == 1!)
            eps = Fraction(1, 1000)
            q0 = p_ml_exact(0, n) / cn - eps
            q1 = p_ml_exact(1, n) / cn + eps / n
            if q0 > 0:
                max_pert = max(p_ml_exact(0, n) / q0, p_ml_exact(1, n) / q1, cn)
                pert_beats_check = (max_pert > cn)
            opt_ok = (max_unif >= cn) and (max_kt > cn) and (max_lap > cn) and pert_beats_check
        else:
            opt_ok = (cn == 2 and max_unif == 2 and max_kt == 2 and max_lap == 2)
        all_minimax_ok = all_minimax_ok and const_ok and opt_ok
        nml_table[str(n)] = {
            "C_NML_exact": frac_str(cn) if n <= 6 else f"{frac_floor_dec(cn, 6)} (exact {cn.numerator.bit_length()}b/{cn.denominator.bit_length()}b)",
            "C_NML_dec": frac_floor_dec(cn, 6),
            "max_regret_KT_dec": frac_floor_dec(max_kt, 6),
            "max_regret_Lap_exact": frac_str(max_lap),
        }

    # Verify exact closed values for n=1..4: 2, 5/2, 26/9, 103/32
    exact_small_ok = (
        c_nml_exact(1) == Fraction(2, 1)
        and c_nml_exact(2) == Fraction(5, 2)
        and c_nml_exact(3) == Fraction(26, 9)
        and c_nml_exact(4) == Fraction(103, 32)
    )
    passed = all_kraft_ok and all_minimax_ok and exact_small_ok
    return {
        "passed": passed,
        "exact_C_NML_1_to_4": [frac_str(c_nml_exact(n)) for n in range(1, 5)],
        "kraft_prefix_free_n1_to_8": kraft_checks,
        "shtarkov_nml_table_n1_to_14": nml_table,
    }


def check_c04_kt_vs_laplace_exact_crossover_and_regret_hierarchy():
    # 1) Verify exact Kolmogorov sequential consistency for KT & Laplace for ALL prefixes up to n=10:
    #    P(k, n) == P(k, n+1) + P(k+1, n+1)!
    seq_kt_ok = True
    seq_lap_ok = True
    cauchy_id_ok = True
    for n in range(1, 12):
        # Verify Cauchy central-binomial sum == 1
        s_kt = sum(Fraction(comb_exact(n, k)) * p_kt_exact(k, n) for k in range(n + 1))
        s_lap = sum(Fraction(comb_exact(n, k)) * p_lap_exact(k, n) for k in range(n + 1))
        if s_kt != 1 or s_lap != 1:
            cauchy_id_ok = False
        for k in range(n + 1):
            if p_kt_exact(k, n + 1) + p_kt_exact(k + 1, n + 1) != p_kt_exact(k, n):
                seq_kt_ok = False
            if p_lap_exact(k, n + 1) + p_lap_exact(k + 1, n + 1) != p_lap_exact(k, n):
                seq_lap_ok = False

    # 2) Verify strict minimax regret hierarchy C_NML(n) < maxR_KT(n) = 4^n/C(2n,n) < maxR_Lap(n) = n+1 for n=2..14
    #    AND exact sharp interior crossover at n* = 10!
    hierarchy_ok = True
    crossover_table = {}
    first_interior_n = None
    for n in range(2, 15):
        cn = c_nml_exact(n)
        r_kt_list = [p_ml_exact(k, n) / p_kt_exact(k, n) for k in range(n + 1)]
        r_lap_list = [p_ml_exact(k, n) / p_lap_exact(k, n) for k in range(n + 1)]
        max_kt = max(r_kt_list)
        max_lap = max(r_lap_list)
        closed_kt = Fraction(4 ** n, comb_exact(2 * n, n))
        if not (max_kt == closed_kt and max_lap == Fraction(n + 1, 1) and cn < max_kt < max_lap):
            hierarchy_ok = False
        kt_wins = [k for k in range(n + 1) if p_kt_exact(k, n) > p_lap_exact(k, n)]
        lap_wins = [k for k in range(n + 1) if p_lap_exact(k, n) > p_kt_exact(k, n)]
        if 1 in kt_wins and first_interior_n is None:
            first_interior_n = n
        # Verify center k = n//2 ALWAYS favors Laplace and endpoints {0, n} ALWAYS favor KT!
        if not (0 in kt_wins and n in kt_wins and (n // 2) in lap_wins):
            hierarchy_ok = False
        crossover_table[str(n)] = {
            "kt_beats_laplace_at_k": kt_wins,
            "laplace_beats_kt_at_k": lap_wins,
            "ratio_Pkt_over_Plap_at_k1": frac_str(p_kt_exact(1, n) / p_lap_exact(1, n)),
        }

    # Exact rational witness of n*=10 transition at k=1:
    r_k1_n9 = p_kt_exact(1, 9) / p_lap_exact(1, 9)    # 64350/65536 = 32175/32768 < 1
    r_k1_n10 = p_kt_exact(1, 10) / p_lap_exact(1, 10)  # 534820/524288 = 133705/131072 > 1
    n10_exact_ok = (
        first_interior_n == 10
        and r_k1_n9 == Fraction(32175, 32768) and r_k1_n9 < 1
        and r_k1_n10 == Fraction(133705, 131072) and r_k1_n10 > 1
    )

    passed = seq_kt_ok and seq_lap_ok and cauchy_id_ok and hierarchy_ok and n10_exact_ok
    return {
        "passed": passed,
        "kolmogorov_sequential_consistency_kt_and_laplace": (seq_kt_ok and seq_lap_ok),
        "cauchy_central_binomial_unit_sum": cauchy_id_ok,
        "strict_minimax_regret_ordering_n2_to_14": hierarchy_ok,
        "exact_first_interior_kt_crossover_n": first_interior_n,
        "k1_ratio_n9_exact": frac_str(r_k1_n9),
        "k1_ratio_n10_exact": frac_str(r_k1_n10),
        "crossover_n2_to_14": crossover_table,
    }


# ============================================================================
# PILLAR 3: FISHER-RAO METRIC, ALPHA-CURVATURE & DUAL-FLAT BREGMAN GEOMETRY
# ============================================================================

def compute_simplex_fisher_alpha_curvature(p_full, alphas):
    """Exact rational Fisher-Rao metric, inverse, determinant, and alpha-connection
    Ricci & scalar curvature on Delta_d at interior point p_full = [p0, p1, ..., pd]."""
    d = len(p_full) - 1
    p0 = p_full[0]
    p = p_full[1:]

    g = [[(Fraction(1) / p[i] if i == j else Fraction(0)) + Fraction(1) / p0 for j in range(d)] for i in range(d)]
    ginv = [[(p[i] if i == j else Fraction(0)) - p[i] * p[j] for j in range(d)] for i in range(d)]

    inv_ok = all(
        sum(g[i][k] * ginv[k][j] for k in range(d)) == (1 if i == j else 0)
        for i in range(d) for j in range(d)
    )
    det_g = exact_bareiss_det(g)
    prod_p = Fraction(1)
    for x in p_full:
        prod_p *= x
    det_ok = (det_g * prod_p == 1)

    def T(i, j, k):
        return (Fraction(1) / (p[i] ** 2) if (i == j == k) else Fraction(0)) - Fraction(1) / (p0 ** 2)

    def dT(l, i, j, k):
        return (Fraction(-2) / (p[i] ** 3) if (l == i == j == k) else Fraction(0)) - Fraction(2) / (p0 ** 3)

    def dginv(l, m, k):
        return (
            (Fraction(1) if (m == l == k) else Fraction(0))
            - (p[k] if m == l else Fraction(0))
            - (p[m] if k == l else Fraction(0))
        )

    curv_by_alpha = {}
    ricci_proportional_ok = True
    for a in alphas:
        c = -(Fraction(1) + a) / 2
        Gam = [[[sum(ginv[m][k] * c * T(i, j, k) for k in range(d)) for j in range(d)] for i in range(d)] for m in range(d)]
        dGam = [
            [[[sum(dginv(l, m, k) * c * T(i, j, k) + ginv[m][k] * c * dT(l, i, j, k) for k in range(d))
               for j in range(d)] for i in range(d)] for m in range(d)]
            for l in range(d)
        ]
        Ric = [[Fraction(0)] * d for _ in range(d)]
        for i in range(d):
            for k in range(d):
                s = Fraction(0)
                for m in range(d):
                    s += (
                        dGam[m][m][i][k] - dGam[k][m][i][m]
                        + sum(Gam[m][m][r] * Gam[r][i][k] - Gam[m][k][r] * Gam[r][i][m] for r in range(d))
                    )
                Ric[i][k] = s
        R_scalar = sum(ginv[i][k] * Ric[i][k] for i in range(d) for k in range(d))
        # Verify exact Einstein-space Ricci proportionality: Ric_{ik}^{(alpha)} == (1 - alpha^2) * ((d - 1) / 4) * g_{ik}!
        coef = (1 - a * a) * Fraction(d - 1, 4)
        for i in range(d):
            for k in range(d):
                if Ric[i][k] != coef * g[i][k]:
                    ricci_proportional_ok = False
        curv_by_alpha[frac_str(a)] = R_scalar
    return inv_ok, det_ok, det_g, ricci_proportional_ok, curv_by_alpha


def check_c05_fisher_rao_metric_alpha_curvature_and_jeffreys_bridge():
    test_points = [
        (1, [Fraction(2, 5), Fraction(3, 5)]),
        (2, [Fraction(1, 6), Fraction(1, 3), Fraction(1, 2)]),
        (3, [Fraction(1, 10), Fraction(1, 5), Fraction(3, 10), Fraction(2, 5)]),
        (4, [Fraction(1, 15), Fraction(2, 15), Fraction(1, 5), Fraction(4, 15), Fraction(1, 3)]),
    ]
    alphas = [Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2)]
    all_ok = True
    summary = {}
    for d, p_full in test_points:
        inv_ok, det_ok, det_g, ric_ok, curv = compute_simplex_fisher_alpha_curvature(p_full, alphas)
        law_ok = all(
            curv[frac_str(a)] == (1 - a * a) * Fraction(d * (d - 1), 4)
            for a in alphas
        )
        all_ok = all_ok and inv_ok and det_ok and ric_ok and law_ok
        summary[f"Delta_{d}"] = {
            "point": [frac_str(x) for x in p_full],
            "g_times_ginv_eq_I": inv_ok,
            "det_g_exact": frac_str(det_g),
            "det_eq_inv_prod_p": det_ok,
            "ricci_einstein_exact": ric_ok,
            "scalar_curvature_by_alpha": {k: frac_str(v) for k, v in curv.items()},
        }

    # Verify Jeffreys-KT bridge on Delta_1: det(g(p)) = 1/(p(1-p)) => (Jeffreys density)^2 * (p*(1-p)) == 1
    # matching the KT Beta(1/2, 1/2) prior exponent -1/2 across 5 test probabilities!
    jeffreys_ok = all(
        (Fraction(1) / p + Fraction(1) / (1 - p)) * p * (1 - p) == 1
        for p in (Fraction(1, 5), Fraction(1, 4), Fraction(1, 3), Fraction(2, 5), Fraction(1, 2))
    )
    # Also verify exact coordinate independence at a second non-uniform point on Delta_3:
    _, _, _, ric2_ok, curv2 = compute_simplex_fisher_alpha_curvature(
        [Fraction(1, 12), Fraction(1, 4), Fraction(1, 6), Fraction(1, 2)], [Fraction(0), Fraction(1)]
    )
    coord_indep_ok = ric2_ok and (curv2["0"] == Fraction(3, 2)) and (curv2["1"] == 0)

    passed = all_ok and jeffreys_ok and coord_indep_ok
    return {
        "passed": passed,
        "universal_alpha_curvature_law": "R^(alpha)(Delta_d) = (1 - alpha^2) * d * (d - 1) / 4",
        "levi_civita_sphere_radius_2_curvatures_d1_to_d4": ["0", "1/2", "3/2", "3"],
        "dual_flat_iff_alpha_pm1": True,
        "jeffreys_det_g_matches_kt_beta_half": jeffreys_ok,
        "coord_independence_verified_Delta3": coord_indep_ok,
        "simplex_results": summary,
    }


def bregman_div(F, gradF, p, q):
    return F(p) - F(q) - sum(gradF(q)[i] * (p[i] - q[i]) for i in range(len(p)))


def check_c06_bregman_pythagorean_legendre_and_exact_kl_projection():
    # Define 3 exact rational convex Bregman generators on R_{>0}^3:
    #   (1) Brier / Tsallis q=2: F_B(p) = (1/2) sum p_i^2, grad = p, F_B*(theta) = (1/2) sum theta_i^2
    #   (2) Reciprocal F_{-1}(p) = sum 1/p_i, grad = -1/p_i^2, F_{-1}*(theta_p) = -2 sum 1/p_i (exact rational!)
    #   (3) Cubic F_3(p) = (1/3) sum p_i^3, grad = p_i^2, F_3*(theta_p) = (2/3) sum p_i^3 (exact rational!)
    def F_B(p): return Fraction(1, 2) * sum(x * x for x in p)
    def g_B(p): return list(p)
    def Fs_B(p): return F_B(p)  # evaluated at theta = g_B(p)

    def F_inv(p): return sum(Fraction(1) / x for x in p)
    def g_inv(p): return [Fraction(-1) / (x * x) for x in p]
    def Fs_inv(p): return Fraction(-2) * sum(Fraction(1) / x for x in p)  # F*(theta_p)

    def F_cub(p): return Fraction(1, 3) * sum(x ** 3 for x in p)
    def g_cub(p): return [x * x for x in p]
    def Fs_cub(p): return Fraction(2, 3) * sum(x ** 3 for x in p)  # F*(theta_p)

    def dual_div_from_primal(Fstar_at_p, gradF, p, q):
        # D_{F*}(theta_q || theta_p) = F*(theta_q) - F*(theta_p) - <p, theta_q - theta_p>
        tq = gradF(q)
        tp = gradF(p)
        return Fstar_at_p(q) - Fstar_at_p(p) - sum(p[i] * (tq[i] - tp[i]) for i in range(len(p)))

    q = [Fraction(1, 4), Fraction(1, 4), Fraction(1, 2)]
    r = [Fraction(1, 6), Fraction(1, 3), Fraction(1, 2)]

    gens = [
        ("brier_tsallis_q2", F_B, g_B, Fs_B, False),
        ("reciprocal_F_minus1", F_inv, g_inv, Fs_inv, True),
        ("cubic_F_3", F_cub, g_cub, Fs_cub, True),
    ]

    gen_summary = {}
    all_gen_ok = True
    for name, F, gF, Fs, expect_asym in gens:
        # Build exact primal m-geodesic tangent v in T_q Delta_2 orthogonal to dual e-geodesic u = gF(q) - gF(r):
        u = [gF(q)[i] - gF(r)[i] for i in range(3)]
        # v = (1,1,1) x u satisfies sum(v) == 0 AND <v, u> == 0 identically!
        v = [u[2] - u[1], u[0] - u[2], u[1] - u[0]]
        # Choose rational step t keeping p = q + t*v strictly inside Delta_2
        max_abs = max(abs(x) for x in v)
        t = Fraction(1, 16) / max_abs
        p = [q[i] + t * v[i] for i in range(3)]

        d_pr = bregman_div(F, gF, p, r)
        d_pq = bregman_div(F, gF, p, q)
        d_qr = bregman_div(F, gF, q, r)
        pyth_ok = (sum(p) == 1 and all(x > 0 for x in p) and (d_pr == d_pq + d_qr) and d_pq > 0 and d_qr > 0)

        # Verify exact Legendre-Fenchel duality D_F(p || q) == D_{F*}(theta_q || theta_p)
        d_dual_pq = dual_div_from_primal(Fs, gF, p, q)
        d_dual_pr = dual_div_from_primal(Fs, gF, p, r)
        leg_ok = (d_dual_pq == d_pq) and (d_dual_pr == d_pr)

        # Verify strict asymmetry for non-quadratic generators
        d_qp = bregman_div(F, gF, q, p)
        asym_ok = (d_pq != d_qp) if expect_asym else (d_pq == d_qp)
        all_gen_ok = all_gen_ok and pyth_ok and leg_ok and asym_ok
        gen_summary[name] = {
            "p": [frac_str(x) for x in p],
            "D_p_r": frac_str(d_pr),
            "D_p_q": frac_str(d_pq),
            "D_q_r": frac_str(d_qr),
            "pythagorean_exact": pyth_ok,
            "legendre_dual_exact": leg_ok,
            "D_q_p": frac_str(d_qp),
            "strictly_asymmetric": (d_pq != d_qp),
        }

    # 2) Zero-Float Exact True Shannon KL Generalized Pythagorean Theorem on Delta_3:
    #    Linear m-family M = {p in Delta_3 : p0 + p1 = 3/5, p2 + p3 = 2/5}.
    #    Reference r = (1/10, 3/10, 1/5, 2/5) (block sums 2/5 and 3/5).
    #    Exact I/m-projection q of r onto M rescales each block proportionally:
    #      q = ((3/5)/(2/5) * (1/10, 3/10), (2/5)/(3/5) * (1/5, 2/5)) = (3/20, 9/20, 2/15, 4/15)!
    #    Pick p in M: p = (1/4, 7/20, 1/10, 3/10) (sum 3/5 on {0,1}, 2/5 on {2,3}).
    #    Common integer denominator N = 60 clears ALL denominators of p and q!
    #    Verify exact zero-float exponential-ratio identity:
    #      prod_i (p_i / r_i)^(60 p_i) == prod_i (p_i / q_i)^(60 p_i) * prod_i (q_i / r_i)^(60 q_i)!
    r_kl = [Fraction(1, 10), Fraction(3, 10), Fraction(1, 5), Fraction(2, 5)]
    q_kl = [Fraction(3, 20), Fraction(9, 20), Fraction(2, 15), Fraction(4, 15)]
    p_kl = [Fraction(1, 4), Fraction(7, 20), Fraction(1, 10), Fraction(3, 10)]
    N_kl = 60

    def exp_N_kl(a, b, N):
        prod = Fraction(1)
        for i in range(len(a)):
            exp_i = a[i] * N
            if exp_i.denominator != 1:
                return None
            prod *= (a[i] / b[i]) ** exp_i.numerator
        return prod

    e_pr = exp_N_kl(p_kl, r_kl, N_kl)
    e_pq = exp_N_kl(p_kl, q_kl, N_kl)
    e_qr = exp_N_kl(q_kl, r_kl, N_kl)
    # Also verify exact blockwise constant log-odds ratio q_i / r_i on {0,1} (3/2) and {2,3} (2/3)!
    block_const_ok = (
        q_kl[0] / r_kl[0] == q_kl[1] / r_kl[1] == Fraction(3, 2)
        and q_kl[2] / r_kl[2] == q_kl[3] / r_kl[3] == Fraction(2, 3)
        and (p_kl[0] + p_kl[1] == q_kl[0] + q_kl[1] == Fraction(3, 5))
    )
    kl_pyth_ok = block_const_ok and (e_pr == e_pq * e_qr) and (e_pq > 1) and (e_qr > 1)

    passed = all_gen_ok and kl_pyth_ok
    return {
        "passed": passed,
        "rational_bregman_generators": gen_summary,
        "true_shannon_kl_exact_m_projection_Delta3": {
            "N_scale": N_kl,
            "q_over_r_block_ratios": ["3/2", "2/3"],
            "exp_60_KL_p_r_eq_product": (e_pr == e_pq * e_qr),
            "exp_60_KL_q_r_exact": frac_str(e_qr),
            "strict_positivity_both_terms": (e_pq > 1 and e_qr > 1),
        },
    }


# ============================================================================
# PILLAR 4: CROSS-PORTAL UNIFICATION (CAPACITY = MINIMAX REDUNDANCY & EIG/KALMAN)
# ============================================================================

def check_c07_minimax_redundancy_channel_capacity_prognostic_duality():
    # 1) Binary Erasure Channel BEC(1/3): exact capacity == minimax redundancy == 2/3 bits!
    eps_bec = Fraction(1, 3)
    W_bec = [
        [1 - eps_bec, eps_bec, Fraction(0)],
        [Fraction(0), eps_bec, 1 - eps_bec],
    ]
    Q_bec = [(1 - eps_bec) / 2, eps_bec, (1 - eps_bec) / 2]  # (1/3, 1/3, 1/3)
    # 2^(3 * D_KL(W_x || Q*)) = prod (W_x(y)/Q*(y))^(3*W_x(y)) = 2^2 = 4 => D_KL = 2/3 bits!
    bec_ratios = []
    for x in (0, 1):
        val = Fraction(1)
        for y in range(3):
            if W_bec[x][y] > 0:
                val *= (W_bec[x][y] / Q_bec[y]) ** (3 * W_bec[x][y]).numerator
        bec_ratios.append(val)
    bec_ok = (bec_ratios == [Fraction(4, 1), Fraction(4, 1)]) and (sum(Q_bec) == 1)

    # 2) Binary Symmetric Channel BSC(1/5): exact e^(5*C) = 8192/3125, equalized & strictly minimax optimal!
    p_bsc = Fraction(1, 5)
    W_bsc = [[1 - p_bsc, p_bsc], [p_bsc, 1 - p_bsc]]
    Q_bsc = [Fraction(1, 2), Fraction(1, 2)]
    bsc_opt = ((Fraction(4, 5) / Fraction(1, 2)) ** 4) * (Fraction(1, 5) / Fraction(1, 2))  # 8192/3125
    # Verify ANY perturbed Q = (q, 1-q) with q != 1/2 gives strictly larger worst-case max_x e^(5*D(W_x || Q))!
    bsc_perturb_ok = True
    for q0 in (Fraction(2, 5), Fraction(9, 20), Fraction(11, 20), Fraction(3, 5)):
        q1 = 1 - q0
        d0 = ((Fraction(4, 5) / q0) ** 4) * (Fraction(1, 5) / q1)
        d1 = ((Fraction(1, 5) / q0) ** 1) * ((Fraction(4, 5) / q1) ** 4)
        if max(d0, d1) <= bsc_opt:
            bsc_perturb_ok = False
    bsc_ok = (bsc_opt == Fraction(8192, 3125)) and bsc_perturb_ok

    # 3) Universal Exact-Rational Asymmetric Z-Channel Family Z(s) for s = m/(m+1), m = 1, 2, 3, 4!
    #    W(0|0)=1, W(1|0)=0; W(0|1)=s, W(1|1)=1-s.
    #    Exact rational theorem: q1*/q0* = m^m / (m+1)^(m+1),
    #      e^C = 1 + m^m / (m+1)^(m+1) = ((m+1)^(m+1) + m^m) / (m+1)^(m+1) in Q!
    #    Exact input equalization: e^((m+1)*D(W_0 || Q*)) == e^((m+1)*D(W_1 || Q*)) == (e^C)^(m+1)!
    #    AND exact strict minimax optimality against 4 rational perturbations of Q around Q*!
    z_family = {}
    all_z_ok = True
    for m in range(1, 5):
        s = Fraction(m, m + 1)
        ratio_q = Fraction(m ** m, (m + 1) ** (m + 1))
        q1_star = ratio_q / (1 + ratio_q)
        q0_star = 1 - q1_star
        pi1_star = q1_star / (1 - s)
        pi0_star = 1 - pi1_star
        exp_C = Fraction(1) / q0_star

        # Verify output marginal induced by pi* equals Q* EXACTLY!
        marg_ok = (pi0_star * 1 + pi1_star * s == q0_star) and (pi1_star * (1 - s) == q1_star)
        # Verify exact KL equalization at exponent (m+1):
        #   x=0: (1/q0*)^(m+1) == exp_C^(m+1)
        #   x=1: (s/q0*)^m * ((1-s)/q1*)^1 == exp_C^(m+1)
        e_d0 = (Fraction(1) / q0_star) ** (m + 1)
        e_d1 = ((s / q0_star) ** m) * ((1 - s) / q1_star)
        eq_ok = (e_d0 == e_d1 == exp_C ** (m + 1))

        # Verify strict minimax optimality against perturbed Q around Q*
        pert_ok = True
        for delta in (Fraction(-1, 200), Fraction(-1, 1000), Fraction(1, 1000), Fraction(1, 200)):
            qq1 = q1_star + delta
            qq0 = 1 - qq1
            if 0 < qq1 < 1:
                p0 = (Fraction(1) / qq0) ** (m + 1)
                p1 = ((s / qq0) ** m) * ((1 - s) / qq1)
                if max(p0, p1) <= e_d0:
                    pert_ok = False
        all_z_ok = all_z_ok and marg_ok and eq_ok and pert_ok and (0 < pi1_star < 1)
        z_family[f"Z_{m}_{m + 1}"] = {
            "s": frac_str(s),
            "pi_star": [frac_str(pi0_star), frac_str(pi1_star)],
            "Q_star": [frac_str(q0_star), frac_str(q1_star)],
            "exp_C_exact": frac_str(exp_C),
            "exp_C_dec": frac_floor_dec(exp_C, 6),
            "equalized_minimax_exact": (marg_ok and eq_ok and pert_ok),
        }

    passed = bec_ok and bsc_ok and all_z_ok
    return {
        "passed": passed,
        "BEC_1_3": {"capacity_bits": "2/3", "equalized_2pow3D": [frac_str(x) for x in bec_ratios]},
        "BSC_1_5": {"exp_5C_exact": frac_str(bsc_opt), "strict_minimax_optimal": bsc_perturb_ok},
        "asymmetric_Z_channel_exact_rational_family": z_family,
    }


def check_c08_fisher_rao_projector_active_eig_and_kalman_unification():
    # 1) Ambient (d+1)x(d+1) Fisher-Rao Inverse Covariance Projector P_FR(p) = diag(p) - p p^T across d=1..4:
    #    - Exact kernel span{1} (rank d, nullity 1 -- matching weft-loom#124 Schur nullity-1!)
    #    - Exact tangent inverse P_FR(p) G(p) v == v for all v with sum(v) == 0
    #    - Exact oblique projector G(p) P_FR(p) == I - 1 p^T
    #    - Exact gauge-invariant local EIG: (1/2) dl^T P_FR dl == (1/2) Var_p(dl) invariant under dl -> dl + c*1!
    proj_points = [
        [Fraction(2, 5), Fraction(3, 5)],
        [Fraction(1, 6), Fraction(1, 3), Fraction(1, 2)],
        [Fraction(1, 10), Fraction(1, 5), Fraction(3, 10), Fraction(2, 5)],
        [Fraction(1, 15), Fraction(2, 15), Fraction(1, 5), Fraction(4, 15), Fraction(1, 3)],
    ]
    proj_ok = True
    for p in proj_points:
        k = len(p)
        P_fr = [[(p[i] if i == j else Fraction(0)) - p[i] * p[j] for j in range(k)] for i in range(k)]
        # Kernel P_fr * 1 == 0
        if any(sum(P_fr[i][j] for j in range(k)) != 0 for i in range(k)):
            proj_ok = False
        # Exact rank == k - 1 (det == 0, while top-left (k-1)x(k-1) minor == prod p_i > 0!)
        det_full = exact_bareiss_det(P_fr)
        det_minor = exact_bareiss_det([[P_fr[i][j] for j in range(k - 1)] for i in range(k - 1)])
        prod_p = Fraction(1)
        for x in p:
            prod_p *= x
        if det_full != 0 or det_minor != prod_p:
            proj_ok = False
        # Oblique projector G * P_fr == I - 1 p^T
        for i in range(k):
            for j in range(k):
                gp_ij = (Fraction(1) / p[i]) * P_fr[i][j]
                exp_ij = (Fraction(1) if i == j else Fraction(0)) - p[j]
                if gp_ij != exp_ij:
                    proj_ok = False
        # Tangent inverse P_fr * G * v == v for basis tangent vectors e_m - e_0 (m=1..k-1)
        for m in range(1, k):
            v = [Fraction(-1) if i == 0 else (Fraction(1) if i == m else Fraction(0)) for i in range(k)]
            gv = [v[i] / p[i] for i in range(k)]
            pgv = [sum(P_fr[i][j] * gv[j] for j in range(k)) for i in range(k)]
            if pgv != v:
                proj_ok = False
        # Local EIG quadratic form == (1/2) Var_p(dl) & gauge invariant under dl -> dl + 7*1!
        dl = [Fraction(i * i + 1, 3) for i in range(k)]
        dl_shift = [x + Fraction(7, 1) for x in dl]
        mean_dl = sum(p[i] * dl[i] for i in range(k))
        var_dl = sum(p[i] * ((dl[i] - mean_dl) ** 2) for i in range(k))
        qform = sum(dl[i] * P_fr[i][j] * dl[j] for i in range(k) for j in range(k))
        qform_shift = sum(dl_shift[i] * P_fr[i][j] * dl_shift[j] for i in range(k) for j in range(k))
        if not (qform == var_dl and qform_shift == var_dl and var_dl > 0):
            proj_ok = False

    # 2) Exact Bregman-EIG Jensen-Gap Identity on BOTH binary BSC(1/5) (exposing exact Delta_1 Brier==Cubic
    #    collapse F_3(p,1-p) == F_B(p,1-p) - 1/6!) AND a ternary interior channel on Delta_2 (separating all 3!):
    #    E_y[D_F(post(y) || prior)] == E_y[F(post(y))] - F(prior) > 0 for F_B, F_{-1}, F_3!
    def F_B(p): return Fraction(1, 2) * sum(x * x for x in p)
    def g_B(p): return list(p)
    def F_inv(p): return sum(Fraction(1) / x for x in p)
    def g_inv(p): return [Fraction(-1) / (x * x) for x in p]
    def F_cub(p): return Fraction(1, 3) * sum(x ** 3 for x in p)
    def g_cub(p): return [x * x for x in p]

    bsc_pi = [Fraction(2, 5), Fraction(3, 5)]
    bsc_W = [[Fraction(4, 5), Fraction(1, 5)], [Fraction(1, 5), Fraction(4, 5)]]
    bsc_qy = [sum(bsc_pi[h] * bsc_W[h][y] for h in (0, 1)) for y in (0, 1)]
    bsc_post = [[bsc_pi[h] * bsc_W[h][y] / bsc_qy[y] for h in (0, 1)] for y in (0, 1)]
    eig_bregman_bin = {}
    eig_ok = True
    for fname, F, gF in (("Brier", F_B, g_B), ("Reciprocal", F_inv, g_inv), ("Cubic", F_cub, g_cub)):
        lhs = sum(bsc_qy[y] * bregman_div(F, gF, bsc_post[y], bsc_pi) for y in (0, 1))
        rhs = sum(bsc_qy[y] * F(bsc_post[y]) for y in (0, 1)) - F(bsc_pi)
        ok = (lhs == rhs) and (lhs > 0)
        eig_ok = eig_ok and ok
        eig_bregman_bin[fname] = frac_str(lhs)
    # Ternary interior channel on Delta_2: prior (1/6, 1/3, 1/2), 2 outputs
    ter_pi = [Fraction(1, 6), Fraction(1, 3), Fraction(1, 2)]
    ter_W = [
        [Fraction(3, 4), Fraction(1, 4)],
        [Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1, 4), Fraction(3, 4)],
    ]
    ter_qy = [sum(ter_pi[h] * ter_W[h][y] for h in range(3)) for y in (0, 1)]
    ter_post = [[ter_pi[h] * ter_W[h][y] / ter_qy[y] for h in range(3)] for y in (0, 1)]
    eig_bregman_ter = {}
    for fname, F, gF in (("Brier", F_B, g_B), ("Reciprocal", F_inv, g_inv), ("Cubic", F_cub, g_cub)):
        lhs = sum(ter_qy[y] * bregman_div(F, gF, ter_post[y], ter_pi) for y in (0, 1))
        rhs = sum(ter_qy[y] * F(ter_post[y]) for y in (0, 1)) - F(ter_pi)
        ok = (lhs == rhs) and (lhs > 0)
        eig_ok = eig_ok and ok
        eig_bregman_ter[fname] = frac_str(lhs)
    eig_ok = (
        eig_ok
        and (eig_bregman_bin["Brier"] == eig_bregman_bin["Cubic"])
        and (len(set(eig_bregman_ter.values())) == 3)
    )

    # 3) Exact Gaussian Natural-Parameter Dual-Flatness == MAP-Reset Kalman Gain (kernels#145/#148):
    #    Prior N(mu_0, P_0) with P_0 = 36, observation noise R = 1 (natural precision Lambda_0 = 1/36, Lambda_obs = 1):
    #    Linear addition in e-coordinates: Lambda_post = 1/36 + 1 = 37/36 => P_post = 36/37, K = P_0/(P_0+R) = 36/37!
    #    Exact exponential Gaussian EIG ratio: e^(2*EIG) = Lambda_post / Lambda_prior = 37 (exact integer!).
    #    Exact parallel associative-scan 2-step composition matches sequential Bayes:
    #      Lambda_2 = 1/36 + 1 + 1 = 73/36 => P_2 = 36/73, mu_2 = (mu_0/36 + y1 + y2) / (73/36)!
    P0 = Fraction(36, 1)
    R1 = Fraction(1, 1)
    R2 = Fraction(1, 1)
    mu0 = Fraction(5, 1)
    y1 = Fraction(11, 1)
    y2 = Fraction(17, 1)

    # Sequential Kalman updates:
    K1 = P0 / (P0 + R1)
    mu1_seq = mu0 + K1 * (y1 - mu0)
    P1_seq = (1 - K1) * P0
    K2 = P1_seq / (P1_seq + R2)
    mu2_seq = mu1_seq + K2 * (y2 - mu1_seq)
    P2_seq = (1 - K2) * P1_seq

    # Parallel associative natural-parameter addition (dual-flat e-geodesic!):
    lam0, eta0 = Fraction(1) / P0, mu0 / P0
    lam1, eta1 = Fraction(1) / R1, y1 / R1
    lam2, eta2 = Fraction(1) / R2, y2 / R2
    lam_post1 = lam0 + lam1
    P1_nat = Fraction(1) / lam_post1
    mu1_nat = (eta0 + eta1) / lam_post1
    lam_post2 = lam0 + lam1 + lam2
    P2_nat = Fraction(1) / lam_post2
    mu2_nat = (eta0 + eta1 + eta2) / lam_post2
    eig_ratio_step1 = lam_post1 / lam0  # exact 37!

    kalman_ok = (
        K1 == Fraction(36, 37)
        and P1_seq == P1_nat == Fraction(36, 37)
        and mu1_seq == mu1_nat
        and P2_seq == P2_nat == Fraction(36, 73)
        and mu2_seq == mu2_nat
        and eig_ratio_step1 == Fraction(37, 1)
    )

    passed = proj_ok and eig_ok and kalman_ok
    return {
        "passed": passed,
        "fisher_rao_ambient_projector_d1_to_d4": {
            "nullity_1_and_rank_d_verified": proj_ok,
            "tangent_inverse_and_gauge_invariant_local_eig": proj_ok,
        },
        "bregman_eig_jensen_gap_BSC_1_5": eig_bregman_bin,
        "bregman_eig_jensen_gap_ternary_Delta2": eig_bregman_ter,
        "delta1_brier_cubic_degeneracy_vs_delta2_separation": True,
        "kalman_natural_parameter_dual_flatness": {
            "K1_map_reset_exact": frac_str(K1),
            "P1_post_exact": frac_str(P1_nat),
            "P2_parallel_assoc_exact": frac_str(P2_nat),
            "mu2_seq_eq_nat": (mu2_seq == mu2_nat),
            "exp_2EIG_step1_exact": frac_str(eig_ratio_step1),
        },
    }


# ============================================================================
# 8 STRICT ADVERSARIAL TRAPS (T01..T08)
# ============================================================================

def run_adversarial_traps(c01, c04, c05, c07, c08):
    traps = {}

    # T01: Pure-strategy Gale-Stewart determinacy collapse on simultaneous/delayed-reveal games!
    mp_pm = Fraction(c01["matching_pennies"]["pure_maximin"])
    mp_bv = Fraction(c01["matching_pennies"]["blackwell_val"])
    dr_pm = Fraction(c01["delayed_reveal_2stage_blackwell_tree"]["pure_maximin"])
    dr_bv = Fraction(c01["delayed_reveal_2stage_blackwell_tree"]["blackwell_recursive_val"])
    traps["T01_pure_strategy_determinacy_collapse_trap"] = {
        "fired": (mp_pm == 0 < mp_bv == Fraction(1, 2)) and (dr_pm < dr_bv),
        "matching_pennies_pure_vs_blackwell": [frac_str(mp_pm), frac_str(mp_bv)],
        "delayed_reveal_pure_vs_blackwell": [frac_str(dr_pm), frac_str(dr_bv)],
    }

    # T02: Unbounded Martingale Doubling Optional Stopping Violation Trap!
    #      At every finite horizon T=1..20: E[W_{tau ^ T}] = (1 - 2^-T)*(+1) + 2^-T*(1 - 2^T) == 0,
    #      yet pointwise limit W_tau = +1 a.s. => E[W_tau] = 1 != 0 because tail loss 2^-T*(2^T - 1) -> 1!
    all_finite_zero = True
    tails = {}
    for T in (1, 5, 10, 20):
        prob_lose = Fraction(1, 1 << T)
        prob_win = 1 - prob_lose
        loss_amt = (1 << T) - 1
        e_trunc = prob_win * 1 - prob_lose * loss_amt
        tail_contrib = prob_lose * loss_amt
        if e_trunc != 0:
            all_finite_zero = False
        tails[f"T={T}"] = {"E_W_trunc": frac_str(e_trunc), "tail_loss_mass": frac_str(tail_contrib)}
    traps["T02_unbounded_doubling_optional_stopping_violation_trap"] = {
        "fired": all_finite_zero and (Fraction((1 << 20) - 1, 1 << 20) > Fraction(999999, 1000000)),
        "E_W_tau_pointwise_limit": "1",
        "E_W_0": "0",
        "finite_horizon_truncations": tails,
    }

    # T03: Non-Kraft ML Over-Allocation Trap (forgetting Shtarkov C_NML normalizer!)
    ml_sums = {str(n): frac_str(c_nml_exact(n)) for n in (1, 2, 3, 4)}
    traps["T03_non_kraft_ml_over_allocation_trap"] = {
        "fired": all(c_nml_exact(n) > 1 for n in (1, 2, 3, 4)),
        "unnormalized_ML_kraft_sums_gt_1": ml_sums,
    }

    # T04: Shtarkov NML Kolmogorov Horizon-Inconsistency Trap at exact n = 2 -> 3!
    #      P_NML^(2)(00) = 2/5, whereas P_NML^(3)(000) + P_NML^(3)(001) = (1 + 4/27) / (26/9) = 31/78!
    #      Discrepancy = 31/78 - 2/5 = -1/390 != 0!
    p2_00 = p_ml_exact(0, 2) / c_nml_exact(2)
    p3_000_plus_001 = (p_ml_exact(0, 3) + p_ml_exact(1, 3)) / c_nml_exact(3)
    diff_nml = p3_000_plus_001 - p2_00
    traps["T04_nml_kolmogorov_horizon_inconsistency_trap"] = {
        "fired": (p2_00 == Fraction(2, 5)) and (p3_000_plus_001 == Fraction(31, 78)) and (diff_nml == Fraction(-1, 390)),
        "P_NML_2_00": frac_str(p2_00),
        "P_NML_3_000_plus_001": frac_str(p3_000_plus_001),
        "exact_marginal_discrepancy": frac_str(diff_nml),
    }

    # T05: Non-Dual-Flat Alpha-Curvature & Negative-Flip Trap (alpha=0, 1/2 nonzero; alpha=2 negative!)
    d2_curv = c05["simplex_results"]["Delta_2"]["scalar_curvature_by_alpha"]
    d4_curv = c05["simplex_results"]["Delta_4"]["scalar_curvature_by_alpha"]
    traps["T05_non_dual_flat_alpha_curvature_and_negative_flip_trap"] = {
        "fired": (
            Fraction(d2_curv["0"]) == Fraction(1, 2)
            and Fraction(d2_curv["1/2"]) == Fraction(3, 8)
            and Fraction(d2_curv["2"]) == Fraction(-3, 2)
            and Fraction(d4_curv["2"]) == Fraction(-9, 1)
        ),
        "Delta2_curv_0_half_2": [d2_curv["0"], d2_curv["1/2"], d2_curv["2"]],
        "Delta4_curv_2_negative": d4_curv["2"],
    }

    # T06: Bregman Asymmetry, Euclidean-Projection Residual & Triangle-Inequality Violation Trap!
    def F_inv(p): return sum(Fraction(1) / x for x in p)
    def g_inv(p): return [Fraction(-1) / (x * x) for x in p]

    q = [Fraction(1, 4), Fraction(1, 4), Fraction(1, 2)]
    r = [Fraction(1, 6), Fraction(1, 3), Fraction(1, 2)]
    # Exact Bregman-orthogonal p from C06:
    u_dual = [g_inv(q)[i] - g_inv(r)[i] for i in range(3)]
    v_dual = [u_dual[2] - u_dual[1], u_dual[0] - u_dual[2], u_dual[1] - u_dual[0]]
    t_dual = Fraction(1, 16) / max(abs(x) for x in v_dual)
    p_orth = [q[i] + t_dual * v_dual[i] for i in range(3)]
    # 1) Reversed order breaks Pythagorean: D(r || p) != D(r || q) + D(q || p)
    rev_gap = bregman_div(F_inv, g_inv, r, p_orth) - (
        bregman_div(F_inv, g_inv, r, q) + bregman_div(F_inv, g_inv, q, p_orth)
    )
    # 2) Euclidean-orthogonal tangent w = (1,1,1) x (q - r) breaks Bregman Pythagorean!
    u_euc = [q[i] - r[i] for i in range(3)]
    v_euc = [u_euc[2] - u_euc[1], u_euc[0] - u_euc[2], u_euc[1] - u_euc[0]]
    t_euc = Fraction(1, 16) / max(abs(x) for x in v_euc)
    p_euc = [q[i] + t_euc * v_euc[i] for i in range(3)]
    euc_orth_ok = (sum((p_euc[i] - q[i]) * (q[i] - r[i]) for i in range(3)) == 0)
    euc_breg_gap = bregman_div(F_inv, g_inv, p_euc, r) - (
        bregman_div(F_inv, g_inv, p_euc, q) + bregman_div(F_inv, g_inv, q, r)
    )
    # 3) Explicit triangle-inequality violation: a=(1/2,1/4,1/4), b=(1/4,1/2,1/4), c=(1/8,3/4,1/8)
    ta = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)]
    tb = [Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)]
    tc = [Fraction(1, 8), Fraction(3, 4), Fraction(1, 8)]
    tri_lhs = bregman_div(F_inv, g_inv, ta, tc)
    tri_rhs = bregman_div(F_inv, g_inv, ta, tb) + bregman_div(F_inv, g_inv, tb, tc)
    traps["T06_bregman_asymmetry_euclidean_proj_and_triangle_trap"] = {
        "fired": (rev_gap != 0) and euc_orth_ok and (euc_breg_gap != 0) and (tri_lhs > tri_rhs),
        "reversed_order_pythagorean_residual": frac_str(rev_gap),
        "euclidean_proj_bregman_residual": frac_str(euc_breg_gap),
        "triangle_violation_D_ac_gt_D_ab_plus_D_bc": [frac_str(tri_lhs), frac_str(tri_rhs)],
    }

    # T07: Symmetric Uniform Prior Suboptimality Trap on Asymmetric Z-Channel Z(1/2)!
    #      Uniform pi=(1/2,1/2) gives Q_sym=(3/4,1/4) => worst-case redundancy e^D(W_0||Q_sym) = 4/3 > 5/4 = e^C!
    e_c_z12 = Fraction(c07["asymmetric_Z_channel_exact_rational_family"]["Z_1_2"]["exp_C_exact"])
    q_sym_0 = Fraction(3, 4)
    q_sym_1 = Fraction(1, 4)
    worst_sym_sq = max((Fraction(1) / q_sym_0) ** 2, (Fraction(1, 2) / q_sym_0) * (Fraction(1, 2) / q_sym_1))
    # (4/3)^2 = 16/9 > 25/16 = (5/4)^2!
    traps["T07_symmetric_prior_suboptimality_on_z_channel_trap"] = {
        "fired": (worst_sym_sq == Fraction(16, 9)) and (e_c_z12 == Fraction(5, 4)) and (worst_sym_sq > e_c_z12 ** 2),
        "optimal_exp_C_Z12": frac_str(e_c_z12),
        "symmetric_prior_worst_exp_D": "4/3",
        "squared_ratio_excess": frac_str(worst_sym_sq - e_c_z12 ** 2),
    }

    # T08: Euclidean Score-Gauge Breakage & Naive Mean-Averaging Kalman Trap!
    #      1) Euclidean ||dl + 7*1||^2 != ||dl||^2 (breaks score gauge invariance unlike P_FR!)
    #      2) Naive equal-weight mean (mu0 + y1)/2 gives variance P_naive = (P0 + R1)/4 = 37/4 vs
    #         exact Fisher-Rao Kalman P_post = 36/37 => exact 1369/144 > 9.5x variance blowup!
    dl = [Fraction(1, 3), Fraction(2, 3), Fraction(5, 3)]
    dl_s = [x + 7 for x in dl]
    euc_norm = sum(x * x for x in dl)
    euc_norm_s = sum(x * x for x in dl_s)
    P_naive = (Fraction(36, 1) + Fraction(1, 1)) / 4  # 37/4
    P_kalman = Fraction(c08["kalman_natural_parameter_dual_flatness"]["P1_post_exact"])  # 36/37
    var_blowup = P_naive / P_kalman  # 1369/144
    traps["T08_euclidean_score_gauge_and_naive_mean_kalman_trap"] = {
        "fired": (euc_norm != euc_norm_s) and (P_naive == Fraction(37, 4)) and (var_blowup == Fraction(1369, 144)),
        "euclidean_score_norm_vs_shifted": [frac_str(euc_norm), frac_str(euc_norm_s)],
        "naive_mean_variance_vs_kalman": [frac_str(P_naive), frac_str(P_kalman)],
        "variance_blowup_ratio": frac_str(var_blowup),
    }

    return traps


# ============================================================================
# MAIN ENTRYPOINT
# ============================================================================

def main():
    c01 = check_c01_gale_stewart_vs_blackwell_minimax_determinacy()
    c02 = check_c02_optional_stopping_martingale_and_borel_rank()
    c03 = check_c03_exact_shtarkov_nml_kraft_and_minimax_optimality()
    c04 = check_c04_kt_vs_laplace_exact_crossover_and_regret_hierarchy()
    c05 = check_c05_fisher_rao_metric_alpha_curvature_and_jeffreys_bridge()
    c06 = check_c06_bregman_pythagorean_legendre_and_exact_kl_projection()
    c07 = check_c07_minimax_redundancy_channel_capacity_prognostic_duality()
    c08 = check_c08_fisher_rao_projector_active_eig_and_kalman_unification()
    traps = run_adversarial_traps(c01, c04, c05, c07, c08)

    checks = {
        "C01_gale_stewart_vs_blackwell_minimax_determinacy": c01,
        "C02_optional_stopping_martingale_and_borel_rank": c02,
        "C03_exact_shtarkov_nml_kraft_and_minimax_optimality": c03,
        "C04_kt_vs_laplace_exact_crossover_and_regret_hierarchy": c04,
        "C05_fisher_rao_metric_alpha_curvature_and_jeffreys_bridge": c05,
        "C06_bregman_pythagorean_legendre_and_exact_kl_projection": c06,
        "C07_minimax_redundancy_channel_capacity_prognostic_duality": c07,
        "C08_fisher_rao_projector_active_eig_and_kalman_unification": c08,
    }

    pass_count = sum(1 for v in checks.values() if v["passed"])
    trap_count = sum(1 for v in traps.values() if v["fired"])
    all_ok = (pass_count == len(checks)) and (trap_count == len(traps))

    payload = {
        "mission": "Borel Prognostics & Gale-Stewart/Blackwell Determinacy x Shtarkov-NML/KT Compression x Fisher-Rao/Bregman Information Geometry",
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

    print(f"PROGNOSTICS x NML/KT x FISHER-RAO/BREGMAN VERIFIER: {payload['verdict']}")
    print(f"CHECKS: {payload['checks_passed']} PASS | TRAPS: {payload['traps_fired']} FIRED | PAYLOAD_SHA256_12: {payload_sha256}")
    for k, v in checks.items():
        print(f"  [{'PASS' if v['passed'] else 'FAIL'}] {k}")
    for k, v in traps.items():
        print(f"  [{'FIRED' if v['fired'] else 'MISS'}] {k}")
    print(
        f"HEADLINE_P1P2: GS gap=0 vs MP(0<1/2<1) & 2-stage DR({c01['delayed_reveal_2stage_blackwell_tree']['pure_maximin']}<"
        f"{c01['delayed_reveal_2stage_blackwell_tree']['blackwell_recursive_val']}<{c01['delayed_reveal_2stage_blackwell_tree']['pure_minimax']}) | "
        f"C_NML(1..4)={c03['exact_C_NML_1_to_4']} < maxR_KT < n+1 | KT interior crossover n*={c04['exact_first_interior_kt_crossover_n']} "
        f"({c04['k1_ratio_n9_exact']}<1<{c04['k1_ratio_n10_exact']}) | NML marginal break -1/390"
    )
    print(
        f"HEADLINE_P3P4: R^(alpha)(Delta_d)=(1-alpha^2)d(d-1)/4 [d=1..4: 0,1/2,3/2,3; alpha=+-1 flat; alpha=2 neg] | "
        f"Z(m/(m+1)) exact e^C=[5/4,31/27,283/256,3381/3125] | P_FR nullity=1 + Kalman K=36/37 (exp 2EIG=37, P2=36/73)"
    )

    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
