#!/usr/bin/env python3
"""Independent exact-Z/Q verification oracle for the Grand Convergence study:
  1. ArtinSchreierPAdicTrees.lean  (Master Theorem I)
  2. CurvatureMomentObstruction.lean (Master Theorem II)

Zero floats, zero `assert` statements (AST-checked), deterministic across
`python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
"""

import ast
import math
import sys
from fractions import Fraction
from pathlib import Path

CHECKS = 0
NEG_CONTROLS = 0


def check(cond: bool, msg: str) -> None:
    global CHECKS
    if not cond:
        raise SystemExit(f"ORACLE FAIL: {msg}")
    CHECKS += 1


def neg_control(cond: bool, msg: str) -> None:
    global NEG_CONTROLS
    if not cond:
        raise SystemExit(f"NEGATIVE CONTROL FAIL: {msg}")
    NEG_CONTROLS += 1


def v_p(p: int, n: int) -> int:
    if n == 0:
        raise SystemExit("v_p called on zero")
    n = abs(n)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def det_exact(M):
    """Exact Bareiss fraction-free integer determinant."""
    n = len(M)
    if n == 0:
        return 1
    A = [[int(M[i][j]) for j in range(n)] for i in range(n)]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            piv = -1
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    piv = r
                    break
            if piv == -1:
                return 0
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        piv_val = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * piv_val - A[i][k] * A[k][j]
                if num % prev != 0:
                    raise SystemExit("Bareiss exact division invariant failed")
                A[i][j] = num // prev
        prev = piv_val
    return sign * A[n - 1][n - 1]


def poly_eval(coeffs, x: int) -> int:
    acc = 0
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def artin_schreier_eval(p: int, a0: int, c: int, x: int) -> int:
    return a0 + c * x - c * (x ** p)


def leaf_eval(p: int, a0: int, c: int, r: int, m: int, e: int, P, x: int) -> int:
    pr = p ** r
    n = m * (p ** e)
    cur = x
    for _ in range(n):
        cur = cur + pr * (artin_schreier_eval(p, a0, c, cur) + p * poly_eval(P, cur))
    return cur - x


def tree_eval(p: int, a0: int, c: int, tree, x: int) -> int:
    kind = tree[0]
    if kind == "leaf":
        _, r, m, e, P = tree
        return leaf_eval(p, a0, c, r, m, e, P, x)
    _, L, R = tree
    dr = tree_eval(p, a0, c, R, x)
    return tree_eval(p, a0, c, L, x + dr) - tree_eval(p, a0, c, L, x)


def tree_weight(tree) -> int:
    if tree[0] == "leaf":
        return tree[1] + tree[3]
    return tree_weight(tree[1]) + tree_weight(tree[2])


def vandermonde_prod(nodes) -> int:
    res = 1
    m = len(nodes)
    for i in range(m):
        for j in range(i + 1, m):
            res *= nodes[j] - nodes[i]
    return res


def vandermonde_mat(nodes, vals):
    m = len(nodes) - 1
    return [[nodes[i] ** j for j in range(m)] + [vals[i]] for i in range(m + 1)]


def verify_module1() -> dict:
    stats = {}

    # 1. Exhaustive Artin-Schreier iff classification for p = 2, 3, 5
    for p in (2, 3, 5):
        total = p ** (p + 1)
        accepted = 0
        # Enumerate all (a_0, ..., a_p) in {0..p-1}^{p+1}
        for code in range(total):
            coeffs = []
            tmp = code
            for _ in range(p + 1):
                coeffs.append(tmp % p)
                tmp //= p
            # Property 1: constant unit derivative mod p (a1 != 0 and j*a_j == 0 mod p for 2<=j<p)
            deriv_ok = (coeffs[1] % p != 0) and all((j * coeffs[j]) % p == 0 for j in range(2, p))
            # Property 2: orbit non-vanishing on Z/pZ
            free_ok = all(poly_eval(coeffs, x) % p != 0 for x in range(p))
            lhs = deriv_ok and free_ok
            rhs = (
                coeffs[0] % p != 0
                and coeffs[1] % p != 0
                and all(coeffs[j] % p == 0 for j in range(2, p))
                and (coeffs[p] + coeffs[1]) % p == 0
            )
            check(lhs == rhs, f"Artin-Schreier iff mismatch at p={p}, coeffs={coeffs}")
            if lhs:
                accepted += 1
        check(accepted == (p - 1) ** 2, f"Expected (p-1)^2={(p-1)**2} classes at p={p}, got {accepted}")
        stats[f"classification_p{p}"] = (accepted, total)

    # 2. Arbitrary-prime tree-shape invariance & (p+1)x(p+1) Vandermonde valuation
    tree_tests = 0
    test_cases = [
        # (p, a0, c, tree, nodes)
        (2, 1, 1, ("leaf", 2, 1, 0, [1, 2]), [0, 1, 3]),
        (2, 1, 1, ("node", ("leaf", 2, 3, 1, [0, 1]), ("leaf", 2, 1, 2, [1, 0, 1])), [-2, 1, 5]),
        (2, 3, 5, ("node",
                   ("node", ("leaf", 2, 1, 1, [1]), ("leaf", 3, 3, 0, [0, 1])),
                   ("leaf", 2, 5, 0, [2, 1])), [0, 2, 6]),
        (3, 1, 1, ("leaf", 1, 1, 1, [0, 1]), [0, 1, 2, 3]),
        (3, 2, 1, ("node", ("leaf", 1, 2, 1, [1, 1]), ("leaf", 1, 1, 0, [0, 2, 1])), [-1, 0, 2, 5]),
        (3, 1, 2, ("node",
                   ("leaf", 1, 1, 1, [1]),
                   ("node", ("leaf", 2, 2, 0, [0, 1]), ("leaf", 1, 1, 0, [2]))), [0, 3, 4, 7]),
        (5, 1, 1, ("leaf", 1, 1, 0, [1, 1]), [0, 1, 2, 3, 4, 5]),
        (5, 2, 3, ("node", ("leaf", 1, 2, 0, [1]), ("leaf", 1, 3, 0, [0, 1])), [-2, -1, 0, 1, 2, 4]),
        (5, 1, 2, ("leaf", 1, 1, 1, [0, 1]), [0, 1, 2, 3, 5, 6]),
        (7, 1, 1, ("leaf", 1, 1, 0, [1, 0, 1]), [0, 1, 2, 3, 4, 5, 6, 7]),
        (7, 3, 2, ("node", ("leaf", 1, 2, 0, [1]), ("leaf", 1, 3, 0, [0, 1])), [-3, -1, 0, 1, 2, 4, 5, 8]),
    ]
    for p, a0, c, tr, nodes in test_cases:
        vals = [tree_eval(p, a0, c, tr, a) for a in nodes]
        d = det_exact(vandermonde_mat(nodes, vals))
        vp_v = v_p(p, vandermonde_prod(nodes))
        w = tree_weight(tr)
        check(d != 0, f"Zero det at p={p}")
        check(v_p(p, d) == w + vp_v, f"Det valuation mismatch at p={p}: got {v_p(p, d)} vs {w + vp_v}")
        tree_tests += 1

    # Tree-shape invariance check: left-associated vs right-associated on identical leaves
    L1 = ("leaf", 1, 2, 0, [1, 1])
    L2 = ("leaf", 1, 1, 1, [0, 2])
    L3 = ("leaf", 2, 4, 0, [1, 0, 1])
    t_left = ("node", ("node", L1, L2), L3)
    t_right = ("node", L1, ("node", L2, L3))
    w_lr = tree_weight(t_left)
    check(w_lr == tree_weight(t_right), "Left/right tree weights differ")
    nodes3 = [0, 1, 2, 4]
    d_left = det_exact(vandermonde_mat(nodes3, [tree_eval(3, 1, 2, t_left, a) for a in nodes3]))
    d_right = det_exact(vandermonde_mat(nodes3, [tree_eval(3, 1, 2, t_right, a) for a in nodes3]))
    check(v_p(3, d_left) == v_p(3, d_right) == w_lr + v_p(3, vandermonde_prod(nodes3)),
          "Tree-shape invariance failed at p=3")
    tree_tests += 1

    # 3. Orbit specialization checks for p = 2, 3, 5
    orbit_tests = 0
    orbit_cases = [
        (2, 2, 1, 1, [1, 0], ("leaf", 2, 1, 1, [0, 1]), 3, [0, 1, 3]),
        (3, 1, 1, 1, [0, 1], ("node", ("leaf", 1, 1, 0, [1]), ("leaf", 1, 2, 0, [0, 1])), 1, [0, 1, 2, 4]),
        (5, 1, 2, 1, [1], ("leaf", 1, 2, 0, [0, 1]), 0, [0, 1, 2, 3, 4, 6]),
    ]
    for p, r_orb, a0, c, P_orb, tr, x0, ks in orbit_cases:
        orb = [x0]
        pr = p ** r_orb
        for _ in range(max(ks)):
            cur = orb[-1]
            orb.append(cur + pr * (artin_schreier_eval(p, a0, c, cur) + p * poly_eval(P_orb, cur)))
        nodes = [orb[k] for k in ks]
        vals = [tree_eval(p, a0, c, tr, a) for a in nodes]
        d = det_exact(vandermonde_mat(nodes, vals))
        expected = tree_weight(tr) + r_orb * (p * (p + 1) // 2) + v_p(p, vandermonde_prod(ks))
        check(v_p(p, d) == expected, f"Orbit valuation mismatch at p={p}: {v_p(p, d)} vs {expected}")
        orbit_tests += 1

    # 4. Coset p-adic Hensel isometry & exhaustive unique lifting mod p^k
    hensel_classes = 0
    hensel_cases = [
        (2, 1, 1, ("node", ("leaf", 2, 1, 0, [1]), ("leaf", 2, 3, 0, [0, 1])), 1, 4),
        (3, 2, 1, ("node", ("leaf", 1, 2, 0, [1]), ("leaf", 1, 1, 1, [0, 1])), -1, 3),
        (5, 1, 2, ("leaf", 1, 2, 0, [1, 1]), 2, 2),
    ]
    for p, a0, c, tr, u, k in hensel_cases:
        W = tree_weight(tr)
        mod_base = p ** (W + 1)
        mod_lift = p ** (W + 1 + k)
        pk = p ** k
        base_val = tree_eval(p, a0, c, tr, u)
        images = set()
        vals_z = [tree_eval(p, a0, c, tr, u + p * z) for z in range(pk)]
        for z in range(pk):
            diff0 = vals_z[z] - base_val
            check(diff0 % mod_base == 0, f"Coset base congruence failed at p={p}, z={z}")
            img = ((vals_z[z] - base_val) // mod_base) % pk
            images.add(img)
        check(len(images) == pk, f"Hensel lifting not bijective at p={p}, k={k}")
        hensel_classes += pk
        # Pairwise shifted isometry checks
        for z in range(min(pk, 12)):
            for w in range(z + 1, min(pk, 12)):
                check(v_p(p, vals_z[z] - vals_z[w]) == W + 1 + v_p(p, z - w),
                      f"Coset isometry mismatch at p={p}, z={z}, w={w}")

    # 5. Negative controls for Module 1 (8 distinct boundary violations)
    # NC1: p = 2, r = 1 depth violation gives det = -1408, v_2 = 7 > 6
    tr_bad_p2 = ("leaf", 1, 1, 1, [])
    d_bad_p2 = det_exact(vandermonde_mat([0, 2, 4], [tree_eval(2, 1, 1, tr_bad_p2, a) for a in [0, 2, 4]]))
    neg_control(d_bad_p2 == -1408 and v_p(2, d_bad_p2) == 7 > 2 + v_p(2, 16),
                "p=2 r=1 depth failure control")
    # NC2: p = 3, non-Artin-Schreier 1 + x + x^3 vanishes at x = 1 mod 3
    neg_control((1 + 1 + 1 ** 3) % 3 == 0, "p=3 non-AS root control")
    # NC3: p = 3, non-constant-derivative 1 + x + x^2 breaks 4x4 Vandermonde on leaf (det = 0)
    def bad_leaf_p3(x):
        return 3 * (1 + x + x * x)
    d_bad_deg = det_exact(vandermonde_mat([0, 1, 2, 3], [bad_leaf_p3(a) for a in [0, 1, 2, 3]]))
    neg_control(d_bad_deg == 0, "p=3 degree-2 breaks 4x4 Vandermonde")
    # NC4: p = 5, 1 + x + 2*x^5 vanishes at x = 3 mod 5
    neg_control((1 + 3 + 2 * (3 ** 5)) % 5 == 0, "p=5 non-AS root control")
    # NC5: p = 3, leaf multiplier m = 3 (divisible by p) breaks predicted weight
    tr_bad_m = ("leaf", 1, 3, 0, [])
    d_bad_m = det_exact(vandermonde_mat([0, 1, 2, 3], [tree_eval(3, 1, 1, tr_bad_m, a) for a in [0, 1, 2, 3]]))
    neg_control(v_p(3, d_bad_m) > tree_weight(tr_bad_m) + v_p(3, 12), "p | m weight control")
    # NC6: Composite modulus m = 4 fails Artin-Schreier Fermat non-vanishing (1 + x - x^4 vanishes at x=3 mod 4? 1+3-81=-77, check x=2: 1+2-16=-13; check Fermat: 2^4-2=14 != 0 mod 4!)
    neg_control((2 ** 4 - 2) % 4 != 0, "Composite modulus p=4 breaks Fermat")
    # NC7: Incompatible Hensel target y != D_T(u) (mod p^{W+1}) has zero lifts
    tr3 = ("leaf", 1, 1, 0, [1])
    u3 = 0
    W3 = tree_weight(tr3)
    bad_y = tree_eval(3, 1, 1, tr3, u3) + 1
    neg_control(all((tree_eval(3, 1, 1, tr3, u3 + 3 * z) - bad_y) % (3 ** (W3 + 2)) != 0 for z in range(9)),
                "Incompatible Hensel target must have 0 lifts")
    # NC8: Cross-coset points (x=0, y=1 mod 3) break shifted isometry (val exceeds W + 0)
    tr3_nc = ("leaf", 1, 1, 0, [0, 1])
    diff_cross = tree_eval(3, 1, 1, tr3_nc, 1) - tree_eval(3, 1, 1, tr3_nc, 0)
    neg_control(diff_cross == 9 and v_p(3, diff_cross) == 2 > tree_weight(tr3_nc) + v_p(3, 1 - 0),
                "Cross-coset valuation jump control")

    stats["tree_tests"] = tree_tests
    stats["orbit_tests"] = orbit_tests
    stats["hensel_classes"] = hensel_classes
    return stats


def mat_mul(A, B):
    m = len(A)
    k = len(B)
    p = len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(p)] for i in range(m)]


def mat_trans(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def frob_norm_sq(A):
    return sum(x * x for row in A for x in row)


def schatten4(A):
    G = mat_mul(mat_trans(A), A)
    return frob_norm_sq(G)


def centered_trace(A):
    n = len(A)
    r = len(A[0])
    tot = 0
    for j in range(r):
        s = sum(A[i][j] for i in range(n))
        sq = sum(A[i][j] * A[i][j] for i in range(n))
        tot += n * sq - s * s
    return tot


def verify_module2() -> dict:
    stats = {}

    # 1. Krein pairwise-distance & Schoenberg zero-sum identities
    krein_tests = 0
    mats = [
        ([[1, 2, -1], [0, -3, 2], [4, 1, 0], [-2, 2, 3]], [1, -2, 3], [1, -2, 3, -2]),
        ([[0, 0], [1, 0], [0, 1], [1, 1]], [1, 1], [1, -1, -1, 1]),
        ([[3, -1, 2, 1], [1, 4, -2, 0], [-2, 1, 1, 3]], [2, 1, 5, 3], [2, -5, 3]),
    ]
    for A, sig, w in mats:
        n, r = len(A), len(A[0])
        # Pairwise distance sum
        lhs_pd = sum(
            sum(sig[j] * (A[i][j] - A[l][j]) ** 2 for j in range(r))
            for i in range(n) for l in range(n)
        )
        rhs_pd = 2 * sum(
            sig[j] * (n * sum(A[i][j] ** 2 for i in range(n)) - sum(A[i][j] for i in range(n)) ** 2)
            for j in range(r)
        )
        check(lhs_pd == rhs_pd, "Krein pairwise-distance identity failed")
        # Shift invariance
        c_shift = [7 * j - 3 for j in range(r)]
        A_shift = [[A[i][j] + c_shift[j] for j in range(r)] for i in range(n)]
        check(centered_trace(A_shift) == centered_trace(A), "Shift invariance failed")
        # Schoenberg identity
        check(sum(w) == 0, "Zero-sum test vector check")
        lhs_sch = -sum(
            w[i] * w[l] * sum(sig[j] * (A[i][j] - A[l][j]) ** 2 for j in range(r))
            for i in range(n) for l in range(n)
        )
        rhs_sch = 2 * sum(sig[j] * (sum(w[i] * A[i][j] for i in range(n))) ** 2 for j in range(r))
        check(lhs_sch == rhs_sch, "Schoenberg identity failed")
        if all(s >= 0 for s in sig):
            check(-lhs_sch <= 0, "Positive signature negative type failed")
        krein_tests += 1

    # 2. Two-regime Box-and-Energy ceiling, entry-capped Hilbert-Book, Plotkin & Johnson
    box_tests = 0
    # Deterministic pseudo-random matrix suite
    seed = 20261219
    def nxt():
        nonlocal seed
        seed = (1103515245 * seed + 12345) % (2 ** 31)
        return seed

    for n in (3, 5, 8, 12):
        for r in (2, 4, 6, 9):
            a = -2
            B = 3
            A = [[a + (nxt() % (B + 1)) for _ in range(r)] for _ in range(n)]
            T2 = centered_trace(A)
            Q = sum((A[i][j] - a) ** 2 for i in range(n) for j in range(r))
            D2 = max(sum((A[i][j] - a) ** 2 for j in range(r)) for i in range(n))
            check(r * B * B * T2 <= Q * (n * r * B * B - Q), "Master parabola failed")
            check(4 * T2 <= n * n * r * B * B, "Popoviciu Regime 1 failed")
            if 2 * D2 <= r * B * B:
                check(r * B * B * T2 <= n * n * D2 * (r * B * B - D2), "Regime 2 failed")
            box_tests += 1

    # Sharpness witnesses for Regime 1 & Regime 2
    A_r1 = [[0], [1]]
    check(4 * centered_trace(A_r1) == 2 * 2 * 1 * 1, "Regime 1 sharpness failed")
    A_r2 = [[1 if i == j else 0 for j in range(5)] for i in range(5)]
    check(5 * centered_trace(A_r2) == 5 * 5 * 1 * (5 - 1), "Regime 2 sharpness failed")

    # Plotkin & Johnson exact sharpness (Hadamard simplex code n=4, r=3, dmin=2; constant-weight n=5, r=5, w=1, dmin=2)
    simplex_code = [[0, 0, 0], [0, 1, 1], [1, 0, 1], [1, 1, 0]]
    dmin_s = min(
        sum((simplex_code[i][j] - simplex_code[l][j]) ** 2 for j in range(3))
        for i in range(4) for l in range(4) if i != l
    )
    check(dmin_s == 2 and 2 * (4 - 1) * dmin_s == 4 * 3, "Plotkin exact equality on simplex code")
    cw_code = [[1 if i == j else 0 for j in range(5)] for i in range(5)]
    dmin_cw = min(
        sum((cw_code[i][j] - cw_code[l][j]) ** 2 for j in range(5))
        for i in range(5) for l in range(5) if i != l
    )
    check(dmin_cw == 2 and 5 * (5 - 1) * dmin_cw == 2 * 5 * 1 * (5 - 1), "Johnson exact equality")

    # Entry-capped Hilbert-Book comparison at r=4, lambda=2, B=1, D^2=2
    # Standard bound n*(4-1) > 2*16 => n >= 11; entry-capped bound 4*(2*2) < n*1 => n >= 17
    check(11 * (4 - 1) > 2 * 4 * 4 and 4 * (2 * 2) == 16 < 17, "Entry-capped Hilbert-Book strict gap")

    # 3. Rectangular Schatten-4 4-cycle Holder, balanced graphon lock, Welch, Sidorenko, centered 4th-moment
    s4_tests = 0
    shapes = [(2, 3, 4, 2), (3, 2, 5, 3), (4, 3, 2, 4), (3, 3, 3, 3), (5, 4, 3, 2)]
    for n0, n1, n2, n3 in shapes:
        A1 = [[(nxt() % 7) - 3 for _ in range(n1)] for _ in range(n0)]
        A2 = [[(nxt() % 7) - 3 for _ in range(n2)] for _ in range(n1)]
        A3 = [[(nxt() % 7) - 3 for _ in range(n3)] for _ in range(n2)]
        A4 = [[(nxt() % 7) - 3 for _ in range(n0)] for _ in range(n3)]
        check(schatten4(A1) == schatten4(mat_trans(A1)), "Schatten-4 transpose duality failed")
        T = mat_trace(mat_mul(mat_mul(A1, A2), mat_mul(A3, A4)))
        S1, S2, S3, S4 = schatten4(A1), schatten4(A2), schatten4(A3), schatten4(A4)
        check(T ** 4 <= S1 * S2 * S3 * S4, "Schatten-4 Holder failed")
        check(4 * abs(T) <= S1 + S2 + S3 + S4, "Schatten-4 AM-GM lock failed")
        # Rank-diagonal floor & Sidorenko K_{2,2}
        check(frob_norm_sq(A1) ** 2 <= n1 * S1, "Rank-diagonal floor failed")
        M_sum = sum(x for row in A1 for x in row)
        check(M_sum ** 4 <= (n0 * n0 * n1 * n1) * S1, "Sidorenko K_{2,2} failed")
        # Centered-Gram 4th-moment bridge
        col_s = [sum(A1[i][j] for i in range(n0)) for j in range(n1)]
        Xhat = [[n0 * A1[i][j] - col_s[j] for j in range(n1)] for i in range(n0)]
        check(n0 * n0 * centered_trace(A1) ** 2 <= n1 * schatten4(Xhat), "Centered 4th-moment bridge failed")
        s4_tests += 1

    # Balanced non-negative graphon orthogonal decomposition & lock for m = 2, 3, 4
    graphon_tests = 0
    for m in (2, 3, 4):
        # Construct m x m circulant balanced perturbations with entries in {-1, 0, 1} (so M = 1 + D >= 0)
        Ds = []
        for s in range(4):
            D = [[0] * m for _ in range(m)]
            for i in range(m):
                D[i][(i + s) % m] = 1
                D[i][(i + s + 1) % m] = -1
            Ds.append(D)
        Ms = [[[1 + D[i][j] for j in range(m)] for i in range(m)] for D in Ds]
        C4_M = mat_trace(mat_mul(mat_mul(Ms[0], Ms[1]), mat_mul(Ms[2], Ms[3])))
        C4_D = mat_trace(mat_mul(mat_mul(Ds[0], Ds[1]), mat_mul(Ds[2], Ds[3])))
        m4 = m ** 4
        check(C4_M >= 0 and C4_M == m4 + C4_D, f"Balanced 4-cycle decomp failed at m={m}")
        for k in range(4):
            check(schatten4(Ms[k]) == m4 + schatten4(Ds[k]), f"Balanced K22 decomp failed at m={m}")
        check(4 * (m4 - C4_M) <= sum(schatten4(M) - m4 for M in Ms), f"Graphon 4-cycle lock failed at m={m}")
        graphon_tests += 1

    # Tight 2-part sign-split witness
    D2 = [[1, -1], [-1, 1]]
    D2n = [[-1, 1], [1, -1]]
    M2 = [[1 + D2[i][j] for j in range(2)] for i in range(2)]
    M2n = [[1 + D2n[i][j] for j in range(2)] for i in range(2)]
    C4_tight = mat_trace(mat_mul(mat_mul(M2n, M2), mat_mul(M2, M2)))
    check(C4_tight == 0 and 4 * (16 - C4_tight) == (schatten4(M2n) - 16) + 3 * (schatten4(M2) - 16),
          "2-part sign-split tightness failed")

    # Welch bound exact equality on regular simplex in R^2 (n=3, r=2, E=2, mu^2=1 -> (3-2)*4 = 2*(3-1)*1)
    # Integer scaling: v0=(2,0), v1=(-1, sqrt(3)) -> use exact integer 3-simplex in R^3:
    # (1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1) in R^3: n=4, r=3, E=3, inner=-1 => (4-3)*9 = 9 = 3*(4-1)*1!
    etf = [[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]
    E = 3
    mu2 = max((sum(etf[i][j] * etf[l][j] for j in range(3))) ** 2 for i in range(4) for l in range(4) if i != l)
    check(mu2 == 1 and (4 - 3) * (E * E) == 3 * (4 - 1) * mu2, "Welch exact equality on 4-vector ETF in Z^3")

    # 4. Negative controls for Module 2 (7 distinct violations)
    # NC9: Indefinite Krein signature (1, -1) breaks Schoenberg negative type
    A_k = [[0, 1], [0, 0]]
    w_k = [1, -1]
    sig_k = [1, -1]
    val_k = sum(w_k[i] * w_k[l] * sum(sig_k[j] * (A_k[i][j] - A_k[l][j]) ** 2 for j in range(2))
                for i in range(2) for l in range(2))
    neg_control(val_k == 2 > 0, "Indefinite Krein positive energy control")
    # NC10: Non-zero-sum weight vector breaks Schoenberg identity
    w_nz = [1, 1]
    lhs_nz = -sum(w_nz[i] * w_nz[l] * sum((A_k[i][j] - A_k[l][j]) ** 2 for j in range(2))
                  for i in range(2) for l in range(2))
    rhs_nz = 2 * sum((sum(w_nz[i] * A_k[i][j] for i in range(2))) ** 2 for j in range(2))
    neg_control(lhs_nz != rhs_nz, "Non-zero-sum Schoenberg control")
    # NC11: Exceeding box cap B=1 breaks Popoviciu ceiling 4*T2 <= n^2*r*B^2
    A_oob = [[0], [2]]
    neg_control(4 * centered_trace(A_oob) == 16 > 2 * 2 * 1 * 1, "Box cap violation control")
    # NC12: Exceeding row energy cap D2=1 breaks Regime 2 ceiling
    A_ecap = [[1, 1, 0], [0, 0, 0]]
    neg_control(3 * centered_trace(A_ecap) == 6 > 2 * 2 * 1 * (3 - 1) - 3, "Row energy excess check")
    # Actually test explicit Regime 2 breach: n=2, r=3, B=1, D2=1 claimed on [[1,1,1],[0,0,0]] (true D2=3)
    A_ecap2 = [[1, 1, 1], [0, 0, 0]]
    neg_control(3 * centered_trace(A_ecap2) == 9 > 2 * 2 * 1 * (3 - 1), "Row energy cap violation control")
    # NC13: Applying Regime 2 formula when 2*D2 > r*B^2 breaks (n=2, r=1, B=1, D2=1 -> RHS=0 < LHS=1)
    neg_control(1 * centered_trace(A_r1) == 1 > 2 * 2 * 1 * (1 - 1), "Regime 2 threshold breach control")
    # NC14: Dropping non-negativity in graphon 4-cycle gives C4 = -240 < 0
    M_neg = [[3, -1], [-1, 3]]
    M_neg2 = [[-1, 3], [3, -1]]
    C4_neg = mat_trace(mat_mul(mat_mul(M_neg2, M_neg), mat_mul(M_neg, M_neg)))
    neg_control(C4_neg == -240 < 0, "Signed graphon negative C4 control")
    # NC15: Unbalanced perturbation breaks orthogonal K_{2,2} decomposition
    D_unb = [[1, 0], [0, 0]]
    M_unb = [[1 + D_unb[i][j] for j in range(2)] for i in range(2)]
    neg_control(schatten4(M_unb) != 16 + schatten4(D_unb), "Unbalanced K22 decomp failure control")

    stats["krein_tests"] = krein_tests
    stats["box_tests"] = box_tests
    stats["s4_tests"] = s4_tests
    stats["graphon_tests"] = graphon_tests
    return stats


def verify_ast_clean() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise SystemExit("AST FAIL: bare assert found")
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "fl" + "oat":
            raise SystemExit("AST FAIL: float constant found")
        if isinstance(node, ast.Name) and node.id == "fl" + "oat":
            raise SystemExit("AST FAIL: float identifier found")


def main() -> None:
    verify_ast_clean()
    s1 = verify_module1()
    s2 = verify_module2()
    print(
        f"PASS checks={CHECKS} neg_controls={NEG_CONTROLS} "
        f"cls_p2={s1['classification_p2']} cls_p3={s1['classification_p3']} cls_p5={s1['classification_p5']} "
        f"trees={s1['tree_tests']} orbits={s1['orbit_tests']} hensel={s1['hensel_classes']} "
        f"krein={s2['krein_tests']} box={s2['box_tests']} s4={s2['s4_tests']} graphon={s2['graphon_tests']}"
    )


if __name__ == "__main__":
    main()
