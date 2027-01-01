#!/usr/bin/env python3
"""Independent exact rational and integer oracle for HorologyCovectorDualityCore:
compound gear pinion-floor multiplier duality, discrete (I - J)^T p = grad_x l
adjoint duality, Kamm friction-circle saturation, and bang-singular ternary
chattering floor.

Pure Python standard library, zero floating-point operations, zero bare
assert statements, deterministic canonical JSON output with payload SHA-256.
"""

from fractions import Fraction
import hashlib
import json
import math
import sys


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"ORACLE_CHECK_FAILED: {msg}")


def trial_is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def enumerate_w_products(lo: int, hi: int, w: int) -> dict[int, tuple[int, ...]]:
    """Build exact map from product -> canonical sorted w-tuple in [lo, hi]^w."""
    dp: dict[int, tuple[int, ...]] = {1: ()}
    for _ in range(w):
        nxt: dict[int, tuple[int, ...]] = {}
        for prod, tup in dp.items():
            start = tup[-1] if tup else lo
            for t in range(start, hi + 1):
                val = prod * t
                if val not in nxt:
                    nxt[val] = tup + (t,)
        dp = nxt
    return dp


def realizable_multipliers_2wheel(p: int, q: int, lo: int, hi: int) -> list[int]:
    prods = enumerate_w_products(lo, hi, 2)
    max_prod = hi * hi
    max_c = max_prod // max(p, q)
    return [c for c in range(1, max_c + 1) if (c * p) in prods and (c * q) in prods]


def zsqrt5_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    a1, b1 = x
    a2, b2 = y
    return (a1 * a2 + 5 * b1 * b2, a1 * b2 + b1 * a2)


def zsqrt5_gt_zero(x: tuple[int, int]) -> bool:
    a, b = x
    if a >= 0 and b >= 0:
        return (a > 0) or (b > 0)
    if a <= 0 and b <= 0:
        return False
    if a > 0 and b < 0:
        return a * a > 5 * b * b
    return 5 * b * b > a * a


def zsqrt5_abs_err_phi(p: int, q: int) -> tuple[int, int, int]:
    """Return (A, B, denom) representing |p/q - (1 + sqrt(5))/2| = (A + B*sqrt(5)) / denom > 0."""
    # p/q - (1 + sqrt(5))/2 = ((2p - q) - q*sqrt(5)) / (2q)
    raw = (2 * p - q, -q)
    if zsqrt5_gt_zero(raw):
        return (raw[0], raw[1], 2 * q)
    return (-raw[0], -raw[1], 2 * q)


def err_strictly_less(e1: tuple[int, int, int], e2: tuple[int, int, int]) -> bool:
    a1, b1, d1 = e1
    a2, b2, d2 = e2
    # e1 < e2 <=> (a2*d1 - a1*d2) + (b2*d1 - b1*d2)*sqrt(5) > 0
    return zsqrt5_gt_zero((a2 * d1 - a1 * d2, b2 * d1 - b1 * d2))


def suite1_pinion_floor_duality() -> dict:
    # 1. Verify GCD zero-rescue across w=2 (caps 2..14, p<=80, c<=15) AND w=3 (caps 2..8, p<=60, c<=10)
    w2_checked = 0
    for cap in range(2, 15):
        prods2 = enumerate_w_products(1, cap, 2)
        for p in range(1, 81):
            base = p in prods2
            for c in range(2, 16):
                w2_checked += 1
                if (c * p) in prods2:
                    check(base, f"w=2 GCD zero-rescue failed at cap={cap}, p={p}, c={c}")

    w3_checked = 0
    for cap in range(2, 9):
        prods3 = enumerate_w_products(1, cap, 3)
        for p in range(1, 61):
            base = p in prods3
            for c in range(2, 11):
                w3_checked += 1
                if (c * p) in prods3:
                    check(base, f"w=3 GCD zero-rescue failed at cap={cap}, p={p}, c={c}")

    # 2. Exact multiplier sets under pinion floor t_min = 6
    m_14_9 = realizable_multipliers_2wheel(14, 9, 6, 8)
    m_45_28 = realizable_multipliers_2wheel(45, 28, 6, 12)
    m_8_5 = realizable_multipliers_2wheel(8, 5, 6, 12)
    m_81_50_floor6 = realizable_multipliers_2wheel(81, 50, 6, 12)
    m_81_50_floor1 = realizable_multipliers_2wheel(81, 50, 1, 12)

    check(m_14_9 == [4], f"expected [4] for 14/9 in [6,8]^2, got {m_14_9}")
    check(m_45_28 == [2], f"expected [2] for 45/28 in [6,12]^2, got {m_45_28}")
    check(m_8_5 == [12, 18], f"expected [12, 18] for 8/5 in [6,12]^2, got {m_8_5}")
    check(m_81_50_floor6 == [], f"expected [] for 81/50 in [6,12]^2, got {m_81_50_floor6}")
    check(m_81_50_floor1 == [1], f"expected [1] for 81/50 in [1,12]^2, got {m_81_50_floor1}")

    # 3. Exhaustive optimal golden-ratio approximations across [1, cap]^2 and [6, cap]^2
    champions = {}
    for cap in (6, 8, 10, 12):
        for lo in (1, 6):
            prods = enumerate_w_products(lo, cap, 2)
            best_any = None
            best_grid = None
            for P in prods:
                for Q in prods:
                    g = math.gcd(P, Q)
                    p, q = P // g, Q // g
                    err = zsqrt5_abs_err_phi(p, q)
                    if best_any is None or err_strictly_less(err, best_any[0]):
                        best_any = (err, p, q, g)
                    if 144 % q == 0:
                        if best_grid is None or err_strictly_less(err, best_grid[0]):
                            best_grid = (err, p, q, g)
            check(best_any is not None and best_grid is not None, "empty search space")
            champions[f"[{lo},{cap}]^2"] = {
                "best_any": f"{best_any[1]}/{best_any[2]}",
                "best_any_min_c": min(realizable_multipliers_2wheel(best_any[1], best_any[2], lo, cap)),
                "best_grid144": f"{best_grid[1]}/{best_grid[2]}",
                "best_grid144_min_c": min(realizable_multipliers_2wheel(best_grid[1], best_grid[2], lo, cap)),
            }

    check(champions["[1,12]^2"]["best_any"] == "81/50", "expected 81/50 optimum in [1,12]^2")
    check(champions["[1,12]^2"]["best_grid144"] == "77/48", "expected 77/48 grid optimum in [1,12]^2")
    check(champions["[1,6]^2"]["best_grid144"] == "5/3", "expected 5/3 grid optimum in [1,6]^2")
    check(champions["[6,8]^2"]["best_any"] == "14/9", "expected 14/9 optimum in [6,8]^2")
    check(champions["[6,12]^2"]["best_any"] == "45/28", "expected 45/28 optimum in [6,12]^2")

    # 4. Exact Z[sqrt(5)] error ratio |8/5 - phi| / |81/50 - phi| = (45 + 25*sqrt(5)) / 11
    check(zsqrt5_mul((56, -25), (56, 25)) == (11, 0), "norm rationalization failed")
    check(zsqrt5_mul((56, -25), (45, 25)) == (-605, 275), "error ratio identity failed")
    check(5587 * 5587 < 5 * 2500 * 2500 < 5598 * 5598, "9.17 < ratio < 9.18 bracket failed")
    check(abs(81 * 55 - 50 * 89) == 5, "Farey determinant != 5")

    # 5. Prime numerator obstruction for 29/18 (cap<=8) and 233/144 (cap<=12)
    check(trial_is_prime(29) and trial_is_prime(233), "29 and 233 must be prime")
    for w in (1, 2, 3):
        prods8 = enumerate_w_products(1, 8, w)
        prods12 = enumerate_w_products(1, 12, w)
        check(all((c * 29) not in prods8 for c in range(1, (8**w) // 29 + 2)), "29*c leaked in [1,8]^w")
        check(all((c * 233) not in prods12 for c in range(1, (12**w) // 233 + 2)), "233*c leaked in [1,12]^w")

    return {
        "w2_gcd_zero_rescue_checks": w2_checked,
        "w3_gcd_zero_rescue_checks": w3_checked,
        "multipliers": {
            "14/9_in_[6,8]^2": m_14_9,
            "45/28_in_[6,12]^2": m_45_28,
            "8/5_in_[6,12]^2": m_8_5,
            "81/50_in_[6,12]^2": m_81_50_floor6,
            "81/50_in_[1,12]^2": m_81_50_floor1,
        },
        "champions": champions,
        "ratio_81_50_vs_8_5_exact": "(45 + 25*sqrt(5))/11 in (917/100, 918/100)",
        "prime_obstruction_verified": {"29_cap8_w1to3": True, "233_cap12_w1to3": True},
    }


def mat_vec(M: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    return [sum(row[j] * v[j] for j in range(len(v))) for row in M]


def mat_transpose(M: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(M)
    return [[M[j][i] for j in range(n)] for i in range(n)]


def solve_unitriangular_upper(U: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    """Exact backward substitution for unit upper-triangular matrix U = (I - J)^T."""
    n = len(rhs)
    p = [Fraction(0)] * n
    for i in range(n - 1, -1, -1):
        acc = rhs[i]
        for j in range(i + 1, n):
            acc -= U[i][j] * p[j]
        p[i] = acc
    return p


def suite2_adjoint_dag_and_kamm() -> dict:
    # 1. Non-autonomous 4-state chain: verify (I - J)^T p = grad_x l and H_t non-conservation
    a = [Fraction(3, 4), Fraction(2, 3), Fraction(1, 2)]
    c = [Fraction(1), Fraction(2), Fraction(3), Fraction(5)]
    u = [Fraction(1, 2), Fraction(-1, 3), Fraction(1, 4)]
    n = 4
    D = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for t in range(3):
        D[t + 1][t] = -a[t]
    DT = mat_transpose(D)

    rhs_fwd = [Fraction(1)] + u
    x = [Fraction(0)] * n
    x[0] = rhs_fwd[0]
    for t in range(3):
        x[t + 1] = a[t] * x[t] + u[t]
    check(mat_vec(D, x) == rhs_fwd, "forward D x != rhs_fwd")

    grad = [c[t] * x[t] for t in range(n)]
    p = solve_unitriangular_upper(DT, grad)
    check(mat_vec(DT, p) == grad, "(I - J)^T p != grad")

    # Verify exact telescoping duality <grad, dx> == <p, D dx> on arbitrary perturbation du
    du = [Fraction(2, 5), Fraction(-3, 7), Fraction(1, 11), Fraction(5, 13)]
    dx = [Fraction(0)] * n
    dx[0] = du[0]
    for t in range(3):
        dx[t + 1] = a[t] * dx[t] + du[t + 1]
    lhs_dual = sum(grad[t] * dx[t] for t in range(n))
    rhs_dual = sum(p[t] * du[t] for t in range(n))
    check(lhs_dual == rhs_dual, f"adjoint duality mismatch: {lhs_dual} != {rhs_dual}")

    H = [p[t + 1] * x[t + 1] - c[t] * x[t] * x[t] / 2 for t in range(3)]
    check(H == [Fraction(59, 12), Fraction(-3, 16), Fraction(7, 8)], f"unexpected H_t: {H}")
    check(len(set(H)) == 3 and Fraction(0) not in H, "H_t unexpectedly constant or zero")

    # 2. General strictly lower-triangular 5x5 skip-DAG (with non-adjacent skip edges!)
    m = 5
    J_dag = [[Fraction(0)] * m for _ in range(m)]
    skip_edges = [(1, 0, Fraction(1, 2)), (2, 0, Fraction(-1, 3)), (2, 1, Fraction(2, 5)),
                  (3, 1, Fraction(3, 4)), (3, 2, Fraction(-1, 6)), (4, 0, Fraction(1, 7)),
                  (4, 2, Fraction(2, 3)), (4, 3, Fraction(1, 5))]
    for i, j, w in skip_edges:
        J_dag[i][j] = w
    D_dag = [[Fraction(1 if i == j else 0) - J_dag[i][j] for j in range(m)] for i in range(m)]
    DT_dag = mat_transpose(D_dag)
    v_in = [Fraction(2), Fraction(-1, 2), Fraction(3, 4), Fraction(-5, 6), Fraction(7, 8)]
    g_dag = [Fraction(1, 3), Fraction(4, 5), Fraction(-2, 7), Fraction(5, 9), Fraction(11, 12)]
    x_dag = [Fraction(0)] * m
    for i in range(m):
        x_dag[i] = v_in[i] + sum(J_dag[i][j] * x_dag[j] for j in range(i))
    p_dag = solve_unitriangular_upper(DT_dag, g_dag)
    check(mat_vec(D_dag, x_dag) == v_in, "5x5 DAG forward solve failed")
    check(mat_vec(DT_dag, p_dag) == g_dag, "5x5 DAG adjoint solve failed")
    dag_lhs = sum(g_dag[i] * x_dag[i] for i in range(m))
    dag_rhs = sum(p_dag[i] * v_in[i] for i in range(m))
    check(dag_lhs == dag_rhs, "5x5 skip-DAG adjoint duality mismatch")

    # 3. Kamm friction circle L2 spherical saturation vs 2 R^2 binary corner overload
    p_vec = (Fraction(3), Fraction(4))
    R = Fraction(1)
    u_sph = (Fraction(3, 5), Fraction(4, 5))
    check(u_sph[0] ** 2 + u_sph[1] ** 2 == R ** 2, "spherical control not on circle")
    dot_sph = p_vec[0] * u_sph[0] + p_vec[1] * u_sph[1]
    check(dot_sph == Fraction(5), "p . u* != 5")
    for sx in (-1, 1):
        for sy in (-1, 1):
            norm2_bin = (sx * R) ** 2 + (sy * R) ** 2
            check(norm2_bin == Fraction(2) * (R ** 2), "binary corner norm2 != 2 R^2")
    # Renormalized diagonal (1/sqrt(2), 1/sqrt(2)): (p . u_diag)^2 = 49/2 < 25 = 50/2
    check(Fraction((3 + 4) ** 2, 2) == Fraction(49, 2) < dot_sph ** 2, "diagonal not strictly suboptimal")

    return {
        "chain_x": [str(v) for v in x],
        "chain_p": [str(v) for v in p],
        "chain_H": [str(v) for v in H],
        "chain_adjoint_duality": str(lhs_dual),
        "skip_dag_5x5_duality": str(dag_lhs),
        "kamm_spherical_dot": str(dot_sph),
        "kamm_binary_overload_ratio": "2",
        "kamm_renorm_diag_dot_sq": "49/2 < 25",
    }


def exact_piecewise_quad_integral(x0: Fraction, steps: list[tuple[Fraction, Fraction]]) -> Fraction:
    """Exact integral int (1/2) x(t)^2 dt for piecewise-constant control u_k over width h_k."""
    total = Fraction(0)
    x = x0
    for h, u in steps:
        x_next = x + h * u
        total += h * (x * x + x * x_next + x_next * x_next) / 6
        x = x_next
    return total


def suite3_bang_singular_ternary_law() -> dict:
    # 1. Exact ternary optimal control on [0, 2]: u = -1 on [0, 1], u = 0 on [1, 2]
    J_ternary = exact_piecewise_quad_integral(
        Fraction(1), [(Fraction(1), Fraction(-1)), (Fraction(1), Fraction(0))]
    )
    check(J_ternary == Fraction(1, 6), f"J_ternary != 1/6: got {J_ternary}")

    # 2. Exact zero-touching N-cycle binary sawtooth for N = 1..30
    for N in range(1, 31):
        h = Fraction(1, 2 * N)
        sched = [(Fraction(1), Fraction(-1))]
        for _ in range(N):
            sched.append((h, Fraction(-1)))
            sched.append((h, Fraction(1)))
        J_saw = exact_piecewise_quad_integral(Fraction(1), sched)
        expected = Fraction(1, 6) + Fraction(1, 24 * N * N)
        check(J_saw == expected, f"sawtooth mismatch at N={N}: {J_saw} != {expected}")

    # 3. Unconditional lower bound >= 1 / (24 * M^2) across centered & uneven binary schedules on [1, 2]
    uneven_tests = [
        # (name, x_at_1, [(h_k, u_k), ...])
        ("centered_2seg", Fraction(-1, 4), [(Fraction(1, 2), Fraction(1)), (Fraction(1, 2), Fraction(-1))]),
        ("centered_4seg", Fraction(-1, 8), [(Fraction(1, 4), Fraction(1)), (Fraction(1, 4), Fraction(-1)),
                                            (Fraction(1, 4), Fraction(1)), (Fraction(1, 4), Fraction(-1))]),
        ("uneven_3seg", Fraction(-1, 6), [(Fraction(1, 6), Fraction(1)), (Fraction(1, 2), Fraction(-1)),
                                          (Fraction(1, 3), Fraction(1))]),
        ("uneven_5seg", Fraction(1, 10), [(Fraction(1, 10), Fraction(-1)), (Fraction(3, 10), Fraction(1)),
                                          (Fraction(1, 5), Fraction(-1)), (Fraction(1, 5), Fraction(1)),
                                          (Fraction(1, 5), Fraction(-1))]),
    ]
    uneven_receipts = {}
    for name, x1, segs in uneven_tests:
        check(sum(h for h, _ in segs) == Fraction(1), f"{name} widths do not sum to 1")
        M = len(segs)
        cost_12 = exact_piecewise_quad_integral(x1, segs)
        floor_val = Fraction(1, 24 * M * M)
        check(cost_12 >= floor_val, f"{name} violated floor: {cost_12} < {floor_val}")
        uneven_receipts[name] = {"M": M, "cost_12": str(cost_12), "floor": str(floor_val)}

    return {
        "J_ternary_exact": str(J_ternary),
        "sawtooth_N1_to_N30_verified": True,
        "sawtooth_gap_formula": "1 / (24 * N^2)",
        "unconditional_M_piece_floor": "1 / (24 * M^2)",
        "uneven_and_centered_receipts": uneven_receipts,
    }


def main() -> int:
    payload = {
        "study": "horology-covector-duality",
        "suites": {
            "suite1_pinion_floor_duality": suite1_pinion_floor_duality(),
            "suite2_adjoint_dag_and_kamm": suite2_adjoint_dag_and_kamm(),
            "suite3_bang_singular_ternary_law": suite3_bang_singular_ternary_law(),
        },
        "all_passed": True,
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    digest = hashlib.sha256(canonical).hexdigest()
    out = {"payload": payload, "payload_sha256": digest}
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
