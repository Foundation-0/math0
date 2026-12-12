#!/usr/bin/env python3
"""Exact-Q Certifier for the Unified Positive-Kernel & Schur-Complement Cone Obstruction Theory.

Unites three pure-algebraic positive-cone & signed-cone dual obstruction realizations over Q:
1. Pair-Sum Incidence Gram Cone (`Q = M^T M`) & Schur-Complement Inertia Transfer:
   `C_rel = k_1 * gamma * Q * (k_1 * Q + gamma * I)^(-1)` transfers positive-definiteness and
   kernel dimension identically from `Q = M^T M` (`sum_{(u,v) in E} (x_u + x_v)^2 >= 0`).
   Strict positivity on the trace-free hyperplane `1^perp` collapses iff `M` admits a balanced
   bipartite `+-1` parity kernel mode (`C_4, K_{2,2}, Q_3`), remains strictly positive on
   unbalanced single-component bipartitions via trace coupling (`K_{1,3}`, trace `-2 != 0`),
   and is strictly positive globally whenever every component contains an odd cycle
   (`C_3, C_5`, Petersen).
2. Orthogonal Krawtchouk Moment Cone (`K^T D K = q^n D`) & Top-Coordinate Boundary Wall:
   Verifies `K^T D K = q^n D` across `(n, q) in {(2,3), (2,7), (3,2), (3,7)}`, the three-term
   degree-raising shortening identity, exact primal-dual optimality at `(53, 7, 39)`
   (`18155728136 / 277`), two consecutive `q`-fold inverse-shortening lifts (`53 -> 54 -> 55`,
   `49x` escape with `u_54^(54) = 17283968 / 21329 > 0` and `u_55^(55) = 96820872837 / 15512 > 0`),
   and sharp step-3 dual coordinate obstruction `y = e_{56}` at `55 -> 56`:
     `277 * u_56^(56) = -20422967058 < 0`,
   forcing strict sub-`q` upper bound `6688465500717 / 505 < 7 * (889630678664 / 277)`.
3. Barycentric Two-Channel Curvature Cone (`tau_{d,s}(rho) = (s + 2 - d)(4 - rho) + d rho`):
   Verifies `4(s + 1 - d) - ((s + 2) rho - 4) + 2 d rho == (s + 2 - d)(4 - rho) + d rho` across
   all `(d, s)`, global positivity on `rho in (0, 4]` for `d <= s + 2`, and sharp near-origin
   cone reversal for `d >= s + 3` below `rho_* = 4(d - s - 2) / (2 d - s - 2) in (0, 4)`,
   certified on `S^4(Q)` at `(d, s) = (4, 1)` (`rho_* = 4/5`) with rational unit vectors yielding
   `-2 < 0` (`rho = 2/5`), `0` (`rho = 4/5`), and `+6 > 0` (`rho = 2`).

Zero IEEE-754 floats, zero bare asserts, deterministic across `-I -B`, `-I -O -B`, `-I -B -W error`.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
from math import comb
import sys


class OracleFailure(RuntimeError):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise OracleFailure(msg)


def q_str(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}" if val.denominator != 1 else str(val.numerator)


def dot_q(u: list[Fraction], v: list[Fraction]) -> Fraction:
    require(len(u) == len(v), "Vector length mismatch")
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def mat_mul_q(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    rows, mid, cols = len(a), len(b), len(b[0])
    require(len(a[0]) == mid, "Matrix shape mismatch")
    return [
        [sum((a[i][k] * b[k][j] for k in range(mid)), Fraction(0)) for j in range(cols)]
        for i in range(rows)
    ]


def mat_inv_q(mat: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(mat)
    aug = [
        [mat[r][c] for c in range(n)] + [Fraction(1 if r == c else 0) for c in range(n)]
        for r in range(n)
    ]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        require(piv is not None, "Singular matrix in mat_inv_q")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = Fraction(1) / aug[col][col]
        aug[col] = [val * inv_p for val in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def kraw_binom_z(n: int, q: int, r: int, w: int) -> int:
    acc = 0
    qm1 = q - 1
    for j in range(r + 1):
        if 0 <= j <= w and 0 <= r - j <= n - w:
            term = (qm1 ** (r - j)) * comb(w, j) * comb(n - w, r - j)
            acc += -term if (j & 1) else term
    return acc


def build_realization_1_pair_sum_schur_cone() -> dict[str, object]:
    configs = [
        {
            "label": "C4_balanced_bipartite",
            "n": 4,
            "edges": [(0, 1), (1, 2), (2, 3), (3, 0)],
            "probe_trace_free": [Fraction(1), Fraction(-1), Fraction(1), Fraction(-1)],
            "collapses_on_1perp": True,
        },
        {
            "label": "Q3_cube_balanced_bipartite",
            "n": 8,
            "edges": [
                (0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3),
                (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7),
            ],
            "probe_trace_free": [
                Fraction(1), Fraction(-1), Fraction(-1), Fraction(1),
                Fraction(-1), Fraction(1), Fraction(1), Fraction(-1),
            ],
            "collapses_on_1perp": True,
        },
        {
            "label": "K13_unbalanced_bipartite",
            "n": 4,
            "edges": [(0, 1), (0, 2), (0, 3)],
            "probe_trace_free": [Fraction(3), Fraction(-1), Fraction(-1), Fraction(-1)],
            "collapses_on_1perp": False,
        },
        {
            "label": "C3_odd_cycle",
            "n": 3,
            "edges": [(0, 1), (1, 2), (2, 0)],
            "probe_trace_free": [Fraction(1), Fraction(-1), Fraction(0)],
            "collapses_on_1perp": False,
        },
        {
            "label": "C5_odd_cycle",
            "n": 5,
            "edges": [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)],
            "probe_trace_free": [Fraction(1), Fraction(-1), Fraction(1), Fraction(-1), Fraction(0)],
            "collapses_on_1perp": False,
        },
        {
            "label": "Petersen_srg_10_3_0_1",
            "n": 10,
            "edges": [
                (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
                (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
                (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
            ],
            "probe_trace_free": [
                Fraction(1), Fraction(-1), Fraction(1), Fraction(-1), Fraction(0),
                Fraction(-1), Fraction(1), Fraction(-1), Fraction(1), Fraction(0),
            ],
            "collapses_on_1perp": False,
        },
    ]

    k1 = Fraction(3)
    gamma = Fraction(4)
    records: list[dict[str, object]] = []
    for cfg in configs:
        n: int = cfg["n"]  # type: ignore[assignment]
        edges: list[tuple[int, int]] = cfg["edges"]  # type: ignore[assignment]
        probe: list[Fraction] = cfg["probe_trace_free"]  # type: ignore[assignment]
        collapses: bool = cfg["collapses_on_1perp"]  # type: ignore[assignment]

        require(len(probe) == n and sum(probe, Fraction(0)) == 0, "Probe must lie in 1^perp")
        require(any(c != 0 for c in probe), "Probe must be nonzero")

        # Build Q = M^T M directly from unsigned incidence rows
        q_mat = [[Fraction(0) for _ in range(n)] for _ in range(n)]
        for u, v in edges:
            q_mat[u][u] += 1
            q_mat[v][v] += 1
            q_mat[u][v] += 1
            q_mat[v][u] += 1

        reg_mat = [
            [k1 * q_mat[i][j] + (gamma if i == j else Fraction(0)) for j in range(n)]
            for i in range(n)
        ]
        reg_inv = mat_inv_q(reg_mat)
        schur_op = mat_mul_q(
            [[k1 * gamma * q_mat[i][j] for j in range(n)] for i in range(n)],
            reg_inv,
        )

        gram_val = sum(((probe[u] + probe[v]) ** 2 for u, v in edges), Fraction(0))
        q_quad = dot_q(probe, [dot_q(row, probe) for row in q_mat])
        require(gram_val == q_quad >= 0, "Pair-sum Gram mismatch")

        schur_val = dot_q(probe, [dot_q(row, probe) for row in schur_op])
        if collapses:
            require(gram_val == 0 and schur_val == 0, "Expected balanced bipartite 1^perp collapse")
        else:
            require(gram_val > 0 and schur_val > 0, "Expected strict positivity on 1^perp probe")

        records.append({
            "label": cfg["label"],
            "n": n,
            "edge_count": len(edges),
            "probe_trace_free": [q_str(c) for c in probe],
            "gram_energy": q_str(gram_val),
            "schur_energy": q_str(schur_val),
            "collapses_on_1perp": "true" if collapses else "false",
        })

    return {
        "k1": q_str(k1),
        "gamma": q_str(gamma),
        "configurations": records,
    }


def build_realization_2_orthogonal_krawtchouk_cone() -> dict[str, object]:
    # 1) Verify weighted involutive orthogonality K^T D K = q^n D
    orth_checks: list[dict[str, object]] = []
    for n_val, q_val in ((2, 3), (2, 7), (3, 2), (3, 7)):
        d_weights = [comb(n_val, w) * ((q_val - 1) ** w) for w in range(n_val + 1)]
        for r in range(n_val + 1):
            for s in range(n_val + 1):
                lhs = sum(
                    d_weights[w] * kraw_binom_z(n_val, q_val, r, w) * kraw_binom_z(n_val, q_val, s, w)
                    for w in range(n_val + 1)
                )
                rhs = (q_val ** n_val) * d_weights[r] if r == s else 0
                require(lhs == rhs, f"K^T D K != q^n D at (n={n_val}, q={q_val}, r={r}, s={s})")
        orth_checks.append({"n": n_val, "q": q_val, "qn": q_val ** n_val, "diag_D": d_weights})

    # 2) Exact 53 -> 54 -> 55 -> 56 primal-dual lift and step-3 signed-cone dual obstruction
    p53_raw = {
        0: 5817,
        39: 17188435565,
        43: 60266090703,
        44: 117869910210,
        47: 91948396995,
        48: 81106235119,
        51: 12519494481,
        52: 371721966,
    }
    dual53 = [11005764, 3679214, 796789, 145089, 21462, 2510, 210, 10]
    dual54 = [297155628, 103002053, 24395728, 4894953, 826728, 115150, 12570, 970, 40]
    dual55 = [1634355954, 585926649, 149897769, 32772474, 6174294, 989114, 130683, 13455, 964, 36]
    dual56 = [550823700, 276843791, 71949430, 17870349, 3552598, 641165, 92904, 11319, 954, 54]

    u53 = {w: Fraction(v, 5817) for w, v in p53_raw.items()}
    opt53 = sum(u53.values(), Fraction(0))
    require(opt53 == Fraction(18155728136, 277), "opt53 != 18155728136/277")

    def inv_shorten(n_curr: int, q_curr: int, u_curr: dict[int, Fraction]) -> dict[int, Fraction]:
        lifted = {w: Fraction(n_curr + 1, n_curr + 1 - w) * val for w, val in u_curr.items()}
        lifted[n_curr + 1] = q_curr * sum(u_curr.values(), Fraction(0)) - sum(lifted.values(), Fraction(0))
        return lifted

    u54 = inv_shorten(53, 7, u53)
    u55 = inv_shorten(54, 7, u54)
    u56 = inv_shorten(55, 7, u55)

    require(u54[54] == Fraction(17283968, 21329) > 0, "u54[54] mismatch")
    require(u55[55] == Fraction(96820872837, 15512) > 0, "u55[55] mismatch")
    require(u56[56] == Fraction(-20422967058, 277) < 0, "u56[56] != -20422967058/277")

    for n_chk, u_chk, d_chk, expected_opt in (
        (53, u53, dual53, Fraction(18155728136, 277)),
        (54, u54, dual54, Fraction(127090096952, 277)),
        (55, u55, dual55, Fraction(889630678664, 277)),
    ):
        require(all(val >= 0 for val in u_chk.values()), f"Negative primal entry on n={n_chk}")
        require(sum(u_chk.values(), Fraction(0)) == expected_opt, f"Primal sum mismatch on n={n_chk}")
        for j in range(1, n_chk + 1):
            mom = sum((val * kraw_binom_z(n_chk, 7, j, w) for w, val in u_chk.items()), Fraction(0))
            require(mom >= 0, f"Negative Krawtchouk moment j={j} on n={n_chk}")
        f0 = sum(d_chk[j] * kraw_binom_z(n_chk, 7, j, 0) for j in range(len(d_chk)))
        require(Fraction(f0, d_chk[0]) == expected_opt, f"Dual ratio mismatch on n={n_chk}")
        for w in range(39, n_chk + 1):
            fw = sum(d_chk[j] * kraw_binom_z(n_chk, 7, j, w) for j in range(len(d_chk)))
            require(fw <= 0, f"Dual profile positive at allowed w={w} on n={n_chk}")

    f0_56 = sum(dual56[j] * kraw_binom_z(56, 7, j, 0) for j in range(len(dual56)))
    bound56 = Fraction(f0_56, dual56[0])
    require(bound56 == Fraction(6688465500717, 505), "dual56 ratio != 6688465500717/505")
    for w in range(39, 57):
        fw56 = sum(dual56[j] * kraw_binom_z(56, 7, j, w) for j in range(len(dual56)))
        require(fw56 <= 0, f"dual56 positive at w={w}")
    require(bound56 < 7 * Fraction(889630678664, 277), "dual56 failed to drop below 7 * opt55")

    return {
        "orthogonality_checks": orth_checks,
        "opt_53": q_str(opt53),
        "opt_54": q_str(7 * opt53),
        "opt_55": q_str(49 * opt53),
        "top_weight_54": q_str(u54[54]),
        "top_weight_55": q_str(u55[55]),
        "obstructed_top_weight_56": q_str(u56[56]),
        "cleared_277_top_weight_56": str(int(277 * u56[56])),
        "lifted_56_vector_277": {str(w): str(int(277 * val)) for w, val in sorted(u56.items())},
        "dual_56_coeffs": [str(c) for c in dual56],
        "dual_56_upper_bound": q_str(bound56),
    }


def build_realization_3_barycentric_curvature_cone() -> dict[str, object]:
    grid_records: list[dict[str, str]] = []
    for s_val in (1, 2, 3):
        for d_val in range(1, s_val + 5):
            for rho in (Fraction(1, 5), Fraction(2, 5), Fraction(4, 5), Fraction(2), Fraction(4)):
                raw_tr = 4 * (s_val + 1 - d_val) - ((s_val + 2) * rho - 4) + 2 * d_val * rho
                bary_tr = (s_val + 2 - d_val) * (4 - rho) + d_val * rho
                require(raw_tr == bary_tr, "Two-channel barycentric trace identity failed")
                if d_val <= s_val + 2:
                    require(bary_tr > 0, f"Expected > 0 below threshold d={d_val} <= {s_val + 2}")
                else:
                    rho_star = Fraction(4 * (d_val - s_val - 2), 2 * d_val - s_val - 2)
                    require(0 < rho_star < 4, "rho_star outside (0, 4)")
                    if rho < rho_star:
                        require(bary_tr < 0, "Expected near-origin reversal < 0")
                    elif rho == rho_star:
                        require(bary_tr == 0, "Expected zero at critical rho_star")
                    else:
                        require(bary_tr > 0, "Expected > 0 above rho_star")
            grid_records.append({
                "d": str(d_val),
                "s": str(s_val),
                "regime": "globally_positive" if d_val <= s_val + 2 else "near_origin_reversed",
                "rho_star": "none" if d_val <= s_val + 2 else q_str(Fraction(4 * (d_val - s_val - 2), 2 * d_val - s_val - 2)),
            })

    north_pole = [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    s4_witnesses = [
        ("near_zone_obstruction", [Fraction(4, 5), Fraction(3, 5), Fraction(0), Fraction(0), Fraction(0)], Fraction(-2)),
        ("critical_boundary_zero", [Fraction(3, 5), Fraction(4, 5), Fraction(0), Fraction(0), Fraction(0)], Fraction(0)),
        ("far_zone_positivity", [Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0)], Fraction(6)),
    ]
    s4_certs: list[dict[str, object]] = []
    for zone, pt, expected_tr in s4_witnesses:
        require(dot_q(pt, pt) == 1, f"Point {pt} not on S^4(Q)")
        rho_sq = sum(((pt[i] - north_pole[i]) ** 2 for i in range(5)), Fraction(0))
        tr_val = (1 + 2 - 4) * (4 - rho_sq) + 4 * rho_sq
        require(tr_val == expected_tr, f"S^4(Q) trace mismatch on {zone}")
        s4_certs.append({
            "zone": zone,
            "unit_point": [q_str(c) for c in pt],
            "rho_sq": q_str(rho_sq),
            "cleared_trace": q_str(tr_val),
        })

    return {
        "critical_threshold_s4_s1": "4/5",
        "dimension_exponent_grid": grid_records,
        "s4q_unit_sphere_certificates": s4_certs,
    }


def generate_certificate() -> dict[str, object]:
    payload: dict[str, object] = {
        "schema_version": "positive-kernel-obstruction-cone-v1",
        "realization_1_pair_sum_schur_cone": build_realization_1_pair_sum_schur_cone(),
        "realization_2_orthogonal_krawtchouk_cone": build_realization_2_orthogonal_krawtchouk_cone(),
        "realization_3_barycentric_curvature_cone": build_realization_3_barycentric_curvature_cone(),
        "falsifiers": [
            "Any connected finite pair-sum system containing an odd cycle whose Schur-complement operator k_1 gamma Q (k_1 Q + gamma I)^(-1) (k_1, gamma > 0) vanishes on a nonzero vector, or any balanced bipartite component failing to collapse strict positivity on 1^perp.",
            "Any nonnegative moment vector in the n = 56, q = 7, d_min = 39 Krawtchouk cone achieving total mass >= 7 * (889630678664 / 277), or an inverse-shortening lift of primal55 with nonnegative top coordinate at w = 56.",
            "Any dimension d <= s + 2 and chord-squared rho in (0, 4] where (s + 2 - d)(4 - rho) + d rho <= 0, or any d >= s + 3 failing to reverse sign across 0 < rho < 4(d - s - 2) / (2 d - s - 2).",
        ],
    }
    canon_bytes = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["payload_sha256"] = hashlib.sha256(canon_bytes).hexdigest()
    return payload


def main() -> int:
    cert = generate_certificate()
    sys.stdout.write(json.dumps(cert, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
