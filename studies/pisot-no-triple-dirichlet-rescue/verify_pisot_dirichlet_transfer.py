#!/usr/bin/env python3
"""Exact clique-permutation transfer and Dirichlet-unit window verifier.

Pure Python standard library, zero floating-point comparisons, zero bare assertions,
deterministic stdout across `-I -B`, `-I -O -B`, and `-I -B -W error`.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import sys


def check(cond, msg):
    if not cond:
        raise ValueError(f"Verification failure: {msg}")


def check_eq(lhs, rhs, msg):
    if lhs != rhs:
        raise ValueError(f"Equality failure ({msg}): lhs={lhs!r} != rhs={rhs!r}")


def vec_sub(u, v):
    return tuple(a - b for a, b in zip(u, v))


def vec_neg(u):
    return tuple(-a for a in u)


class PisotTransferClock:
    """Exact interval-certified Pisot gap and r-clique transfer engine."""

    def __init__(self, label):
        self.label = label
        if label == "plastic":
            self.deg = 3
            self.coeffs = (1, 1, 0)
            self.automaton = (
                [[(0, 0), (1, 4)]]
                + [[(0, s - 1)] for s in range(1, 5)]
            )
        elif label == "tribonacci":
            self.deg = 3
            self.coeffs = (1, 1, 1)
            self.automaton = [
                [(0, 0), (1, 1)],
                [(0, 0), (1, 2)],
                [(0, 0)],
            ]
        elif label == "tetranacci":
            self.deg = 4
            self.coeffs = (1, 1, 1, 1)
            self.automaton = [
                [(0, 0), (1, 1)],
                [(0, 0), (1, 2)],
                [(0, 0), (1, 3)],
                [(0, 0)],
            ]
        else:
            raise ValueError(f"Unknown clock {label}")

        self.period = len(self.automaton)
        self.base_scale = 10 ** 45
        lo, hi = self.base_scale, 2 * self.base_scale
        d = self.deg
        while hi - lo > 1:
            mid = (lo + hi) // 2
            rhs = sum(
                c * (mid ** i) * (self.base_scale ** (d - i))
                for i, c in enumerate(self.coeffs)
            )
            if mid ** d < rhs:
                lo = mid
            else:
                hi = mid
        self.pow_lo = [lo ** i * (self.base_scale ** (d - 1 - i)) for i in range(d)]
        self.pow_err = [
            hi ** i * (self.base_scale ** (d - 1 - i)) - self.pow_lo[i]
            for i in range(d)
        ]
        self.ordered_pairs = {}

    def step_ring(self, x, digit_diff):
        return (x[-1] + digit_diff,) + tuple(
            coord + c * x[-1] for coord, c in zip(x, self.coeffs[1:])
        )

    def raw_eval(self, x):
        return sum(a * p for a, p in zip(x, self.pow_lo))

    def contraction_cutoff(self):
        m = self.deg - 1
        unit = self.pow_lo[0]
        lo_mat = [
            [
                -self.pow_lo[j + 1] - self.pow_err[j + 1]
                + (1 if j == m - 1 else 0) * self.coeffs[1] * unit
                for j in range(m)
            ]
        ]
        hi_mat = [
            [
                -self.pow_lo[j + 1]
                + (1 if j == m - 1 else 0) * self.coeffs[1] * unit
                for j in range(m)
            ]
        ]
        for i in range(1, m):
            row = [
                ((1 if j == i - 1 else 0) + self.coeffs[i + 1] * (1 if j == m - 1 else 0)) * unit
                for j in range(m)
            ]
            lo_mat.append(row)
            hi_mat.append(row)

        cur_lo = [[(1 if i == j else 0) * unit for j in range(m)] for i in range(m)]
        cur_hi = [row[:] for row in cur_lo]
        col_acc = [0] * m
        for step_k in range(1, 120):
            col_acc = [
                acc + max(abs(u_row[0]), abs(v_row[0]))
                for acc, u_row, v_row in zip(col_acc, cur_lo, cur_hi)
            ]
            nxt_lo = [[0] * m for _ in range(m)]
            nxt_hi = [[0] * m for _ in range(m)]
            for i in range(m):
                for j in range(m):
                    prods = [
                        (
                            lo_mat[i][r] * cur_lo[r][j],
                            lo_mat[i][r] * cur_hi[r][j],
                            hi_mat[i][r] * cur_lo[r][j],
                            hi_mat[i][r] * cur_hi[r][j],
                        )
                        for r in range(m)
                    ]
                    nxt_lo[i][j] = sum(min(p) for p in prods) // unit
                    nxt_hi[i][j] = -((-sum(max(p) for p in prods)) // unit)
            cur_lo, cur_hi = nxt_lo, nxt_hi
            inf_norm = max(
                sum(max(abs(cur_lo[i][j]), abs(cur_hi[i][j])) for j in range(m))
                for i in range(m)
            )
            if inf_norm * 100 < unit:
                return step_k, max(col_acc) // (unit - inf_norm)
        raise RuntimeError(f"Contraction cutoff did not converge for {self.label}")

    def build_ordered_pairs(self):
        step_k, box_b = self.contraction_cutoff()
        unit = self.pow_lo[0]
        cand_gaps = set()
        for tail in product(range(-box_b, box_b + 1), repeat=self.deg - 1):
            if not any(tail):
                continue
            a0 = -(self.raw_eval((0,) + tail) // unit)
            g = (a0,) + tail
            margin = min(self.raw_eval(g), unit - self.raw_eval(g))
            err_bound = sum(abs(c) * e for c, e in zip(g, self.pow_err))
            check(margin > err_bound, f"Enclosure ambiguity at gap {g}")
            cand_gaps.add(g)
            cand_gaps.add(vec_neg(g))

        raw_graph = {}
        for g in sorted(cand_gaps):
            for s1, s2 in product(range(self.period), repeat=2):
                outs = []
                for (u1, n1), (u2, n2) in product(self.automaton[s1], self.automaton[s2]):
                    g_next = self.step_ring(g, u2 - u1)
                    if g_next in cand_gaps:
                        outs.append((g_next, n1, n2))
                raw_graph[(g, s1, s2)] = outs

        self.ordered_pairs = recurrent_core(raw_graph, tagged=False)
        return step_k, box_b, self.ordered_pairs

    def verify_no_mixed_endpoint(self):
        def max_next(st):
            return self.automaton[st][-1][-1]

        restricted = {
            u: [v for v in outs if v[1] == max_next(u[1])]
            for u, outs in self.ordered_pairs.items()
        }
        core_max = recurrent_core(restricted, tagged=False)
        check_eq(
            len(core_max),
            self.period * (self.period - 1),
            f"{self.label} maximal-strand recurrent size",
        )
        for u, outs in core_max.items():
            for v in outs:
                check_eq(
                    v[2],
                    max_next(u[2]),
                    f"{self.label} mixed endpoint survival",
                )

    def build_cliques(self, r):
        zero_g = (0,) * self.deg
        pos_pairs = sorted(v for v in self.ordered_pairs if self.raw_eval(v[0]) > 0)

        def grow(clique):
            if len(clique) == r:
                yield clique
                return
            top_mem = clique[0][1]
            for g, m_top, m_new in pos_pairs:
                if m_top == top_mem and all(
                    (vec_sub(g, prev_g), prev_m, m_new) in self.ordered_pairs
                    and self.raw_eval(vec_sub(g, prev_g)) > 0
                    for prev_g, prev_m in clique
                ):
                    yield from grow(clique + ((g, m_new),))

        all_cliques = sorted(
            {cl for m0 in range(self.period) for cl in grow(((zero_g, m0),))}
        )
        clique_set = set(all_cliques)
        graph_r = {}
        for cl in all_cliques:
            outs = []
            for choices in product(*(self.automaton[m] for _, m in cl)):
                stepped = [
                    (self.step_ring(g, u), nxt_m)
                    for (g, _), (u, nxt_m) in zip(cl, choices)
                ]
                perm = tuple(
                    sorted(range(r), key=lambda idx: self.raw_eval(stepped[idx][0]))
                )
                norm_cl = tuple(
                    (vec_sub(stepped[idx][0], stepped[perm[0]][0]), stepped[idx][1])
                    for idx in perm
                )
                if norm_cl in clique_set:
                    outs.append((norm_cl, perm, tuple(u for u, _ in choices)))
            graph_r[cl] = outs
        return recurrent_core(graph_r, tagged=True)


def recurrent_core(graph, tagged=False):
    def dst(edge):
        return edge[0] if tagged else edge

    cur = dict(graph)
    while True:
        non_empty = {u for u, outs in cur.items() if outs}
        targets = {dst(e) for outs in cur.values() for e in outs}
        keep = non_empty & targets
        if len(keep) == len(cur):
            break
        cur = {u: [e for e in cur[u] if dst(e) in keep] for u in sorted(keep)}

    reach = {u: set(dst(e) for e in outs) for u, outs in cur.items()}
    nodes = sorted(reach)
    for mid in nodes:
        for src in nodes:
            if mid in reach[src]:
                reach[src].update(reach[mid])
    return {
        u: [e for e in cur[u] if u in reach[dst(e)]]
        for u in nodes
        if u in reach[u]
    }


def perm_weights(perm):
    r = len(perm)
    cur = 0
    cyc_len = 0
    while True:
        cur = perm[cur]
        cyc_len += 1
        if cur == 0:
            break
    inversions = sum(perm[i] > perm[j] for i, j in combinations(range(r), 2))
    sgn = -1 if (inversions % 2 == 1) else 1
    e_wt = ((-1) ** r) * sgn
    d_wt = e_wt + (r if cyc_len == r else 0)
    u_wt = 2 * ((-1) ** r) * (1 if perm == tuple(range(r)) else 0) - e_wt
    return e_wt, d_wt, u_wt


def clique_traces(graph_r, r, endpoint_period, max_age):
    acc = [[0, 0, 0] for _ in range(max_age + 1)]
    id_perm = tuple(range(r))
    for start in sorted(graph_r):
        frontier = {(start, id_perm): 1}
        for age in range(1, max_age + 1):
            nxt_frontier = Counter()
            for (node, cur_p), cnt in frontier.items():
                for dst_node, edge_p, _ in graph_r[node]:
                    comp = tuple(cur_p[idx] for idx in edge_p)
                    nxt_frontier[(dst_node, comp)] += cnt
                    if dst_node == start:
                        wts = perm_weights(comp)
                        for k in range(3):
                            acc[age][k] += wts[k] * cnt
            frontier = nxt_frontier

    if endpoint_period > 0:
        for age in range(1, max_age + 1):
            for sub_idx in combinations(range(endpoint_period), r):
                if all(((i + age) % endpoint_period) in sub_idx for i in sub_idx):
                    induced = tuple(
                        sub_idx.index((i + age) % endpoint_period) for i in sub_idx
                    )
                    wts = perm_weights(induced)
                    for k in range(3):
                        acc[age][k] -= wts[k]
    return acc


def lucas_power_sum(max_age, poly_coeffs):
    # poly_coeffs = [1, c_1, ..., c_m] representing 1 + sum_{j>=1} c_j z^j
    # returns [0, L_1, ..., L_{max_age}] where L_n = [z^n](-z F'(z) / F(z))
    terms = {j: -c for j, c in enumerate(poly_coeffs) if j > 0 and c != 0}
    seq = [0] * (max_age + 1)
    for n in range(1, max_age + 1):
        seq[n] = n * terms.get(n, 0) + sum(
            coeff * seq[n - j] for j, coeff in terms.items() if n > j
        )
    return seq


def poly_mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def verify_plastic_telescopic_and_exponent():
    # 1. Algebraic 9-step telescopic identity in Z[beta]/(beta^3 - beta - 1)
    def zp_add(u, v):
        return (u[0] + v[0], u[1] + v[1], u[2] + v[2])

    def zp_mul(u, v):
        return (
            u[0] * v[0] + u[1] * v[2] + u[2] * v[1],
            u[0] * v[1] + u[1] * v[0] + u[1] * v[2] + u[2] * v[1] + u[2] * v[2],
            u[0] * v[2] + u[2] * v[0] + u[1] * v[1] + u[2] * v[2],
        )

    weights_u = [
        (1, 0, 0), (0, -1, 0), (1, 0, 0), (1, -1, 0), (1, -1, 0),
        (2, -1, 0), (2, -2, 0), (3, -2, 0), (4, -3, 0),
    ]
    coeffs_b = {idx: (0, 0, 0) for idx in range(-1, 10)}
    coeffs_b[0] = zp_add(coeffs_b[0], (5, -4, 0))
    coeffs_b[-1] = zp_add(coeffs_b[-1], (7, 0, -4))
    for j, uj in enumerate(weights_u):
        k = 8 - j
        coeffs_b[k + 1] = zp_add(coeffs_b[k + 1], zp_mul(uj, (1, 0, 0)))
        coeffs_b[k] = zp_add(coeffs_b[k], zp_mul(uj, (0, 1, 0)))
        coeffs_b[k - 1] = zp_add(coeffs_b[k - 1], zp_mul(uj, (-1, 0, 1)))
    for idx in range(-1, 9):
        check_eq(coeffs_b[idx], (0, 0, 0), f"Telescopic cancellation at b_{idx}")
    check_eq(coeffs_b[9], (1, 0, 0), "Telescopic leading coefficient b_9")

    # 2. Signed polynomial factorization & exponent collapse 0.550..0.551 -> 1/2
    f_signed = [1, 0, 0, 0, 1, -1]
    check_eq(
        poly_mul([1, -1, 1], [1, 1, 0, -1]),
        f_signed,
        "Signed denominator factorization (1-z+z^2)(1+z-z^3) = 1+z^4-z^5",
    )
    l_signed = lucas_power_sum(52, f_signed)
    l_cyc6 = lucas_power_sum(52, [1, -1, 1])
    l_recip = lucas_power_sum(52, [1, 1, 0, -1])
    for n in range(1, 53):
        check_eq(l_signed[n], l_cyc6[n] + l_recip[n], f"Signed Lucas split at n={n}")
        check(abs(l_cyc6[n]) <= 2, f"Cyclotomic L_n bound at n={n}")
    check_eq(l_cyc6[29], 1, "Age-29 cyclotomic term")
    check_eq(l_recip[29], -1, "Age-29 reciprocal Plastic term")
    check_eq(l_signed[29], 0, "Age-29 exact signed cancellation E_29 = 0")

    # Rational root brackets for Plastic beta and unsigned dominant root rho (X^5 - X - 1 = 0)
    b_lo, b_hi = Fraction(1324717, 10 ** 6), Fraction(1324718, 10 ** 6)
    check(b_lo ** 3 < b_lo + 1 and b_hi ** 3 > b_hi + 1, "Plastic beta rational bracket")
    r_lo, r_hi = Fraction(11673, 10 ** 4), Fraction(11674, 10 ** 4)
    check(r_lo ** 5 < r_lo + 1 and r_hi ** 5 > r_hi + 1, "Unsigned rho rational bracket")
    check(r_lo ** 2 > b_hi, "rho > beta^(1/2) strict separation")
    check(r_lo ** 20 > b_hi ** 11, "a_beta > 11/20 = 0.550")
    check(r_hi ** 1000 < b_lo ** 551, "a_beta < 551/1000 = 0.551")


def verify_three_clocks():
    expected_clique_shapes = {
        "plastic": [(2, 13, 14), (3, 10, 10), (4, 5, 5), (5, 1, 1), (6, 0, 0)],
        "tribonacci": [(2, 7, 9), (3, 2, 2), (4, 0, 0)],
        "tetranacci": [
            (2, 26, 38), (3, 30, 34), (4, 17, 17),
            (5, 6, 6), (6, 1, 1), (7, 0, 0),
        ],
    }
    expected_cw = {
        "plastic": Fraction(279, 235),
        "tribonacci": Fraction(861505, 615769),
        "tetranacci": Fraction(1723383959, 1056328023),
    }
    max_ages = {"plastic": 52, "tribonacci": 40, "tetranacci": 40}

    for name in ("plastic", "tribonacci", "tetranacci"):
        clk = PisotTransferClock(name)
        step_k, box_b, ord_pairs = clk.build_ordered_pairs()
        clk.verify_no_mixed_endpoint()
        max_age = max_ages[name]
        totals = [[0, 0, 0] for _ in range(max_age + 1)]
        shapes_seen = []
        cliques_by_r = {}

        for r, exp_v, exp_e in expected_clique_shapes[name]:
            gr = clk.build_cliques(r)
            cliques_by_r[r] = gr
            v_cnt = len(gr)
            e_cnt = sum(len(outs) for outs in gr.values())
            check_eq((v_cnt, e_cnt), (exp_v, exp_e), f"{name} r={r} clique graph size")
            shapes_seen.append((r, v_cnt, e_cnt))

            if r == 2:
                vec = {u: 1 for u in gr}
                for _ in range(45):
                    vec = {u: sum(vec[v] for v, _, _ in outs) for u, outs in gr.items()}
                nxt_vec = {u: sum(vec[v] for v, _, _ in outs) for u, outs in gr.items()}
                cw_ratio = max(Fraction(nxt_vec[u], vec[u]) for u in gr)
                check_eq(cw_ratio, expected_cw[name], f"{name} Collatz-Wielandt ratio")
                beta_lo = Fraction(clk.pow_lo[1], clk.pow_lo[0])
                check(
                    cw_ratio ** clk.deg < beta_lo ** (clk.deg - 1),
                    f"{name} scalar bound rho^d < beta^(d-1)",
                )

            if v_cnt > 0:
                part = clique_traces(gr, r, clk.period, max_age)
                for age in range(1, max_age + 1):
                    for k in range(3):
                        totals[age][k] += part[age][k]

        if name == "plastic":
            # Verify all 10 recurrent 3-cliques emit exclusively maximal-endpoint digits
            for cl, outs in cliques_by_r[3].items():
                check_eq(len(outs), 1, "Plastic 3-clique deterministic out-degree")
                _, _, digs = outs[0]
                exp_digs = tuple(1 if m == 0 else 0 for _, m in cl)
                check_eq(digs, exp_digs, "Plastic 3-clique forced onto (10000)^inf")

            lu = lucas_power_sum(max_age, [1, 0, 0, 0, -1, -1])
            le = lucas_power_sum(max_age, [1, 0, 0, 0, 1, -1])
            for n in range(1, max_age + 1):
                e_val, d_val, u_val = totals[n]
                sub5 = 5 if (n % 5 == 0) else 0
                check_eq(u_val, d_val, f"Plastic U_n == D_n at n={n}")
                check_eq(u_val, lu[n] - sub5, f"Plastic closed-form U_n at n={n}")
                check_eq(e_val, le[n] - sub5, f"Plastic closed-form E_n at n={n}")
            check_eq(
                [totals[n][2] for n in range(29, 36)],
                [58, 90, 155, 164, 132, 153, 245],
                "Plastic U_{29..35} anchor values",
            )
            check_eq((totals[29][0], totals[29][2]), (0, 58), "Plastic age-29 (E, U)")
            check_eq((totals[52][0], totals[52][2]), (1361, 2929), "Plastic age-52 (E, U)")

        elif name == "tribonacci":
            ld = lucas_power_sum(max_age, [1, 0, 0, -2, -1])
            le = lucas_power_sum(max_age, [1, 0, 0, -2, 1])
            for n in range(1, max_age + 1):
                e_val, d_val, u_val = totals[n]
                d_pred = ld[n] + 2 - (6 if (n % 3 == 0) else 0)
                u_pred = d_pred - (1 if (n % 3 != 0) else 0)
                e_pred = le[n] - 1 - (3 if (n % 3 == 0) else 0)
                check_eq(d_val, d_pred, f"Tribonacci D_n at n={n}")
                check_eq(u_val, u_pred, f"Tribonacci U_n at n={n}")
                check_eq(e_val, e_pred, f"Tribonacci E_n at n={n}")

        elif name == "tetranacci":
            g2 = cliques_by_r[2]
            raw_pair_tr = [row[1] for row in clique_traces(g2, 2, 0, len(g2))]
            det_poly = [1]
            for i in range(1, len(g2) + 1):
                num = -sum(det_poly[i - j] * raw_pair_tr[j] for j in range(1, i + 1))
                check_eq(num % i, 0, f"Newton-Girard integrality at i={i}")
                det_poly.append(num // i)
            target_f = [1, -1, -3, 3, -2, 0, 14, -8, -12, 6, 3, -1, -1, 1]
            check_eq(
                det_poly,
                target_f + [0] * (len(det_poly) - len(target_f)),
                "Tetranacci 26-node pair-transfer det(I - zA)",
            )

            poly_b = [1, 0, 0, 0, -2, -1]
            poly_c = [1, 0, 0, 0, -4, 1, 0, 0, 4, -2, 1]
            lf = lucas_power_sum(max_age, target_f)
            lb = lucas_power_sum(max_age, poly_b)
            lc = lucas_power_sum(max_age, poly_c)
            for n in range(1, max_age + 1):
                _, d_val, u_val = totals[n]
                check_eq((lb[n] - 2 * lc[n]) % 3, 0, f"Tetranacci mod-3 integrality n={n}")
                d_pred = (
                    lf[n] + 2 * (lb[n] - lc[n]) + 7
                    - (6 if n % 2 == 0 else 0)
                    - (4 if n % 4 == 0 else 0)
                )
                u_pred = (
                    lf[n] + 2 * ((lb[n] - 2 * lc[n]) // 3) + 1
                    - (6 if n % 2 == 0 else 0)
                    + (2 if n % 4 == 0 else 0)
                )
                check_eq(d_val, d_pred, f"Tetranacci D_n at n={n}")
                check_eq(u_val, u_pred, f"Tetranacci U_n at n={n}")
            check_eq((totals[1][1], totals[1][2]), (8, 2), "Tetranacci age-1 D=8 vs U=2")
            check_eq((totals[4][0], totals[4][2]), (8, 8), "Tetranacci age-4 E=U=8")

        print(
            f"CLOCK {name}: cutoff=({step_k},{box_b}) ordered_pairs={len(ord_pairs)} "
            f"cliques={shapes_seen} cw={expected_cw[name]} max_age_verified={max_age}"
        )


def verify_dirichlet_unit_rescue():
    # Exact ring Z[beta]/(beta^4 - beta^3 - 1) unit inverse and norm certification
    def zq_mul(x, y):
        acc = [0] * 7
        for i in range(4):
            for j in range(4):
                acc[i + j] += x[i] * y[j]
        for deg in (6, 5, 4):
            c = acc[deg]
            acc[deg] = 0
            acc[deg - 1] += c
            acc[deg - 4] += c
        return tuple(acc[:4])

    beta_el = (0, 1, 0, 0)
    beta_inv = (0, 0, -1, 1)
    eta_el = (1, 1, 0, 0)
    eta_inv = (2, -2, 2, -1)
    check_eq(zq_mul(beta_el, beta_inv), (1, 0, 0, 0), "beta * (beta^3 - beta^2) == 1")
    check_eq(
        zq_mul(eta_el, eta_inv),
        (1, 0, 0, 0),
        "(beta + 1) * (2 - 2*beta + 2*beta^2 - beta^3) == 1",
    )

    # Exact Fraction brackets for beta > 1 and s = -t in (0, 1) on X^4 - X^3 - 1 = 0
    denom = 10 ** 6
    b_lo, b_hi = Fraction(1380277, denom), Fraction(1380278, denom)
    s_lo, s_hi = Fraction(819172, denom), Fraction(819173, denom)
    check(b_lo ** 4 - b_lo ** 3 - 1 < 0 < b_hi ** 4 - b_hi ** 3 - 1, "Quartic beta bracket")
    check(s_lo ** 4 + s_lo ** 3 - 1 < 0 < s_hi ** 4 + s_hi ** 3 - 1, "Quartic -t bracket")

    # 1) Opposite sign pattern on contracting places (t, alpha):
    # |t| = s < 1, |alpha|^2 = 1/(beta*s) < 1 (since beta*s > 1);
    # |t+1| = 1-s < 1, |alpha+1|^2 = 1/((beta+1)*(1-s)) > 1 (since (beta+1)*(1-s) < 1).
    check(b_lo * s_lo > 1, "|alpha|^2 = 1/(beta*|t|) < 1")
    check((b_hi + 1) * (1 - s_lo) < 1, "|alpha+1|^2 = 1/((beta+1)*(1+t)) > 1")

    # 2) Isotropic single-power failure: beta * |t|^3 < 1 => beta * |alpha|^3 > 1!
    check(b_hi * (s_hi ** 3) < 1, "Quartic isotropic barrier beta*|t|^3 < 1")
    q = 10 ** 6
    # Single-power k=86 (2h) and k=129 (3h) both leave (q*|alpha|^k)^2 >> 1:
    iso86_sq_lo = Fraction(q ** 2, 1) / ((b_hi * s_hi) ** 86)
    iso129_sq_lo = Fraction(q ** 2, 1) / ((b_hi * s_hi) ** 129)
    check(iso86_sq_lo > 5084 ** 2, "Single-power k=86 complex leakage > 5084")
    check(iso129_sq_lo > 362 ** 2, "Single-power k=129 complex leakage > 362")

    # 3) Explicit Dirichlet unit witness u = beta^156 * (beta + 1)^(-10) at q = 10^6:
    ut_lo = Fraction(q, 1) * (s_lo ** 156) / ((1 - s_lo) ** 10)
    ut_hi = Fraction(q, 1) * (s_hi ** 156) / ((1 - s_hi) ** 10)
    ua2_lo = (
        Fraction(q ** 2, 1) * ((b_lo + 1) ** 10) * ((1 - s_hi) ** 10)
        / ((b_hi ** 156) * (s_hi ** 156))
    )
    ua2_hi = (
        Fraction(q ** 2, 1) * ((b_hi + 1) ** 10) * ((1 - s_lo) ** 10)
        / ((b_lo ** 156) * (s_lo ** 156))
    )
    ub_lo = Fraction(1, q ** 3) * (b_lo ** 156) / ((b_hi + 1) ** 10)
    ub_hi = Fraction(1, q ** 3) * (b_hi ** 156) / ((b_lo + 1) ** 10)

    check(
        Fraction(8200, 10000) < ut_lo and ut_hi < Fraction(8203, 10000),
        "Dirichlet witness q*|u(t)| in (0.8200, 0.8203)",
    )
    check(
        Fraction(10411, 10000) < ua2_lo and ua2_hi < Fraction(10416, 10000),
        "Dirichlet witness (q*|u(alpha)|)^2 in (1.0411, 1.0416)",
    )
    check(
        Fraction(11707, 10000) < ub_lo and ub_hi < Fraction(11709, 10000),
        "Dirichlet witness q*u(beta)/q^4 in (1.1707, 1.1709)",
    )

    # Also check Tetranacci isotropic barrier beta_T4 * (-t_T4)^3 < 1 and eta = beta_T4 + 1 rescue
    tb_lo, tb_hi = Fraction(1927561, denom), Fraction(1927563, denom)
    ts_lo, ts_hi = Fraction(774804, denom), Fraction(774805, denom)
    check(
        tb_lo ** 4 - tb_lo ** 3 - tb_lo ** 2 - tb_lo - 1 < 0
        < tb_hi ** 4 - tb_hi ** 3 - tb_hi ** 2 - tb_hi - 1,
        "Tetranacci beta bracket",
    )
    check(
        ts_lo ** 4 + ts_lo ** 3 - ts_lo ** 2 + ts_lo - 1 < 0
        < ts_hi ** 4 + ts_hi ** 3 - ts_hi ** 2 + ts_hi - 1,
        "Tetranacci -t bracket",
    )
    check(tb_hi * (ts_hi ** 3) < 1, "Tetranacci isotropic barrier beta*|t|^3 < 1")
    check((tb_hi + 1) * (1 - ts_lo) < 1, "Tetranacci |alpha+1|^2 > 1")

    print(
        "DIRICHLET_RESCUE X^4-X^3-1: |N(beta+1)|=1 witness=(156,-10) q=10^6 "
        "q|u(t)| in (0.8200,0.8203) (q|u(alpha)|)^2 in (1.0411,1.0416) "
        "q*u(beta)/q^4 in (1.1707,1.1709)"
    )


def main():
    verify_plastic_telescopic_and_exponent()
    verify_three_clocks()
    verify_dirichlet_unit_rescue()
    print("PASS verify_pisot_dirichlet_transfer")


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        sys.exit(1)
