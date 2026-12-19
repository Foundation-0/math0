#!/usr/bin/env python3
"""
Zero-Shared-Code Pure-Z/Q Verifier & Lean 4.36.0 Auditor for Petersen Snark,
Blanusa Snark, Aquarius/Unit-Dials CRT, Winding Mirrors, Had.16.3, & Roller Coaster.

Covers:
  1. Petersen graph P_10 = KG(5,2): Whitney rank-nullity chromatic polynomial P(P_10, t),
     120 | P(P_10, t) for all t in Z, deterministic prime factorization of
     n = 7349018265530947712856, monic Rational Root Theorem exclusion, 6-PM primal vs
     exhaustive matching dual (chi'_f = 3), 3-coloring impossibility (chi' = 4,
     4/3 odd-cycle LP integrality gap), plus Blanuša 1st snark (18v, 27e), graph-checked
     1-cochain cycle potential peeling invariance, and Edmonds C_5 odd-set blossom cut;
  2. Aquarius: Z/12Z ~= Z/3Z x Z/4Z ring isomorphism, Mordell identity, tritUnify &
     reversible 3-trit lift, conductance junction NAND/NOR, coboundary telescope, and
     unit-dials / Sunzi (105) / Qin Jiushao (20, 12) CRT;
  3. Winding geometry: W10 degree-3 monopole parity (+/-1, +/-3, 1:3:3:1), global charge
     sum 0, W8 D_12 (24 distinct maps), and W9 p=97 sign-mirror orbits;
  4. Sloane Had.16.3 (-3/7) vs Sylvester H_16 (-1/3) primal/dual LP minimax
     certificates + PR #27 Roller Coaster n=17 witness (t = 798,783, even mirror sums 26 at j=4,6);
  5. Pure-Init Lean 4.36.0 static + live kernel / #print axioms verification (0 axioms),
     Lean-Python constant cross-binding, REPORT.md parity, and negative controls.

Strict invariants: pure Python 3 stdlib, zero IEEE-754 floats, zero ast.Div / ast.Pow /
ast.Assert on trust paths, zero unseeded RNG, zero host-path leaks.
"""
from __future__ import annotations

import argparse
import ast
from collections.abc import Callable, Sequence
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from typing import Any


STUDY_DIR = Path(__file__).resolve().parent
TARGET_N = 7349018265530947712856

EXPECTED_THEOREM_NAMES: tuple[str, ...] = (
    "p10_kg52_edges_and_regular",
    "p10_girth_five",
    "dcPolyOpt_sound",
    "p10_colorings_exact",
    "p10_chrom_poly_algebraic_match",
    "p10_chrom_eval_witnesses",
    "p10_chrom_div_120",
    "p10_target_n_mod120_and_impossible",
    "p10_six_perfect_matchings_valid_and_cover_twice",
    "p10_matching_size_le_five",
    "p10_no_three_edge_coloring",
    "p10_cochain_peeling_cycle_invariant",
    "p10_four_coloring_valid_and_gap",
    "aquarius_crt_bijection_12",
    "aquarius_crt_ring_hom_12",
    "aquarius_psi12_ring_hom",
    "aquarius_unify_and_reversible_lift",
    "aquarius_junction_nand_nor",
    "aquarius_coboundary_telescope",
    "unit_dials_sunzi_105_and_qin_20",
    "w10_charge_parity_identity",
    "w10_odd_degree_never_neutral",
    "w10_global_charge_conservation",
    "w10_degree3_monopole_spectrum",
    "w8_dihedral_d12_relations",
    "w9_sign_mirror_p97_counts",
    "had16_3_and_sylvester_orthogonal",
    "had16_3_s0_primal_minus_3_7",
    "had16_3_s0_dual_certificate_exact",
    "had16_3_s0_dual_simplex_lower_bound",
    "sylvester_s0_dual_certificate_exact",
    "sylvester_s0_dual_simplex_lower_bound",
    "had16_3_beats_sylvester_t6",
    "tFast_eq_sumAltRunsGe3",
    "kenwu_pr27_roller_coaster_n17_witness",
)
EXPECTED_LEAN_THEOREMS = len(EXPECTED_THEOREM_NAMES)
EXPECTED_NEGATIVE_CONTROLS = 35
CERT_FILE_NAME = "petersen_dials_certificate.json"
REPORT_FILE_NAME = "REPORT.md"

# Exact 15 edges of Petersen graph P_10 ordered with vertex 0's edges at indices 0, 1, 2
P10_EDGES: tuple[tuple[int, int], ...] = (
    (0, 7), (0, 8), (0, 9),
    (1, 5), (1, 6), (1, 9),
    (2, 4), (2, 6), (2, 8),
    (3, 4), (3, 5), (3, 7),
    (4, 9), (5, 8), (6, 7),
)

P10_WITNESS_4: tuple[int, ...] = (0, 1, 2, 0, 1, 3, 0, 2, 3, 2, 3, 1, 1, 2, 3)

# Sloane Had.16.3 rows (+1 / -1 strings)
HAD_16_3_STRINGS: tuple[str, ...] = (
    "++++++++++++++++",
    "+-+-+-+-+-+-+-+-",
    "++--++--++--++--",
    "+--++--++--++--+",
    "++++----++++----",
    "+-+--+-++-+--+-+",
    "++----++++----++",
    "+--+-++-+--+-++-",
    "++++++++--------",
    "+++-+------+-+++",
    "++-+---+--+-+++-",
    "++---++---+++--+",
    "+-++-+---+--+-++",
    "+-+---++-+-+++--",
    "+--++-+--++--+-+",
    "+---++-+-+++--+-",
)

ROLLER_COASTER_N17_WITNESS: tuple[int, ...] = (
    8, 14, 3, 15, 6, 10, 2, 17, 7, 12, 1, 16, 5, 11, 4, 13, 9
)


class ExactVerificationError(ValueError):
    """Fail-closed typed verification error for exact math & Lean audit."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        super().__init__(f"{code}: {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise ExactVerificationError(code, message)


def is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def to_fraction(val: int | Fraction) -> Fraction:
    """Convert strict int or Fraction to Fraction using 2-arg Fraction(val, 1)."""
    if isinstance(val, Fraction):
        return val
    require_ok(is_strict_int(val), "BAD_FRACTION_ARG", "Expected strict int or Fraction")
    return Fraction(val, 1)


def int_pow(base: int, exp: int) -> int:
    """Exact integer exponentiation without Python `**` (ast.Pow)."""
    require_ok(is_strict_int(base) and is_strict_int(exp) and exp >= 0, "BAD_INT_POW", "Expected non-negative strict ints")
    res = 1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res *= b
        e >>= 1
        if e > 0:
            b *= b
    return res


def _reject_json_float(token: str) -> Any:
    raise ExactVerificationError("JSON_FLOAT_FORBIDDEN", f"Disallowed JSON float/constant token: {token}")


def _reject_dup_keys_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for key, val in pairs:
        require_ok(key not in obj, "JSON_DUP_KEY", f"Duplicate JSON key: {key!r}")
        obj[key] = val
    return obj


def loads_strict_json(raw: str) -> Any:
    return json.loads(
        raw,
        parse_float=_reject_json_float,
        parse_constant=_reject_json_float,
        object_pairs_hook=_reject_dup_keys_hook,
    )


def strict_json_equal(a: Any, b: Any) -> bool:
    """Type-strict deep equality rejecting bool/int coercion (True == 1)."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if a.keys() != b.keys():
            return False
        return all(strict_json_equal(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(strict_json_equal(x, y) for x, y in zip(a, b))
    return a == b


def q_div(num: int | Fraction, den: int | Fraction) -> Fraction:
    """Exact rational division without using Python's ast.Div `/` operator."""
    fn = to_fraction(num)
    fd = to_fraction(den)
    require_ok(fd != Fraction(0, 1), "ZERO_DIVISION", "Division by zero in exact rational arithmetic")
    inv_d = Fraction(fd.denominator, fd.numerator)
    return fn * inv_d


def poly_mul_z(a: list[int], b: list[int]) -> list[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    return res


def poly_eval_q(coeffs: list[int], x: Fraction | int) -> Fraction:
    acc = Fraction(0, 1)
    xq = to_fraction(x)
    for c in reversed(coeffs):
        acc = acc * xq + Fraction(c, 1)
    return acc


def build_kg52() -> tuple[list[tuple[int, int]], list[tuple[int, int]], list[list[int]]]:
    """Construct Kneser KG(5, 2) = P_10 independently via 2-element subsets."""
    verts = [(a, b) for a in range(5) for b in range(a + 1, 5)]
    edges: list[tuple[int, int]] = []
    adj: list[list[int]] = [[] for _ in range(10)]
    for u in range(10):
        for v in range(u + 1, 10):
            if set(verts[u]).isdisjoint(set(verts[v])):
                edges.append((u, v))
                adj[u].append(v)
                adj[v].append(u)
    return verts, edges, adj


def compute_chromatic_poly_whitney(n_verts: int, edges: list[tuple[int, int]]) -> list[int]:
    """Independent Whitney rank-nullity sum: P(G, t) = sum_{S <= E} (-1)^|S| t^{c(V, S)}."""
    coeffs = [0] * (n_verts + 1)
    m = len(edges)
    for mask in range(1 << m):
        parent = list(range(n_verts))
        comps = n_verts
        e_count = 0
        rem = mask
        while rem:
            lsb = rem & -rem
            idx = lsb.bit_length() - 1
            rem ^= lsb
            e_count += 1
            u, v = edges[idx]
            while parent[u] != u:
                parent[u] = parent[parent[u]]
                u = parent[u]
            while parent[v] != v:
                parent[v] = parent[parent[v]]
                v = parent[v]
            if u != v:
                parent[v] = u
                comps -= 1
        coeffs[comps] += -1 if (e_count & 1) else 1
    return coeffs


def check_graph_girth5(n_verts: int, adj: list[list[int]]) -> dict[str, Any]:
    require_ok(len(adj) == n_verts, "ADJ_LEN", f"Expected {n_verts} adjacency lists, got {len(adj)}")
    adj_sets = [set(nbrs) for nbrs in adj]
    for u, nbrs in enumerate(adj):
        require_ok(len(nbrs) == len(set(nbrs)), "GRAPH_DUP_EDGE", f"Duplicate neighbor at vertex {u}")
        for v in nbrs:
            require_ok(is_strict_int(v) and 0 <= v < n_verts, "GRAPH_OOB_VERT", f"Neighbor {v} out of range")
            require_ok(v != u, "GRAPH_SELF_LOOP", f"Self-loop at vertex {u}")
            require_ok(u in adj_sets[v], "GRAPH_ASYMMETRIC", f"Asymmetric edge ({u}, {v})")
    degs = sorted(set(len(nbrs) for nbrs in adj))
    require_ok(degs == [3], "GRAPH_NOT_CUBIC", f"Expected 3-regular graph, got degrees {degs}")
    has_tri = any(
        w in adj_sets[u]
        for u in range(n_verts)
        for v in adj[u]
        for w in adj[v]
        if w != u
    )
    has_c4 = any(
        x in adj_sets[u]
        for u in range(n_verts)
        for v in adj[u]
        for w in adj[v]
        if w != u
        for x in adj[w]
        if x != v and x != u
    )
    five_cycle: list[int] | None = None
    for a in range(n_verts):
        for b in adj[a]:
            for c in adj[b]:
                if c == a:
                    continue
                for d in adj[c]:
                    if d in (a, b):
                        continue
                    for e in adj[d]:
                        if e not in (a, b, c) and a in adj_sets[e]:
                            five_cycle = [a, b, c, d, e]
                            break
                    if five_cycle is not None:
                        break
                if five_cycle is not None:
                    break
            if five_cycle is not None:
                break
        if five_cycle is not None:
            break
    require_ok(not has_tri and not has_c4 and five_cycle is not None, "GIRTH_NOT_5", "Graph does not have girth 5")
    return {"degrees": degs, "triangle_free": True, "c4_free": True, "girth": 5, "five_cycle_witness": five_cycle}


def is_prime_deterministic(p: int) -> bool:
    if not is_strict_int(p) or p < 2:
        return False
    d = 2
    while d * d <= p:
        if p % d == 0:
            return False
        d += 1 if d == 2 else 2
    return True


def verify_prime_factorization(num: int, factors: list[tuple[int, int]]) -> None:
    require_ok(is_strict_int(num) and num >= 2 and len(factors) >= 1, "BAD_FACTOR_LIST", "Invalid factorization input")
    prod = 1
    seen: set[int] = set()
    for p, exp in factors:
        require_ok(is_strict_int(p) and is_strict_int(exp) and exp >= 1, "BAD_EXP", "Exponent must be strict int >= 1")
        require_ok(p not in seen, "DUP_PRIME_FACTOR", f"Duplicate factor {p}")
        seen.add(p)
        require_ok(is_prime_deterministic(p), "NONPRIME_FACTOR", f"Factor {p} is not prime")
        prod *= int_pow(p, exp)
    require_ok(prod == num, "FACTOR_PROD_MISMATCH", f"Factor product {prod} != {num}")


def deterministic_prime_factorization(num: int) -> list[tuple[int, int]]:
    """Deterministic trial division factorization with unconditional primality of every factor."""
    require_ok(is_strict_int(num) and num >= 2, "BAD_INT_FACTOR", "Expected num >= 2")
    rem = num
    factors: list[tuple[int, int]] = []
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            exp = 0
            while rem % d == 0:
                rem //= d
                exp += 1
            factors.append((d, exp))
        d += 1 if d == 2 else 2
    if rem > 1:
        factors.append((rem, 1))
    verify_prime_factorization(num, factors)
    return factors


def verify_edge_coloring_valid(
    n_verts: int,
    edges: Sequence[tuple[int, int]],
    coloring: Sequence[int],
    num_colors: int,
) -> None:
    require_ok(len(coloring) == len(edges), "EDGE_COL_LEN", "Coloring length mismatch")
    used = [set() for _ in range(n_verts)]
    for idx, (u, v) in enumerate(edges):
        col = coloring[idx]
        require_ok(
            is_strict_int(col) and 0 <= col < num_colors,
            "EDGE_COL_RANGE",
            f"Color {col!r} out of range [0, {num_colors})",
        )
        require_ok(col not in used[u] and col not in used[v], "EDGE_COL_CONFLICT", f"Color {col} conflicts at edge {idx} ({u},{v})")
        used[u].add(col)
        used[v].add(col)


def count_proper_3_edge_colorings(n_verts: int, edges: Sequence[tuple[int, int]]) -> tuple[int, int]:
    """Exhaustive S_3-canonical backtracking proving chi'(G) >= 4.

    Fixes the 3 distinct colors on vertex 0's incident edges (breaking S_3 color
    symmetry so the total coloring count is 6 * sols; sols == 0 iff no 3-coloring
    exists).
    """
    adj_e: list[list[int]] = [[] for _ in range(n_verts)]
    for idx, (u, v) in enumerate(edges):
        adj_e[u].append(idx)
        adj_e[v].append(idx)
    require_ok(len(adj_e[0]) == 3, "V0_NOT_CUBIC", "Expected vertex 0 degree 3")
    col = [-1] * len(edges)
    used = [set() for _ in range(n_verts)]
    for c, e_idx in enumerate(adj_e[0]):
        col[e_idx] = c
        u, v = edges[e_idx]
        used[u].add(c)
        used[v].add(c)
    rem = [i for i in range(len(edges)) if col[i] == -1]
    nodes = 0
    sols = 0

    def dfs(pos: int) -> None:
        nonlocal nodes, sols
        nodes += 1
        if pos == len(rem):
            sols += 1
            return
        e_idx = rem[pos]
        u, v = edges[e_idx]
        for c in range(3):
            if c not in used[u] and c not in used[v]:
                col[e_idx] = c
                used[u].add(c)
                used[v].add(c)
                dfs(pos + 1)
                used[u].remove(c)
                used[v].remove(c)
                col[e_idx] = -1

    dfs(0)
    return sols, nodes


def verify_fractional_cover_and_dual(
    n_verts: int,
    edges: list[tuple[int, int]],
    primal_matchings: list[list[int]],
    primal_weights: list[Fraction],
    dual_weights: list[Fraction],
) -> tuple[Fraction, Fraction]:
    """Verify exact primal matching cover >= 1 per edge and dual <= 1 per matching."""
    require_ok(len(primal_matchings) == len(primal_weights), "PRIMAL_LEN", "Primal weights length mismatch")
    for w in primal_weights:
        require_ok(w >= Fraction(0, 1), "PRIMAL_NEG", "Negative primal weight")
    for y in dual_weights:
        require_ok(y >= Fraction(0, 1), "DUAL_NEG", "Negative dual weight")
    require_ok(len(dual_weights) == len(edges), "DUAL_LEN", "Dual weights length mismatch")

    cov = [Fraction(0, 1)] * len(edges)
    for m_edges, w in zip(primal_matchings, primal_weights):
        seen_v = set()
        for e_idx in m_edges:
            require_ok(0 <= e_idx < len(edges), "MATCHING_EDGE_OOB", f"Edge {e_idx} out of range")
            u, v = edges[e_idx]
            require_ok(u not in seen_v and v not in seen_v, "NOT_A_MATCHING", f"Matching shares vertex at edge {e_idx}")
            seen_v.add(u)
            seen_v.add(v)
            cov[e_idx] += w
    for idx, cval in enumerate(cov):
        require_ok(cval >= Fraction(1, 1), "PRIMAL_UNCOVERED_EDGE", f"Edge {idx} covered by {cval} < 1")

    if len(edges) <= 15:
        for mask in range(1, 1 << len(edges)):
            used_v = 0
            ok = True
            d_sum = Fraction(0, 1)
            rem = mask
            while rem:
                lsb = rem & -rem
                idx = lsb.bit_length() - 1
                rem ^= lsb
                u, v = edges[idx]
                bit = (1 << u) | (1 << v)
                if used_v & bit:
                    ok = False
                    break
                used_v |= bit
                d_sum += dual_weights[idx]
            if ok:
                require_ok(d_sum <= Fraction(1, 1), "DUAL_INFEASIBLE_MATCHING", f"Dual weight {d_sum} > 1 on matching mask {mask}")
    else:
        star_support = [i for i, y in enumerate(dual_weights) if y > Fraction(0, 1)]
        common_verts = set(edges[star_support[0]]) if star_support else set()
        for i in star_support[1:]:
            common_verts &= set(edges[i])
        if len(common_verts) > 0:
            for i in star_support:
                require_ok(dual_weights[i] <= Fraction(1, 1), "STAR_DUAL_GT1", f"Star dual edge weight {dual_weights[i]} > 1")
        else:
            max_y = max(dual_weights)
            require_ok(max_y * Fraction(n_verts // 2, 1) <= Fraction(1, 1), "GLOBAL_DUAL_INFEASIBLE", "Max matching bound violated")

    primal_obj = sum(primal_weights, Fraction(0, 1))
    dual_obj = sum(dual_weights, Fraction(0, 1))
    require_ok(primal_obj == dual_obj, "DUALITY_GAP_NONZERO", f"Primal {primal_obj} != Dual {dual_obj}")
    return primal_obj, dual_obj


def verify_cochain_peeling_invariant(
    n_verts: int,
    adj: list[list[int]],
    cycle: list[int],
    h_pot: list[Fraction],
    edge_unit_cost: Fraction = Fraction(1, 1),
) -> Fraction:
    """Graph-verified 1-cochain vertex-potential peeling around an actual graph cycle."""
    require_ok(len(h_pot) == n_verts, "COCHAIN_POT_LEN", "Potential length != n_verts")
    require_ok(len(cycle) >= 3 and len(set(cycle)) == len(cycle), "COCHAIN_NOT_GRAPH_CYCLE", "Cycle vertices must be distinct")
    adj_sets = [set(nbrs) for nbrs in adj]
    total = Fraction(0, 1)
    k = len(cycle)
    for i in range(k):
        u, v = cycle[i], cycle[(i + 1) % k]
        require_ok(
            0 <= u < n_verts and 0 <= v < n_verts and v in adj_sets[u],
            "COCHAIN_NOT_GRAPH_CYCLE",
            f"Cycle step ({u}, {v}) is not an edge in graph",
        )
        total += edge_unit_cost - (h_pot[u] - h_pot[v])
    expected = Fraction(k, 1) * edge_unit_cost
    require_ok(total == expected, "COCHAIN_CYCLE_INV", f"1-cochain peeling gave {total} != {expected}")
    return total


def verify_c5_blossom_bounds(
    n_verts: int,
    edges: list[tuple[int, int]],
    adj: list[list[int]],
    cycle5: list[int],
    x_vec: list[Fraction],
) -> dict[str, Any]:
    """Verify induced C_5 cycle edges in adj, max-matching <= 2, and Edmonds blossom cut."""
    require_ok(len(cycle5) == 5 and len(set(cycle5)) == 5, "BLOSSOM_NOT_C5", "Expected 5 distinct cycle vertices")
    require_ok(len(adj) == n_verts, "BLOSSOM_ADJ_LEN", "Adjacency length != n_verts")
    require_ok(len(x_vec) == len(edges), "BLOSSOM_X_LEN", "Fractional vector length != |E|")
    adj_sets = [set(nbrs) for nbrs in adj]
    for i in range(5):
        u, v = cycle5[i], cycle5[(i + 1) % 5]
        require_ok(
            0 <= u < n_verts and 0 <= v < n_verts and v in adj_sets[u],
            "BLOSSOM_NOT_C5_CYCLE",
            f"Cycle step ({u}, {v}) is not an edge in graph",
        )
    s_set = set(cycle5)
    induced_idx = [idx for idx, (u, v) in enumerate(edges) if u in s_set and v in s_set]
    require_ok(len(induced_idx) == 5, "BLOSSOM_CHORDED_C5", f"Expected chord-free induced C_5 (5 edges), got {len(induced_idx)}")

    # Exhaustive enumeration of matchings on the 5 induced C_5 edges
    max_m = 0
    for mask in range(1 << len(induced_idx)):
        seen_v: set[int] = set()
        valid = True
        cnt = 0
        for bit_i, e_idx in enumerate(induced_idx):
            if mask & (1 << bit_i):
                u, v = edges[e_idx]
                if u in seen_v or v in seen_v:
                    valid = False
                    break
                seen_v.add(u)
                seen_v.add(v)
                cnt += 1
        if valid and cnt > max_m:
            max_m = cnt
    require_ok(max_m == 2, "BLOSSOM_MAX_MATCHING", f"Expected C_5 max matching == 2, got {max_m}")

    # Degree constraints sum_{delta(v)} x_e <= 1 on all vertices
    deg_loads = [Fraction(0, 1)] * n_verts
    for (u, v), xv in zip(edges, x_vec):
        require_ok(xv >= Fraction(0, 1), "BLOSSOM_NEG_X", "Negative edge weight")
        deg_loads[u] += xv
        deg_loads[v] += xv
    for v_idx, load in enumerate(deg_loads):
        require_ok(load <= Fraction(1, 1), "BLOSSOM_DEG_VIOLATION", f"Vertex {v_idx} load {load} > 1")

    blossom_sum = sum((x_vec[i] for i in induced_idx), Fraction(0, 1))
    require_ok(
        blossom_sum <= Fraction(2, 1),
        "BLOSSOM_CUT_VIOLATION",
        f"Edmonds C_5 blossom cut violated: {blossom_sum} > 2",
    )
    return {"induced_c5_edges": len(induced_idx), "max_integer_matching_c5": max_m, "blossom_sum_q": str(blossom_sum)}


def verify_cochain_peeling_and_blossom_separation(
    n_verts: int,
    edges: list[tuple[int, int]],
    adj: list[list[int]],
    cycle5: list[int],
) -> dict[str, Any]:
    """Run actual cycle peeling + blossom separation against degree-LP 5/2 vs matching 5/3."""
    h_pot = [Fraction(v * v + 1, 3) for v in range(n_verts)]
    peeled_sum = verify_cochain_peeling_invariant(n_verts, adj, cycle5, h_pot)
    # Valid matching polytope point (x_e = 1/3 -> 5/3 <= 2) passes both degree and blossom bounds
    x_third = [Fraction(1, 3)] * len(edges)
    valid_res = verify_c5_blossom_bounds(n_verts, edges, adj, cycle5, x_third)

    # Degree-only fractional vector (x_e = 1/2 on induced C_5, 0 outside) satisfies degree <= 1
    # yet MUST violate Edmonds odd-set blossom cut by 5/2 - 2 = 1/2
    s_set = set(cycle5)
    x_deg = [Fraction(1, 2) if (u in s_set and v in s_set) else Fraction(0, 1) for u, v in edges]
    deg_violated = False
    try:
        verify_c5_blossom_bounds(n_verts, edges, adj, cycle5, x_deg)
    except ExactVerificationError as exc:
        if exc.code == "BLOSSOM_CUT_VIOLATION":
            deg_violated = True
    require_ok(deg_violated, "BLOSSOM_SEPARATION_FAIL", "Degree-only 1/2 vector on C_5 failed to trigger blossom violation")
    return {
        "peeled_c5_sum_q": str(peeled_sum),
        "x_third_c5_sum_q": valid_res["blossom_sum_q"],
        "degree_half_separated_5_2": True,
    }


def build_blanusa_first_snark() -> tuple[list[tuple[int, int]], list[list[int]]]:
    """Construct Blanuša's first snark (18 vertices, 27 edges) via Isaacs dot product of two P_10."""
    g1 = [e for e in P10_EDGES if e not in ((0, 7), (1, 5))]
    rem2 = {1, 2, 3, 4, 5, 6, 8, 9}
    g2 = [(10 + u, 10 + v) for (u, v) in P10_EDGES if u in rem2 and v in rem2]
    bridge = [(0, 18), (7, 19), (1, 13), (5, 16)]
    raw_edges = g1 + g2 + bridge
    verts = sorted({u for e in raw_edges for u in e})
    remap = {v: i for i, v in enumerate(verts)}
    edges = [(min(remap[u], remap[v]), max(remap[u], remap[v])) for (u, v) in raw_edges]
    adj: list[list[int]] = [[] for _ in range(18)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return edges, adj


def verify_petersen_and_snarks() -> dict[str, Any]:
    verts, kg_edges, _ = build_kg52()
    require_ok(len(verts) == 10 and len(kg_edges) == 15, "KG52_SIZE", "KG(5,2) size mismatch")
    require_ok(sorted(P10_EDGES) == sorted(kg_edges), "P10_EDGES_MISMATCH", "P10_EDGES != KG(5,2)")

    p10_adj: list[list[int]] = [[] for _ in range(10)]
    for u, v in P10_EDGES:
        p10_adj[u].append(v)
        p10_adj[v].append(u)
    girth_info = check_graph_girth5(10, p10_adj)

    # Independent Whitney rank-nullity chromatic polynomial
    p_whitney = compute_chromatic_poly_whitney(10, list(P10_EDGES))
    p_factored = poly_mul_z(
        [0, 1],
        poly_mul_z([-1, 1], poly_mul_z([-2, 1], [-352, 775, -814, 529, -230, 67, -12, 1])),
    )
    require_ok(p_whitney == p_factored, "WHITNEY_POLY_MISMATCH", "Whitney chromatic polynomial mismatch")
    require_ok(len(p_whitney) == 11 and p_whitney[-1] == 1, "RRT_NOT_MONIC", "P(P_10, t) must be monic degree-10 for RRT")

    # Unconditional 120 | P(P_10, t) across all Z via residue check + shift invariance
    residues_mod120 = sorted(set(int(poly_eval_q(p_whitney, r)) % 120 for r in range(120)))
    require_ok(residues_mod120 == [0], "MOD120_NONZERO", f"Unexpected mod 120 residues: {residues_mod120}")
    n_mod120 = TARGET_N % 120
    require_ok(n_mod120 == 96, "TARGET_N_MOD120", f"Expected n % 120 == 96, got {n_mod120}")

    # Exact magnitude bracketing & monic Rational Root Theorem exclusion
    p_155 = int(poly_eval_q(p_whitney, 155))
    p_156 = int(poly_eval_q(p_whitney, 156))
    p_neg152 = int(poly_eval_q(p_whitney, -152))
    p_neg153 = int(poly_eval_q(p_whitney, -153))
    require_ok(p_155 < TARGET_N < p_156, "POS_BRACKET_FAIL", "Positive bracket failed")
    require_ok(p_neg152 < TARGET_N < p_neg153, "NEG_BRACKET_FAIL", "Negative bracket failed")

    lo_q, hi_q = Fraction(155, 1), Fraction(156, 1)
    for _ in range(40):
        mid = (lo_q + hi_q) * Fraction(1, 2)
        if poly_eval_q(p_whitney, mid) < Fraction(TARGET_N, 1):
            lo_q = mid
        else:
            hi_q = mid

    factors = deterministic_prime_factorization(TARGET_N)

    # Fractional vs Integer chromatic index on P_10
    pms_p10 = [
        [0, 4, 8, 10, 12],
        [1, 3, 7, 11, 12],
        [0, 5, 7, 9, 13],
        [2, 4, 6, 11, 13],
        [2, 3, 8, 9, 14],
        [1, 5, 6, 10, 14],
    ]
    primal_p10, dual_p10 = verify_fractional_cover_and_dual(
        10,
        list(P10_EDGES),
        pms_p10,
        [Fraction(1, 2)] * 6,
        [Fraction(1, 5)] * 15,
    )
    sols3_p10, nodes3_p10 = count_proper_3_edge_colorings(10, list(P10_EDGES))
    require_ok(sols3_p10 == 0, "P10_HAD_3COLOR", "Petersen graph unexpectedly 3-edge-colored")
    verify_edge_coloring_valid(10, P10_EDGES, list(P10_WITNESS_4), 4)
    gap_p10 = q_div(Fraction(4, 1), primal_p10)
    require_ok(gap_p10 == Fraction(4, 3), "GAP_NOT_4_3", f"Expected gap 4/3, got {gap_p10}")

    # Blanuša first snark (18v, 27e, girth 5)
    bl_edges, bl_adj = build_blanusa_first_snark()
    bl_girth = check_graph_girth5(18, bl_adj)
    bl_pms = [
        [0, 3, 4, 8, 12, 14, 18, 20, 21],
        [0, 3, 4, 8, 12, 15, 17, 19, 22],
        [1, 2, 6, 7, 13, 18, 19, 24, 26],
        [1, 5, 7, 11, 14, 16, 22, 24, 25],
        [2, 6, 9, 10, 15, 16, 20, 23, 26],
        [5, 9, 10, 11, 13, 17, 21, 23, 25],
    ]
    bl_dual = [Fraction(1, 1) if 0 in e else Fraction(0, 1) for e in bl_edges]
    primal_bl, _ = verify_fractional_cover_and_dual(
        18, bl_edges, bl_pms, [Fraction(1, 2)] * 6, bl_dual
    )
    sols3_bl, nodes3_bl = count_proper_3_edge_colorings(18, bl_edges)
    require_ok(sols3_bl == 0, "BLANUSA_HAD_3COLOR", "Blanuša snark unexpectedly 3-edge-colored")
    col4_bl = [-1] * 27
    used4_bl = [set() for _ in range(18)]

    def bt4_bl(pos: int) -> bool:
        if pos == 27:
            return True
        u, v = bl_edges[pos]
        for c in range(4):
            if c not in used4_bl[u] and c not in used4_bl[v]:
                col4_bl[pos] = c
                used4_bl[u].add(c)
                used4_bl[v].add(c)
                if bt4_bl(pos + 1):
                    return True
                used4_bl[u].remove(c)
                used4_bl[v].remove(c)
                col4_bl[pos] = -1
        return False

    require_ok(bt4_bl(0), "BLANUSA_NO_4COLOR", "Failed to find 4-coloring for Blanuša snark")
    verify_edge_coloring_valid(18, bl_edges, col4_bl, 4)

    # Real graph-verified 1-cochain cycle peeling invariance + C_5 Edmonds blossom-cut separation
    p10_blossom = verify_cochain_peeling_and_blossom_separation(
        10, list(P10_EDGES), p10_adj, girth_info["five_cycle_witness"]
    )
    bl_blossom = verify_cochain_peeling_and_blossom_separation(
        18, bl_edges, bl_adj, bl_girth["five_cycle_witness"]
    )

    return {
        "p10_vertices": 10,
        "p10_edges": len(P10_EDGES),
        "p10_girth": girth_info["girth"],
        "p10_five_cycle": girth_info["five_cycle_witness"],
        "p10_chrom_poly_coeffs_asc": p_whitney,
        "p10_poly_monic_rrt": p_whitney[-1] == 1,
        "p10_values": {str(k): int(poly_eval_q(p_whitney, k)) for k in (3, 4, 5, 6)},
        "p10_mod120_residues": residues_mod120,
        "target_n": str(TARGET_N),
        "target_n_mod120": n_mod120,
        "target_n_prime_factors": [[p, e] for p, e in factors],
        "target_n_excluded_from_Z_and_Q": (p_whitney[-1] == 1) and (residues_mod120 == [0]) and (n_mod120 == 96),
        "pos_root_bracket_q": [str(lo_q), str(hi_q)],
        "p10_chi_f_q": str(primal_p10),
        "p10_dual_chi_f_q": str(dual_p10),
        "p10_chi_int": 4,
        "p10_bt3_nodes": nodes3_p10,
        "p10_integrality_gap_q": str(gap_p10),
        "p10_witness4": list(P10_WITNESS_4),
        "blanusa_vertices": 18,
        "blanusa_edges": len(bl_edges),
        "blanusa_girth": bl_girth["girth"],
        "blanusa_five_cycle": bl_girth["five_cycle_witness"],
        "blanusa_chi_f_q": str(primal_bl),
        "blanusa_chi_int": 4,
        "blanusa_bt3_nodes": nodes3_bl,
        "blanusa_integrality_gap_q": str(q_div(Fraction(4, 1), primal_bl)),
        "p10_cochain_blossom": p10_blossom,
        "blanusa_cochain_blossom": bl_blossom,
        "cochain_blossom_gap_verified": True,
    }


def verify_crt12(
    phi12: Callable[[int], tuple[int, int]],
    psi12: Callable[[int, int], int],
) -> None:
    for x in range(12):
        r3, r4 = phi12(x)
        require_ok(psi12(r3, r4) == x, "CRT12_LEFT_INV", f"psi12(phi12({x})) != {x}")
    for r3 in range(3):
        for r4 in range(4):
            require_ok(phi12(psi12(r3, r4)) == (r3, r4), "CRT12_RIGHT_INV", f"phi12(psi12({r3},{r4})) mismatch")

    require_ok(phi12(0) == (0, 0) and phi12(1) == (1, 1), "CRT12_UNIT", "CRT12 unit/zero mismatch")
    for x in range(12):
        for y in range(12):
            a1, b1 = phi12(x)
            a2, b2 = phi12(y)
            require_ok(phi12((x + y) % 12) == ((a1 + a2) % 3, (b1 + b2) % 4), "CRT12_ADD_HOM", "CRT12 add hom failed")
            require_ok(phi12((x * y) % 12) == ((a1 * a2) % 3, (b1 * b2) % 4), "CRT12_MUL_HOM", "CRT12 mul hom failed")


def verify_aquarius_and_unit_dials() -> dict[str, Any]:
    phi12 = lambda x: (x % 3, x % 4)
    psi12 = lambda r3, r4: (4 * r3 + 9 * r4) % 12
    verify_crt12(phi12, psi12)

    # Unit-dials identity 1/N = sum eps_i / n_i
    require_ok(Fraction(1, 3) - Fraction(1, 4) == Fraction(1, 12), "MORDELL_12_Q", "1/3 - 1/4 != 1/12")
    require_ok(
        Fraction(2, 3) + Fraction(1, 5) + Fraction(1, 7) - Fraction(1, 1) == Fraction(1, 105),
        "SUNZI_105_Q",
        "Sunzi 105 identity failed",
    )
    for x in range(105):
        rec = (70 * (x % 3) + 21 * (x % 5) + 15 * (x % 7)) % 105
        require_ok(rec == x, "SUNZI_105_CRT", f"Sunzi CRT failed at {x}")

    # Qin Jiushao CRT: coprime (4,5)->20 and non-coprime (4,6)->12 feasible set
    require_ok(Fraction(1, 4) + Fraction(4, 5) - Fraction(1, 1) == Fraction(1, 20), "QIN_20_Q", "Qin 20 identity failed")
    for x in range(20):
        rec20 = (5 * (x % 4) + 16 * (x % 5)) % 20
        require_ok(rec20 == x, "QIN_20_CRT", f"Qin (4,5) CRT failed at {x}")
    feasible_4_6 = {(x % 4, x % 6) for x in range(24)}
    require_ok(len(feasible_4_6) == 12, "QIN_4_6_FEASIBLE", "Expected 12 feasible (mod 4, mod 6) pairs")
    for a in range(4):
        for b in range(6):
            if a % 2 == b % 2:
                rec12 = (9 * a + 4 * b) % 12
                require_ok((rec12 % 4, rec12 % 6) == (a, b), "QIN_4_6_REC", f"Failed (4,6) lift for ({a},{b})")
            else:
                require_ok((a, b) not in feasible_4_6, "QIN_4_6_INCOMP", f"Incompatible ({a},{b}) should not appear")

    # Prop 5.1 carry unifier & reversible 3-trit lift
    unify = lambda x, y: y if x == 1 else x
    for x in range(3):
        require_ok(unify(1, x) == x and unify(x, 1) == x, "UNIFY_ID", "Unify identity failed")
        for y in range(3):
            for z in range(3):
                require_ok(unify(unify(x, y), z) == unify(x, unify(y, z)), "UNIFY_ASSOC", "Unify assoc failed")
                l_fwd = (x, y, (z + unify(x, y)) % 3)
                l_inv = (l_fwd[0], l_fwd[1], (l_fwd[2] - unify(l_fwd[0], l_fwd[1])) % 3)
                require_ok(l_inv == (x, y, z), "TRIT_LIFT_INV", "3-trit lift inversion failed")

    # Thm A10 junction NAND/NOR & TAA coboundary telescope
    theta_mid = Fraction(1, 2)
    for a in (0, 1):
        for b in (0, 1):
            pj = q_div(Fraction(a + b, 1), Fraction(3, 1))
            nand_out = 1 if pj < theta_mid else 0
            require_ok(nand_out == (1 - a * b), "JUNCTION_NAND", "NAND mismatch")
            nor_out = 1 if pj < Fraction(1, 6) else 0
            require_ok(nor_out == ((1 - a) * (1 - b)), "JUNCTION_NOR", "NOR mismatch")
            dist = abs(pj - theta_mid)
            require_ok(dist >= Fraction(1, 6), "JUNCTION_MARGIN", f"Margin {dist} < 1/6")

    # Discrete TAA coboundary telescope check on deterministic Z-trajectory
    traj = [(t * t + 3 * t + 1) for t in range(15)]
    potential = lambda s: 2 * s * s - 5 * s + 7
    telescope_sum = sum(potential(traj[i + 1]) - potential(traj[i]) for i in range(14))
    require_ok(telescope_sum == potential(traj[14]) - potential(traj[0]), "TAA_COBOUNDARY", "Coboundary telescope mismatch")

    return {
        "crt_z12_bijection_pairs": 12,
        "crt_z12_ring_hom_pairs": 144,
        "unit_dials_mordell_12_q": "1/12",
        "sunzi_105_bijection_size": 105,
        "qin_jiushao_coprime_4_5_size": 20,
        "qin_jiushao_noncoprime_4_6_feasible": len(feasible_4_6),
        "trit_lift_reversible_tuples": 27,
        "junction_nand_bilateral_margin_q": "1/6",
        "taa_coboundary_telescope_verified": True,
    }


def verify_w10_deg3_spectrum(sign_choices: Sequence[int] = (-1, 1)) -> dict[int, int]:
    hist: dict[int, int] = {-3: 0, -1: 0, 1: 0, 3: 0}
    for b0 in sign_choices:
        for b1 in sign_choices:
            for b2 in sign_choices:
                c = b0 + b1 + b2
                require_ok(c in (-3, -1, 1, 3), "W10_BAD_CHARGE", f"Unexpected degree-3 charge {c}")
                hist[c] += 1
    require_ok(hist == {-3: 1, -1: 3, 1: 3, 3: 1}, "W10_HIST", f"Unexpected 1:3:3:1 histogram: {hist}")
    return hist


def verify_winding_geometry() -> dict[str, Any]:
    hist = verify_w10_deg3_spectrum((-1, 1))

    # Global conservation on Petersen + deterministic seeded multigraphs
    rng = random.Random(203)
    for trial_edges in (
        list(P10_EDGES),
        [(rng.randrange(12), rng.randrange(12)) for _ in range(35)],
    ):
        charges = [0] * 12
        for h, t in trial_edges:
            if rng.randrange(2) == 0:
                charges[h] += 1
                charges[t] -= 1
            else:
                charges[t] += 1
                charges[h] -= 1
        require_ok(sum(charges) == 0, "W10_GLOBAL_SUM", f"Global charge sum {sum(charges)} != 0")

    # W8 D_12 on Z/12Z
    rot = lambda x: (x + 1) % 12
    refl = lambda x: (12 - x % 12) % 12
    d12_maps: set[tuple[int, ...]] = set()
    for a in range(12):
        for b in range(2):
            img: list[int] = []
            for x in range(12):
                v = refl(x) if b == 1 else x
                for _ in range(a):
                    v = rot(v)
                img.append(v)
            d12_maps.add(tuple(img))
    require_ok(len(d12_maps) == 24, "W8_D12_CARD", f"Expected 24 distinct D_12 maps, got {len(d12_maps)}")

    # W9 sign mirrors modulo prime p = 97
    p = 97
    orbits: set[frozenset[tuple[int, int]]] = set()
    for a in range(p):
        for b in range(1, p):
            orb = frozenset({
                (a, b),
                ((-a) % p, b),
                (a, (-b) % p),
                ((-a) % p, (-b) % p),
            })
            orbits.add(orb)
    size4 = sum(1 for o in orbits if len(o) == 4)
    size2 = sum(1 for o in orbits if len(o) == 2)
    require_ok(
        len(orbits) == 2352 and size4 == 2304 and size2 == 48 and size4 * 4 + size2 * 2 == p * (p - 1),
        "W9_P97_ORBITS",
        "W9 p=97 orbit count mismatch",
    )
    return {
        "w10_deg3_histogram": {str(k): v for k, v in sorted(hist.items())},
        "w10_global_charge_conservation": True,
        "w8_d12_distinct_maps": len(d12_maps),
        "w9_p97_orbits_total": len(orbits),
        "w9_p97_size4_size2": [size4, size2],
    }


def check_hadamard_matrix(mat: list[list[int]]) -> None:
    require_ok(len(mat) == 16 and all(len(r) == 16 for r in mat), "HAD_SHAPE", "Expected 16x16")
    require_ok(all(v in (-1, 1) for r in mat for v in r), "HAD_ENTRIES", "Expected +/-1 entries")
    require_ok(all(v == 1 for v in mat[0]), "HAD_ROW0", "Expected normalized all-+1 row 0")
    for r in range(1, 16):
        require_ok(sum(mat[r]) == 0, "HAD_ZERO_SUM", f"Row {r} non-zero sum")
    for i in range(16):
        for j in range(16):
            target = 16 if i == j else 0
            dot_r = sum(mat[i][k] * mat[j][k] for k in range(16))
            dot_c = sum(mat[k][i] * mat[k][j] for k in range(16))
            require_ok(dot_r == target and dot_c == target, "HAD_ORTH", f"Orthogonality failed at ({i},{j})")


def verify_hadamard_dual_certificate(
    mat: list[list[int]],
    s0: Sequence[int],
    y_map: dict[int, Fraction],
    expected_margin: Fraction,
) -> list[Fraction]:
    require_ok(all(1 <= r < 16 for r in y_map), "HAD_DUAL_ROW_OOB", "Dual row index out of 1..15")
    l1_y = sum((abs(v) for v in y_map.values()), Fraction(0, 1))
    require_ok(l1_y == Fraction(1, 1), "HAD_DUAL_L1", f"Expected ||y||_1 == 1, got {l1_y}")
    col_margins = [
        sum((yr * Fraction(mat[r][c], 1) for r, yr in y_map.items()), Fraction(0, 1))
        for c in s0
    ]
    require_ok(all(m == expected_margin for m in col_margins), "HAD_DUAL_COL", f"Dual column margin != {expected_margin}")
    return col_margins


def verify_pr27_witness(pi: Sequence[int], expected_t: int | None = 798783) -> dict[str, Any]:
    pi_list = list(pi)
    require_ok(
        all(is_strict_int(v) for v in pi_list) and sorted(pi_list) == list(range(1, 18)),
        "PR27_NOT_PERM",
        "PR #27 witness is not a permutation of 1..17",
    )
    mirror_sums = [pi_list[j] + pi_list[16 - j] for j in range(8)]
    even_indices = [j + 1 for j, s in enumerate(mirror_sums) if s % 2 == 0]
    require_ok(
        even_indices == [4, 6] and mirror_sums[3] == 26 and mirror_sums[5] == 26 and pi_list[8] == 7,
        "PR27_MIRROR_SUMS",
        "Expected even sums 26 at j=4,6 and midpoint 7",
    )

    t_val = 0
    for mask in range(1 << 17):
        if mask.bit_count() < 3:
            continue
        runs = 0
        prev_dir: bool | None = None
        prev_val: int | None = None
        rem = mask
        while rem:
            lsb = rem & -rem
            idx = lsb.bit_length() - 1
            rem ^= lsb
            cur = pi_list[idx]
            if prev_val is not None:
                d = cur > prev_val
                if d != prev_dir:
                    runs += 1
                    prev_dir = d
            prev_val = cur
        t_val += runs
    if expected_t is not None:
        require_ok(t_val == expected_t, "PR27_T_MISMATCH", f"Expected t(pi) == {expected_t}, got {t_val}")
    return {"pi": pi_list, "t_val": t_val, "even_indices": even_indices}


def verify_had16_3_and_pr27() -> dict[str, Any]:
    had_16_3 = [[1 if ch == "+" else -1 for ch in row] for row in HAD_16_3_STRINGS]
    sylv_16 = [[1 if ((r & c).bit_count() & 1) == 0 else -1 for c in range(16)] for r in range(16)]
    check_hadamard_matrix(had_16_3)
    check_hadamard_matrix(sylv_16)

    s0 = (0, 1, 2, 4, 8, 15)
    w_star = [Fraction(1, 7), Fraction(1, 7), Fraction(1, 7), Fraction(1, 7), Fraction(2, 7), Fraction(1, 7)]
    require_ok(sum(w_star, Fraction(0, 1)) == Fraction(1, 1), "HAD_PRIMAL_SUM", "w* does not sum to 1")
    max_primal = max(
        abs(sum((Fraction(had_16_3[r][c], 1) * w_star[idx] for idx, c in enumerate(s0)), Fraction(0, 1)))
        for r in range(1, 16)
    )
    require_ok(max_primal == Fraction(3, 7), "HAD_PRIMAL_INF", f"Expected primal inf norm 3/7, got {max_primal}")

    # Exact dual certificates for Had.16.3 (-3/7) and Sylvester (-1/3)
    y_star = {1: Fraction(1, 7), 2: Fraction(1, 7), 3: Fraction(1, 7), 9: Fraction(2, 7), 15: Fraction(-2, 7)}
    verify_hadamard_dual_certificate(had_16_3, s0, y_star, Fraction(3, 7))

    w_unif = [Fraction(1, 6)] * 6
    sylv_inf = max(
        abs(sum((Fraction(sylv_16[r][c], 1) * w_unif[idx] for idx, c in enumerate(s0)), Fraction(0, 1)))
        for r in range(1, 16)
    )
    require_ok(sylv_inf == Fraction(1, 3), "SYLV_INF", f"Expected Sylvester inf norm 1/3, got {sylv_inf}")
    y_sylv = {5: Fraction(1, 3), 10: Fraction(1, 3), 15: Fraction(-1, 3)}
    verify_hadamard_dual_certificate(sylv_16, s0, y_sylv, Fraction(1, 3))
    require_ok(-max_primal < -sylv_inf, "HAD_GAP_ORDER", "Expected -3/7 < -1/3")

    pr27 = verify_pr27_witness(ROLLER_COASTER_N17_WITNESS, expected_t=798783)
    had_canon_sha = hashlib.sha256("\n".join(HAD_16_3_STRINGS).encode("utf-8")).hexdigest()
    return {
        "had16_3_matrix_sha256": had_canon_sha,
        "had16_3_s0_val_d_q": str(-max_primal),
        "sylvester_s0_val_d_q": str(-sylv_inf),
        "sylvester_dual_verified": True,
        "had16_3_lt_sylvester": True,
        "pr27_n17_witness": pr27["pi"],
        "pr27_t_value": pr27["t_val"],
        "pr27_even_mirror_positions": pr27["even_indices"],
    }


def strip_lean_comments_and_strings(text: str) -> str:
    """Remove Lean `--`, nested `/- ... -/`, `"..."` strings, and `'...'` Char literals."""
    out: list[str] = []
    n = len(text)
    i = 0
    block_depth = 0
    in_line_comment = False
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            i += 1
        elif block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                in_line_comment = True
                i += 2
            elif ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            elif ch == "'":
                prev_ch = text[i - 1] if i > 0 else ""
                is_ident_prime = prev_ch.isalnum() or prev_ch in ("_", "'")
                if not is_ident_prime and i + 2 < n:
                    if nxt == "\\":
                        j = i + 3
                        while j < n and text[j] not in ("\n", "'"):
                            j += 1
                        if j < n and text[j] == "'":
                            out.append(" ")
                            i = j + 1
                            continue
                    elif text[i + 2] == "'":
                        out.append(" ")
                        i += 3
                        continue
                out.append(ch)
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def _parse_int_list(raw: str) -> list[int]:
    items = [tok.strip() for tok in raw.strip().split(",") if tok.strip()]
    return [int(tok) for tok in items]


def parse_lean_constants(src_text: str) -> dict[str, Any]:
    """Parse canonical mathematical definitions from comment/string-stripped Lean source."""
    cleaned = strip_lean_comments_and_strings(src_text)

    m_coeffs = re.search(r"def\s+petersenCoeffs\s*:\s*List\s+Int\s*:=\s*\[([^\]]+)\]", cleaned, re.DOTALL)
    require_ok(m_coeffs is not None, "LEAN_PARSE_COEFFS", "Failed to parse petersenCoeffs from Lean source")

    m_target = re.search(r"def\s+targetN\s*:\s*Nat\s*:=\s*([0-9]+)", cleaned)
    require_ok(m_target is not None, "LEAN_PARSE_TARGET", "Failed to parse targetN from Lean source")

    m_w4 = re.search(r"def\s+p10Witness4\s*:\s*List\s+Nat\s*:=\s*\[([^\]]+)\]", cleaned)
    require_ok(m_w4 is not None, "LEAN_PARSE_W4", "Failed to parse p10Witness4 from Lean source")

    m_pr27 = re.search(r"def\s+kenwuPr27Witness17\s*:\s*List\s+Nat\s*:=\s*\[([^\]]+)\]", cleaned, re.DOTALL)
    require_ok(m_pr27 is not None, "LEAN_PARSE_PR27", "Failed to parse kenwuPr27Witness17 from Lean source")

    m_s0 = re.search(r"def\s+hadS0Cols\s*:\s*List\s+Nat\s*:=\s*\[([^\]]+)\]", cleaned)
    require_ok(m_s0 is not None, "LEAN_PARSE_S0", "Failed to parse hadS0Cols from Lean source")

    m_pms = re.search(r"def\s+perfectMatchingsP10\s*:\s*List\s*\(List\s+Nat\)\s*:=(.*?)(?=\ndef\s+)", cleaned, re.DOTALL)
    require_ok(m_pms is not None, "LEAN_PARSE_PMS", "Failed to parse perfectMatchingsP10 from Lean source")
    pms_rows = [_parse_int_list(g) for g in re.findall(r"\[\s*([0-9,\s]+)\s*\]", m_pms.group(1))]
    require_ok(len(pms_rows) == 6, "LEAN_PARSE_PMS_LEN", f"Expected 6 PMs, got {len(pms_rows)}")

    m_edges_blk = re.search(r"def\s+p10Edge\s*:\s*Nat\s*→\s*Nat\s*×\s*Nat(.*?)(?=\ndef\s+)", cleaned, re.DOTALL)
    require_ok(m_edges_blk is not None, "LEAN_PARSE_EDGES", "Failed to parse p10Edge from Lean source")
    edge_matches = re.findall(r"\|\s*([0-9]+|_)\s*=>\s*\(\s*([0-9]+)\s*,\s*([0-9]+)\s*\)", m_edges_blk.group(1))
    require_ok(len(edge_matches) == 15, "LEAN_PARSE_EDGES_LEN", f"Expected 15 p10Edge arms, got {len(edge_matches)}")
    edge_labels = [lbl for lbl, _, _ in edge_matches]
    require_ok(
        edge_labels == [str(i) for i in range(14)] + ["_"],
        "LEAN_PARSE_EDGES_LABELS",
        f"Unexpected p10Edge match-arm labels: {edge_labels}",
    )
    edge_pairs = [(int(u), int(v)) for _, u, v in edge_matches]

    m_had_blk = re.search(r"def\s+had16_3RowList\s*:\s*Nat\s*→\s*List\s+Int(.*?)(?=\ndef\s+)", cleaned, re.DOTALL)
    require_ok(m_had_blk is not None, "LEAN_PARSE_HAD", "Failed to parse had16_3RowList from Lean source")
    had_matches = re.findall(r"\|\s*([0-9]+|_)\s*=>\s*\[([^\]]+)\]", m_had_blk.group(1))
    require_ok(len(had_matches) == 16, "LEAN_PARSE_HAD_LEN", f"Expected 16 had16_3 rows, got {len(had_matches)}")
    had_labels = [lbl for lbl, _ in had_matches]
    require_ok(
        had_labels == [str(i) for i in range(15)] + ["_"],
        "LEAN_PARSE_HAD_LABELS",
        f"Unexpected had16_3RowList match-arm labels: {had_labels}",
    )
    had_rows = [_parse_int_list(row) for _, row in had_matches]

    return {
        "petersenCoeffs": _parse_int_list(m_coeffs.group(1)),
        "targetN": int(m_target.group(1)),
        "p10Witness4": _parse_int_list(m_w4.group(1)),
        "kenwuPr27Witness17": _parse_int_list(m_pr27.group(1)),
        "hadS0Cols": _parse_int_list(m_s0.group(1)),
        "perfectMatchingsP10": pms_rows,
        "p10Edge": edge_pairs,
        "had16_3RowList": had_rows,
    }


def cross_bind_lean_constants(parsed: dict[str, Any], whitney_coeffs: list[int]) -> None:
    expected_had = [[1 if ch == "+" else -1 for ch in row] for row in HAD_16_3_STRINGS]
    expected_pms = [
        [0, 4, 8, 10, 12],
        [1, 3, 7, 11, 12],
        [0, 5, 7, 9, 13],
        [2, 4, 6, 11, 13],
        [2, 3, 8, 9, 14],
        [1, 5, 6, 10, 14],
    ]
    checks = [
        ("petersenCoeffs", parsed.get("petersenCoeffs") == whitney_coeffs),
        ("targetN", parsed.get("targetN") == TARGET_N),
        ("p10Witness4", parsed.get("p10Witness4") == list(P10_WITNESS_4)),
        ("kenwuPr27Witness17", parsed.get("kenwuPr27Witness17") == list(ROLLER_COASTER_N17_WITNESS)),
        ("hadS0Cols", parsed.get("hadS0Cols") == [0, 1, 2, 4, 8, 15]),
        ("perfectMatchingsP10", parsed.get("perfectMatchingsP10") == expected_pms),
        ("p10Edge", parsed.get("p10Edge") == list(P10_EDGES)),
        ("had16_3RowList", parsed.get("had16_3RowList") == expected_had),
    ]
    for label, ok in checks:
        require_ok(ok, "LEAN_CROSS_BIND_MISMATCH", f"Lean constant `{label}` != Python verified constant")


def validate_lean_axiom_lines(text: str, expected_names: Sequence[str] = EXPECTED_THEOREM_NAMES) -> dict[str, Any]:
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    expected_count = len(expected_names)
    require_ok(
        len(lines) == expected_count,
        "LEAN_AXIOM_COUNT",
        f"Expected {expected_count} #print axioms lines, got {len(lines)}",
    )
    forbidden = (
        "Classical.choice",
        "propext",
        "Quot.sound",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.ofReduceNat",
        "Lean.trustCompiler",
        "_native.bv_decide",
    )
    zero_ax = 0
    for ln, exp_name in zip(lines, expected_names):
        for bad in forbidden:
            require_ok(bad not in ln, "LEAN_FORBIDDEN_AXIOM", f"Forbidden axiom {bad} in: {ln}")
        require_ok("does not depend on any axioms" in ln, "LEAN_NONZERO_AXIOMS", f"Theorem uses non-empty axioms: {ln}")
        expected_line = f"'PetersenAndDials.{exp_name}' does not depend on any axioms"
        require_ok(ln == expected_line, "LEAN_AXIOM_NAME_MISMATCH", f"Expected `{expected_line}`, got `{ln}`")
        zero_ax += 1
    return {
        "theorems_audited": zero_ax,
        "zero_axiom_theorems": zero_ax,
        "propext_count": 0,
        "quot_sound_count": 0,
        "classical_choice_count": 0,
    }


_LEAN_FORBIDDEN_PATTERNS: tuple[str, ...] = (
    r"\baxiom\b",
    r"\bopaque\b",
    r"\bunsafe\b",
    r"@\[extern\b",
    r"\bimplemented_by\b",
    r"\bsorry\b",
    r"\badmit\b",
    r"\bsorryAx\b",
    r"\bnative_decide\b",
    r"\bbv_decide\b",
    r"\bClassical\.choice\b",
    r"\bpropext\b",
    r"\bQuot\.sound\b",
    r"\bLean\.ofReduceBool\b",
    r"\bLean\.ofReduceNat\b",
    r"\bLean\.trustCompiler\b",
)


def check_lean_forbidden_keywords(cleaned_lean_text: str) -> None:
    for pat in _LEAN_FORBIDDEN_PATTERNS:
        require_ok(re.search(pat, cleaned_lean_text) is None, "LEAN_FORBIDDEN_KW", f"Forbidden Lean pattern {pat}")


def verify_lean_artifacts(
    study_dir: Path,
    whitney_coeffs: list[int],
    run_live_lean: bool = False,
) -> dict[str, Any]:
    toolchain_path = study_dir.joinpath("lean-toolchain")
    manifest_path = study_dir.joinpath("lake-manifest.json")
    lakefile_path = study_dir.joinpath("lakefile.toml")
    src_path = study_dir.joinpath("PetersenAndDials.lean")
    audit_path = study_dir.joinpath("VerifyAxioms.lean")
    log_path = study_dir.joinpath("axiom_audit.log")
    for p in (toolchain_path, manifest_path, lakefile_path, src_path, audit_path, log_path):
        require_ok(p.is_file(), "MISSING_LEAN_FILE", f"Missing {p.name}")

    toolchain = toolchain_path.read_text(encoding="utf-8").strip()
    require_ok(toolchain == "leanprover/lean4:v4.36.0", "BAD_LEAN_TOOLCHAIN", f"Unexpected toolchain {toolchain}")
    manifest = loads_strict_json(manifest_path.read_text(encoding="utf-8"))
    require_ok(manifest.get("packages") == [], "NONEMPTY_LAKE_PACKAGES", "Expected empty packages [] in lake-manifest.json")

    src_text = src_path.read_text(encoding="utf-8")
    audit_text = audit_path.read_text(encoding="utf-8")
    cleaned_src = strip_lean_comments_and_strings(src_text)
    cleaned_audit = strip_lean_comments_and_strings(audit_text)
    pub_thms = re.findall(r"(?m)^theorem[ \t]+([A-Za-z0-9_.']+)", cleaned_src)
    audited_thms = re.findall(r"(?m)^#print[ \t]+axioms[ \t]+PetersenAndDials\.([A-Za-z0-9_.']+)", cleaned_audit)
    require_ok(pub_thms == list(EXPECTED_THEOREM_NAMES), "PUB_THM_ORDER_MISMATCH", f"Public theorems != expected {EXPECTED_LEAN_THEOREMS}")
    require_ok(audited_thms == list(EXPECTED_THEOREM_NAMES), "AUDIT_THM_ORDER_MISMATCH", "VerifyAxioms.lean != expected theorems")

    check_lean_forbidden_keywords(cleaned_src + "\n" + cleaned_audit)

    for m_imp in re.finditer(r"(?m)^\s*(?:public|private|meta)?\s*import\s+([^\s]+)", cleaned_src):
        raise ExactVerificationError("FORBIDDEN_IMPORT", f"PetersenAndDials.lean must be pure-Init (found import {m_imp.group(1)})")
    for m_imp in re.finditer(r"(?m)^\s*(?:public|private|meta)?\s*import\s+([^\s]+)", cleaned_audit):
        mod = m_imp.group(1)
        require_ok(mod == "PetersenAndDials", "FORBIDDEN_IMPORT", f"Non-Init import {mod} in VerifyAxioms.lean")

    parsed_consts = parse_lean_constants(src_text)
    cross_bind_lean_constants(parsed_consts, whitney_coeffs)

    log_text = log_path.read_text(encoding="utf-8")
    ax_info = validate_lean_axiom_lines(log_text, EXPECTED_THEOREM_NAMES)

    if run_live_lean:
        elan_bin = str(Path.home().joinpath(".elan", "bin"))
        env = dict(os.environ)
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
        env["CUDA_VISIBLE_DEVICES"] = ""
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        with tempfile.TemporaryDirectory() as td:
            tmp_proj = Path(td).joinpath("leanproj")
            shutil.copytree(study_dir, tmp_proj, ignore=shutil.ignore_patterns(".lake", "*.log", "__pycache__"))
            r_build = subprocess.run(["lake", "build"], cwd=tmp_proj, env=env, capture_output=True, text=True, timeout=180, check=False)
            require_ok(r_build.returncode == 0, "LAKE_BUILD_FAIL", f"lake build failed: {r_build.stderr}")
            r_lc = subprocess.run(
                ["lake", "env", "leanchecker", "--fresh", "PetersenAndDials"],
                cwd=tmp_proj, env=env, capture_output=True, text=True, timeout=240, check=False,
            )
            require_ok(r_lc.returncode == 0, "LEANCHECKER_FAIL", f"leanchecker failed: {r_lc.stderr}")
            r_ax = subprocess.run(
                ["lake", "env", "lean", "VerifyAxioms.lean"],
                cwd=tmp_proj, env=env, capture_output=True, text=True, timeout=180, check=False,
            )
            require_ok(r_ax.returncode == 0, "VERIFY_AXIOMS_FAIL", f"VerifyAxioms.lean failed: {r_ax.stderr}")
            ax_info = validate_lean_axiom_lines(r_ax.stdout, EXPECTED_THEOREM_NAMES)
            require_ok(log_text == r_ax.stdout, "AXIOM_LOG_DRIFT", "Saved axiom_audit.log != live VerifyAxioms.lean output")

    return {
        "axiom_verification_mode": "live_lean_kernel_and_pinned_log" if run_live_lean else "static_log_pinned",
        "lean_toolchain": toolchain,
        "public_theorems": len(pub_thms),
        "lean_cross_binding_verified": True,
        "petersen_lean_sha256": hashlib.sha256(src_path.read_bytes()).hexdigest(),
        "verify_axioms_sha256": hashlib.sha256(audit_path.read_bytes()).hexdigest(),
        "axiom_audit_log_sha256": hashlib.sha256(log_path.read_bytes()).hexdigest(),
        "axiom_audit": ax_info,
    }


def check_ast_zero_float_zero_div_zero_assert(
    script_path: Path,
    source_override: str | None = None,
) -> dict[str, int]:
    src = source_override if source_override is not None else script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    floats = 0
    divs = 0
    pows = 0
    asserts = 0
    banned_names = {
        "float", "complex", "eval", "exec", "compile",
        "__import__", "__builtins__", "getattr", "setattr", "delattr", "hasattr",
        "globals", "vars", "locals", "pow",
        "operator", "math", "cmath", "decimal", "statistics",
        "importlib", "builtins", "ctypes", "pickle", "marshal",
    }
    banned_modules = {
        "math", "cmath", "decimal", "statistics", "operator",
        "numpy", "torch", "scipy",
        "importlib", "builtins", "ctypes", "pickle", "marshal",
    }
    banned_attrs = {
        "float", "complex", "truediv", "itruediv", "rtruediv",
        "__truediv__", "__rtruediv__", "__itruediv__",
        "from_float", "from_decimal", "import_module",
        "sqrt", "exp", "log", "pow",
        "__dict__", "__globals__", "__builtins__",
    }
    fraction_aliases: set[str] = {"Fraction"}
    fractions_mod_aliases: set[str] = {"fractions"}

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "fractions":
                    fractions_mod_aliases.add(alias.asname or "fractions")
                if alias.name.split(".")[0] in banned_modules:
                    floats += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned_modules:
                floats += 1
            for alias in node.names:
                if alias.name == "*":
                    floats += 1
                elif node.module == "fractions" and alias.name == "Fraction":
                    fraction_aliases.add(alias.asname or "Fraction")

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and node.value is not None and node.value is not Ellipsis and not isinstance(node.value, (bool, int, str, bytes)):
            floats += 1
        elif isinstance(node, ast.Name) and node.id in banned_names:
            floats += 1
        elif isinstance(node, ast.Attribute) and node.attr in banned_attrs:
            floats += 1
        elif isinstance(node, ast.Call):
            is_frac_call = False
            if isinstance(node.func, ast.Name) and node.func.id in fraction_aliases:
                is_frac_call = True
            elif (
                isinstance(node.func, ast.Attribute)
                and node.func.attr == "Fraction"
                and isinstance(node.func.value, ast.Name)
                and node.func.value.id in fractions_mod_aliases
            ):
                is_frac_call = True
            if is_frac_call:
                if len(node.args) != 2 or len(node.keywords) != 0:
                    floats += 1
                for arg in list(node.args) + [kw.value for kw in node.keywords]:
                    if isinstance(arg, ast.Starred):
                        floats += 1
                    elif isinstance(arg, ast.Constant) and not is_strict_int(arg.value):
                        floats += 1
        elif isinstance(node, ast.Div):
            divs += 1
        elif isinstance(node, ast.Pow):
            pows += 1
        elif isinstance(node, ast.Assert):
            asserts += 1

    require_ok(
        floats == 0 and divs == 0 and pows == 0 and asserts == 0,
        "AST_HYGIENE_FAIL",
        f"floats={floats}, divs={divs}, pows={pows}, asserts={asserts}",
    )
    return {"float_nodes": floats, "div_nodes": divs, "pow_nodes": pows, "assert_nodes": asserts}


def verify_report_parity(report_text: str, cert_obj: dict[str, Any], cert_file_sha256: str) -> None:
    required_tokens = [
        cert_obj["payload_sha256"],
        cert_obj["core_payload_sha256"],
        cert_file_sha256,
        cert_obj["verifier_script_sha256"],
        cert_obj["part_a_lean_436"]["petersen_lean_sha256"],
        cert_obj["part_a_lean_436"]["verify_axioms_sha256"],
        cert_obj["part_a_lean_436"]["axiom_audit_log_sha256"],
        f"{EXPECTED_LEAN_THEOREMS}/{EXPECTED_LEAN_THEOREMS}",
        f"{EXPECTED_NEGATIVE_CONTROLS}/{EXPECTED_NEGATIVE_CONTROLS}",
    ]
    for tok in required_tokens:
        require_ok(tok in report_text, "REPORT_PARITY", f"Missing required REPORT.md token: {tok}")
    for stale in ("29/29", "11/11"):
        require_ok(stale not in report_text, "REPORT_PARITY", f"Stale count {stale} found in REPORT.md")


def run_negative_controls() -> dict[str, Any]:
    """Adversarial negative controls that MUST fail closed with exact expected error codes."""
    pms_p10 = [
        [0, 4, 8, 10, 12],
        [1, 3, 7, 11, 12],
        [0, 5, 7, 9, 13],
        [2, 4, 6, 11, 13],
        [2, 3, 8, 9, 14],
        [1, 5, 6, 10, 14],
    ]
    valid_axiom_log = [f"'PetersenAndDials.{name}' does not depend on any axioms" for name in EXPECTED_THEOREM_NAMES]
    had_16_3 = [[1 if ch == "+" else -1 for ch in row] for row in HAD_16_3_STRINGS]
    sylv_16 = [[1 if ((r & c).bit_count() & 1) == 0 else -1 for c in range(16)] for r in range(16)]
    s0 = (0, 1, 2, 4, 8, 15)
    p10_adj: list[list[int]] = [[] for _ in range(10)]
    for u, v in P10_EDGES:
        p10_adj[u].append(v)
        p10_adj[v].append(u)
    c5_p10 = [0, 7, 3, 4, 9]
    s_set = set(c5_p10)
    x_deg_half = [Fraction(1, 2) if (u in s_set and v in s_set) else Fraction(0, 1) for u, v in P10_EDGES]

    # Precompute reference Lean parse and K_4-e+K_1 non-cycle graph for adversarial controls
    lean_src_text = STUDY_DIR.joinpath("PetersenAndDials.lean").read_text(encoding="utf-8")
    lean_parsed = parse_lean_constants(lean_src_text)
    mutated_parsed = dict(lean_parsed)
    mutated_parsed["targetN"] = TARGET_N + 1
    swapped_arm_lean = lean_src_text.replace("| 0  => (0, 7)\n  | 1  => (0, 8)", "| 1  => (0, 7)\n  | 0  => (0, 8)", 1)
    p_whitney = compute_chromatic_poly_whitney(10, list(P10_EDGES))
    k4_minus_e_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)]
    k4_minus_e_adj: list[list[int]] = [[] for _ in range(5)]
    for u, v in k4_minus_e_edges:
        k4_minus_e_adj[u].append(v)
        k4_minus_e_adj[v].append(u)

    controls: list[tuple[str, str, Callable[[], Any]]] = [
        ("neg_invalid_p10_3coloring", "EDGE_COL_CONFLICT", lambda: verify_edge_coloring_valid(10, P10_EDGES, [0, 1, 2] * 5, 3)),
        ("neg_overweight_dual_matching", "DUAL_INFEASIBLE_MATCHING", lambda: verify_fractional_cover_and_dual(
            10, list(P10_EDGES), pms_p10, [Fraction(1, 2)] * 6, [Fraction(1, 4)] * 15
        )),
        ("neg_non_matching_claimed", "NOT_A_MATCHING", lambda: verify_fractional_cover_and_dual(
            10, list(P10_EDGES), [[0, 1, 2, 3, 4]] * 6, [Fraction(1, 2)] * 6, [Fraction(1, 5)] * 15
        )),
        ("neg_broken_crt_map", "CRT12_LEFT_INV", lambda: verify_crt12(lambda x: (x % 3, x % 4), lambda r3, r4: (4 * r3 + 8 * r4) % 12)),
        ("neg_wrong_prime_factor", "FACTOR_PROD_MISMATCH", lambda: verify_prime_factorization(TARGET_N, [(2, 3), (3, 1), (89, 1), (211, 1), (55871, 1), (312947216303, 1)])),
        ("neg_composite_prime_claim", "NONPRIME_FACTOR", lambda: verify_prime_factorization(90, [(2, 1), (9, 1), (5, 1)])),
        ("neg_bad_had16_dual_l1", "HAD_DUAL_L1", lambda: verify_hadamard_dual_certificate(
            had_16_3, s0, {1: Fraction(1, 3), 2: Fraction(1, 3), 3: Fraction(1, 2)}, Fraction(3, 7)
        )),
        ("neg_bad_sylvester_dual_margin", "HAD_DUAL_COL", lambda: verify_hadamard_dual_certificate(
            sylv_16, s0, {5: Fraction(1, 3), 10: Fraction(1, 3), 15: Fraction(1, 3)}, Fraction(1, 3)
        )),
        ("neg_deg3_zero_charge_claim", "W10_BAD_CHARGE", lambda: verify_w10_deg3_spectrum((-1, 0, 1))),
        ("neg_perturbed_pr27_perm", "PR27_NOT_PERM", lambda: verify_pr27_witness([1] + list(ROLLER_COASTER_N17_WITNESS[1:]))),
        ("neg_poisoned_axiom_log_propext", "LEAN_FORBIDDEN_AXIOM", lambda: validate_lean_axiom_lines(
            "\n".join(["'PetersenAndDials.p10_kg52_edges_and_regular' depends on axioms: [propext]"] + valid_axiom_log[1:]),
            EXPECTED_THEOREM_NAMES,
        )),
        ("neg_poisoned_axiom_log_choice", "LEAN_FORBIDDEN_AXIOM", lambda: validate_lean_axiom_lines(
            "\n".join(["'PetersenAndDials.p10_kg52_edges_and_regular' depends on axioms: [Classical.choice]"] + valid_axiom_log[1:]),
            EXPECTED_THEOREM_NAMES,
        )),
        ("neg_dummy_axiom_log_35x", "LEAN_AXIOM_NAME_MISMATCH", lambda: validate_lean_axiom_lines(
            "\n".join(["'dummy' does not depend on any axioms"] * EXPECTED_LEAN_THEOREMS),
            EXPECTED_THEOREM_NAMES,
        )),
        ("neg_duplicate_axiom_log", "LEAN_AXIOM_NAME_MISMATCH", lambda: validate_lean_axiom_lines(
            "\n".join([valid_axiom_log[0]] * EXPECTED_LEAN_THEOREMS),
            EXPECTED_THEOREM_NAMES,
        )),
        ("neg_short_axiom_log", "LEAN_AXIOM_COUNT", lambda: validate_lean_axiom_lines(
            "\n".join(valid_axiom_log[:-1]),
            EXPECTED_THEOREM_NAMES,
        )),
        ("neg_ast_pow_bypass", "AST_HYGIENE_FAIL", lambda: check_ast_zero_float_zero_div_zero_assert(
            Path(__file__).resolve(), source_override="x = 2 ** -1"
        )),
        ("neg_ast_truediv_bypass", "AST_HYGIENE_FAIL", lambda: check_ast_zero_float_zero_div_zero_assert(
            Path(__file__).resolve(), source_override="import operator\nx = operator.truediv(1, 2)"
        )),
        ("neg_ast_getattr_float_bypass", "AST_HYGIENE_FAIL", lambda: check_ast_zero_float_zero_div_zero_assert(
            Path(__file__).resolve(), source_override="x = getattr(__builtins__, 'float')('1.5')"
        )),
        ("neg_ast_fraction_decimal_str", "AST_HYGIENE_FAIL", lambda: check_ast_zero_float_zero_div_zero_assert(
            Path(__file__).resolve(), source_override="from fractions import Fraction\nx = Fraction('0.1')"
        )),
        ("neg_ast_builtin_pow_bypass", "AST_HYGIENE_FAIL", lambda: check_ast_zero_float_zero_div_zero_assert(
            Path(__file__).resolve(), source_override="x = pow(2, -1)"
        )),
        ("neg_ast_importlib_bypass", "AST_HYGIENE_FAIL", lambda: check_ast_zero_float_zero_div_zero_assert(
            Path(__file__).resolve(), source_override="import importlib\nx = importlib.import_module('math')"
        )),
        ("neg_ast_globals_bypass", "AST_HYGIENE_FAIL", lambda: check_ast_zero_float_zero_div_zero_assert(
            Path(__file__).resolve(), source_override="x = globals()['__builtins__']"
        )),
        ("neg_ast_dunder_truediv_bypass", "AST_HYGIENE_FAIL", lambda: check_ast_zero_float_zero_div_zero_assert(
            Path(__file__).resolve(), source_override="x = (1).__truediv__(2)"
        )),
        ("neg_ast_aliased_fraction_bypass", "AST_HYGIENE_FAIL", lambda: check_ast_zero_float_zero_div_zero_assert(
            Path(__file__).resolve(), source_override="from fractions import Fraction as F\nx = F('0.1')"
        )),
        ("neg_ast_dynamic_fraction_bypass", "AST_HYGIENE_FAIL", lambda: check_ast_zero_float_zero_div_zero_assert(
            Path(__file__).resolve(), source_override="from fractions import Fraction\ns = '0.1'\nx = Fraction(s)"
        )),
        ("neg_json_duplicate_key", "JSON_DUP_KEY", lambda: loads_strict_json(
            '{"overall_pass": false, "overall_pass": true}'
        )),
        ("neg_bool_as_int_coloring", "EDGE_COL_RANGE", lambda: verify_edge_coloring_valid(
            10, P10_EDGES, [False] + list(P10_WITNESS_4[1:]), 4
        )),
        ("neg_bool_as_int_prime_exp", "BAD_EXP", lambda: verify_prime_factorization(2, [(2, True)])),
        ("neg_c5_blossom_cut_violation", "BLOSSOM_CUT_VIOLATION", lambda: verify_c5_blossom_bounds(
            10, list(P10_EDGES), p10_adj, c5_p10, x_deg_half
        )),
        ("neg_c5_blossom_noncycle", "BLOSSOM_NOT_C5_CYCLE", lambda: verify_c5_blossom_bounds(
            5, k4_minus_e_edges, k4_minus_e_adj, [0, 1, 2, 3, 4], [Fraction(1, 3)] * 5
        )),
        ("neg_cochain_broken_cycle", "COCHAIN_NOT_GRAPH_CYCLE", lambda: verify_cochain_peeling_invariant(
            10, p10_adj, [0, 1, 2, 3, 4], [Fraction(v, 3) for v in range(10)]
        )),
        ("neg_lean_cross_binding_mismatch", "LEAN_CROSS_BIND_MISMATCH", lambda: cross_bind_lean_constants(
            mutated_parsed, p_whitney
        )),
        ("neg_lean_swapped_arm_label", "LEAN_PARSE_EDGES_LABELS", lambda: parse_lean_constants(swapped_arm_lean)),
        ("neg_lean_char_quote_strip", "LEAN_FORBIDDEN_KW", lambda: check_lean_forbidden_keywords(
            strip_lean_comments_and_strings('def q : Char := \'"\'\naxiom bogus : False\n')
        )),
        ("neg_stale_report_rejected", "REPORT_PARITY", lambda: verify_report_parity(
            "stale report 29/29 11/11",
            {
                "payload_sha256": "a" * 64,
                "core_payload_sha256": "g" * 64,
                "verifier_script_sha256": "b" * 64,
                "part_a_lean_436": {
                    "petersen_lean_sha256": "c" * 64,
                    "verify_axioms_sha256": "d" * 64,
                    "axiom_audit_log_sha256": "e" * 64,
                },
            },
            "f" * 64,
        )),
    ]
    killed: list[str] = []
    for name, expected_code, fn in controls:
        failed_closed = False
        caught_code = ""
        try:
            fn()
        except ExactVerificationError as exc:
            failed_closed = True
            caught_code = exc.code
        require_ok(failed_closed, "NEG_CONTROL_SURVIVED", f"Control {name} did not fail closed")
        require_ok(
            caught_code == expected_code,
            "NEG_CONTROL_WRONG_CODE",
            f"Control {name} failed with {caught_code}, expected {expected_code}",
        )
        killed.append(name)
    require_ok(
        len(killed) == EXPECTED_NEGATIVE_CONTROLS,
        "NEG_CONTROL_COUNT_MISMATCH",
        f"Expected {EXPECTED_NEGATIVE_CONTROLS} negative controls, got {len(killed)}",
    )
    return {"controls_total": len(controls), "controls_killed": len(killed), "killed_names": killed}


def _strip_mode_for_core_hash(payload: dict[str, Any]) -> dict[str, Any]:
    copy_payload = dict(payload)
    copy_payload.pop("payload_sha256", None)
    copy_payload.pop("core_payload_sha256", None)
    lean_part = dict(copy_payload["part_a_lean_436"])
    lean_part.pop("axiom_verification_mode", None)
    copy_payload["part_a_lean_436"] = lean_part
    return copy_payload


def compute_verdict_payload(study_dir: Path, run_live_lean: bool = False) -> dict[str, Any]:
    script_path = Path(__file__).resolve()
    ast_check = check_ast_zero_float_zero_div_zero_assert(script_path)
    p10_info = verify_petersen_and_snarks()
    aq_info = verify_aquarius_and_unit_dials()
    w_info = verify_winding_geometry()
    had_info = verify_had16_3_and_pr27()
    lean_info = verify_lean_artifacts(
        study_dir,
        whitney_coeffs=p10_info["p10_chrom_poly_coeffs_asc"],
        run_live_lean=run_live_lean,
    )
    neg_info = run_negative_controls()

    kill_gates = {
        f"lean_zero_axioms_{EXPECTED_LEAN_THEOREMS}_of_{EXPECTED_LEAN_THEOREMS}": (
            lean_info["public_theorems"] == EXPECTED_LEAN_THEOREMS
            and lean_info["axiom_audit"]["theorems_audited"] == EXPECTED_LEAN_THEOREMS
            and lean_info["axiom_audit"]["zero_axiom_theorems"] == EXPECTED_LEAN_THEOREMS
            and lean_info["axiom_audit"]["propext_count"] == 0
            and lean_info["axiom_audit"]["quot_sound_count"] == 0
            and lean_info["axiom_audit"]["classical_choice_count"] == 0
            and lean_info["lean_cross_binding_verified"] is True
        ),
        "pure_z_q_zero_float_zero_div_zero_assert": (
            ast_check["float_nodes"] == 0
            and ast_check["div_nodes"] == 0
            and ast_check["pow_nodes"] == 0
            and ast_check["assert_nodes"] == 0
        ),
        "all_negative_controls_rejected": (
            neg_info["controls_total"] == EXPECTED_NEGATIVE_CONTROLS
            and neg_info["controls_killed"] == neg_info["controls_total"]
        ),
        "p10_mod120_and_4_3_gap_verified": (
            p10_info["p10_mod120_residues"] == [0]
            and p10_info["target_n_mod120"] == 96
            and p10_info["target_n_excluded_from_Z_and_Q"] is True
            and p10_info["p10_integrality_gap_q"] == "4/3"
            and p10_info["cochain_blossom_gap_verified"] is True
        ),
        "had16_3_minus_3_7_and_pr27_verified": (
            had_info["had16_3_s0_val_d_q"] == "-3/7"
            and had_info["sylvester_s0_val_d_q"] == "-1/3"
            and had_info["sylvester_dual_verified"] is True
            and had_info["had16_3_lt_sylvester"] is True
            and had_info["pr27_t_value"] == 798783
        ),
    }
    overall_pass = all(kill_gates.values())

    payload: dict[str, Any] = {
        "schema_version": "math0.petersen_snark_unit_dials_had163.v1",
        "execution_mode": "cpu_only_pure_z_q_and_pure_init_lean436",
        "oracle_class": "exact",
        "verifier_script_sha256": hashlib.sha256(script_path.read_bytes()).hexdigest(),
        "kill_gates": kill_gates,
        "overall_pass": overall_pass,
        "ast_hygiene": ast_check,
        "part_a_lean_436": lean_info,
        "part_b_petersen_and_blanusa": p10_info,
        "part_b_aquarius_and_unit_dials": aq_info,
        "part_b_winding_geometry": w_info,
        "part_b_had16_3_and_pr27": had_info,
        "negative_controls": neg_info,
    }
    core_canon = json.dumps(_strip_mode_for_core_hash(payload), sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["core_payload_sha256"] = hashlib.sha256(core_canon).hexdigest()
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["payload_sha256"] = hashlib.sha256(canon).hexdigest()
    return payload


def verify_certificate_parity(study_dir: Path, payload: dict[str, Any], live_lean: bool) -> None:
    cert_path = study_dir.joinpath(CERT_FILE_NAME)
    require_ok(cert_path.is_file(), "MISSING_CERTIFICATE", f"{CERT_FILE_NAME} missing for --check")
    cert_bytes = cert_path.read_bytes()
    loaded = loads_strict_json(cert_bytes.decode("utf-8"))
    require_ok(
        isinstance(loaded, dict)
        and isinstance(loaded.get("part_a_lean_436"), dict)
        and loaded["part_a_lean_436"].get("axiom_verification_mode") == "live_lean_kernel_and_pinned_log",
        "CERT_MODE_MISMATCH",
        "Committed certificate must record live_lean_kernel_and_pinned_log",
    )
    if live_lean:
        require_ok(strict_json_equal(loaded, payload), "CERT_CHECK_MISMATCH", f"Rederived live payload != {CERT_FILE_NAME}")
    else:
        require_ok(
            loaded.get("core_payload_sha256") == payload.get("core_payload_sha256"),
            "CERT_CORE_MISMATCH",
            "Core payload SHA-256 mismatch against committed certificate",
        )
        require_ok(
            strict_json_equal(_strip_mode_for_core_hash(loaded), _strip_mode_for_core_hash(payload)),
            "CERT_CHECK_MISMATCH",
            f"Rederived core payload != {CERT_FILE_NAME}",
        )
    report_path = study_dir.joinpath(REPORT_FILE_NAME)
    require_ok(report_path.is_file(), "MISSING_REPORT", f"{REPORT_FILE_NAME} missing for --check")
    verify_report_parity(
        report_path.read_text(encoding="utf-8"),
        loaded,
        hashlib.sha256(cert_bytes).hexdigest(),
    )


class TestPetersenDialsExact(unittest.TestCase):
    def test_certificate_parity_and_negative_controls(self) -> None:
        rederived = compute_verdict_payload(STUDY_DIR, run_live_lean=False)
        verify_certificate_parity(STUDY_DIR, rederived, live_lean=False)
        self.assertEqual(rederived["part_a_lean_436"]["public_theorems"], EXPECTED_LEAN_THEOREMS)
        self.assertEqual(rederived["negative_controls"]["controls_killed"], EXPECTED_NEGATIVE_CONTROLS)

    def test_strict_json_bool_and_duplicate_key_rejection(self) -> None:
        self.assertFalse(strict_json_equal({"flag": True}, {"flag": 1}))
        self.assertTrue(strict_json_equal({"flag": True, "n": 1}, {"flag": True, "n": 1}))
        with self.assertRaises(ExactVerificationError) as ctx_dup:
            loads_strict_json('{"overall_pass": false, "overall_pass": true}')
        self.assertEqual(ctx_dup.exception.code, "JSON_DUP_KEY")
        with self.assertRaises(ExactVerificationError) as ctx_flt:
            loads_strict_json('{"x": 1.5}')
        self.assertEqual(ctx_flt.exception.code, "JSON_FLOAT_FORBIDDEN")

    def test_blanusa_and_c5_blossom_controls(self) -> None:
        edges, adj = build_blanusa_first_snark()
        self.assertEqual(len(edges), 27)
        girth_info = check_graph_girth5(18, adj)
        self.assertEqual(girth_info["girth"], 5)
        blossom = verify_cochain_peeling_and_blossom_separation(18, edges, adj, girth_info["five_cycle_witness"])
        self.assertEqual(blossom["peeled_c5_sum_q"], "5")
        self.assertEqual(blossom["x_third_c5_sum_q"], "5/3")
        self.assertTrue(blossom["degree_half_separated_5_2"])


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Pure-Z/Q & Lean 4.36.0 Exact Verifier for Petersen, Unit-Dials, Winding, & Had.16.3.")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", action="store_true", help=f"Write {CERT_FILE_NAME} from exact derivation (requires --live-lean).")
    group.add_argument("--check", action="store_true", help=f"Re-derive from scratch and assert equality with {CERT_FILE_NAME} and {REPORT_FILE_NAME} (default).")
    group.add_argument("--test", action="store_true", help="Run unittest suite including negative controls.")
    parser.add_argument("--live-lean", action="store_true", help="Execute live lake build + leanchecker --fresh + VerifyAxioms.lean.")
    parser.add_argument("--json", action="store_true", dest="json_out", help="Emit full JSON certificate payload instead of summary.")
    args = parser.parse_args(argv)

    if args.test:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestPetersenDialsExact)
        res = unittest.TextTestRunner(verbosity=2).run(suite)
        return 0 if res.wasSuccessful() else 1

    if args.write:
        require_ok(args.live_lean, "WRITE_REQUIRES_LIVE_LEAN", "--write requires --live-lean to seal live kernel mode")

    payload = compute_verdict_payload(STUDY_DIR, run_live_lean=args.live_lean)
    cert_path = STUDY_DIR.joinpath(CERT_FILE_NAME)
    if args.write:
        cert_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    else:
        verify_certificate_parity(STUDY_DIR, payload, live_lean=args.live_lean)

    if args.json_out:
        sys.stdout.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    else:
        summary = {
            "axiom_verification_mode": payload["part_a_lean_436"]["axiom_verification_mode"],
            "core_payload_sha256": payload["core_payload_sha256"],
            "had16_3_s0_val_d_q": payload["part_b_had16_3_and_pr27"]["had16_3_s0_val_d_q"],
            "lean_theorems_zero_axioms": payload["part_a_lean_436"]["axiom_audit"]["zero_axiom_theorems"],
            "negative_controls_killed": payload["negative_controls"]["controls_killed"],
            "overall_pass": payload["overall_pass"],
            "p10_integrality_gap_q": payload["part_b_petersen_and_blanusa"]["p10_integrality_gap_q"],
            "payload_sha256": payload["payload_sha256"],
        }
        sys.stdout.write(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
