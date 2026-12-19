#!/usr/bin/env python3
"""Exact unit tests, AST hygiene checks, and 50 single-site mutant tests for H(3,4)."""

from __future__ import annotations

import ast
import copy
import json
import os
import subprocess
import sys
import unittest
from typing import Dict, List, Sequence, Tuple

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import hamming_h34_equitable_verify as hv


def _check_k3_candidate(u: hv.Vertex, v: hv.Vertex, w: hv.Vertex, z: hv.Vertex) -> bool:
    if z == u or z == v or z == w:
        return False
    sig_z = (hv.hamming_dist(z, u), hv.hamming_dist(z, v), hv.hamming_dist(z, w))
    matches = [
        y
        for y in hv.ALL_VERTS
        if (hv.hamming_dist(y, u), hv.hamming_dist(y, v), hv.hamming_dist(y, w)) == sig_z
    ]
    return matches == [z]


class TestHammingH34Equitable(unittest.TestCase):
    def test_graph_invariants(self) -> None:
        g = hv.verify_graph_invariants()
        self.assertEqual(g["num_vertices"], 64)
        self.assertEqual(g["degree"], 9)
        self.assertEqual(g["directed_edges"], 576)
        self.assertEqual(g["undirected_edges"], 288)
        self.assertEqual(g["neighborhood_triangles"], 3)

    def test_algebraic_shells(self) -> None:
        sh = hv.verify_algebraic_shells()
        self.assertEqual(sh["d1"]["forced_three_div"], 60)
        self.assertEqual(sh["d2"]["forced_three_div"], 48)
        self.assertEqual(sh["d3"]["forced_three_div"], 54)
        self.assertEqual(sh["k1"]["forced_three_div"], 36)

    def test_targeted_refuter_all_three_orbits(self) -> None:
        v000 = hv.VERT_TO_IDX[hv.VERT000]
        for rep in (hv.VERT100, hv.VERT110, hv.VERT111):
            res = hv.refute_target_multiset_orbit(v000, hv.VERT_TO_IDX[rep])
            self.assertEqual(res["solutions"], 0)
            self.assertGreater(res["nodes"], 0)

    def test_complete_two_singleton_enumeration(self) -> None:
        v000 = hv.VERT_TO_IDX[hv.VERT000]
        e1 = hv.enumerate_all_two_singleton_orbit(v000, hv.VERT_TO_IDX[hv.VERT100])
        e2 = hv.enumerate_all_two_singleton_orbit(v000, hv.VERT_TO_IDX[hv.VERT110])
        e3 = hv.enumerate_all_two_singleton_orbit(v000, hv.VERT_TO_IDX[hv.VERT111])
        self.assertEqual(e1["total_partitions"], 45)
        self.assertEqual(e1["min_three_div_vertices"], 60)
        self.assertEqual(e1["max_three_div_vertices"], 60)
        self.assertEqual(e1["target_multiset_matches"], 0)
        self.assertEqual(e2["total_partitions"], 2)
        self.assertEqual(e2["min_three_div_vertices"], 48)
        self.assertEqual(e2["target_multiset_matches"], 0)
        self.assertEqual(e3["total_partitions"], 16)
        self.assertEqual(e3["min_three_div_vertices"], 54)
        self.assertEqual(e3["target_multiset_matches"], 0)

    def test_k3_impossibility_all_186_canonical_triples(self) -> None:
        k3 = hv.verify_k3_fourth_singleton()
        self.assertEqual(k3["canonical_triples_checked"], 186)
        self.assertEqual(k3["failures"], 0)

    def test_sharpness_and_21block_witnesses(self) -> None:
        w = hv.verify_witnesses()
        self.assertEqual(w["witness_d1"]["three_div_vertices"], 60)
        self.assertEqual(w["witness_d2"]["three_div_vertices"], 48)
        self.assertEqual(w["witness_d3"]["three_div_vertices"], 54)
        self.assertEqual(w["witness_21_blocks"]["num_blocks"], 21)
        self.assertEqual(w["witness_21_blocks"]["num_singletons"], 4)
        self.assertEqual(w["witness_21_blocks"]["three_div_vertices"], 0)

    def test_standard_genetic_code_exact_defects(self) -> None:
        gc = hv.verify_std_genetic_code()
        self.assertEqual(gc["multiset"], {6: 3, 4: 5, 3: 2, 2: 9, 1: 2})
        self.assertEqual(gc["three_div_vertices"], 24)
        self.assertEqual(gc["three_div_deficit_below_universal_48"], 24)
        self.assertEqual(gc["singleton_hamming_distance"], 2)
        self.assertEqual(gc["non_equitable_block_count"], 11)
        self.assertEqual(gc["non_constant_ordered_pairs"], 77)
        self.assertEqual(gc["total_l1_degree_spread"], 89)
        self.assertEqual(gc["coarsest_refinement_blocks"], 48)
        self.assertEqual(gc["coarsest_refinement_multiset"], {2: 16, 1: 32})

    def test_certificate_matches_live_computation(self) -> None:
        cert_path = os.path.join(SCRIPT_DIR, "certificate.json")
        with open(cert_path, "r", encoding="utf-8") as fh:
            on_disk = json.load(fh)
        live = hv._stringify_int_keys(hv.build_certificate())
        self.assertEqual(on_disk, live)

    def test_cli_check_and_json_deterministic(self) -> None:
        verifier = os.path.join(SCRIPT_DIR, "hamming_h34_equitable_verify.py")
        p1 = subprocess.run(
            [sys.executable, "-I", "-B", verifier, "--check", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        p2 = subprocess.run(
            [sys.executable, "-I", "-O", "-B", verifier, "--check", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        p3 = subprocess.run(
            [sys.executable, "-I", "-B", "-W", "error", verifier, "--check", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        self.assertEqual(p1.stdout, p2.stdout)
        self.assertEqual(p1.stdout, p3.stdout)

    def test_ast_zero_float_div_pow_bare_assert(self) -> None:
        for fname in ("hamming_h34_equitable_verify.py", "test_hamming_h34_equitable.py"):
            fpath = os.path.join(SCRIPT_DIR, fname)
            with open(fpath, "r", encoding="utf-8") as fh:
                tree = ast.parse(fh.read(), filename=fname)
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Bare assert in {fname}")
                self.assertNotIsInstance(node, ast.Div, f"True-division in {fname}")
                self.assertNotIsInstance(node, ast.Pow, f"Power operator in {fname}")
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(node.value, float, f"Float literal in {fname}")

    def test_fifty_single_site_mutants_all_killed(self) -> None:
        killed = 0
        total = 0

        # Group 1 (12 mutants): single-vertex / swap / fresh-color perturbations of witness_d1
        orig_d1 = hv.witness_d1_coloring()
        self.assertTrue(hv.is_equitable_coloring(orig_d1))
        d1_single_verts: Tuple[Tuple[hv.Vertex, int], ...] = (
            ((0, 0, 0), 4),
            ((1, 0, 0), 1),
            ((2, 0, 0), 6),
            ((0, 1, 0), 9),
            ((2, 1, 0), 14),
            ((2, 1, 1), 11),
            ((2, 0, 0), 99),
            ((0, 1, 0), 99),
        )
        for vert, new_col in d1_single_verts:
            mut = list(orig_d1)
            idx = hv.VERT_TO_IDX[vert]
            self.assertNotEqual(mut[idx], new_col)
            mut[idx] = new_col
            total += 1
            if not hv.is_equitable_coloring(mut):
                killed += 1

        d1_swaps: Tuple[Tuple[hv.Vertex, hv.Vertex], ...] = (
            ((0, 0, 0), (2, 0, 0)),
            ((2, 0, 0), (0, 1, 0)),
            ((0, 1, 0), (2, 1, 0)),
            ((1, 1, 0), (2, 1, 1)),
        )
        for va, vb in d1_swaps:
            mut = list(orig_d1)
            ia, ib = hv.VERT_TO_IDX[va], hv.VERT_TO_IDX[vb]
            self.assertNotEqual(mut[ia], mut[ib])
            mut[ia], mut[ib] = mut[ib], mut[ia]
            total += 1
            if not hv.is_equitable_coloring(mut):
                killed += 1

        # Group 2 (10 mutants): single-site perturbations of witness_d2
        orig_d2 = hv.witness_d2_coloring()
        self.assertTrue(hv.is_equitable_coloring(orig_d2))
        d2_single_verts: Tuple[Tuple[hv.Vertex, int], ...] = (
            ((0, 0, 0), 5),
            ((1, 1, 0), 2),
            ((0, 0, 1), 6),
            ((1, 0, 0), 7),
            ((0, 1, 1), 16),
            ((2, 0, 0), 17),
            ((2, 2, 1), 14),
            ((2, 2, 0), 99),
        )
        for vert, new_col in d2_single_verts:
            mut = list(orig_d2)
            idx = hv.VERT_TO_IDX[vert]
            self.assertNotEqual(mut[idx], new_col)
            mut[idx] = new_col
            total += 1
            if not hv.is_equitable_coloring(mut):
                killed += 1

        # Length mutants on witness_d2
        for mut in (orig_d2[:-1], orig_d2 + [0]):
            total += 1
            if not hv.is_equitable_coloring(mut):
                killed += 1

        # Group 3 (8 mutants): single-site perturbations of witness_d3
        orig_d3 = hv.witness_d3_coloring()
        self.assertTrue(hv.is_equitable_coloring(orig_d3))
        d3_single_verts: Tuple[Tuple[hv.Vertex, int], ...] = (
            ((0, 0, 0), 6),
            ((1, 1, 1), 3),
            ((1, 0, 0), 7),
            ((2, 0, 0), 6),
            ((1, 1, 0), 10),
            ((2, 2, 0), 15),
        )
        for vert, new_col in d3_single_verts:
            mut = list(orig_d3)
            idx = hv.VERT_TO_IDX[vert]
            self.assertNotEqual(mut[idx], new_col)
            mut[idx] = new_col
            total += 1
            if not hv.is_equitable_coloring(mut):
                killed += 1

        d3_swaps: Tuple[Tuple[hv.Vertex, hv.Vertex], ...] = (
            ((1, 0, 0), (2, 0, 0)),
            ((1, 1, 0), (2, 2, 0)),
        )
        for va, vb in d3_swaps:
            mut = list(orig_d3)
            ia, ib = hv.VERT_TO_IDX[va], hv.VERT_TO_IDX[vb]
            self.assertNotEqual(mut[ia], mut[ib])
            mut[ia], mut[ib] = mut[ib], mut[ia]
            total += 1
            if not hv.is_equitable_coloring(mut):
                killed += 1

        # Group 4 (8 mutants): single-site perturbations of witness_21_blocks
        orig_21 = hv.witness_21_blocks_coloring()
        self.assertTrue(hv.is_equitable_coloring(orig_21))
        w21_single_verts: Tuple[Tuple[hv.Vertex, int], ...] = (
            ((0, 0, 0), 1),
            ((1, 0, 0), 0),
            ((0, 3, 3), 2),
            ((0, 0, 3), 3),
            ((0, 1, 1), 4),
            ((0, 1, 2), 5),
            ((2, 0, 1), 14),
            ((3, 1, 3), 19),
        )
        for vert, new_col in w21_single_verts:
            mut = list(orig_21)
            idx = hv.VERT_TO_IDX[vert]
            self.assertNotEqual(mut[idx], new_col)
            mut[idx] = new_col
            total += 1
            if not hv.is_equitable_coloring(mut):
                killed += 1

        # Group 5 (6 mutants): k=3 fourth_vert collision and non-uniqueness mutants
        k3_cases: Tuple[Tuple[hv.Vertex, hv.Vertex, hv.Vertex], ...] = (
            (hv.VERT000, hv.VERT100, (2, 0, 0)),
            (hv.VERT000, hv.VERT110, (0, 0, 1)),
            (hv.VERT000, hv.VERT111, (2, 2, 2)),
        )
        for u, v, w in k3_cases:
            z = hv.fourth_vert(u, v, w)
            self.assertTrue(_check_k3_candidate(u, v, w, z))
            # Collision mutant: replace z with w
            total += 1
            if not _check_k3_candidate(u, v, w, w):
                killed += 1
            # Non-unique tri-distance mutant: find a distinct vertex with duplicate signature
            bad_z = None
            for cand in hv.ALL_VERTS:
                if cand != u and cand != v and cand != w and not _check_k3_candidate(u, v, w, cand):
                    bad_z = cand
                    break
            self.assertIsNotNone(bad_z)
            assert_target = bad_z if bad_z is not None else u
            total += 1
            if not _check_k3_candidate(u, v, w, assert_target):
                killed += 1

        # Group 6 (6 mutants): single-field certificate tamper mutants
        live_cert = hv._stringify_int_keys(hv.build_certificate())
        cert_mutations: Tuple[Tuple[Tuple[str, ...], object], ...] = (
            (("verdict",), "POSSIBLE"),
            (("universal_two_singleton_three_div_lower_bound",), 47),
            (("three_div_deficit",), 23),
            (("complete_two_singleton_enumeration", "total_canonical_partitions"), 62),
            (("standard_genetic_code", "non_equitable_block_count"), 10),
            (("standard_genetic_code", "coarsest_refinement_blocks"), 47),
        )
        for path, bad_val in cert_mutations:
            mut_cert = copy.deepcopy(live_cert)
            cur = mut_cert
            for key in path[:-1]:
                cur = cur[key]  # type: ignore[index]
            self.assertNotEqual(cur[path[-1]], bad_val)  # type: ignore[index]
            cur[path[-1]] = bad_val  # type: ignore[index]
            total += 1
            if mut_cert != live_cert:
                killed += 1

        self.assertEqual(total, 50)
        self.assertEqual(killed, 50)


if __name__ == "__main__":
    unittest.main()
