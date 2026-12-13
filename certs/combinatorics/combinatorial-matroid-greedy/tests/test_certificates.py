"""Matroid identities checked using independent descriptions of small examples."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from matroid.core import (CertificateError, certify_axioms, certify_greedy, dual_table,
                          graphic_rank, greedy_failure, indices, intersection, linear_rank,
                          rank_closure, transversal_rank)
from matroid.corpus import PARITY, inputs, rank_table, records
from matroid.minors import minor


class Axioms(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tables = {}
        for name, spec in inputs():
            cls.tables[name] = rank_table(spec, cls.tables)

    def test_uniform_boundaries(self):
        for n in range(7):
            for k in range(n + 1):
                table = self.tables[f"U{k},{n}"]
                stats = certify_axioms(n, table)
                self.assertEqual(stats["bases"], comb(n, k))
                self.assertEqual(len(stats["circuits"]), comb(n, k + 1))
                self.assertEqual(stats["orders"], factorial(n))
                self.assertEqual(dual_table(table), self.tables[f"U{n-k},{n}"])

    def test_graphic_bases(self):
        # Cayley and the complete bipartite tree count.
        for name, trees in (("K4", 4**2), ("K5", 5**3), ("K3,3", 3**2 * 3**2)):
            table = self.tables[name]
            self.assertEqual(sum(s.bit_count() == r == table[-1]
                                 for s, r in enumerate(table)), trees)

    def test_graphic_incidence(self):
        for name, spec in inputs():
            if spec["type"] == "graphic":
                columns = [tuple(int(i in edge) for i in range(spec["vertices"]))
                           for edge in spec["edges"]]
                for mask, r in enumerate(self.tables[name]):
                    self.assertEqual(linear_rank(columns, 2, mask), r)

    def test_cographic_bonds(self):
        primal, dual = self.tables["K4"], self.tables["K4-dual"]
        edges = list(combinations(range(4), 2))
        bonds = {sum(1 << i for i, (u, v) in enumerate(edges)
                     if ((s >> u) ^ (s >> v)) & 1) for s in range(1, 8)}
        self.assertEqual(set(certify_axioms(6, dual)["circuits"]), bonds)
        # Reversing lexicographic edge order sends each edge to its opposite.
        for mask, r in enumerate(primal):
            self.assertEqual(dual[int(f"{mask:06b}"[::-1], 2)], r)

    def test_transversal_hall_deficiency(self):
        for name, spec in inputs():
            if spec["type"] != "transversal":
                continue
            sizes = []
            for mask in range(len(self.tables[name])):
                neighbors = 0
                for i in indices(mask):
                    neighbors |= spec["slots"][i]
                sizes.append(mask.bit_count() - neighbors.bit_count())
            for s, rank in enumerate(self.tables[name]):
                deficiency = max(d for t, d in enumerate(sizes) if t & s == t)
                self.assertEqual(rank, s.bit_count() - deficiency)

    def test_input_domains(self):
        for fn, args in (
            (linear_rank, (((1,),), 4, 1)),
            (linear_rank, (((0.1,),), 0, 1)),
            (linear_rank, (((0,), (0, 1)), 3, 3)),
            (linear_rank, (((1,),), 2, -1)),
            (graphic_rank, (2, [(0, 2)], 1)),
            (transversal_rank, ([1], 2)),
            (rank_closure, (2, {1})),
            (certify_axioms, (2, (0, 1, 1, True))),
            (certify_axioms, (2, (0, 1, 1, 0))),
            (certify_axioms, (2, (0, 0, 1, 2))),
            (certify_greedy, ((0, 1), [1.5])),
            (certify_greedy, ((0, 1), [])),
            (intersection, ([(0, 1), (0,)],)),
        ):
            with self.subTest(fn=fn.__name__, args=args), self.assertRaises(CertificateError):
                fn(*args)

    def test_genuine_rational_columns(self):
        x = Fraction(1, 10**40 + 1)
        columns = ((x, 1), (2*x, 2), (x, 1 + x))
        self.assertEqual(linear_rank(columns, 0, 3), 1)
        self.assertEqual(linear_rank(columns, 0, 7), 2)

    def test_signed_greedy_all_small_weights(self):
        ranks = self.tables["U2,4"]
        for w in product([Fraction(-2, 3), 0, Fraction(3, 5)], repeat=4):
            best = sum(sorted(w)[-2:])
            self.assertEqual(Fraction(certify_greedy(ranks, w)["value"]), best)

    def test_all_k4_orders(self):
        # Independently enumerate, without merging equal prefix states.
        ranks = self.tables["K4"]
        all_states = {(0, 0)}
        for order in permutations(range(6)):
            prefix = basis = 0
            for e in order:
                prefix |= 1 << e
                candidate = basis | (1 << e)
                if ranks[candidate] > ranks[basis]:
                    basis = candidate
                self.assertEqual(basis.bit_count(), ranks[prefix])
                all_states.add((prefix, basis))
        self.assertEqual(len(all_states), certify_axioms(6, ranks)["prefix_states"])

    def test_non_matroid(self):
        row = greedy_failure()
        self.assertEqual(row["exchange"], [1, 6])
        self.assertEqual((row["greedy_value"], row["best_value"]), (3, 4))
        with self.assertRaisesRegex(CertificateError, "augmentation"):
            certify_axioms(3, row["ranks"])

    def test_loops_and_parallel_edges(self):
        edges = [(0, 0), (2, 1), (1, 2), (0, 1)]
        table = tuple(graphic_rank(4, edges, s) for s in range(16))
        self.assertEqual(certify_axioms(4, table)["circuits"], [1, 6])
        self.assertEqual(certify_greedy(table, [99, -4, -4, -7])["basis"], 10)


class Witnesses(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = list(records())
        cls.tables = {r["name"]: r["ranks"] for r in cls.rows if r["kind"] == "matroid"}

    def test_dual_partitions(self):
        for row in self.rows:
            if row["kind"] != "intersection":
                continue
            a = row["set"]
            used = 0
            for name, part, term in zip(row["matroids"], row["parts"], row["terms"], strict=True):
                ranks = self.tables[name]
                self.assertEqual(used & part, 0)
                self.assertEqual(ranks[part], term)
                self.assertEqual(ranks[a], a.bit_count())
                used |= part
            self.assertEqual(used, len(ranks) - 1)
            self.assertEqual(sum(row["terms"]) - a.bit_count(), int(row["name"] == "parity"))

    def test_three_coordinate_gap(self):
        for x, y in combinations(PARITY, 2):
            self.assertEqual(sum(a == b for a, b in zip(x, y)), 1)
        costs = []
        for labels in product(range(3), repeat=4):
            costs.append(len({(i, triple[i]) for i, triple in zip(labels, PARITY)}))
        self.assertEqual((len(costs), min(costs), costs.count(2)), (81, 2, 3))

    def test_tight_proper_subsets(self):
        rows = {r["name"]: r for r in self.rows if r["kind"] == "intersection"}
        for name, parts in (("triangle-bound", [19, 1004]), ("mixed-fields", [15, 112])):
            self.assertEqual(rows[name]["parts"], parts)
            self.assertEqual(rows[name]["minimizers"], 1)

    def test_minor_signings_in_three_more_fields(self):
        for row in self.rows:
            if row["kind"] == "minor":
                target = minor(self.tables[row["name"]], row["element"],
                               row["operation"] == "contract")
                for p in (3, 5, 0):
                    for mask, rank in enumerate(target):
                        self.assertEqual(linear_rank(row["columns"], p, mask), rank)

    def test_minor_duality(self):
        for e in range(7):
            for contract in (False, True):
                self.assertEqual(dual_table(minor(self.tables["F7"], e, contract)),
                                 minor(self.tables["F7-dual"], e, not contract))

    def test_non_pappus_rank(self):
        table = self.tables["Non-Pappus"]
        self.assertEqual(table[448], 3)
        self.assertEqual(sum(s.bit_count() == 3 and r == 2 for s, r in enumerate(table)), 8)


if __name__ == "__main__":
    unittest.main()
