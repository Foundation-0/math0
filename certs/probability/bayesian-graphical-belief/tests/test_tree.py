"""Exact tree propagation, clique inversion and support counterexamples."""

import sys
import unittest
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

import examples
import markov
import tree
from inference import Factor, Model, brute_force


class TreeTests(unittest.TestCase):
    def test_isolated_variable_and_constant(self):
        model = Model({"x": 3}, [Factor((), [Q(2, 5)])])
        result = tree.certify(model)
        self.assertEqual((result["diameter"], result["rounds"]), (0, 0))
        self.assertEqual(result["messages_per_round"], [])
        self.assertEqual(result["marginals"]["x"], [Q(1, 3)] * 3)
        self.assertEqual(result["partition"], Q(6, 5))
        self.assertEqual(tree.verify_map(model, {"x": 2}), Q(2, 5))
        with self.assertRaises(ValueError):
            tree.obstruction(model)

    def test_parallel_chain(self):
        result = tree.certify(examples.chain())
        self.assertEqual(result["diameter"], 11)
        self.assertEqual(result["messages_per_round"], [2] * 11)
        self.assertEqual(result["partition"], 1)
        self.assertEqual(result["map_weight"], Q(3, 5) * Q(7, 8) ** 5)

    def test_branching_and_higher_arity(self):
        for model, rounds in ((examples.branch(), 8), (examples.collider(), 5),
                              (examples.parity(), 5), (examples.alarm(), 5)):
            with self.subTest(variables=tuple(model.cards), rounds=rounds):
                result = tree.certify(model)
                z, marginals = brute_force(model, {})
                self.assertEqual(result["partition"], z)
                self.assertEqual(result["rounds"], rounds)
                self.assertEqual(sum(result["messages_per_round"]),
                                 2 * sum(len(f.scope) for f in model.factors))
                for name, row in marginals.items():
                    self.assertEqual(result["marginals"][name], list(row))
                self.assertEqual(tree.verify_map(model, result["map"]), result["map_weight"])

    def test_joint_tie_traceback(self):
        # Both B and C separately allow either mode, but their maximizing pair must differ.
        model = Model(dict.fromkeys("ABC", 2), [Factor("ABC", (0, 5, 5, 0, 0, 0, 0, 0))])
        result = tree.certify(model)
        self.assertEqual(result["map"], dict(A=0, B=0, C=1))
        self.assertEqual(result["max_marginals"], dict(A=[5, 0], B=[5, 5], C=[5, 5]))
        self.assertEqual(result["messages_per_round"], [3, 3])
        self.assertEqual(tree.verify_map(model, dict(A=0, B=1, C=0)), 5)
        with self.assertRaises(tree.NonMaximizer):
            tree.verify_map(model, dict(A=0, B=0, C=0))

    def test_forgery(self):
        model = examples.branch()
        witness = tree.obstruction(model)
        self.assertEqual(witness["states"], 288)
        self.assertEqual(witness["gap"], Q(2939, 1680))
        self.assertGreater(witness["forged_weight"], 0)
        with self.assertRaises(tree.NonMaximizer):
            tree.verify_map(model, witness["forged"])

    def test_invalid_assignments(self):
        model = Model({"x": 2}, [Factor(("x",), [1, 2])])
        for bad in ({}, {"x": 1, "other": 0}, {"x": -1}, {"x": 2}, {"x": True}, {"x": 1.0}):
            with self.subTest(assignment=bad), self.assertRaises(ValueError):
                tree.verify_map(model, bad)

    def test_zero_mass(self):
        model = Model({"x": 2}, [Factor(("x",), [0, 0])])
        with self.assertRaises(ValueError):
            tree.certify(model)
        with self.assertRaises(ValueError):
            tree.verify_map(model, {"x": 0})

    def test_graph_checks(self):
        with self.assertRaises(ValueError):
            tree.certify(examples.ring())
        # A cyclic component plus an isolate has the same edge count as a tree.
        factors = [Factor(edge, [1] * 4) for edge in ("AB", "BC", "AC")]
        with self.assertRaises(ValueError):
            tree.certify(Model(dict.fromkeys("ABCD", 2), factors))


class MarkovTests(unittest.TestCase):
    def test_recovery_from_joint(self):
        raw = [5, 6, 14, 16, 15, 18, 28, 32]
        cert = markov.from_joint(dict.fromkeys("ABC", 2), ["AB", "CB"], raw)
        self.assertEqual(cert["partition"], 134)
        self.assertEqual((cert["separations"], cert["identities"]), (1, 8))
        self.assertEqual(cert["nonclique_checks"], 2)
        terms = {"".join(t["scope"]): t["ratio"] for t in cert["interactions"]}
        self.assertEqual(terms, {"": Q(5, 134), "A": 3, "B": Q(14, 5), "C": Q(6, 5),
                                 "AB": Q(2, 3), "BC": Q(20, 21)})
        raw[-1] += 1
        with self.assertRaisesRegex(ValueError, "conditional independence"):
            markov.from_joint(dict.fromkeys("ABC", 2), ["AB", "CB"], raw)

    def test_independent_variables(self):
        cert = markov.from_joint(dict.fromkeys("ABC", 2), [], [1, 2, 3, 6, 5, 10, 15, 30])
        self.assertEqual(cert["separations"], 9)
        self.assertEqual(cert["pairwise_separations"], 3)
        self.assertEqual(cert["identities"], 60)

    def test_mixed_cardinality(self):
        cert = markov.certify(examples.branch())
        self.assertEqual(cert["separations"], 259)
        self.assertEqual(cert["identities"], 33564)
        self.assertEqual(cert["nonclique_checks"], 263)
        self.assertEqual(len(cert["interactions"]), 25)
        self.assertEqual(cert["residual"], 0)

    def test_nonbinary_clique(self):
        model = Model(dict(A=2, B=3, C=2), [Factor("ABC", range(1, 13))])
        cert = markov.certify(model)
        self.assertEqual(cert["separations"], 0)
        self.assertEqual(cert["nonclique_checks"], 0)
        self.assertEqual(len(cert["interactions"]), 12)

    def test_all_graphs_on_four_vertices(self):
        # Independently compute reachability through vertices outside the conditioning set.
        vertices = range(4)
        pairs = tuple(combinations(vertices, 2))
        for flags in product((0, 1), repeat=len(pairs)):
            edges = {edge for edge, flag in zip(pairs, flags) if flag}
            observed = list(markov._separations(4, edges))
            expected = set()
            for colors in product(range(4), repeat=4):
                a, b, c = (tuple(i for i in vertices if colors[i] == k) for k in range(3))
                if not a or not b or a >= b:
                    continue
                reachable = edges | {(j, i) for i, j in edges}
                for k in vertices:
                    if k not in c:
                        reachable |= {(i, j) for i, j in product(vertices, repeat=2)
                                      if (i, k) in reachable and (k, j) in reachable}
                if not reachable.intersection(product(a, b)):
                    expected.add((a, b, c))
            self.assertCountEqual(observed, expected)

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            markov.certify(examples.parity())
        for bad in ([0, 1], [-1, 1], [1.0, 1], [True, 1], [1], [1, 1, 1]):
            with self.subTest(weights=bad), self.assertRaises(ValueError):
                markov.from_joint({"x": 2}, [], bad)
        for edge in ("xx", "xy"):
            with self.assertRaises(ValueError):
                markov.from_joint({"x": 2}, [edge], [1, 2])

    def test_positive_and_zero_support_cycle(self):
        positive = markov.certify(examples.ring())
        witness = markov.obstruction()
        for result in (positive, witness):
            self.assertEqual(result["separations"], 2)
            self.assertEqual(result["pairwise_separations"], 2)
            self.assertEqual(result["identities"], 32)
            self.assertEqual(result["null_context_cells"], 0)
        self.assertNotIn(witness["forbidden"], witness["support"])
        self.assertCountEqual([p["edge"] for p in witness["projections"]], positive["edges"])
        for projection in witness["projections"]:
            self.assertIn(projection["source"], witness["support"])
            for variable in projection["edge"]:
                j = witness["variables"].index(variable)
                self.assertEqual(projection["source"][j], witness["forbidden"][j])


if __name__ == "__main__":
    unittest.main()
