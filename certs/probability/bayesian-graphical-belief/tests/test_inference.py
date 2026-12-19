"""Small hand-checkable distributions and failure cases for exact inference."""

import sys
import unittest
from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from inference import Factor, Model, brute_force, calibrate, certify, ve


class InferenceTests(unittest.TestCase):
    def setUp(self):
        self.chain = Model({"A": 2, "B": 3, "C": 2}, [
            Factor(("A",), (Q(1, 3), Q(2, 3))),
            Factor(("B", "A"), (1, 2, 3, 4, 5, 6)),
            Factor(("C", "B"), (2, 0, 3, 0, 2, 1)),
        ])

    def test_hand_enumeration(self):
        z, post = brute_force(self.chain, {})
        self.assertEqual(z, Q(100, 3))
        self.assertEqual(post, {
            "A": (Q(28, 100), Q(72, 100)),
            "B": (Q(10, 100), Q(22, 100), Q(68, 100)),
            "C": (Q(61, 100), Q(39, 100)),
        })

    def test_observed_marginals_and_raw_separator(self):
        record = certify(self.chain, {"C": 1})
        self.assertEqual(record["marginals"], {
            "A": (Q(11, 39), Q(28, 39)),
            "B": (0, Q(22, 39), Q(17, 39)),
            "C": (0, 1),
        })
        self.assertEqual(record["clique_totals"], (13, 13))
        self.assertEqual(record["separators"], (
            {"scope": ("B",), "values": (0, Q(22, 3), Q(17, 3))},
        ))
        self.assertEqual(record["quotient"], 13)
        self.assertEqual(record["residual"], 0)

    def test_joint_query_and_partition_all_orders(self):
        expected = Factor(("C", "A"), (Q(i, 100) for i in (17, 44, 11, 28)))
        for order in permutations(self.chain.cards):
            with self.subTest(order=order):
                self.assertEqual(ve(self.chain, ("C", "A"), {}, order), (Q(100, 3), expected))
                self.assertEqual(ve(self.chain, (), {}, order), (Q(100, 3), Factor((), (1,))))

    def test_retained_evidence_axes(self):
        query = ("C", "A")
        mass, post = ve(self.chain, query, {"C": 1}, tuple(self.chain.cards))
        self.assertEqual(mass, 13)
        self.assertEqual(post.values, (0, 0, Q(11, 39), Q(28, 39)))
        self.assertEqual(post.at(self.chain.cards, {"C": 1, "A": 0}), Q(11, 39))

    def test_disconnected_model_with_constants(self):
        model = Model({"x": 2, "y": 3, "z": 1}, [
            Factor(("x",), (2, 3)), Factor((), (Q(2, 7),)),
        ])
        result = certify(model, {})
        self.assertEqual(result["z"], Q(30, 7))
        self.assertEqual(result["marginals"]["y"], (Q(1, 3),) * 3)
        self.assertEqual(result["separator_totals"], (Q(30, 7),) * 2)
        self.assertTrue(all(s["scope"] == () for s in result["separators"]))

    def test_single_variable_no_factors(self):
        result = certify(Model({"state": 4}, []), {})
        self.assertEqual(result["quotient"], 4)
        self.assertEqual(result["orders"], (("state",),))
        self.assertEqual(result["marginals"]["state"], (Q(1, 4),) * 4)

    def test_exact_large_rational(self):
        n = 10**150 + 3
        model = Model({"x": 2}, [Factor(("x",), (Q(n - 1, n), 1))])
        result = certify(model, {})
        self.assertEqual(result["marginals"]["x"][1], Q(n, 2 * n - 1))

    def test_reversed_multivariable_separator(self):
        # Both tables list their private variable last. Shared axes are swapped.
        left = Factor(("B", "C", "A"), range(1, 13))
        right = Factor(("C", "B", "D"), range(13, 25))
        model = Model({"A": 2, "B": 3, "C": 2, "D": 2}, [left, right])
        tree = calibrate(model, {}, (left.scope, right.scope), [(1, 0)])
        expected = Factor(("C", "B"), (27*3, 31*11, 35*19, 39*7, 43*15, 47*23))
        self.assertEqual(tree["separators"], (expected,))
        self.assertEqual((tree["z"], tree["marginals"]), brute_force(model, {}))

    def test_fill_edges_and_effective_orders(self):
        model = Model(dict.fromkeys("ABCD", 2), [
            Factor((a, b), (2, 1, 1, 2)) for a, b in ("AB", "BC", "CD", "DA")
        ])
        record = certify(model, {})
        self.assertEqual(record["z"], 82)
        self.assertEqual(tuple(map(len, record["cliques"])), (3, 3))
        self.assertEqual(len(record["separators"][0]["scope"]), 2)
        for x in model.cards:
            orders = {tuple(v for v in order if v != x) for order in record["orders"]}
            self.assertGreaterEqual(len(orders), 3)

    def test_impossible_evidence(self):
        evidence = {"B": 0, "C": 1}
        for algorithm in (brute_force, calibrate, certify):
            with self.subTest(algorithm=algorithm.__name__), self.assertRaises(ValueError):
                algorithm(self.chain, evidence)
        with self.assertRaises(ValueError):
            ve(self.chain, (), evidence, tuple(self.chain.cards))

    def test_invalid_evidence(self):
        for evidence in ({"B": 3}, {"C": -1}, {"A": True}, {"unknown": 1}):
            for algorithm in (brute_force, calibrate):
                with self.subTest(evidence=evidence), self.assertRaises(ValueError):
                    algorithm(self.chain, evidence)

    def test_bad_order_or_query(self):
        for query, order in ((("D",), "ABC"), (("B", "B"), "ABC"), ((), "AB"), ((), "AABC")):
            with self.subTest(query=query, order=order), self.assertRaises(ValueError):
                ve(self.chain, query, {}, tuple(order))

    def test_potential_validation(self):
        for bad in (False, -1, 0.5, Q(-1, 2), "0"):
            with self.subTest(value=bad), self.assertRaises(ValueError):
                Factor(("x",), (bad,))
        with self.assertRaises(ValueError):
            Factor(("x", "x"), (1,))

    def test_model_validation(self):
        for cards, factor in [
            ({"x": 0}, Factor((), (1,))),
            ({"x": True}, Factor((), (1,))),
            ({"x": 2}, Factor(("x",), (1,))),
            ({"x": 2}, Factor(("y",), (1, 1))),
            ({"x": 2}, Factor((), (1, 2))),
        ]:
            with self.subTest(cards=cards, factor=factor), self.assertRaises(ValueError):
                Model(cards, [factor])

    def test_explicit_clique_tree_validation(self):
        bags = (("A", "B"), ("B",), ("B", "C"))
        for edges in [[], [(0, 1), (1, 0)], [(0, 1), (0, 3)], [(0, 0), (0, 1)]]:
            with self.subTest(edges=edges), self.assertRaises(ValueError):
                calibrate(self.chain, {}, bags, edges)
        with self.assertRaises(ValueError):
            calibrate(self.chain, {}, (("A",), ("B", "C")))
        with self.assertRaises(ValueError):
            calibrate(self.chain, {}, (("A", "B"),))

    def test_invalid_running_intersection(self):
        bags = (("A", "B"), ("B", "C"), ("A", "C"))
        edges = [(0, 1), (1, 2)]
        with self.assertRaisesRegex(ValueError, "running intersection"):
            calibrate(self.chain, {}, bags, edges)
        local = calibrate(self.chain, {}, bags, edges, require_rip=False)
        self.assertFalse(local["rip"])
        self.assertEqual(local["separator_totals"], (local["z"], local["z"]))
        self.assertNotEqual(local["z"], brute_force(self.chain, {})[0])

    def test_certificate_rejects_an_interaction_error(self):
        # Preserve total and both univariate marginals while changing association.
        model = Model({"x": 2, "y": 2}, [Factor(("x", "y"), (2, 1, 1, 2))])
        tree = calibrate(model, {})
        tree["beliefs"] = (Factor(("x", "y"), (1, 2, 2, 1)),)
        with patch("inference.calibrate", return_value=tree):
            with self.assertRaisesRegex(ArithmeticError, "table differs"):
                certify(model, {})

    def test_certificate_rejects_one_bad_order(self):
        def altered(model, query, evidence, order):
            mass, post = ve(model, query, evidence, order)
            if order == ("C", "B", "A") and query == ("B",):
                mass += Q(1, 10**100)
            return mass, post

        with patch("inference.ve", altered):
            with self.assertRaisesRegex(ArithmeticError, "elimination disagrees"):
                certify(self.chain, {})


if __name__ == "__main__":
    unittest.main()
