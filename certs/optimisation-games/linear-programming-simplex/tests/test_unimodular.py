"""Check exhaustive enumeration, signed paths and the strict integrality gap."""

from copy import deepcopy
from fractions import Fraction
from math import comb
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import unimodular


class UnimodularityTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.examples = {r["name"]: r for r in unimodular.records()}

    def test_exhaustive_counts(self):
        expected = {
            "incidence": (20, 5, "37"),
            "network": (30, 22, "29"),
            "interval": (38, 23, "23"),
            "odd-cycle": (14, 5, "1/2"),
        }
        self.assertEqual(self.examples.keys(), expected.keys())
        for name, record in self.examples.items():
            with self.subTest(name=name):
                unimodular.verify(record)
                m, n = len(record["b"]), len(record["c"])
                self.assertEqual(
                    [len(group) for group in record["minors"]],
                    [comb(m, k) * comb(n, k) for k in range(1, min(m, n) + 1)],
                )
                count, vertices, value = expected[name]
                self.assertEqual(record["bases"], count)
                self.assertEqual(len(set(map(tuple, record["vertices"]))), vertices)
                self.assertEqual(record["optimum"], value)

    def test_integral_vertices(self):
        for name in ("incidence", "network", "interval"):
            record = self.examples[name]
            self.assertIs(record["tu"], True)
            self.assertEqual({d for group in record["minors"] for d in group}, {-1, 0, 1})
            for x in record["vertices"]:
                self.assertTrue(all(Fraction(v).denominator == 1 for v in x))
            self.assertEqual(record["integer_optimum"], record["optimum"])

    def test_incidence_and_intervals(self):
        for column in zip(*self.examples["incidence"]["A"]):
            self.assertEqual(sorted(column), [-1, 0, 0, 1])
        for column in zip(*self.examples["interval"]["A"]):
            self.assertRegex("".join(map(str, column)), r"^0*1+0*$")

    def test_signed_tree_paths(self):
        # The root row omitted during construction must also have the right balance.
        tree = [[1, 0, 0, 0], [-1, -1, 1, 0], [0, 1, 0, 0],
                [0, 0, -1, -1], [0, 0, 0, 1]]
        endpoints = [(0, 2), (0, 3), (0, 4), (2, 3), (2, 4)]
        paths = list(zip(*self.examples["network"]["A"]))
        self.assertIn((1, 0, 1, -1), paths)
        for path, (start, end) in zip(paths, endpoints, strict=True):
            balance = [sum(a * b for a, b in zip(row, path, strict=True)) for row in tree]
            self.assertEqual(balance, [int(i == start) - int(i == end) for i in range(5)])

    def test_triangle_obstruction(self):
        record = self.examples["odd-cycle"]
        self.assertIs(record["tu"], False)
        self.assertEqual(record["minors"][-1], [2])
        self.assertEqual(record["integer_optimum"], "1/3")
        self.assertLess(Fraction(record["integer_optimum"]), Fraction(record["optimum"]))
        winners = [x for x in record["vertices"] if sum(map(Fraction, x)) / 3 == Fraction(1, 2)]
        self.assertEqual(winners, [["1/2"] * 3])

    def test_singular_and_fractional_bases(self):
        self.assertEqual(unimodular._eliminate([[1, 2], [2, 4]], [1, 2]), (0, None))
        self.assertEqual(unimodular._eliminate([[0, 2], [1, 1]], [1, 2]),
                         (-2, (Fraction(3, 2), Fraction(1, 2))))

    def test_malformed_records(self):
        original = self.examples["odd-cycle"]
        for bad in (None, [], {}, {**original, "name": []}, {**original, "extra": 1},
                    {**original, "tu": 0}, {**original, "bases": 14.0},
                    {**original, "optimum": "2/4"}, {**original, "integer_optimum": "1/2"}):
            with self.assertRaises(ValueError):
                unimodular.verify(bad)
        for field, replacement in (("A", True), ("minors", 1.0), ("vertices", 0)):
            record = deepcopy(original)
            record[field][0][0] = replacement
            with self.assertRaises(ValueError):
                unimodular.verify(record)

    def test_missing_evidence(self):
        for field in ("vertices", "minors", "b", "dual"):
            record = deepcopy(self.examples["incidence"])
            record[field].pop()
            with self.assertRaises(ValueError):
                unimodular.verify(record)


if __name__ == "__main__":
    unittest.main()
