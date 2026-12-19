"""Independent numerical and structural checks for envelope certificates."""

from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import struct
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import geometry


def linear(row, point):
    return sum(Q(a) * x for a, x in zip(row, (*point, 1), strict=True))


def evaluate(poly, point):
    return max(linear(row, point) for row in poly["terms"])


def packed(x):
    return struct.unpack(">f", struct.pack(">f", float(x)))[0]


class Envelopes(unittest.TestCase):
    def test_round_trip(self):
        for row in geometry.records():
            geometry.verify(json.loads(json.dumps(row)))

    def test_convex_extrapolation_and_collinearity(self):
        row = geometry.convex([-2, -1, 0, 3], [4, 2, 0, 1])
        geometry.verify(row)
        poly = row["numerator"]
        self.assertEqual(poly["terms"], [["-2", "0"], ["1/3", "0"]])
        for x, y in ((-9, 18), (Q(-1, 4), Q(1, 2)), (1, Q(1, 3)), (12, 4)):
            self.assertEqual(evaluate(poly, (x,)), y)

    def test_simplicial_extensions(self):
        a, b = [r for r in geometry.records() if r["kind"] == "simplicial"]
        for x, y in product((-3, Q(1, 3), 0, 2), repeat=2):
            self.assertEqual(evaluate(a["numerator"], (x, y)), max(abs(x), abs(y)))
            self.assertEqual(evaluate(b["numerator"], (x, y, 7)), Q(abs(x), 2))
        a["cells"][0]["inverse"][0][0] = "100"
        with self.assertRaisesRegex(ValueError, "simplex inverse"):
            geometry.verify(a)

    def test_invalid_simplices(self):
        with self.assertRaisesRegex(ValueError, "degenerate"):
            geometry.simplicial([[(0, 0, 0), (0, 1, 1), (0, 2, 2)]])
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            geometry.simplicial([[(0, 0, 0), (0, 1, 0), (i, 0, -1)] for i in (-1, 1)])
        with self.assertRaises(ValueError):
            geometry.relu([0, 10**1024], [])

    def test_invalid_inputs(self):
        for xs, ys in (([1], [0]), ([0, 0], [0, 1]), ([0, 1, 2], [0, 1, 0])):
            with self.assertRaises(ValueError):
                geometry.convex(xs, ys)
        for units in ([[1, 2]], [[True, 2, 3]], [[1.0, 2, 3]], [[0, 0, 0]] * 13):
            with self.assertRaises(ValueError):
                geometry.relu([0, 0], units)

    def test_knot_values_alone_do_not_prove_interpolation(self):
        row = geometry.convex([0, 2], [1, 1])
        row["numerator"] = geometry.relu([-1, 1], [[1, -1, 2]])["numerator"]
        with self.assertRaisesRegex(ValueError, "missing chord"):
            geometry.verify(row)

    def test_reject_spurious_extrapolation(self):
        row = geometry.convex([0, 1], [0, 0])
        row["numerator"] = geometry.relu([0, 0], [[1, -1, 1]])["numerator"]
        with self.assertRaisesRegex(ValueError, "extraneous form"):
            geometry.verify(row)

    def test_signed_network_on_grid(self):
        for row in geometry.records():
            if row["kind"] != "relu":
                continue
            for x in product((-3, Q(-1, 3), 0, Q(2, 5), 2), repeat=len(row["affine"]) - 1):
                direct = linear(row["affine"], x)
                for unit in row["units"]:
                    direct += Q(unit[-1]) * max(0, linear(unit[:-1], x))
                self.assertEqual(evaluate(row["numerator"], x)
                                 - evaluate(row["denominator"], x), direct)

    def test_duplicate_hidden_units_and_tie_only_form(self):
        row = geometry.relu([0, 0], [[1, 0, 1], [1, 0, 1], [0, 1, 0]])
        geometry.verify(row)
        self.assertIn("mix", row["numerator"]["upper"][1])
        self.assertIn("mix", row["numerator"]["newton"][1])
        # Same function, missing the singleton switch patterns.
        row["numerator"] = geometry.relu([0, 0], [[1, 0, 2]])["numerator"]
        with self.assertRaisesRegex(ValueError, "missing switch pattern"):
            geometry.verify(row)

    def test_newton_projection_differs_from_lifted_support(self):
        row = geometry.relu([0, 0], [[1, 1, 1], [-1, 1, 1]])
        geometry.verify(row)
        poly = row["numerator"]
        self.assertEqual([t[0] for t in poly["terms"]], ["-1", "0", "0", "1"])
        self.assertIn("mix", poly["upper"][1])
        self.assertIn("point", poly["upper"][2])
        self.assertIn("mix", poly["newton"][1])
        poly["newton"][1] = {"direction": ["0"], "gap": "1"}
        with self.assertRaises(ValueError):
            geometry.verify(row)

    def test_invalid_domination(self):
        row = geometry.relu([0, 0], [[1, 1, 1], [-1, 1, 1]])
        upper = row["numerator"]["upper"]
        for mix in ([[1, "1"]], [[True, "1"]], [[0, "1/2"], [3, "1/2"]]):
            upper[2] = {"mix": mix}
            with self.assertRaises(ValueError):
                geometry.verify(row)

    def test_strict_schema(self):
        row = geometry.relu([0, 0], [])
        geometry.verify(row)
        for value in (0, False, "-0", "00", "0/2", "0/0", "0e9999999", " 0", [], None):
            row["affine"][0] = value
            with self.assertRaises(ValueError):
                geometry.verify(row)
        row["affine"][0] = "0"
        row["denominator"]["unused"] = None
        with self.assertRaises(ValueError):
            geometry.verify(row)


class Binary32(unittest.TestCase):
    def test_dyadic_cases_with_independent_rounding(self):
        # Here all source values and intermediate products fit in binary64.
        for case in geometry.records():
            if case["kind"] != "binary32":
                continue
            scores = []
            for row in case["terms"]:
                acc = 0.0
                for a, x in zip(row[:-1], case["point"], strict=True):
                    acc = packed(acc + packed(packed(Q(a)) * packed(Q(x))))
                scores.append(str(Q(packed(acc + packed(Q(row[-1]))))))
            self.assertEqual(scores, case["rounded"])

    def test_rounding_at_even_ties_and_subnormals(self):
        h = Q(1, 2 ** 24)
        tiny = Q(1, 2 ** 149)
        for sign in (-1, 1):
            for x, expected in ((1 + h, 1), (1 + 3 * h, 1 + 4 * h),
                                (tiny / 2, 0), (tiny * Q(3, 2), 2 * tiny),
                                (2 ** 128 - 2 ** 104, 2 ** 128 - 2 ** 104)):
                self.assertEqual(geometry.round32(sign * x), sign * expected)
        with self.assertRaises(ValueError):
            geometry.round32(2 ** 128 - 2 ** 103)

    def test_direct_rounding_avoids_double_rounding(self):
        x = 1 + Q(1, 2 ** 24) + Q(1, 2 ** 100)
        self.assertEqual(packed(x), 1.0)
        self.assertEqual(geometry.round32(x), 1 + Q(1, 2 ** 23))

    def test_ties_and_strict_reversal(self):
        h = Q(1, 2 ** 24)
        terms = [[0, 0, h / 2], [1, 1, -1]]
        flip = geometry.binary32(terms, [1, h])
        self.assertEqual((flip["event"], flip["winner"], flip["rounded_winner"]),
                         ("flip", 1, 0))
        self.assertEqual(geometry.binary32(terms, [1, 2 * h])["event"], "stable")
        tie = geometry.binary32([[0, 1], [1, 0]], [1 + h])
        self.assertEqual(tie["event"], "tie")
        for forged in (1, False):
            tie["rounded_winner"] = forged
            with self.assertRaises(ValueError):
                geometry.verify(tie)
        with self.assertRaises(ValueError):
            geometry.binary32([[0, 1], [1, 0]], [1])


if __name__ == "__main__":
    unittest.main()
