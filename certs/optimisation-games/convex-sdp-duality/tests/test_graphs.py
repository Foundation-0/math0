"""Algebra, primal-dual feasibility and discrete witnesses for the graph examples."""

import sys
import unittest
from copy import deepcopy
from fractions import Fraction
from math import isqrt
from pathlib import Path

if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import graphs


class RealFields(unittest.TestCase):
    def test_square_root_sign_at_high_precision(self):
        r = graphs._element("c5", (0, 1))
        self.assertEqual(r * r, 5)
        self.assertEqual(1 / r, r / 5)
        scale = 1 << 160
        k = isqrt(5 * scale * scale)
        self.assertLess(Fraction(k, scale), r)
        self.assertLess(r, Fraction(k + 1, scale))
        self.assertLess(5 - 3 * r, 0)

    def test_cubic_extensions(self):
        for name in ("c7", "c9"):
            with self.subTest(name=name):
                t = graphs._element(name, (0, 1, 0))
                self.assertTrue(-2 < t < Fraction(-3, 2))
                cube = t * t * t
                expected = 1 + 2 * t - t * t if name == "c7" else 3 * t - 1
                self.assertEqual(cube, expected)
                self.assertEqual((t + 1) / (1 - t) * (1 - t), t + 1)
                self.assertEqual(t / t, 1)
                self.assertGreater(t * t - 3, 0)

    def test_illegal_coordinates(self):
        for g, v in (("c5", ["1", "0"]), ("c7", ["0", "1"]), ("c9", "2/4"),
                     ("c5", [1, "0"]), ("k4", ["0", "1"]), ("k33", True)):
            with self.subTest(graph=g, coordinates=v):
                with self.assertRaises(ValueError):
                    graphs._read(g, v)


class Graphs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.records = {r["id"]: r for r in graphs.examples()}

    def test_all_witnesses(self):
        self.assertEqual(len(self.records), 11)
        for key, r in self.records.items():
            with self.subTest(key=key):
                graphs.verify(r)
                # The examples attain strict complementarity.
                combined = r["x_ldl"]["d"] + r["s_ldl"]["d"]
                self.assertEqual(sum(q != "0" for q in combined), len(r["x"]))

    def test_max_cut_values_and_gaps(self):
        sqrt5 = graphs._element("c5", (0, 1))
        targets = {"c3": (2, Fraction(9, 4)), "c5": (4, 5 * (5 + sqrt5) / 8),
                   "k4": (4, 4), "k33": (9, 9), "petersen": (12, Fraction(25, 2))}
        for n in (7, 9):
            t = graphs._element(f"c{n}", (0, 1, 0))
            targets[f"c{n}"] = (n - 1, n * (2 - t) / 4)
        for name, (mc, optimum) in targets.items():
            with self.subTest(graph=name):
                r = self.records["gw-" + name]
                self.assertEqual(r["max_cut"], mc)
                self.assertEqual(graphs._read(name, r["value"]), optimum)
                self.assertEqual(optimum > mc, name not in {"k4", "k33"})

    def test_sandwich_values(self):
        for n in (5, 7, 9):
            name = f"c{n}"
            r = self.records["theta-" + name]
            value = graphs._read(name, r["value"])
            self.assertEqual((r["alpha"], r["chi"]), (n // 2, n // 2 + 1))
            self.assertTrue(r["alpha"] < value < r["chi"])
            if n == 5:
                self.assertEqual(value * value, 5)
            else:
                t = graphs._element(name, (0, 1, 0))
                self.assertEqual(value * (2 - t), -n * t)
        r = self.records["theta-petersen"]
        self.assertEqual((r["alpha"], r["value"], r["chi"]), (4, "4", 5))

    def test_alternative_optimal_witnesses(self):
        r = deepcopy(self.records["gw-c5"])
        r["cut"] = [i for i in range(5) if i not in r["cut"]]
        graphs.verify(r)
        r = deepcopy(self.records["theta-c7"])
        r["stable"] = [1, 3, 5]
        r["color"] = [3 - i for i in r["color"]]
        graphs.verify(r)

    def test_inferior_discrete_solutions(self):
        r = dict(self.records["gw-k4"], cut=[0], max_cut=3)
        with self.assertRaisesRegex(ValueError, "larger cut"):
            graphs.verify(r)
        r = dict(self.records["theta-petersen"], stable=[0, 1, 2], alpha=3)
        with self.assertRaisesRegex(ValueError, "larger independent"):
            graphs.verify(r)
        r = dict(self.records["theta-c5"], color=[0, 1, 0, 1, 2])
        with self.assertRaisesRegex(ValueError, "color conflict"):
            graphs.verify(r)

    def test_forged_matrices_and_objectives(self):
        r = deepcopy(self.records["theta-c9"])
        r["s_ldl"]["d"][0] = ["0", "1", "0"]
        with self.assertRaisesRegex(ValueError, "negative"):
            graphs.verify(r)
        r = deepcopy(self.records["gw-petersen"])
        r["x"][0][1] = "1"
        with self.assertRaisesRegex(ValueError, "asymmetric"):
            graphs.verify(r)
        r = dict(self.records["gw-c5"], value=["25/8", "-5/8"])
        with self.assertRaisesRegex(ValueError, "objectives"):
            graphs.verify(r)


if __name__ == "__main__":
    unittest.main()
