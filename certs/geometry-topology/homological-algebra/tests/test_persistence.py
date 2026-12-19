"""Filtered chain certificates, diagram matchings and rank-loss controls."""

from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import contrasts, experiments, integral, persistence as ph, stability
from src.persistence import Cell


class PersistenceTests(unittest.TestCase):
    def test_exact_endpoints(self):
        cases = experiments.filtrations()
        for field in experiments.FIELDS:
            for name, start, end in (("rips", "1", "2"), ("rips_changed", "9/8", "2"),
                                     ("cubical", "1", "4"), ("cubical_changed", "9/8", "31/8")):
                cert = ph.certify(cases[name], field)
                ph.verify(cases[name], field, cert)
                h1 = [bar[-2:] for bar in cert["bars"] if bar[0] == 1 and bar[-2] != bar[-1]]
                self.assertEqual(h1, [[start, end]])

    def test_coefficient_change(self):
        cases = experiments.filtrations()
        rp = cases["rp2"]
        self.assertEqual(ph.certify(rp, "Q")["low"], [-1, -1, 1])
        self.assertEqual(ph.certify(rp, "F2")["low"], [-1, -1, -1])
        c = ph.certify(cases["rational"], "Q")
        self.assertEqual(c["V"][4], [[3, "3/7"], [4, "1"]])
        self.assertEqual(c["R"][4], [[1, "17/35"]])
        self.assertEqual(ph.certify(cases["rational"], "F2")["R"][4], [[1, "1"]])

    def test_duplicate_pivot_despite_product(self):
        cells = [Cell("v", 0, 0), Cell("a", 1, 1, (("v", 1),)),
                 Cell("b", 1, 2, (("v", 1),))]
        for field in experiments.FIELDS:
            cert = ph.certify(cells, field)
            cert["V"][2] = [[2, "1"]]
            cert["R"][2] = [[0, "1"]]
            cert["low"][2] = 0
            with self.assertRaisesRegex(ValueError, "duplicate pivot"):
                ph.verify(cells, field, cert)

    def test_noncanonical_but_valid_basis(self):
        cells = [Cell("u", 0, 0), Cell("v", 0, 0)]
        cert = ph.certify(cells, "Q")
        cert["V"][1].insert(0, [0, "-7/3"])
        ph.verify(cells, "Q", cert)
        cert["V"][0].append([1, "2"])
        with self.assertRaisesRegex(ValueError, "unit upper"):
            ph.verify(cells, "Q", cert)

    def test_coefficient_validation(self):
        for value in ("+1", "01", "-0", "1.0", "0/1", "1/0", "3/3", "1e99999999", 1, True):
            with self.subTest(value=value), self.assertRaises(ValueError):
                ph.decode([[[0, value]]], 1, "Q")
        for col in ([[1, "1"], [0, "1"]], [[0, "1"], [0, "1"]], [[-1, "1"]], [[True, "1"]]):
            with self.assertRaises(ValueError):
                ph.decode([col, []], 2, "F2")

    def test_obstructions(self):
        v = Cell("v", 0, 1)
        e = Cell("e", 1, 2, (("v", 1),))
        for bad in ([e, v], [v, v], [v, Cell("u", 0, 0)], [v, Cell("b", -1, 1)],
                    [v, Cell("x", 1, 2.0)], [v, e, Cell("x", 2, 3, (("e", 1),))],
                    [v, Cell("e", 2, 2, (("v", 1),))], [v, Cell("e", 1, 2, (("v", 0),))],
                    [v, Cell("e", 1, 2, (("v", 1), ("v", -1)))]):
            with self.assertRaises(ValueError):
                ph.certify(bad, "Q")
        with self.assertRaises(ValueError):
            ph.boundary([v, Cell("e", 1, 2, (("v", Q(1, 2)),))], "F2")
        with self.assertRaises(ValueError):
            ph.certify([], "R")
        for bad in ([-1], [1], [True], [0, 2]):
            with self.assertRaises(ValueError):
                ph.reduce_bits(bad)

    def test_invalid_geometry(self):
        for points in ([[0, 1], [2]], [[0.1]], [[]]):
            with self.assertRaises(ValueError):
                ph.rips(points)
            with self.assertRaises(ValueError):
                ph.cubical(points)

    def test_empty(self):
        for field in experiments.FIELDS:
            ph.verify([], field, ph.certify([], field))
        self.assertEqual(ph.reduce_bits([]), [])


class StabilityTests(unittest.TestCase):
    def test_bounds(self):
        cases = experiments.filtrations()
        for name in experiments.STABILITY:
            a, b = cases[name], cases[name + "_changed"]
            for field in experiments.FIELDS:
                x, y = (ph.certify(c, field)["bars"] for c in (a, b))
                cert = stability.certify(a, b, x, y)
                stability.verify(a, b, x, y, cert)
                self.assertEqual((cert["distance"], cert["sup"]), ("1/8", "1/8"))
                cert["hall"] = []
                with self.assertRaisesRegex(ValueError, "Hall"):
                    stability.verify(a, b, x, y, cert)

    def test_diagonal_and_essential(self):
        # The least expensive matching sends both finite intervals to the diagonal.
        def pair(t):
            return [Cell("v", 0, 0), Cell("a", 1, t), Cell("x", 2, t + 1, (("a", 1),))]

        a, b = pair(1), pair(4)
        x, y = (ph.certify(c, "Q")["bars"] for c in (a, b))
        cert = stability.certify(a, b, x, y)
        stability.verify(a, b, x, y, cert)
        self.assertEqual(cert["distance"], "1/2")
        self.assertEqual(cert["matching"][:2], [0, 3])
        with self.assertRaisesRegex(ValueError, "no finite matching"):
            stability.certify(a, b, x, y[1:])
        with self.assertRaisesRegex(ValueError, "labelled"):
            stability.certify(a, b[1:], x, y)

    def test_permutation_oracle(self):
        # Exhaust independent small matching instances including ties.
        for shift in range(5):
            x = [[0, 0, None, "0", None], [1, 1, 2, "1", "4"], [1, 3, 4, "4", "5"]]
            y = [[0, 0, None, "1/2", None], [1, 1, 2, str(shift), str(shift + 1)]]
            costs = stability._costs(x, y)
            possible = ([costs[i][j] for i, j in enumerate(p)] for p in permutations(range(5)))
            minimum = min(max(path) for path in possible if None not in path)
            cert = stability.certify([Cell("v", 0, 0)], [Cell("v", 0, 5)], x, y)
            self.assertEqual(Q(cert["distance"]), minimum)

    def test_empty_diagrams(self):
        cert = stability.certify([], [], [], [])
        stability.verify([], [], [], [], cert)
        self.assertEqual(cert["distance"], "0")


class FloatingPointTests(unittest.TestCase):
    def test_hidden_rank_and_torsion(self):
        for power in experiments.POWERS:
            n = 2**power
            self.assertEqual(float(n + 2), float(n))
            integral_cert = integral.certify(*experiments.ill_conditioned(power))
            cells = experiments.filtrations()[f"large{power}"]
            rational = ph.certify(cells, "Q")
            contrast = contrasts.observe(power)
            contrasts.verify(power, contrast, integral_cert, rational)
            self.assertEqual(rational["R"][-1], [[1, "-2"]])
            self.assertEqual(rational["V"][-1][0], [3, str(-Q(n + 2, n))])
            self.assertEqual(integral_cert["torsion"][1], [2, n])

    def test_rank_control(self):
        self.assertEqual(contrasts._ranks(3.0, 0.0, 0.0, 4.0), (2, 2))
        self.assertEqual(contrasts.observe(4)["float_low"], [2, 1])


if __name__ == "__main__":
    unittest.main()
