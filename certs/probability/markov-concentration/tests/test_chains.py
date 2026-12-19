"""Small exact instances and attempts to forge graph witnesses."""

import sys
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from markovcert import chains


def _matrix(record):
    return [list(map(Q, row)) for row in record["P"]]


class WalkChecks(unittest.TestCase):
    def test_stochasticity(self):
        half = Q(1, 2)
        pi = [half, half]
        chains.check_chain([[0, 1], [1, 0]], pi)
        for bad in ([], [[1]], [[1], [1, 0]], [[0, 1], [1, 1]],
                    [[2, -1], [-1, 2]], [[0, 1.0], [1, 0]], [[0, True], [1, 0]]):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                chains.check_chain(bad, pi)

    def test_stationarity(self):
        flip = [[0, 1], [1, 0]]
        for bad in ([0, 1], [1, 1], [-1, 2], [Q(1, 2)], [0.5, 0.5]):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                chains.check_chain(flip, bad, reversible=False)

    def test_pivoting_and_singularity(self):
        self.assertEqual(chains.solve([[0, 2], [3, 1]], [1, 1]), [Q(1, 6), Q(1, 2)])
        with self.assertRaises(ValueError):
            chains.solve([[1, 1], [1, 1]], [0, 0])
        with self.assertRaises(ValueError):
            chains.solve([[1.0]], [1])

    def test_zero_conductance(self):
        P = [[1, 0], [0, 1]]
        self.assertEqual(chains.conductance(P, [Q(3, 4), Q(1, 4)]), (0, 2))
        with self.assertRaises(ValueError):
            chains.conductance(P, [1, 0])
        with self.assertRaises(ValueError):
            chains.hitting(P, 1)
        with self.assertRaises(ValueError):
            chains.voltage(3, [(0, 1)], 0, 2)

    def test_loops_and_nonuniform_law(self):
        P = [[Q(1, 3), Q(2, 3)], [Q(1, 2), Q(1, 2)]]
        self.assertEqual(chains.conductance(P, [Q(3, 7), Q(4, 7)]), (Q(2, 3), 1))
        self.assertEqual(chains.hitting(P, 1), [Q(3, 2), 0])

    def test_invalid_terminals_and_edges(self):
        for edges in ([(0, 1), (1, 0)], [(0, 1), (1, 1)], [(-1, 0)], [(0, 2)]):
            with self.assertRaises(ValueError):
                chains.voltage(2, edges, 0, 1)
        with self.assertRaises(ValueError):
            chains.voltage(2, [(0, 1)], 0, 0)
        with self.assertRaises(ValueError):
            chains.hitting([[1]], -1)


class Certificates(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = {r["id"]: r for r in chains.records()}

    def test_inventory(self):
        self.assertEqual(tuple(self.cases), chains.IDS)
        for name, r in self.cases.items():
            with self.subTest(name=name):
                chains.verify(r)

    def test_cuts_and_commutes(self):
        expected = {
            "path": (3, "1/3", "4", "32"),
            "cycle": (7, "1/3", "3/2", "18"),
            "barbell": (15, "1/13", "2", "52"),
            "hypercube": (15, "1/3", "5/6", "20"),
            "petersen": (31, "1/3", "4/5", "24"),
            "paley13": (63, "4/9", "14/39", "28"),
        }
        for name, answers in expected.items():
            r = self.cases[name]
            self.assertEqual((r["cut"], r["phi"], r["resistance"], r["commute"]), answers)

    def test_all_terminal_pairs(self):
        count = 0
        for name, r in self.cases.items():
            if r["kind"] != "graph":
                continue
            P, edges = _matrix(r), r["edges"]
            n = len(P)
            times = [chains.hitting(P, t) for t in range(n)]
            for u, v in combinations(range(n), 2):
                with self.subTest(name=name, u=u, v=v):
                    z = chains.voltage(n, edges, u, v)
                    self.assertEqual(times[u][v] + times[v][u], 2 * len(edges) * (z[u] - z[v]))
                    count += 1
        self.assertEqual(count, 204)

    def test_asymmetric_hits(self):
        path = self.cases["path"]
        P = _matrix(path)
        self.assertEqual(chains.hitting(P, 2)[0], 4)
        self.assertEqual(chains.hitting(P, 0)[2], 12)
        self.assertEqual(chains.voltage(5, path["edges"], 0, 2)[0], 2)

    def test_forged_polynomial(self):
        for name in ("path", "barbell", "paley13", "petersen"):
            r = deepcopy(self.cases[name])
            r["gap_poly"][-1] += 1
            with self.subTest(name=name), self.assertRaises(ValueError):
                chains.verify(r)

    def test_rational_gaps(self):
        for name, gap in (("cycle", "1/2"), ("hypercube", "2/3"), ("petersen", "2/3")):
            r = self.cases[name]
            self.assertEqual((r["gap_lo"], r["gap_hi"]), (gap, gap))

    def test_algebraic_gaps(self):
        # Each enclosure brackets the smaller root of its expected quadratic.
        for name, a, b, c in (("path", 2, -4, 1), ("barbell", 12, -19, 2),
                              ("paley13", 12, -26, 13)):
            r = self.cases[name]
            lo, hi = Q(r["gap_lo"]), Q(r["gap_hi"])
            self.assertLess(hi - lo, Q(1, 2**24))
            self.assertGreater(a * lo**2 + b * lo + c, 0)
            self.assertLess(a * hi**2 + b * hi + c, 0)

    def test_stationary_irreversible(self):
        r = self.cases["kolmogorov"]
        P, pi = _matrix(r), list(map(Q, r["pi"]))
        chains.check_chain(P, pi, reversible=False)
        with self.assertRaisesRegex(ValueError, "detailed balance"):
            chains.check_chain(P, pi)

    def test_cut_tie_and_oversize(self):
        for mask in (14, 15):
            with self.assertRaises(ValueError):
                chains.verify(dict(self.cases["cycle"], cut=mask))

    def test_forged_certificates(self):
        for field, index in (("hit_u", 1), ("hit_v", 2), ("voltage", 2), ("ray", 0)):
            r = deepcopy(self.cases["barbell"])
            r[field][index] = str(1 + Q(r[field][index]))
            with self.subTest(field=field), self.assertRaises(ValueError):
                chains.verify(r)
        r = deepcopy(self.cases["cycle"])
        r["ldl"][0][0] = "-1"
        with self.assertRaises(ValueError):
            chains.verify(r)

    def test_malformed_records(self):
        r = self.cases["path"]
        for bad in (None, [], {}, dict(r, kind="other"), dict(r, u=False),
                    dict(r, extra=True), dict(r, cut=True), dict(r, pi=["1"]),
                    dict(r, phi="2/6"), dict(r, id="cycle")):
            with self.assertRaises(ValueError):
                chains.verify(bad)


if __name__ == "__main__":
    unittest.main()
