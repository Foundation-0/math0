"""Independent small-grid checks of exact spatial certificates."""

from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from spectral import spatial


class SpatialTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = {r["id"]: r for r in spatial.records()}

    def test_catalog(self):
        self.assertEqual(len(self.cases), 13)
        self.assertEqual(tuple(self.cases), spatial.CASE_IDS)
        for name, rec in self.cases.items():
            with self.subTest(name=name):
                self.assertIsNone(spatial.verify(rec))

    def test_boundaries(self):
        for bc, expected in (("dirichlet", 4), ("periodic", 0), ("neumann", 0)):
            self.assertEqual(spatial.operator((1, 1), bc), [[expected]])
        self.assertEqual(spatial.operator((2,), "periodic"), [[2, -2], [-2, 2]])
        self.assertEqual(spatial.operator((3, 2), "neumann")[2], [0, -1, 2, 0, 0, -1])
        self.assertEqual(spatial.operator((3, 2), "periodic")[2], [-1, -1, 4, 0, 0, -2])
        self.assertEqual(spatial.operator((3,), "dirichlet", "variable")[1],
                         [Q(-5, 4), Q(3), Q(-3, 2)])

    def test_invalid_operators(self):
        for shape in (None, (), (0,), (True, 2), (1, 2, 3)):
            with self.assertRaises(ValueError):
                spatial.operator(shape, "dirichlet")
        for args in (((2,), "open"), ((2,), "neumann", "unknown"),
                     ((3, 3), "dirichlet", "centered")):
            with self.assertRaises(ValueError):
                spatial.operator(*args)

    def test_inverse_with_pivoting(self):
        self.assertEqual(spatial.inverse([[0, 2], [1, 1]]), [[Q(-1, 2), 1], [Q(1, 2), 0]])
        for a in ([], [[1, 0]], spatial.operator((5,), "periodic")):
            with self.assertRaises(ValueError):
                spatial.inverse(a)
        for value in (True, 1.0, "2"):
            with self.assertRaises(TypeError):
                spatial.inverse([[value]])

    def test_bilinear_green_identity(self):
        for r in self.cases.values():
            if "faces" not in r:
                continue
            n = len(r["rows"])
            u = [Q(i - 1, i + 2) for i in range(n)]
            v = [Q((-1) ** i, 3) for i in range(n)]
            lhs = sum(u[i] * Q(x) * v[j] for i, row in enumerate(r["matrix"])
                      for j, x in enumerate(row))
            rhs = sum(Q(q) * x * y for q, x, y in zip(r["potential"], u, v))
            # A final zero represents the exterior node with index -1.
            u.append(0)
            v.append(0)
            rhs += sum(Q(w) * (u[i] - u[j]) * (v[i] - v[j]) for i, j, w in r["faces"])
            self.assertEqual(lhs, rhs, r["id"])

    def test_dirichlet_spectrum(self):
        r = self.cases["space-1d-dirichlet-laplacian"]
        self.assertEqual(r["pivots"], ["2", "3/2", "4/3", "5/4", "6/5"])
        self.assertEqual(r["gershgorin"], ["0", "4"])
        self.assertEqual(r["rayleigh"], ["2/5", "18/5"])
        # The eigenvalues are 2 ± sqrt(3), 1, 2 and 3.
        for k, (lo, hi, multiplicity) in enumerate(r["intervals"]):
            a, b = Q(lo), Q(hi)
            self.assertEqual(multiplicity, 1)
            if k == 0:
                self.assertTrue((2 - a) ** 2 > 3 > (2 - b) ** 2)
            elif k == 4:
                self.assertTrue((a - 2) ** 2 < 3 < (b - 2) ** 2)
            else:
                self.assertTrue(a < k < b)

    def test_repeated_roots(self):
        targets = {
            "neumann": [(0, 1), (1, 2), (2, 1), (3, 2), (4, 2), (6, 1)],
            "periodic": [(0, 1), (3, 4), (6, 4)],
        }
        for bc, spectrum in targets.items():
            r = self.cases[f"space-2d-{bc}-laplacian"]
            self.assertEqual(r["pivots"][-1], "0")
            self.assertEqual(r["inverse"], [])
            self.assertEqual(len(r["intervals"]), len(spectrum))
            for (x, mult), (lo, hi, m) in zip(spectrum, r["intervals"]):
                self.assertTrue(Q(lo) < x < Q(hi))
                self.assertEqual(Q(hi) - Q(lo), Q(1, 4096))
                self.assertEqual(m, mult)

    def test_maximum_principle(self):
        for r in self.cases.values():
            if r["maximum"] in ("weak", "strict"):
                self.assertTrue(all(Q(v) >= 0 for row in r["inverse"] for v in row))
                self.assertEqual(min(map(Q, r["rows"])) > 0, r["maximum"] == "strict")
        r = self.cases["space-1d-dirichlet-centered"]
        self.assertEqual(r["negative"], [0, 1, "-5/42"])
        # A nonnegative load concentrated on the right produces alternating signs.
        self.assertEqual([row[-1] for row in r["inverse"]],
                         ["1/42", "-1/42", "1/14", "-5/42", "11/42"])

    def test_reject_wrong_problem_and_noncanonical_entries(self):
        r = self.cases["space-1d-dirichlet-laplacian"]
        for bad in (dict(r, boundary="periodic"), dict(r, unknown=[]),
                    dict(r, id="space-1d-dirichlet-variable"), {}, None):
            with self.assertRaises(ValueError):
                spatial.verify(bad)
        for value in ("2/1", "4/2", "2/0", "02", "2.0", "2e0", " 2", 2, True):
            with self.assertRaises(ValueError):
                spatial.verify(dict(r, pivots=[value] + r["pivots"][1:]))

    def test_reject_false_spectral_data(self):
        r = self.cases["space-2d-periodic-laplacian"]
        for key, i, j, fake in (("lower", 0, 1, "1"), ("sturm", 1, 1, "0"),
                                ("faces", 0, 0, False), ("intervals", 0, 2, True),
                                ("intervals", 1, 2, 3), ("intervals", 0, 0, "0")):
            bad = deepcopy(r)
            bad[key][i][j] = fake
            with self.subTest(key=key), self.assertRaises(ValueError):
                spatial.verify(bad)
        with self.assertRaises(ValueError):
            spatial.verify(dict(r, intervals=r["intervals"][1:]))


if __name__ == "__main__":
    unittest.main()
