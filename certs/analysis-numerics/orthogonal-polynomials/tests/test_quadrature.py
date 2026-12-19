"""Independent quadrature checks on exact polynomials and forged records."""

import sys
import unittest
from fractions import Fraction as Q
from math import comb
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src.quadrature import quadrature_sum, records, verify


def integrate(rule, polynomial):
    if rule in ("chebyshev", "hahn"):
        # Twice the Hahn mass cancels in the normalization.
        mass = [1 if rule == "chebyshev" else (x + 1) * (13 - x) * (14 - x)
                for x in range(13)]
        return sum(w * sum(c * x**k for k, c in enumerate(polynomial))
                   for x, w in enumerate(mass)) * Q(1, sum(mass))
    result, moment = Q(0), Q(1)
    for k in range(0, len(polynomial), 2):
        result += moment * polynomial[k]
        moment *= Q(k + 1, k + (4 if rule == "semicircle" else 3))
    return result


class QuadratureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rules = {r["id"]: r for r in records()}

    def test_exact_and_first_missing_degree(self):
        self.assertEqual(len(self.rules), 50)
        for key, rule in self.rules.items():
            with self.subTest(rule=key):
                degree = 2 * rule["n"]
                p = [Q((-1)**i * (i + 1), i + 3) for i in range(degree)]
                self.assertEqual(quadrature_sum(rule, p), integrate(rule["rule"], p))
                p.append(1)
                error = integrate(rule["rule"], p) - quadrature_sum(rule, p)
                self.assertEqual(error, Q(rule["error"]))
                self.assertNotEqual(error, 0)
                self.assertEqual(error < 0, rule["rule"] == "lobatto")
                witness = list(map(Q, rule["witness"]))
                self.assertEqual(quadrature_sum(rule, witness), 0)
                self.assertEqual(integrate(rule["rule"], witness), abs(error))

    def test_continuous_norms(self):
        for n in range(1, 11):
            legendre = Q(4**n, (2 * n + 1) * comb(2 * n, n)**2)
            self.assertEqual(Q(self.rules[f"gauss-{n}"]["integral"]), legendre)
            self.assertEqual(Q(self.rules[f"lobatto-{n}"]["integral"]),
                             legendre * Q(n + 1, n))
            self.assertEqual(Q(self.rules[f"semicircle-{n}"]["integral"]), Q(1, 4**n))

    def test_lobatto_derivative(self):
        # (x^2 - 1) P'_n / n in monic scaling, from the binomial formula.
        for n in range(1, 11):
            expected = [Q(0)] * (n + 2)
            for j in range((n + 1) // 2):
                k = n - 2 * j
                d = Q(k * (-1)**j * comb(n, j) * comb(2 * n - 2 * j, n),
                      n * comb(2 * n, n))
                expected[k + 1] += d
                expected[k - 1] -= d
            self.assertEqual(self.rules[f"lobatto-{n}"]["node_poly"],
                             list(map(str, expected)))

    def test_explicit_points_above_precision(self):
        explicit = [r for r in self.rules.values() if r["points"]]
        self.assertEqual(len(explicit), 8)
        for rule in explicit:
            points = [(Q(x), Q(w)) for x, w in rule["points"]]
            self.assertEqual(quadrature_sum(rule, [0] * 24 + [1]),
                             sum(w * x**24 for x, w in points))

    def test_implicit_poles(self):
        rule = self.rules["gauss-2"]
        self.assertEqual(rule["node_poly"], ["-1/3", "0", "1"])
        self.assertEqual(rule["numerator"], ["0", "1"])
        self.assertEqual(quadrature_sum(rule, [0] * 80 + [1]), Q(1, 3**40))
        for changes in ({"node_poly": ["0", "0", "1"]},           # repeated
                        {"node_poly": ["1/3", "0", "1"]},         # nonreal
                        {"node_poly": ["-4", "0", "1"]},          # outside
                        {"numerator": ["-3/4", "1"]}):             # negative residue
            with self.assertRaises(ValueError):
                verify(rule | changes)

    def test_false_exactness_and_forged_points(self):
        rule = self.rules["lobatto-2"]
        for changes in ({"moments": rule["moments"][:-1] + ["1/5"], "error": "0"},
                        {"integral": "-2/15"}, {"error": "2/15"},
                        {"points": rule["points"][::-1]},
                        {"points": [["-1", "1/3"], ["0", "1/3"], ["1", "1/3"]]},
                        {"witness": ["0", "0", "1", "0", "1"]}):
            with self.assertRaises(ValueError):
                verify(rule | changes)

    def test_invalid_encodings(self):
        rule = self.rules["hahn-1"]
        for value in ("1e9999999", "1/0", "-0", "1_0", 0, None, "9" * 201, "2/2"):
            with self.assertRaises(ValueError):
                verify(rule | {"integral": value})
        for changes in ({"n": True}, {"n": 11}, {"points": []}, {"extra": 0}):
            with self.assertRaises(ValueError):
                verify(rule | changes)
        with self.assertRaises(TypeError):
            quadrature_sum(rule, [0.5])


if __name__ == "__main__":
    unittest.main()
