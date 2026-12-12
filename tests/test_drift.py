"""Independent identities and rounding checks for the conditioning experiments."""

import sys
import unittest
from fractions import Fraction
from math import comb
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import drift


class DriftTests(unittest.TestCase):
    def test_monomial_projection(self):
        # Expand x^m = cos(theta/2)^(2m) with x = (1 + cos(theta))/2.
        for m in (0, 1, 2, 9, 24):
            expected = [Fraction(comb(2 * m, m), 4 ** m)]
            expected.extend(Fraction(2 * comb(2 * m, m - k), 4 ** m)
                            for k in range(1, m + 1))
            self.assertEqual(drift.project([0] * m + [1]), expected)

    def test_forward_matches_clenshaw(self):
        c = [Fraction((-1) ** k, k + 1) for k in range(49)]
        for x in (0, 1, Fraction(2, 7), Fraction(-1, 3), Fraction(5, 4)):
            t = 2 * x - 1
            a, b = 1, t
            total = c[0]
            for coefficient in c[1:]:
                total += coefficient * b
                a, b = b, 2 * t * b - a
            self.assertEqual(drift.clenshaw(c, x), total)
        self.assertEqual(drift.clenshaw([5], Fraction(1, 7)), 5)

    def test_empty_series(self):
        with self.assertRaises(ValueError):
            drift.project([])
        with self.assertRaises(ValueError):
            drift.clenshaw([], 0)

    def test_single_input_ties(self):
        half = Fraction(1, 2 ** 24)
        self.assertEqual(drift._single_input(1 + half), 1)
        self.assertEqual(drift._single_input(1 + 3 * half), 1 + 4 * half)
        # A preliminary round to binary64 would erase the perturbation.
        self.assertEqual(drift._single_input(1 + half + Fraction(1, 2 ** 90)), 1 + 2 * half)
        self.assertEqual(drift._single_input(Fraction(1, 2 ** 150)), 0)

    def test_singular_fit(self):
        with self.assertRaises(ValueError):
            drift._fit([0, 0], [1, 2], float, float)

    def test_failure_witnesses(self):
        endpoints = {
            (32, 16): "187/128",
            (32, 24): "5/2",
            (64, 32): "608398561/134217728",
            (64, 48): "261011839/33554432",
            (64, 64): "3349838355/16777216",
        }
        for row in drift.records():
            bits, n = row["bits"], row["degree"]
            self.assertEqual(row["fitted_endpoint"], endpoints.pop((bits, n)))
            self.assertEqual(row["exact_endpoint"], "7/4")
            leading = 2 ** (2 * n - 1)
            self.assertGreaterEqual(Fraction(row["condition_lower_bound"]),
                                    Fraction(4 * (n + 1) * leading, 7))
            self.assertLess(abs(Fraction(row["fitted_leading"])), Fraction(leading, 100))
            self.assertNotEqual(row["gram_cross"], "0")
            self.assertEqual(Fraction(row["gram_norm"]) < 0, bits == 32 or n == 48)
        self.assertFalse(endpoints)

    def test_invalid_witness(self):
        record = next(drift.records())
        drift.verify(record)
        for changes in ({"degree": 10 ** 9}, {"bits": 32.0}, {"gram_cross": "0"},
                        {"projection": record["projection"][:-1]}, {"unknown": 0}):
            with self.assertRaises(ValueError):
                drift.verify(record | changes)


if __name__ == "__main__":
    unittest.main()
