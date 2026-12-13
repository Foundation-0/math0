"""Exact orbit and polynomial checks for the interval certificates."""

import sys
import unittest
from fractions import Fraction
from math import gcd
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import interval


class IntervalTests(unittest.TestCase):
    def test_records(self):
        rows = list(interval.records())
        self.assertEqual(len(rows), 67)
        self.assertEqual(len(set(rows)), len(rows))
        self.assertEqual({row[0] for row in rows}, interval.KINDS)
        for row in rows:
            self.assertIsNone(interval.verify(row))

    def test_reject_malformed(self):
        for row in (None, (), ("unknown", 0), ("tent",), ("doubling", 0, 1, True, 2),
                    ("chebyshev", 2, 1, -8), ("critical", 1, 2, 1, 1, 0, 0),
                    ("threshold", 1, 999999, 1000001, 1.0), ("logistic", 1, 1, 1)):
            with self.subTest(row=row), self.assertRaises(ValueError):
                interval.verify(row)

    def test_domains(self):
        for x in (True, 0.5, -1, Fraction(4, 3)):
            for function in (interval.tent, interval.doubling):
                with self.assertRaises(ValueError):
                    function(x)
            with self.assertRaises(ValueError):
                interval.logistic(4, x)
        for r in (-1, 5, 4.0):
            with self.assertRaises(ValueError):
                interval.logistic(r, 0)
        with self.assertRaises(ValueError):
            interval.doubling(1)
        self.assertEqual(interval.tent(1), 0)

    def test_fixed_point_multipliers(self):
        for row in (("logistic", 1, 1, 1, 0, 0, 1, 1, 1),
                    ("logistic", 2, 1, 1, 1, 1, 2, 0, 1),
                    ("logistic", 8, 3, 1, 5, 5, 8, -2, 3),
                    ("logistic", 3, 1, 1, 2, 2, 3, -1, 1)):
            interval.verify(row)
        with self.assertRaises(ValueError):
            interval.verify(("logistic", 3, 1, 2, 2, 2, 3, 1, 1))

    def test_primitive_two_cycles(self):
        interval.verify(("logistic", 19, 6, 2, 10, 15, 19, 11, 36))
        interval.verify(("logistic", 79, 21, 2, 30, 70, 79, -1159, 441))
        for row in (("logistic", 7, 2, 2, 6, 3, 7, -5, 4),
                    ("logistic", 7, 2, 2, 3, 6, 7, 5, 4),
                    ("logistic", 7, 2, 2, 3, 5, 7, -5, 4),
                    ("logistic", 7, 2, 1, 3, 6, 7, -5, 4)):
            with self.subTest(row=row), self.assertRaises(ValueError):
                interval.verify(row)

    def test_thresholds(self):
        rows = [row for row in interval.records() if row[0] == "threshold"]
        self.assertEqual([row[2:4] for row in rows], [
            (999999, 1000001), (2999999, 3000001), (3449489, 3449490)])
        for kind, j, lo, hi, den in rows:
            for shift in (-1, 1):
                with self.assertRaises(ValueError):
                    interval.verify((kind, j, lo + shift, hi + shift, den))
            with self.assertRaises(ValueError):
                interval.verify((kind, j, lo - 1, hi + 1, den))

    def test_sharkovsky_witnesses(self):
        self.assertEqual({r[3] for r in interval.records() if r[0] == "tent"},
                         set(range(1, 9)))
        for q, last, multiplier in ((7, 6, 8), (9, 8, -8)):
            orbit = [Fraction(p, q) for p in (2, 4, last)]
            self.assertEqual([interval.tent(x) for x in orbit], orbit[1:] + orbit[:1])
            for x in orbit:
                interval.verify(("tent", x.numerator, x.denominator, 3, multiplier))
            with self.assertRaises(ValueError):
                interval.verify(("tent", 2, q, 3, -multiplier))

    def test_critical_orbit(self):
        x = Fraction(1, 2)
        for expected in (1, 0, 0):
            x = interval.tent(x)
            self.assertEqual(x, expected)
        with self.assertRaises(ValueError):
            interval.verify(("tent", 1, 2, 2, 0))
        with self.assertRaises(ValueError):
            interval.verify(("critical", 0, 1, 0, 1, 0, 1))

    def test_primitive_period_required(self):
        # These claims close with the stated derivative at twice the true period.
        for row in (("tent", 2, 9, 6, 64), ("doubling", 1, 7, 6, 64),
                    ("doubling", 1, 5, 8, 256)):
            with self.assertRaisesRegex(ValueError, "proper divisor"):
                interval.verify(row)

    def test_doubling_periods(self):
        # Enumerate all numerators up to period 8, including shorter subcycles.
        for k in range(1, 9):
            den = 2**k - 1
            for p in range(den):
                q = den // gcd(p, den)
                first = next(j for j in range(1, k + 1) if (2**j - 1) % q == 0)
                interval.verify(("doubling", p * q // den, q, first, 2**first))
                if first != k:
                    with self.assertRaises(ValueError):
                        interval.verify(("doubling", p * q // den, q, k, 2**k))

    def test_fraction_and_period_bounds(self):
        for row in (("doubling", 2, 14, 3, 8), ("doubling", 1, 7, 2, 4),
                    ("doubling", 1, 7, 3, -8), ("doubling", 1, 131071, 17, 131072),
                    ("tent", 0, 1, 1, 0), ("tent", 1, 1, 1, -2)):
            with self.subTest(row=row), self.assertRaises(ValueError):
                interval.verify(row)

    def test_chebyshev_coefficients(self):
        rows = [row for row in interval.records() if row[0] == "chebyshev"]
        self.assertIn(("chebyshev", 2, 1, -8, 8), rows)
        for _, n, *coefs in rows:
            for x in (0, Fraction(1, 7), Fraction(4, 5), 1):
                value = 0
                for c in reversed(coefs):
                    value = value * x + c
                y = x
                for _ in range(n.bit_length() - 1):
                    y = interval.logistic(4, y)
                self.assertEqual(value, 1 - 2 * y)
            coefs[n // 2] += 1
            with self.assertRaises(ValueError):
                interval.verify(("chebyshev", n, *coefs))

    def test_folded_shift(self):
        for _, j, slope, intercept in (row for row in interval.records() if row[0] == "fold"):
            for i in range(32):
                u = Fraction(32*j + i, 128)
                self.assertEqual(slope*u + intercept, interval.tent(interval.doubling(u)))
                self.assertEqual(slope*u + intercept, interval.tent(interval.tent(u)))
            with self.assertRaises(ValueError):
                interval.verify(("fold", j, -slope, intercept))
        self.assertEqual(interval.tent(Fraction(1, 7)), interval.tent(Fraction(6, 7)))

    def test_conjugacy_rational_values(self):
        # Known values of sin²(πy/2) include both sides of the fold and the peak.
        h = {0: 0, Fraction(1, 3): Fraction(1, 4), Fraction(1, 2): Fraction(1, 2),
             Fraction(2, 3): Fraction(3, 4), 1: 1}
        for y, x in h.items():
            self.assertEqual(h[interval.tent(y)], interval.logistic(4, x))


if __name__ == "__main__":
    unittest.main()
