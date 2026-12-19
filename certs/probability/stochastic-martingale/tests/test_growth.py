"""Independent rational checks of log enclosures, concavity and root isolation."""

from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from martingale.growth import (
    derivatives,
    growth_bounds,
    growth_sign,
    kelly,
    log_bounds,
    zero_bracket,
)


def reference_log(x):
    """Use log(x) = sum((1-1/x)^j/j) for 1 <= x <= 2."""
    r = 1 - 1 / x
    lo = sum((r**j / j for j in range(1, 81)), Q(0))
    return lo, lo + r**81 / (81 * (1 - r))


class LogTests(unittest.TestCase):
    def test_unit_interval(self):
        self.assertEqual(log_bounds(1), (0, 0))
        for x in (Q(5, 4), Q(3, 2), Q(5, 3), Q(2)):
            ref_lo, ref_hi = reference_log(x)
            lo, hi = log_bounds(x)
            self.assertLess(lo, ref_lo)
            self.assertGreater(hi, ref_hi)
            self.assertLess(hi - lo, Q(1, 10**12))
            self.assertEqual(log_bounds(1 / x), (-hi, -lo))

    def test_range_reduction(self):
        lo2, hi2 = reference_log(Q(2))
        for shift in (1, 17, 256):
            lo, hi = log_bounds(1 << shift)
            self.assertLess(lo, shift * lo2)
            self.assertGreater(hi, shift * hi2)
            self.assertEqual(log_bounds(Q(1, 1 << shift)), (-hi, -lo))

    def test_more_terms_tighten_enclosures(self):
        for x in (Q(17, 25), Q(5, 2), Q(9, 11), Q(7, 3)):
            lo, hi = log_bounds(x, 3)
            lower, upper = log_bounds(x, 6)
            self.assertLess(lo, lower)
            self.assertLess(lower, upper)
            self.assertLess(upper, hi)

    def test_invalid_arguments(self):
        for x in (True, "3", 1.0, 0, Q(-1, 2)):
            with self.assertRaises(ValueError):
                log_bounds(x)
        for terms in (False, Q(2), 0, -1):
            with self.assertRaises(ValueError):
                log_bounds(2, terms)


class KellyTests(unittest.TestCase):
    def test_binary_weights(self):
        # With one odd term, log(3/2) lies between 2/5 and 2/5 + 1/180.
        # The corresponding bounds on log(2) are 2/3 and 2/3 + 1/36.
        p = Q(2, 3)
        self.assertEqual(growth_bounds(p, Q(1, 2), 1),
                         (p * Q(2, 5) - (1 - p) * Q(25, 36),
                          p * Q(73, 180) - (1 - p) * Q(2, 3)))

    def test_concavity_and_turning_point(self):
        for p in (Q(3, 5), Q(2, 3), Q(7, 8), Q(99, 100)):
            star = p - (1 - p)
            for bet in (Q(0), star / 2, star, p):
                first, second = derivatives(p, bet)
                self.assertEqual(first, p / (1 + bet) - (1 - p) / (1 - bet))
                self.assertEqual(second * (1 - bet**2) ** 2, -1 + 2 * star * bet - bet**2)
                self.assertLess(second, 0)
            self.assertEqual(derivatives(p, star)[0], 0)
            self.assertGreater(derivatives(p, star / 2)[0], 0)
            self.assertLess(derivatives(p, p)[0], 0)

    def test_overbet_gap(self):
        # Both profitable and losing bets can fall short of full Kelly.
        for bet in (Q(1, 2), Q(3, 4), Q(999, 1000)):
            cert = kelly(Q(2, 3), bet)
            self.assertEqual(cert["star"], Q(1, 3))
            self.assertGreater(cert["gap_lower"], 0)
            self.assertGreater(cert["opt_lower"] - cert["bet_upper"], cert["gap_lower"])
            self.assertGreater(cert["opt_lower"], 0)
            self.assertEqual(cert["bet_lower"] > 0, bet == Q(1, 2))
            self.assertTrue(all(type(value) is Q for value in cert.values()))

    def test_nearly_optimal_bet(self):
        delta = Q(1, 1 << 55)
        cert = kelly(Q(3, 4), Q(1, 2) + delta)
        self.assertLess(cert["opt_lower"], cert["bet_upper"])
        self.assertEqual(cert["gap_lower"], Q(2, 3) * delta**2)

    def test_nonzero_algebraic_root(self):
        # For p=2/3 the polynomial reduces to f(1-f-f^2).
        p = Q(2, 3)
        lo, hi = zero_bracket(p, 60)
        self.assertLessEqual(hi - lo, Q(1, 1 << 60))
        self.assertLess(lo + lo * lo, 1)
        self.assertGreater(hi + hi * hi, 1)
        scale = 1 << 128
        root = isqrt(5 * scale**2)
        self.assertLess(lo, Q(root - scale, 2 * scale))
        self.assertGreater(hi, Q(root + 1 - scale, 2 * scale))

    def test_growth_sign_and_isolation(self):
        for p in (Q(11, 21), Q(3, 5), Q(3, 4), Q(999, 1000)):
            lo, hi = zero_bracket(p)
            self.assertGreaterEqual(lo, 2 * p - 1)
            self.assertLessEqual(hi, 1)
            self.assertLessEqual(hi - lo, Q(1, 1 << 32))
            self.assertEqual(growth_bounds(p, 0), (0, 0))
            for bet, expected in ((0, 0), (1, -1), (lo, 1), (hi, -1)):
                self.assertEqual(growth_sign(p, bet), expected)

    def test_high_denominator(self):
        p = Q(2, 3) + Q(1, 1 << 90)
        scale = 1 << 61
        near = isqrt(5 * scale**2) - scale
        self.assertEqual(growth_sign(p, Q(near, 2 * scale)), 1)
        self.assertEqual(growth_sign(p, Q(near + 1, 2 * scale)), -1)

    def test_invalid_arguments(self):
        for p in (True, "2/3", 0.75, Q(1, 2), 1, 2):
            with self.assertRaises(ValueError):
                zero_bracket(p)
        p = Q(3, 4)
        for bet in (-1, 0, Q(1, 2), 0.6, 1):
            with self.assertRaises(ValueError):
                kelly(p, bet)
        for bet in (-1, 2, True):
            with self.assertRaises(ValueError):
                growth_sign(p, bet)
        for bits in (True, False, Q(1), 0, -1):
            with self.assertRaises(ValueError):
                zero_bracket(p, bits)


if __name__ == "__main__":
    unittest.main()
