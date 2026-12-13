"""Precision losses with round-to-nearest-even."""

from fractions import Fraction as Q
from pathlib import Path
import struct
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from martingale.rounding import contrast, nearest


class RoundingTests(unittest.TestCase):
    def test_ties_and_carry(self):
        for b in (8, 24):
            half = Q(1, 2**b)
            self.assertEqual(nearest(1 + half, b), 1)
            self.assertEqual(nearest(1 + 3 * half, b), 1 + 4 * half)
            self.assertEqual(nearest(2 - half, b), 2)
            self.assertEqual(nearest(-2 + half, b), -2)
            self.assertEqual(nearest(0, b), 0)
            self.assertEqual(nearest(half / 3, b), half * nearest(Q(1, 3), b))

    def test_rejects_outside_domain(self):
        for x, b in [(1.0, 8), (True, 8), (1, 7), (1, 8.0), (2**128, 8),
                     (2**128 - 1, 24), (Q(1, 2**127), 8)]:
            with self.assertRaises(ValueError):
                nearest(x, b)
        for p, gain in [(1, 1), (0, 1), (0.25, 3), (Q(1, 2), 1),
                        (Q(1, 4), 0), (Q(1, 4), 257), (Q(1, 4), True)]:
            with self.assertRaises(ValueError):
                contrast(8, p, gain)

    def test_binary32_bits(self):
        # These rationals are well separated from double-rounding boundaries.
        for x in (Q(1, 10), Q(-1, 3), Q(4294967297, 48695175265910784)):
            measured = struct.unpack(">f", struct.pack(">f", float(x)))[0]
            self.assertEqual(Q(measured), nearest(x, 24))

    def test_sign_reversal(self):
        for b, reward, mass in [(8, 172, Q(32829, 32768)),
                                (24, 11337728, Q(140737492379919, 140737488355328))]:
            bias = Q(1, 2**(b + 8))
            self.assertEqual(contrast(b, (1 + bias) / (reward + 1), reward),
                             dict(exact=bias, rounded=Q(-1, 2**b), mass=mass,
                                  tenths=1 + Q(1, 2**(b - 1))))


if __name__ == "__main__":
    unittest.main()
