"""Runtime floating-point probes and exact failure witnesses."""

from fractions import Fraction
import math
from pathlib import Path
import struct
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import obstructions as obs


class ObstructionTests(unittest.TestCase):
    def test_records(self):
        rows = list(obs.records())
        self.assertEqual(len(rows), 9)
        for row in rows:
            self.assertIsNone(obs.verify(row))

    def test_ties_and_subnormals(self):
        for width, fraction_bits, bias in ((32, 23, 127), (64, 52, 1023)):
            quantum = Fraction(1, 1 << (bias - 1 + fraction_bits))
            unit = Fraction(1, 1 << fraction_bits)
            one = bias << fraction_bits
            for value, expected in (
                (quantum / 2, (0, 0)), (3 * quantum / 2, (2 * quantum, 2)),
                (1 - unit / 4, (1, one)), (1 + unit / 2, (1, one)),
                (1 + 3 * unit / 2, (1 + 2 * unit, one + 2)),
                (2 - unit / 2, (2, one + (1 << fraction_bits))),
            ):
                self.assertEqual(obs.rounded(value, width), expected)
        for value, width in ((1, 16), (-1, 64), (5, 32)):
            with self.assertRaises(ValueError):
                obs.rounded(value, width)

    def test_binary64_collapse(self):
        x = 1 / 7
        self.assertEqual(x.as_integer_ratio(), (2573485501354569, 2**54))
        expected = [Fraction(n, 7) for n in (1, 2, 4)]
        exact = expected[0]
        for i in range(1, 10003):
            x = 2*x % 1
            exact = 2*exact % 1
            self.assertEqual(exact, expected[i % 3])
            self.assertEqual(x == 0, i >= 54)
            if i == 53:
                self.assertEqual(x, 0.5)
        for neighbor in (math.nextafter(1/7, 0), math.nextafter(1/7, 1)):
            self.assertEqual(neighbor.as_integer_ratio()[1], 2**55)
        with self.assertRaises(ValueError):
            obs.verify(("collapse", 1, 7, 2573485501354569, 2**54, 53, 10002))

    def test_runtime_reordering(self):
        for p, q, step32, step64 in ((249997, 500000, 13, 38), (1, 7, 22, 51)):
            for width, code, crossing in ((32, ">f", step32), (64, ">d", step64)):
                def quantize(x):
                    return struct.unpack(code, struct.pack(code, x))[0]

                x = y = quantize(p / q)
                first = None
                for step in range(1, crossing + 1):
                    x = quantize(4*x * quantize(1-x))
                    y = quantize(4*y - quantize(4*y*y))
                    if first is None and x != y:
                        first = step
                    self.assertEqual(abs(x-y) >= 0.25, step == crossing)
                bits = tuple(int.from_bytes(struct.pack(code, z), "big") for z in (x, y))
                self.assertEqual(obs.divergence(width, p, q),
                                 ("reorder", width, p, q, first, crossing, *bits))

    def test_false_claims(self):
        for row in (("reorder", 32, 1, 7, 1, 53, 0, 1),
                    ("collapse", 3, 7, 0, 0, 0, 0),
                    ("nonminimal", 1, 7, 6, 6),
                    ("nonminimal", 1, 7, 6, 2),
                    ("nonminimal", 1, 7, 7, 3),
                    ("nonminimal", 2, 14, 6, 3)):
            with self.subTest(row=row), self.assertRaises(ValueError):
                obs.verify(row)


if __name__ == "__main__":
    unittest.main()
