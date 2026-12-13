"""Boundary, adversarial and bit-parity tests for the batch API."""

import ctypes as ct
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys
import unittest

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import native


def diagonal(*entries):
    return [[v if i == j else 0 for j in range(len(entries))] for i, v in enumerate(entries)]


class NativeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lib = native.load()

    def status(self, record, expected):
        batch = native.Batch([record] * 9)
        for isa in native.paths(self.lib):
            self.assertEqual(self.lib.sdp_batch(
                isa, batch.n, batch.count, batch.inputs, batch.outputs
            ), expected)

    def test_batch_parity(self):
        self.assertEqual(native.parity(self.lib), (1290, 47374))

    def test_all_symmetric_ternary_order_three(self):
        identity = diagonal(1, 1, 1)
        records = []
        for a, b, c, d, e, f in product((-1, 0, 1), repeat=6):
            x = [[a, b, c], [b, d, e], [c, e, f]]
            records.append((x, identity, x, identity))
        native.check(self.lib, records)

    def test_zero_prefix_does_not_decide_psd(self):
        positive = diagonal(1, 0, 1, 1)
        negative = diagonal(1, 0, 1, -1)
        hidden = [[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 2], [0, 0, 2, 0]]
        for indefinite in (negative, hidden):
            b = native.check(self.lib, [(positive, indefinite, positive, positive)] * 8)
            self.assertEqual(b.outputs[33*8::8], [1, 0, 0, 0, 1, 1, 0, 0, 0, 0])

    def test_trace_cancellation_does_not_prove_slackness(self):
        x = diagonal(1, 1)
        s = diagonal(1, -1)
        batch = native.check(self.lib, [(x, s, s, x)] * 9)
        self.assertEqual(batch.outputs[4*9:9*9:9], [1, 0, 0, -1, 0])

    def test_fixed_point_scales(self):
        x = [[1, -2], [-2, 4]]
        s = [[4, 2], [2, 1]]
        c = diagonal(-3, 1)
        t = [[1, 2], [2, 1]]
        batch = native.check(self.lib, [(x, s, c, t)] * 8)
        result = batch.outputs[::8]
        self.assertEqual(Fraction(result[0], 4**3), Fraction(9, 64))
        self.assertEqual(result[4:8], [0, 0, 0, 0])
        self.assertEqual(Fraction(result[8], 4**2), Fraction(1, 16))
        self.assertEqual(result[9:], [1, 0, 1, 4, 0, 1])

    def test_large_bareiss_numerator(self):
        x = diagonal(*([4096] * 5))  # Final numerator is 2^96.
        s = diagonal(4096, -4096, 4096, 4096, 4096)
        b = native.check(self.lib, [(x, s, x, s)] * 9)
        self.assertEqual(b.outputs[-8*9], 1 << 60)
        self.assertEqual(b.outputs[-2*9], -(1 << 60))

    def test_product_bounds(self):
        x = [[8192] * 10 for _ in range(10)]
        s = [[-8192] * 10 for _ in range(10)]
        b = native.check(self.lib, [(x, s, x, s)] * 9)
        self.assertEqual(b.outputs[0], 100 * 8192**3)
        self.assertEqual(b.outputs[100*9], -10 * 8192**2)

    def test_overflow_rejected(self):
        x = diagonal(*([8192] * 5))
        self.status((x, x, x, x), 5)

    def test_entry_and_symmetry_checks(self):
        x = diagonal(1, 1)
        for i in range(4):
            record = [x] * 4
            for v in (8193, -8193, -(1 << 63), (1 << 63) - 1):
                record[i] = diagonal(v, 0)
                self.status(record, 3)
            record[i] = [[1, 0], [1, 1]]
            self.status(record, 4 if i < 3 else 0)

    def test_argument_checks(self):
        data = (native.WORD * 10)()
        self.assertEqual(self.lib.sdp_supported(97), 0)
        self.assertEqual(self.lib.sdp_batch(97, 1, 1, data, data), 2)
        for n, count in ((0, 1), (11, 1), (1, 0), (1, ct.c_size_t(-1).value)):
            self.assertEqual(self.lib.sdp_batch(0, n, count, data, data), 1)
        self.assertEqual(self.lib.sdp_batch(0, 1, 1, None, data), 1)
        self.assertEqual(self.lib.sdp_batch(0, 1, 1, data, None), 1)

    def test_packing_rejects_truncation(self):
        with self.assertRaises(ValueError):
            native.Batch([])
        for empty in ([], [()]):
            with self.assertRaises(ValueError):
                native.Batch(empty)
        for isa in (-1, False, 2**32):
            with self.assertRaises(ValueError):
                native.Batch([([[0]],) * 4]).run(self.lib, isa)
        for bad in (True, 1.0, 1 << 64, -(1 << 64)):
            with self.assertRaises(ValueError):
                native.Batch([([[bad]],) * 4])
        with self.assertRaises(ValueError):
            native.Batch([([[1]],) * 3])


if __name__ == "__main__":
    unittest.main()
