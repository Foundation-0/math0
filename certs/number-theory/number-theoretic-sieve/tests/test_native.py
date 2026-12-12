"""Differential tests including segment tails and full-width arithmetic."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import arithmetic, native, oracle, proofs


class NativeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lib = native.load()
        cls.paths = native.paths(cls.lib)

    def test_divisor_formulas_against_linear_sieve(self):
        table = oracle.sieve(10_000)
        self.assertEqual(table[3:], (1229, -23, 30397486))
        for n in range(1, 10_001):
            row = arithmetic._dirichlet(n)
            self.assertEqual((table.mu[n], table.phi[n]), (row["mu"], row["phi"]), n)
            bit = (table.bits[n >> 3] >> (n & 7)) & 1
            self.assertEqual(bit, row["sigma0"] == 2, n)

    def test_segment_and_lane_boundaries(self):
        for n in (*range(34), 32766, 32767, 32768, 32769, 32783, 32784, 65535, 65552):
            table = oracle.sieve(n)
            batch = native.SieveBatch(self.lib, n)
            for isa in self.paths:
                with self.subTest(n=n, isa=isa):
                    batch.bits[-1] = 255
                    batch.mu[-1] = 42
                    batch.phi[-1] = 0xffffffff
                    batch.run(isa)
                    batch.check(table)

    def test_montgomery_radix_boundary(self):
        values = [2**k + delta for k in (31, 32, 33, 53, 62, 63) for delta in range(-256, 257)]
        values.extend(range(2**64 - 1024, 2**64))
        self.check_flags(values)

    def test_long_squaring_chains(self):
        values = [m * 2**s + 1 for s in range(2, 64)
                  for m in (1, 3, 5, 7, 11, 15, 27, 57, 65537) if m * 2**s < 2**64]
        self.check_flags(values)

    def check_flags(self, values):
        batch = native.PrimeBatch(self.lib, values)
        for count in (7, 12):
            flags = bytes(proofs.is_prime64(n, count) for n in values)
            for isa in self.paths:
                batch.run(isa, count)
                batch.check(flags)

    def test_empty_and_bad_inputs(self):
        self.check_flags([])
        for invalid in (False, -1, 1 << 64, 1.0):
            with self.assertRaises(ValueError):
                native.PrimeBatch(self.lib, [invalid])
            with self.assertRaises(ValueError):
                native.SieveBatch(self.lib, invalid)
        with self.assertRaises(ValueError):
            native.PrimeBatch(self.lib, [3]).run(0, 1)
        self.assertEqual(self.lib.nt_supported(3), 0)
        for isa in (3, True, 1 << 32):
            with self.assertRaises(ValueError):
                native.SieveBatch(self.lib, 10).run(isa)
            with self.assertRaises(ValueError):
                native.PrimeBatch(self.lib, [3]).run(isa, 7)

    def test_interior_bit_drift(self):
        batch = native.SieveBatch(self.lib, 513)
        table = oracle.sieve(513)
        for buffer in (batch.bits, batch.mu, batch.phi):
            batch.run(0)
            batch.check(table)
            buffer[11] ^= 1
            with self.assertRaisesRegex(ValueError, "mismatch"):
                batch.check(table)
        batch.run(0)
        batch.mertens.value += 1
        with self.assertRaisesRegex(ValueError, "totals"):
            batch.check(table)

    def test_swapped_classifications(self):
        batch = native.PrimeBatch(self.lib, [3, 4])
        batch.run(0, 7)
        batch.check(bytes([1, 0]))
        with self.assertRaises(ValueError):
            batch.check(bytes([0, 1]))


if __name__ == "__main__":
    unittest.main()
