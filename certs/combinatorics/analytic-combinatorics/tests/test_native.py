"""Cross-check native arithmetic, ISA selection and the C error contract."""

import ctypes as ct
from math import isqrt
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from native import (
    Kernels, LANES, MODULUS, PRIMES, Word, check_table, lift, pack, product, verify,
)
from partitions import partitions


class NativeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.kernels = Kernels()
        cls.lib = cls.kernels.lib

    def test_crt_basis(self):
        self.assertEqual(len(set(PRIMES)), LANES)
        for p in PRIMES:
            self.assertEqual(p.bit_length(), 30)
            self.assertTrue(all(p % d for d in range(2, isqrt(p) + 1)))
        self.assertEqual(MODULUS.bit_length(), 240)

    def test_full_tables(self):
        self.assertEqual(verify(self.kernels)[-1], 24061467864032622473692149727991)

    def test_crt_boundaries(self):
        half = MODULUS // 2
        values = [0, 1, -1, half, -half]
        for bit in (64, 128, 192):
            values.extend([2**bit - 1, 2**bit, -(2**bit)])
        check_table(self.kernels, "boundary", pack(values), values)
        for value in (half + 1, -half - 1, MODULUS):
            with self.assertRaisesRegex(ValueError, "CRT range"):
                check_table(self.kernels, "aliased integer", pack([value]), [value])

    def test_signed_convolution(self):
        for n in (1, 2, 7, 8, 9, 16, 17, 31, 32, 33, 65):
            a = [(-1)**i * (2**105 + i**3) for i in range(n)]
            b = [i**4 - 2**110 for i in range(n)]
            expected = product(a, b)
            for isa in self.kernels.paths:
                with self.subTest(isa=isa, n=n):
                    table = self.kernels.convolve(isa, pack(a), pack(b))
                    check_table(self.kernels, "signed", table, expected)

    def test_maximum_residue_products(self):
        # Every product is (p - 1)^2 in its lane, stressing delayed reduction.
        inputs = pack([-1] * 257)
        for isa in self.kernels.paths:
            table = self.kernels.convolve(isa, inputs, inputs)
            check_table(self.kernels, "maximal residues", table, list(range(1, 258)))

    def test_maximum_partition_count(self):
        # This is only a residue comparison. The CRT bound ends much earlier.
        scalar = bytes(self.kernels.partitions(0, 65536))
        for isa in self.kernels.paths[1:]:
            self.assertTrue(bytes(self.kernels.partitions(isa, 65536)) == scalar)

    def test_natural_alignment_and_write_extent(self):
        n = 17
        values = partitions(n - 1)
        expected = product(values, [-1] * n)
        guarded = (Word * (n * LANES + 2))()
        guarded[0], guarded[-1] = 123, 456
        rows = (Word * (n * LANES)).from_buffer(guarded, ct.sizeof(Word))
        for isa in self.kernels.paths:
            self.assertEqual(self.lib.ac_partitions(isa, n, rows), 0)
            check_table(self.kernels, "unaligned", rows, values)
            result = self.kernels.convolve(isa, rows, pack([-1] * n))
            check_table(self.kernels, "unaligned read", result, expected)
            self.assertEqual(self.lib.ac_convolve(isa, n, result, result, rows), 0)
            check_table(self.kernels, "unaligned write", rows, product(expected, expected))
            self.assertEqual((guarded[0], guarded[-1]), (123, 456))

    def test_corrupt_lane(self):
        for lane in range(LANES):
            table = pack([1, 2, 3])
            table[LANES + lane] ^= 1
            with self.assertRaisesRegex(ValueError, str(PRIMES[lane])):
                check_table(self.kernels, "corrupt", table, [1, 2, 3])

    def test_buffer_sizes(self):
        short = (Word * (LANES - 1))()
        with self.assertRaises(ValueError):
            self.kernels.convolve(0, short, short)
        with self.assertRaises(ValueError):
            self.kernels.convolve(0, pack([1]), pack([1, 2]))
        for decode in (lift, self.kernels.reconstruct):
            with self.assertRaises(ValueError):
                decode(short)
        with self.assertRaises(ValueError):
            self.kernels.partitions(0, 65537)

    def test_unsupported_path(self):
        a = pack([1])
        out = pack([77])
        for isa in set(range(-1, 4)).difference(self.kernels.paths):
            self.assertEqual(self.lib.ac_supported(isa), 0)
            self.assertEqual(self.lib.ac_partitions(isa, 1, out), -2)
            self.assertEqual(self.lib.ac_convolve(isa, 1, a, a, out), -2)
            self.assertEqual(list(out), [77] * LANES)

    def test_bad_sizes_and_nulls(self):
        a = pack([1])
        out = pack([77])
        limbs = (ct.c_uint64 * 4)(1, 2, 3, 4)
        for n in (0, 65537, ct.c_size_t(-1).value):
            self.assertEqual(self.lib.ac_partitions(0, n, out), -1)
            self.assertEqual(self.lib.ac_convolve(0, n, a, a, out), -1)
            self.assertEqual(self.lib.ac_reconstruct(n, a, limbs), -1)
        self.assertEqual(self.lib.ac_partitions(0, 1, None), -1)
        self.assertEqual(self.lib.ac_reconstruct(1, None, limbs), -1)
        self.assertEqual(self.lib.ac_reconstruct(1, a, None), -1)
        for args in ((None, a, out), (a, None, out), (a, a, None)):
            self.assertEqual(self.lib.ac_convolve(0, 1, *args), -1)
        self.assertEqual(list(out), [77] * LANES)
        self.assertEqual(list(limbs), [1, 2, 3, 4])

    def test_noncanonical_input(self):
        a = pack([1, 2])
        b = pack([3, 4])
        for lane, prime in enumerate(PRIMES):
            a[LANES + lane] = prime
            out = pack([77, 88])
            for isa in self.kernels.paths:
                for left, right in ((a, b), (b, a)):
                    self.assertEqual(self.lib.ac_convolve(isa, 2, left, right, out), -1)
                    self.assertEqual(list(out), list(pack([77, 88])))
            limbs = (ct.c_uint64 * 8)(*range(8))
            self.assertEqual(self.lib.ac_reconstruct(2, a, limbs), -1)
            self.assertEqual(list(limbs), list(range(8)))
            a[LANES + lane] = 2

    def test_overlapping_buffers(self):
        a = pack([1, 2, 3])
        b = pack([4, 5])
        middle = ct.cast(ct.byref(a, LANES * ct.sizeof(Word)), ct.POINTER(Word))
        for out in (a, middle):
            for left, right in ((a, b), (b, a)):
                self.assertEqual(self.lib.ac_convolve(0, 2, left, right, out), -1)
            limbs = ct.cast(out, ct.POINTER(ct.c_uint64))
            self.assertEqual(self.lib.ac_reconstruct(2, a, limbs), -1)
        self.assertEqual(list(a), list(pack([1, 2, 3])))


if __name__ == "__main__":
    unittest.main()
