"""Independent C checks of signed integer identities."""

import ctypes as ct
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import integral, product


class ProductTests(unittest.TestCase):
    def test_integral_corpus(self):
        for name, (ranks, boundaries) in integral.examples().items():
            with self.subTest(name=name):
                cert = integral.certify(ranks, boundaries)
                product.verify(ranks, boundaries, cert)

    def test_signed_rectangular(self):
        m = (1 << 193) + 51
        a = [[m, -1, 2], [1, -m, 0]]
        b = [[1, -m], [m, -1], [3, 2]]
        c = [[6, 5 - m*m], [1 - m*m, 0]]
        product.verify_product(a, b, c)
        c[1][0] += 1 << 128
        with self.assertRaisesRegex(ValueError, "mismatch"):
            product.verify_product(a, b, c)

    def test_extra_carry_limb(self):
        # The correct sum is 2^64. A 64-bit accumulator would wrap to zero.
        with self.assertRaisesRegex(ValueError, "mismatch"):
            product.verify_product([[1 << 31] * 4], [[1 << 31]] * 4, [[0]])
        m = (1 << 256) - 1
        product.verify_product([[m, m, m, -m, -m, -m]], [[m]] * 6, [[0]])

    def test_empty_dimensions(self):
        product.verify_product([], [[1]], [])
        product.verify_product([[], []], [], [[0], [0]])
        product.verify_product([[1]], [[]], [[]])
        with self.assertRaisesRegex(ValueError, "mismatch"):
            product.verify_product([[]], [], [[1]])

    def test_obstructions(self):
        forms = [integral.smith([[x]]) for x in (1, 2)]
        with self.assertRaisesRegex(ValueError, "mismatch"):
            product.verify([1, 1, 1], [[[1]], [[2]]], {"smith": forms})
        for key in ("Uinv", "Vinv", "U", "V", "diag"):
            form = integral.smith([[2]])
            if key == "diag":
                form[key][0] = 3
            else:
                form[key][0][0] = 2
            with self.assertRaisesRegex(ValueError, "mismatch"):
                product.verify([1, 1], [[[2]]], {"smith": [form]})

    def test_limits_and_types(self):
        for matrix in ([[True]], [[0.0]], [[0, 1]], [[1 << 16384]], [[1]] * 513):
            with self.assertRaises(ValueError):
                product.verify_product(matrix, [[0]], [[0]])

    def test_malformed_packing(self):
        check = product._checker()
        words = (ct.c_uint32 * 6)(0, 1, 0, 0, 0, 0)
        self.assertEqual(check(1, 1, 1, 1, words, 6), 0)
        self.assertEqual(check(1, 1, 1, 1, words, 5), -1)
        self.assertEqual(check(1, 1, 1, 1, None, 6), -1)
        self.assertEqual(check(1, 1, 1, 0, words, 6), -1)
        words[0] = 2
        self.assertEqual(check(1, 1, 1, 1, words, 6), -1)
        words[0], words[1] = 1, 0
        self.assertEqual(check(1, 1, 1, 1, words, 6), -1)  # negative zero


if __name__ == "__main__":
    unittest.main()
