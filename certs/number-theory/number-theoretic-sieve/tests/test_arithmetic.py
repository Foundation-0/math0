"""Direct checks independent of the packed polynomial representation."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import arithmetic


def multiply(left, right):
    out = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i + j] += a * b
    return out


class ArithmeticTests(unittest.TestCase):
    def test_unit_and_endpoint(self):
        arithmetic.verify(dict(kind="dirichlet", n=1, mu=1, phi=1, sigma0=1,
                               sigma1=1, rad_pp=1, density=[1, 1]))
        arithmetic.verify(dict(kind="dirichlet", n=10_000, mu=0, phi=4_000, sigma0=25,
                               sigma1=24_211, rad_pp=1, density=[2, 5]))

    def test_prime_power(self):
        arithmetic.verify(dict(kind="dirichlet", n=343, mu=0, phi=294, sigma0=4,
                               sigma1=400, rad_pp=7, density=[6, 7]))

    def test_fraction_must_be_reduced(self):
        bad = next(arithmetic.records())
        bad["density"] = [2, 2]
        with self.assertRaises(ValueError):
            arithmetic.verify(bad)

    def test_exact_types_and_domain(self):
        for bad in (0, -1, True, 2.0, "3", 10_001):
            with self.subTest(index=bad), self.assertRaises(ValueError):
                arithmetic.cyclotomic(bad)
        for bad in ([-1, True], [-1.0, 1], (0, 1)):
            with self.subTest(coefficients=bad), self.assertRaises(ValueError):
                arithmetic.verify(dict(kind="cyclotomic", n=1, coefficients=bad))

    def test_literal_products(self):
        for n in range(1, 201):
            product = [1]
            for d in range(1, n + 1):
                if n % d == 0:
                    product = multiply(product, arithmetic.cyclotomic(d))
            self.assertEqual(product, [-1] + [0] * (n - 1) + [1], n)

    def test_first_exception(self):
        for n in range(1, 105):
            self.assertEqual(max(map(abs, arithmetic.cyclotomic(n))), 1)
        poly = arithmetic.cyclotomic(105)
        self.assertEqual([(i, x) for i, x in enumerate(poly) if abs(x) > 1],
                         [(7, -2), (41, -2)])

    def test_large_indices(self):
        for n in (6545, 7917, 8645):
            self.assertEqual(max(map(abs, arithmetic.cyclotomic(n))), 9)
        poly = arithmetic.cyclotomic(10_000)
        self.assertEqual(len(poly), 4001)
        self.assertEqual([(i, x) for i, x in enumerate(poly) if x],
                         [(1000 * j, (-1) ** j) for j in range(5)])

    def test_carry_collision(self):
        # (x+64)(x-51) and x^2+64 agree at x=256 but differ as polynomials.
        self.assertEqual((256 + 64) * (256 - 51), 256 ** 2 + 64)
        with self.assertRaises(ValueError):
            arithmetic._check_extension(2, 2, bytes([192, 129]), bytes([77, 129]))


if __name__ == "__main__":
    unittest.main()
