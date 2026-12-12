"""Edge cases, independent coefficient checks and coverage of the series fields."""

import unittest
from fractions import Fraction

from modular_certs.series import (
    bernoulli,
    delta_jacobi,
    delta_product,
    eisenstein,
    j_invariant,
    partitions,
    series_fields,
)


class ExpansionTests(unittest.TestCase):
    def test_invalid_inputs(self):
        for function in (bernoulli, delta_product, delta_jacobi, partitions):
            for bad in (-1, True, Fraction(3), "4"):
                with self.subTest(function=function.__name__, bad=bad):
                    with self.assertRaises(ValueError):
                        function(bad)
        for bad in (2, 3, 5, -4, Fraction(4), "4"):
            with self.assertRaises(ValueError):
                eisenstein(bad, 10)
        with self.assertRaises(ValueError):
            eisenstein(4, -1)
        for bad in (-2, False, Fraction(1)):
            with self.assertRaises(ValueError):
                j_invariant(bad)

    def test_normalizations(self):
        self.assertEqual([bernoulli(i) for i in range(4)],
                         [1, Fraction(-1, 2), Fraction(1, 6), 0])
        self.assertEqual(bernoulli(12), Fraction(-691, 2730))
        self.assertEqual(eisenstein(4, 0), (1,))
        self.assertEqual(eisenstein(4, 3), (1, 240, 2160, 6720))
        self.assertEqual(eisenstein(6, 2), (1, -504, -16632))
        self.assertEqual(eisenstein(8, 1), (1, 480))
        self.assertEqual(eisenstein(10, 1), (1, -264))
        self.assertEqual(eisenstein(12, 1), (1, Fraction(65520, 691)))
        self.assertEqual(eisenstein(14, 1), (1, -24))

    def test_truncation_at_small_degrees(self):
        initial = (0, 1, -24, 252, -1472, 4830, -6048, -16744, 84480)
        for degree in range(len(initial)):
            expected = initial[:degree + 1]
            self.assertEqual(delta_product(degree), expected)
            self.assertEqual(delta_jacobi(degree), expected)
        j = (1, 744, 196884, 21493760, 864299970, 20245856256)
        for degree in range(-1, 5):
            self.assertEqual(j_invariant(degree), j[:degree + 2])
        self.assertEqual(partitions(0), (1,))
        self.assertEqual(partitions(10), (1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42))


class CertificateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = list(series_fields())
        cls.fields = {}
        for label, index, value in cls.rows:
            cls.fields.setdefault(label, {})[index] = value

    def test_order_and_precision(self):
        layout = (
            ("E4", 0, 60), ("E6", 0, 60), ("E8", 0, 40), ("E10", 0, 40),
            ("691E12", 0, 60), ("TAU", 1, 280), ("J", -1, 40),
            ("P", 0, 150), ("W13", 0, 12),
        )
        expected = [(tag, n) for tag, lo, hi in layout for n in range(lo, hi + 1)]
        self.assertEqual([(tag, n) for tag, n, _ in self.rows], expected)
        self.assertTrue(all(type(value) is int for _, _, value in self.rows))

    def test_logarithmic_derivative_of_delta(self):
        # q Delta'/Delta = 1 - 24 sum sigma_1(n) q^n.
        tau = self.fields["TAU"]
        self.assertEqual(tau[1], 1)
        sigma = [sum(d for d in range(1, n + 1) if n % d == 0) for n in range(280)]
        for n in range(2, 281):
            convolution = sum(sigma[k] * tau[n - k] for k in range(1, n))
            self.assertEqual((n - 1) * tau[n], -24 * convolution)

    def test_laurent_precision(self):
        # The pole consumes one additional Delta coefficient, even at the endpoint.
        tau = self.fields["TAU"]
        e6 = self.fields["E6"]
        j = self.fields["J"]
        self.assertEqual(tuple(j.values()), j_invariant(40))
        for n in range(42):
            product = sum(j[k] * tau[n - k] for k in range(-1, n))
            square = sum(e6[i] * e6[n - i] for i in range(n + 1))
            self.assertEqual(product - 1728 * tau.get(n, 0), square)

    def test_congruence_multiplier(self):
        self.assertEqual(65520 % 691, (-250 * 1728) % 691)
        self.assertEqual((65520 * pow(65520, -1, 691)) % 691, 1)
        for n in range(1, 61):
            self.assertEqual((65520 * self.fields["TAU"][n]) % 691,
                             self.fields["691E12"][n] % 691)

    def test_partition_witnesses(self):
        counts = self.fields["P"]
        self.assertEqual(counts[100], 190569292)
        self.assertEqual(counts[150], 40853235313)
        for residue, n in self.fields["W13"].items():
            self.assertEqual(n, residue)
            self.assertNotEqual(counts[n] % 13, 0)
        for modulus, offset, total in ((5, 4, 30), (7, 5, 21), (11, 6, 14)):
            remainders = [counts[n] % modulus for n in range(offset, 151, modulus)]
            self.assertEqual(remainders, [0] * total)


if __name__ == "__main__":
    unittest.main()
