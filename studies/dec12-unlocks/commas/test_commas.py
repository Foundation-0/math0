#!/usr/bin/env python3
"""Anchors and negative controls for commas.py."""
import unittest

import commas as C


class Anchors(unittest.TestCase):
    def test_convergents(self):
        self.assertEqual(C.log2_3_convergents(8),
                         [(1, 1), (2, 1), (3, 2), (8, 5), (19, 12), (65, 41),
                          (84, 53), (485, 306)])

    def test_historical_commas(self):
        self.assertEqual(3**12 - 2**19, 7153)                 # Pythagorean comma
        self.assertEqual(3**53 - 2**84, 40432553845953101497907)  # Mercator / Jing Fang
        self.assertEqual(C.factor(7153), {23: 1, 311: 1})

    def test_factor_multiplies_back(self):
        for n in (2**64 + 1, 3**53 - 2**84, 2**65 - 3**41, 10**18 + 9):
            prod = 1
            for p, e in C.factor(n).items():
                self.assertTrue(C.is_prime(p))
                prod *= p**e
            self.assertEqual(prod, n)

    def test_levi_ben_gerson(self):
        self.assertEqual(C.levi_ben_gerson(500), [(1, 1), (2, 1), (3, 2)])


class NegativeControls(unittest.TestCase):
    def test_primality_rejects_strong_pseudoprime(self):
        self.assertFalse(C.is_prime(3825123056546413051))  # fools the first 11 primes

    def test_primality_refuses_beyond_proven_range(self):
        with self.assertRaises(ValueError):
            C.is_prime(3317044064679887385961981 + 2)


if __name__ == "__main__":
    unittest.main()
