#!/usr/bin/env python3
"""Anchors and negative controls for erh_checks.py."""
import unittest

import erh_checks as E

SPF = E.spf_sieve(20000)
# class numbers h(D) from Cohen, A Course in Computational Algebraic Number Theory, App. B
CLASS_NUMBERS = {-3: 1, -4: 1, -15: 2, -23: 3, -39: 4, -47: 5, -71: 7, -87: 6,
                 -163: 1, -191: 13, -239: 15, -311: 19, -1019: 13, -5923: 7}


class Anchors(unittest.TestCase):
    def test_class_numbers(self):
        for D, h in CLASS_NUMBERS.items():
            self.assertEqual(len(E.reduced_forms(D)), h, D)

    def test_composition_is_a_group_law(self):
        for D in (-23, -47, -71, -87, -231, -1019):
            forms = E.reduced_forms(D)
            one = E.reduce_form(1, D % 2, (D % 2 - D) // 4)
            for f in forms:
                self.assertEqual(E.compose(f, one, D), f)
                self.assertIn(E.compose(f, (f[0], -f[1], f[2]), D), [one])
                x = one
                for _ in range(len(forms)):
                    x = E.compose(x, f, D)
                self.assertEqual(x, one)
                for g in forms:
                    self.assertEqual(E.compose(f, g, D), E.compose(g, f, D))
                    self.assertIn(E.compose(f, g, D), forms)

    def test_generating_norm(self):
        # -23: the forms of norm 2 generate the cyclic group of order 3
        self.assertEqual(E.generating_norm(-23, SPF), (3, 2))
        # -84 has class group C2 x C2 and needs two generators
        h, norm = E.generating_norm(-84, SPF)
        self.assertEqual(h, 4)
        self.assertGreaterEqual(norm, 3)

    def test_least_generating_bound(self):
        # 2 is a primitive root mod 11; mod 7 it is not, 3 is; mod 41 need 6 = least p.r.
        self.assertEqual(E.least_generating_bound(11, [2, 5]), 2)
        self.assertEqual(E.least_generating_bound(7, [2, 3]), 3)
        self.assertEqual(E.least_generating_bound(71, [2, 5, 7]), 7)

    def test_psi_records_are_composite(self):
        self.assertEqual(2047, 23 * 89)
        self.assertEqual(1373653, 829 * 1657)
        self.assertEqual(3215031751, 151 * 751 * 28351)

    def test_hooley_density(self):
        a = 0.3739558136
        self.assertAlmostEqual(E.hooley_density(2, a), a)
        self.assertAlmostEqual(E.hooley_density(5, a), a * 20 / 19)
        self.assertAlmostEqual(E.hooley_density(21, a), a * (1 - 1 / (5 * 41)))


class NegativeControls(unittest.TestCase):
    def test_bound_can_fail(self):
        # with the constant 2 replaced by 1/4 the generator bound fails at once
        p = 7
        self.assertGreater(E.least_generating_bound(p, [2, 3]),
                           E.strict_log2_bound(0.25, p))

    def test_weak_cap_misses_a_pseudoprime(self):
        n = E.PSI[13]
        self.assertTrue(all(E.strong_probable_prime(n, a) for a in E.FIRST_PRIMES[:13]))
        self.assertIsNotNone(E.least_strong_witness(n, E.strict_log2_bound(2, n)))


if __name__ == "__main__":
    unittest.main()
