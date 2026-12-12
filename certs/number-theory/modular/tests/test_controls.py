"""Small falsifiers for plausible but incorrect strengthenings."""

from math import gcd
from unittest import TestCase

from modular_certs import (
    S, T, delta_product, discriminant, generate, is_reduced, partitions, reduce_form,
    replay, transform, verify,
)


class Controls(TestCase):
    def test_boundary_duplicates(self):
        # With only the weak inequalities we would count each pair twice.
        for q, matrix in (((1, -1, 1), T), ((3, -1, 3), S)):
            alternate = transform(q, matrix)
            self.assertNotEqual(q, alternate)
            for a, b, c in (q, alternate):
                self.assertLessEqual(abs(b), a)
                self.assertLessEqual(a, c)
            self.assertEqual(discriminant(q), discriminant(alternate))
            self.assertFalse(is_reduced(q))
            self.assertTrue(is_reduced(alternate))
            self.assertEqual(reduce_form(q)[0], alternate)

    def test_central_sign(self):
        self.assertNotEqual(replay((("S", 2),)), replay(()))

    def test_missing_hecke_term(self):
        tau = delta_product(80)
        misses = [n for n in range(1, 41) if tau[2*n] != tau[2]*tau[n]]
        self.assertEqual(misses[0], 2)
        self.assertEqual(tau[4] - tau[2]**2, -2048)
        self.assertEqual(tau[4] + 2**11 * tau[1], tau[2]**2)

    def test_sharp_congruence_modulus(self):
        # Two differences together rule out any larger common modulus.
        self.assertEqual(delta_product(2)[2] - (1 + 2**11), -3 * 691)
        self.assertEqual(gcd(3 * 691, delta_product(3)[3] - (1 + 3**11)), 691)

    def test_competing_progressions(self):
        counts = partitions(150)
        for modulus, survivors in ((5, [4]), (7, [5]), (11, [6]), (13, [])):
            candidates = [r for r in range(modulus)
                          if all(x % modulus == 0 for x in counts[r::modulus])]
            self.assertEqual(candidates, survivors)
        self.assertEqual(counts[8] % 11, 0)
        self.assertEqual(counts[19] % 11, 6)

    def test_codec_round_trip(self):
        self.assertEqual(verify(generate()), 832)
        for obj in (None, "text", bytearray()):
            with self.assertRaises(ValueError):
                verify(obj)
