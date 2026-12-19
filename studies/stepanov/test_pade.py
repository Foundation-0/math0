"""Cross-check the two constructions and reject altered evidence."""

import sys
import unittest
from fractions import Fraction
from itertools import islice
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import indices
import pade
import padecheck


class PadeTests(unittest.TestCase):
    def test_taylor_system(self):
        for k in (3, 4):
            for n in range(8):
                pair = pade.diagonal(k, n)
                self.assertEqual(tuple(map(tuple, pair)), padecheck.diagonal(k, n))

    def test_convergents(self):
        terms = padecheck.convergents(2, 3)
        self.assertEqual(list(islice(terms, 5)), [(1, 1), (4, 3), (5, 4), (29, 23), (34, 27)])
        with self.assertRaisesRegex(ValueError, "gap"):
            padecheck.check_convergents(2, 3, Fraction(1), Fraction(3))

    def test_seed_improvement(self):
        for x, seed, exponent in ((2, "5/4", "609/250"), (17, "18/7", "2201/1000")):
            direct = pade.certificate(3, x)
            self.assertEqual(direct["method"], "liouville")
            best = pade.search(3, x)
            self.assertEqual((best["seed"], best["mu"]), (seed, exponent))
            self.assertEqual(padecheck.verify(best), padecheck.verify(direct))

    def test_reject_rational_root(self):
        for k, x in ((3, 8), (4, Fraction(81, 16))):
            with self.assertRaises(ValueError):
                pade.certificate(k, x)

    def test_denominator_bonus(self):
        for k, a, b, h2 in ((3, 1009, 1000, 27), (4, 193, 201, 64)):
            x = Fraction(a, b)
            self.assertEqual(pade.Growth.at(k, x).bonus_squared, h2)
            row = pade.certificate(k, x)
            self.assertEqual(row["method"], "pade")
            padecheck.verify(row)

    def test_reject_tampering(self):
        row = pade.certificate(3, Fraction(19, 20))
        self.assertEqual(row["mu"], "2533/1000")
        for key, value in (("W", "0"), ("det", "1"), ("P", row["Q"]),
                           ("Q", row["P"]), ("mu", "5/2"), ("seed", "2"),
                           ("method", "liouville"), ("C", "1/1000")):
            with self.subTest(key=key), self.assertRaises(ValueError):
                padecheck.verify({**row, key: value})

    def test_unit_seed_thresholds(self):
        with self.assertRaises(ValueError):
            pade.crossover(3, -1, Fraction(2001, 1000))
        for k, sign, target, first in (
            (3, -1, 3, 5), (3, -1, Fraction(5, 2), 26),
            (4, 1, 4, 6), (4, 1, 3, 29), (4, 1, Fraction(5, 2), 686),
        ):
            self.assertEqual(pade.crossover(k, sign, target), first)
            D = Fraction(5, 2) if k == 3 else Fraction(243, 50)
            # S + 1/S = 4N + 2 sign. Strictly exceeding R requires
            # 4N + 2 sign > R + 1/R, even when the threshold is integral.
            R = D ** (target // (target - 2))
            critical = (R + 1 / R - 2 * sign) // 4 + 1
            self.assertEqual(pade.crossover(k, sign, target, grid=False), critical)
            for N in (first - 1, first):
                b, a = sorted((N, N + sign))
                threshold = target - Fraction(1, 1000)
                passes = padecheck.enough_growth(a, b, D, 1, threshold)
                self.assertEqual(passes, N == first)
                row = pade.certificate(k, Fraction(N + sign, N))
                self.assertEqual(Fraction(row["mu"]) < target, passes)
                padecheck.verify(row)

    def test_seed_search_on_the_binomial_grid(self):
        row = pade.search(3, Fraction(7, 8), limit=64)
        self.assertEqual((row["seed"], row["mu"]), ("22/23", "1337/500"))
        padecheck.verify(row)

    def test_dyson(self):
        row = indices.dyson()
        padecheck.verify_dyson(row)
        with self.assertRaises(ValueError):
            padecheck.verify_dyson({**row, "nullities": [1, 1]})
        row["coefficients"][0] += 1
        with self.assertRaises(ValueError):
            padecheck.verify_dyson(row)

    def test_simultaneous(self):
        row = indices.simultaneous()
        padecheck.verify_simultaneous(row)
        with self.assertRaises(ValueError):
            padecheck.verify_simultaneous({**row, "W": "0"})
        row["forms"][2][3] = "0"
        with self.assertRaisesRegex(ValueError, "logarithmic"):
            padecheck.verify_simultaneous(row)


if __name__ == "__main__":
    unittest.main()
