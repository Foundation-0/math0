"""Reference identities, changes of variables and insufficient witnesses."""

from fractions import Fraction
from math import comb
from pathlib import Path
from unittest import TestCase

from galois import cayley
from galois.certificate import CASES, Verifier, generate
from galois.poly import (add, discriminant, divexact, divrem, evaluate, integer_roots,
                         mul, resultant, square, sub)
from galois.proofs import (classify_quintic, classify_small, eisenstein,
                           odd_part, quartic, real_lift)


class ArithmeticTests(TestCase):
    def test_euclidean(self):
        f, g = (1, 2, 3), (2, 2)
        q, r = divrem(f, g)
        self.assertEqual(q, (Fraction(-1, 2), Fraction(3, 2)))
        self.assertEqual(r, (2,))
        self.assertEqual(add(mul(g, q), r), f)
        self.assertEqual(sub(f, f), (0,))
        self.assertEqual(divexact(mul(g, f), g), f)
        with self.assertRaises(ValueError):
            divexact(f, g)
        with self.assertRaises(ValueError):
            divexact((0, 1), (2,))
        with self.assertRaises(ZeroDivisionError):
            divrem(f, (0,))

    def test_resultant(self):
        for a in range(-5, 6):
            for b in range(1, 5):
                f = (a, b)
                g = (3, 0, 0, -7)
                expected = b**3 * evaluate(g, Fraction(-a, b))
                self.assertEqual(resultant(f, g), expected)
                self.assertEqual(resultant(g, f), -expected)
                self.assertEqual(resultant(f, mul(f, g)), 0)
                self.assertEqual(discriminant(mul(f, f)), 0)
        self.assertEqual(resultant((7,), (1, 3, 4)), 49)
        self.assertEqual(discriminant((-1, -6, 0, 8)), 5184)
        self.assertEqual(discriminant((16, 20, 0, 0, 0, 1)), 2**16 * 5**6)
        with self.assertRaises(TypeError):
            resultant((True, 1), (1, 1))

    def test_exact_sign_and_square(self):
        n = (1 << 512) + 17
        self.assertTrue(square(n*n))
        for x in (-n*n, n*n-1, n*n+1):
            self.assertFalse(square(x))
        self.assertEqual(integer_roots((0, 0, -4, 0, 1)), (-2, 0, 2))
        self.assertTrue(eisenstein((-2, 0, 0, 0, 0, 1), 2))
        self.assertFalse(eisenstein((-4, 0, 0, 1), 2))
        self.assertFalse(eisenstein((-4, 0, 0, 1), 4))


class ClassificationTests(TestCase):
    def test_all_cases(self):
        expected = ("C2 C3 S3 C3 C4 V4 D4 A4 S4 C4 D4 S5 S5 S5 A5 A5 C5 D5 F20").split()
        self.assertEqual(len(CASES), len(expected))
        for (key, f, primes), group in zip(CASES, expected):
            with self.subTest(case=key):
                if len(f) < 6:
                    self.assertEqual(classify_small(f), group)
                    # Change both the origin and the rational normalization.
                    shifted = tuple(sum(c * comb(i, j) for i, c in enumerate(f) if i >= j)
                                    for j in range(len(f)))
                    self.assertEqual(discriminant(shifted), discriminant(f))
                    self.assertEqual(classify_small(tuple(Fraction(c, 3) for c in shifted)), group)
                else:
                    self.assertEqual(classify_quintic(f, primes), group)

    def test_quadratic_pair_elimination(self):
        for a in range(-2, 3):
            for b in range(-3, 4):
                for d in range(-3, 4):
                    f = mul((b, a, 1), (d, -a, 1))
                    with self.assertRaises(ValueError):
                        quartic(f)
        for f in ((-1, 0, 1), (0, -1, 0, 1), (1, 2, 1), mul((1, -1, 2), (2, 2, 1))):
            with self.assertRaises(ValueError):
                classify_small(f)
        with self.assertRaises(TypeError):
            classify_small((False, -1, 1))

    def test_quintic_controls(self):
        d5 = (12, -5, 0, 0, 0, 1)
        a5 = (16, 20, 0, 0, 0, 1)
        self.assertEqual(classify_quintic(d5, [7, 3]), "D5")
        self.assertEqual(classify_quintic(a5, [3, 7]), "A5")
        for f, primes in ((a5, [3, 23]), (a5, [7]), (d5, [7]), (d5, [2]),
                          ((-1, -1, 0, 0, 0, 1), [3])):
            with self.assertRaises(ValueError):
                classify_quintic(f, primes)
        self.assertEqual(real_lift((1, 3, -3, -4, 1, 1)), (1,)*11)
        self.assertEqual(odd_part(8), 1)
        self.assertEqual(odd_part(12), 3)

    def test_cayley_specializations(self):
        for a, b in ((-5, 12), (0, -2), (20, 16), (-1, -1), (2, 3)):
            # Closed form for x^5+a*x+b, scaled from edge-sum squared by four.
            h = (25*a**6, -106*a**5 - 3125*b**4, 175*a**4, -140*a**3,
                 55*a**2, -10*a, 1)
            self.assertEqual(cayley.resolvent((b, a, 0, 0, 0, 1)),
                             tuple(c*4**(6-i) for i, c in enumerate(h)))
        # Known roots give an independent check of the six orbit values.
        from itertools import permutations
        f = h = (1,)
        for i in range(5):
            f = mul(f, (-i, 1))
        for tail in permutations((2, 3, 4)):
            r = (0, 1) + tail
            v = sum(r[i]*(r[(i+1)%5]-r[(i+2)%5]) for i in range(5))
            h = mul(h, (-v*v, 1))
        self.assertEqual(cayley.resolvent(f), h)

    def test_certificate(self):
        data = (Path(__file__).resolve().parents[1]/"data"/"proof.txt").read_bytes()
        self.assertEqual(generate(), data)
        checker = Verifier()
        checker.check(data)
        for bad in (None, bytearray(data), data.decode(), b"", data+b"\n", data[:-1]):
            with self.assertRaises(ValueError):
                checker.check(bad)
