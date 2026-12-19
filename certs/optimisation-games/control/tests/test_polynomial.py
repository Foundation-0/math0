"""Analytic controls for the polynomial and interval tests."""

import unittest
from fractions import Fraction as F
from itertools import product
from math import comb

from control_certs import (
    bareiss, cayley, cayley_polynomial, corners, hurwitz, hurwitz_minors,
    imaginary_parts, jury, jury_table, kharitonov, lienard_chipart, routh,
    routh_table, schur, segment_minimum, verify_line,
)


class PolynomialTests(unittest.TestCase):
    def test_determinants_and_pivots(self):
        self.assertEqual(bareiss([[0, 1], [2, 3]]), -2)
        self.assertEqual(bareiss([[0, 3], [0, 1]]), 0)
        self.assertEqual(bareiss([[1, 2, 3], [1, 2, -1], [0, 3, 1]]), 12)
        self.assertRaises(ValueError, bareiss, [[1], [2]])
        self.assertRaises(ValueError, bareiss, [[F(1, 2)]])
        self.assertEqual(hurwitz_minors([6, 11, 6, 1]), (6, 60, 360))
        self.assertEqual([x[0] for x in routh_table([6, 11, 6, 1])], [1, 6, 10, 6])
        for n in range(1, 11):
            a = tuple(F(-comb(n, k), 7) for k in range(n+1))
            d = (1,) + hurwitz_minors(a)
            self.assertEqual(d[-1], F(2**(n*(n-1)//2), 7**n))
            self.assertEqual([r[0] for r in routh_table(a)][1:],
                             [d[i] / d[i-1] for i in range(1, n+1)])

    def test_boundaries(self):
        for row in ((0, 1), (1, 0, 1), (1, 1, 1, 1), (1, 1, 1, 1, 1)):
            self.assertFalse(hurwitz(row))
        for row in ((1, 1), (-1, 1), (1, 0, 1), (0, 0, -1, -1)):
            self.assertFalse(schur(row))
        self.assertEqual(cayley_polynomial((1, 1)), (2, 0))
        self.assertTrue(schur([0]*10 + [-2]))
        self.assertEqual(jury_table([1, 2, 4]), ((1, 2, 4), (2, 5)))

    def test_cayley_identity(self):
        for a in ((-1, 4, -2, 3), (F(1, 2), -3, 4), (1, 3, 3, 1)):
            b = cayley_polynomial(a)
            for x in [F(k, 5) for k in range(-6, 5)]:
                z = (1+x)/(1-x)
                self.assertEqual(sum(c*x**k for k,c in enumerate(b)),
                                 (1-x)**(len(a)-1)*sum(c*z**k for k,c in enumerate(a)))

    def test_known_real_roots(self):
        roots = (-2, -1, F(-1, 2), 0, F(1, 3), 1, 2)
        for x, y, z in product(roots, repeat=3):
            a = (-x*y*z, x*y+x*z+y*z, -x-y-z, 1)
            self.assertEqual(hurwitz(a), max(x, y, z) < 0)
            self.assertEqual(schur(a), max(abs(x), abs(y), abs(z)) < 1)

    def test_box(self):
        l, u = (1, 2, 2, 1), (2, 3, 3, 2)
        self.assertEqual(kharitonov(l, u), (True, True, False, True))
        self.assertEqual(corners(l, u)[2], (2, 2, 2, 2))
        self.assertEqual(imaginary_parts(corners(l, u)[2], 1), (0, 0))
        self.assertEqual(imaginary_parts([2, 2, 1, 1], 2), (0, 0))
        self.assertEqual(segment_minimum(l, (5, 3, 3, F(9, 8))), (F(383, 128), F(1, 8)))
        self.assertEqual(segment_minimum((1, F(5, 4), F(5, 4), 1),
                                         (F(19, 2), F(13, 4), F(13, 4), 1)),
                         (F(-13, 64), F(7, 16)))
        self.assertRaises(ValueError, corners, u, l)
        self.assertRaises(ValueError, imaginary_parts, l, 0)
        self.assertRaises(ValueError, segment_minimum, (1, 1), (2, 2))

    def test_input_contract(self):
        for decide in (routh, lienard_chipart, jury, cayley):
            for a in ([], [1], [1, 0], [True, 1], ["1", 1], [complex(1), 1]):
                self.assertRaises(ValueError, decide, a)
        self.assertRaises(ValueError, verify_line, b"CT 1 1 1 1")
        self.assertRaises(ValueError, verify_line, b"CT 1 1 1 1\n\n")
