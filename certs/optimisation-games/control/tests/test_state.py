"""Direct checks of the exact state-space API."""

import unittest
from fractions import Fraction as F

from control_certs.state import (
    ackermann, brl, care, dare, kalman, ldl_pivots, obstruction, pbh,
)

I = ((1, 0), (0, 1))
P = ((2, 1), (1, 2))
CHAIN = ((0, 1), (0, 0))
INPUT = ((0,), (1,))


class StateTests(unittest.TestCase):
    def test_diagonal_modes(self):
        # Distinct diagonal modes give Vandermonde blocks on the active indices.
        roots = (F(-7, 2), 0, F(2, 3))
        a = tuple(tuple(x if i == j else 0 for j in range(3)) for i, x in enumerate(roots))
        for mask in range(8):
            b = tuple(((mask >> j) & 1,) for j in range(3))
            c = (tuple(1 - row[0] for row in b),)
            self.assertEqual(kalman(a, b, c), (mask.bit_count(), 3 - mask.bit_count()))
            expected = tuple((2 + b[i][0], 2 + c[0][i]) for i in range(3))
            self.assertEqual(pbh(a, b, c, roots), expected)

    def test_repeated_mode_and_missing_spectrum(self):
        c = ((1, 0),)
        self.assertEqual(kalman(CHAIN, INPUT, c), (2, 2))
        self.assertEqual(pbh(CHAIN, INPUT, c, (0, 0)), ((2, 2), (2, 2)))
        self.assertEqual(kalman(I, INPUT, c), (1, 1))
        self.assertEqual(pbh(I, INPUT, c, (1, 1)), ((1, 1), (1, 1)))
        self.assertEqual(pbh(I, I, I, (1, 1)), ((2, 2), (2, 2)))
        self.assertRaises(ValueError, pbh, CHAIN, INPUT, c, (0,))
        self.assertRaises(ValueError, pbh, ((1, 0), (0, 2)), INPUT, c, (1, 1))
        self.assertRaises(ValueError, pbh, ((0, 1), (-1, 0)), INPUT, c, (0, 0))

    def test_obstruction(self):
        a = ((1, 2), (0, -1))
        b = ((1,), (-1,))
        obstruction(a, b, 1, (1, 1))
        obstruction(CHAIN, ((1,), (0,)), 0, (0, 1))
        self.assertRaises(ValueError, obstruction, a, b, 1, (0, 0))
        self.assertRaises(ValueError, obstruction, a, b, 2, (1, 1))
        self.assertRaises(ValueError, obstruction, a, I, 1, (1, 1))
        self.assertRaises(ValueError, obstruction, a, ((1,), (0,)), -1, (0, 1))

    def test_placement(self):
        self.assertEqual(ackermann(CHAIN, INPUT, (2, 3, 1)), (2, 3))
        self.assertEqual(ackermann(((0, 1), (-5, -4)), ((0,), (2,)), (F(1, 2), F(3, 2), 1)),
                         (F(-9, 4), F(-5, 4)))
        self.assertRaises(ValueError, ackermann, I, INPUT, (2, 3, 1))
        self.assertRaises(ValueError, ackermann, CHAIN, I, (2, 3, 1))
        self.assertRaises(ValueError, ackermann, CHAIN, INPUT, (2, 3, 2))

    def test_ldl(self):
        tiny = F(1, 2**90)
        self.assertEqual(ldl_pivots(P), (2, F(3, 2)))
        self.assertEqual(ldl_pivots(((1, 1), (1, 1 + tiny))), (1, tiny))
        for m in ((), ((),), ((1,), (0,)), ((1, 2), (0, 1)), ((1, 1), (1, 1)),
                  ((1, 1), (1, 1 - tiny)), ((-1, 0), (0, -1)), (("1",),)):
            self.assertRaises(ValueError, ldl_pivots, m)

    def test_lqr(self):
        self.assertEqual(care(CHAIN, INPUT, ((1, 0), (0, 2)), ((1,),), P), ((1, 2),))
        a = ((1, F(1, 2)), (0, F(1, 2)))
        q = ((F(9, 7), F(11, 14)), (F(11, 14), F(25, 14)))
        self.assertEqual(dare(a, ((1,), (1,)), q, ((1,),), P), ((F(3, 7), F(3, 7)),))
        self.assertEqual(care(((0, 0), (0, 0)), I, P, P, P), I)
        self.assertEqual(dare(I, I, ((1, F(1, 2)), (F(1, 2), 1)), P, P),
                         ((F(1, 2), 0), (0, F(1, 2))))
        self.assertRaises(ValueError, care, CHAIN, INPUT, I, ((1,),), P)
        self.assertRaises(ValueError, dare, a, INPUT, q, ((1,),), P)
        # Equalities alone can hold for indefinite, singular or nonstabilizing data.
        self.assertRaises(ValueError, care, ((0,),), ((1,),), ((1,),), ((1,),), ((-1,),))
        self.assertRaises(ValueError, care, ((1,),), ((1,),), ((-1,),), ((1,),), ((1,),))
        self.assertRaises(ValueError, dare, ((1,),), ((0,),), ((0,),), ((1,),), ((1,),))
        self.assertRaises(ValueError, dare, ((0,),), ((1,),), ((1,),), ((-2,),), ((1,),))

    def test_bounded_real_strictness(self):
        self.assertEqual(brl(((-2, 1), (0, -1)), INPUT, ((1, 0),), I, 1), (3, F(2, 3)))
        # G(s) = 1/(s+1) has norm 1 at s = 0. Equality must fail.
        plant = (((-1,),), ((1,),), ((1,),), ((1,),))
        for g in (1, 0, -2, 1 - F(1, 2**60)):
            self.assertRaises(ValueError, brl, *plant, g)
        g = 1 + F(1, 2**60)
        self.assertEqual(brl(*plant, g), (1 - 1 / g**2,))
        self.assertRaises(ValueError, brl, ((2,),), ((1,),), ((1,),), ((-1,),), 1)
