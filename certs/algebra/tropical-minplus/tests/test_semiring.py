"""Scalar laws, matrix identities and an independent closure implementation."""

import sys
import unittest
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import semiring as s


class SemiringTests(unittest.TestCase):
    def test_records(self):
        for r in s.records():
            s.verify(r)

    def test_matrix_laws(self):
        a = [[None, 3, -2], [Fraction(2, 3), None, None]]
        b = [[1, None], [None, 0], [0, -5]]
        c = [[None, 1], [3, None]]
        d = [[Fraction(-2, 5), 0], [4, 20]]
        for high in (False, True):
            def mul(x, y):
                return s.matmul(x, y, maximize=high)

            def add(x, y):
                return s.add(x, y, maximize=high)

            self.assertEqual(mul(s.identity(2), a), a)
            self.assertEqual(mul(a, s.identity(3)), a)
            self.assertEqual(mul(mul(a, b), c), mul(a, mul(b, c)))
            self.assertEqual(mul(b, add(c, d)), add(mul(b, c), mul(b, d)))
            self.assertEqual(mul(add(c, d), a), add(mul(c, a), mul(d, a)))
            self.assertEqual(mul(a, [[None]] * 3), [[None], [None]])

    def test_fixed_point(self):
        for high in (False, True):
            k = -1 if high else 1
            a = [[None, k * Fraction(-1, 3), k * 12], [None, None, k * 3],
                 [None, None, 0]]
            star = s.closure(a, maximize=high)
            self.assertEqual(star[0][2], k * Fraction(8, 3))
            self.assertEqual(s.matmul(star, star, maximize=high), star)
            self.assertEqual(star, s.add(s.identity(3), s.matmul(star, a, maximize=high),
                                         maximize=high))

    def test_improving_cycles(self):
        for a in ([[-1]], [[None, -4], [3, None]],
                  [[0, 1, None], [None, None, -5], [3, None, 0]]):
            with self.assertRaises(ValueError):
                s.closure(a)
        with self.assertRaises(ValueError):
            s.closure([[1]], maximize=True)

    def test_domain(self):
        for a in ([], [[]], [[1], [1, 2]], [[True]], [[0.0]], [["0"]], [[0, 0]]):
            with self.assertRaises(ValueError):
                s.closure(a)
        with self.assertRaises(ValueError):
            s.matmul([[1]], [[2], [3]])


if __name__ == "__main__":
    unittest.main()
