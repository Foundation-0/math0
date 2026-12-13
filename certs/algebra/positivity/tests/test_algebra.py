"""Independent checks of the rational cone and the classical examples."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
import unittest

from positivity.algebra import determinant, ldl, minors, natural, rational
from positivity.classics import classics
from positivity.polynomial import (
    gram, gram_map, lift, moment_matrix, monomials, multiply, norm, pairing,
    polynomial, preordering, separator, square_gram,
)


def principal_minors(a):
    """Laplace expansion on row and column sets, independent of elimination."""
    @cache
    def cofactor(rows, columns):
        if not rows:
            return 1
        row = a[rows[0]]
        return sum((-1)**j * row[c] * cofactor(rows[1:], columns[:j] + columns[j+1:])
                   for j, c in enumerate(columns) if row[c])

    try:
        for k in range(1, len(a) + 1):
            for indices in combinations(range(len(a)), k):
                yield k, cofactor(indices, indices)
    finally:
        cofactor.cache_clear()


class LinearAlgebra(unittest.TestCase):
    def test_domains(self):
        for value in (True, "1", None, b"1"):
            self.assertRaises(TypeError, rational, value)
            self.assertRaises(TypeError, ldl, [[value]])
        for value in (-1, True, Q(1)):
            self.assertRaises(ValueError, natural, value)
        for rows in ([], [[1, 2]], [[1, 2], [1]], [[0, 1], [2, 0]]):
            self.assertRaises(ValueError, ldl, rows)

    def test_singular_pivot(self):
        zero = ldl([[0, 0], [0, 0]])
        self.assertTrue(zero.psd)
        self.assertEqual(zero.pivots, ())
        a = ((0, 0, 0), (0, Q(1, 2), -1), (0, -1, 2))
        f = ldl(a)
        self.assertTrue(f.psd)
        self.assertEqual(f.permutation[0], 2)
        self.assertEqual(f.pivots, (2,))
        self.assertEqual(f.reconstruct(), a)
        self.assertEqual(determinant(a), 0)

    def test_negative_directions(self):
        # Includes an indefinite Schur complement with vanishing diagonal.
        for a in ([[-1]], [[0, -2], [-2, 0]], [[1, 2], [2, 1]],
                  [[4, 2, 2], [2, 1, 2], [2, 2, 1]],
                  [[36, 6, 6], [6, 10, 7], [6, 7, 4]]):
            f = ldl(a)
            self.assertFalse(f.psd)
            self.assertRaises(ValueError, f.reconstruct)
            v = f.negative
            self.assertEqual(len(v), len(a))
            self.assertLess(sum(v[i] * c * v[j] for i, row in enumerate(a)
                                for j, c in enumerate(row)), 0)

    def test_minor_signs(self):
        a = [[0, Q(1, 3)], [2, 4]]
        self.assertEqual([v for _, _, v in minors(a)], [0, Q(1, 3), 2, 4, Q(-2, 3)])


class PolynomialCone(unittest.TestCase):
    def test_inputs(self):
        for p in ({(0,): 0}, {(True,): 1}, {(-1,): 1}, {(1, 0): 1}):
            self.assertRaises(ValueError, polynomial, 1, p)
        self.assertRaises(TypeError, polynomial, 1, {(1,): True})
        self.assertRaises(TypeError, polynomial, 1, [])
        self.assertRaises(ValueError, moment_matrix, 1, 1, {(3,): 1})
        self.assertRaises(ValueError, separator, 1, 1, {(3,): 1}, {})
        self.assertRaises(ValueError, gram_map, 1, [(0,), (0,)], [[1, 0], [0, 1]])
        self.assertRaises(ValueError, gram_map, 1, [(0,)], [[1, 0], [0, 1]])
        self.assertRaises(ValueError, lift, 1, {}, -1, [])
        self.assertRaises(ValueError, square_gram, 1, [(-1, {(0,): 1})])

    def test_gram_and_duality(self):
        b = monomials(1, 2)
        a = [[1, 0, -1], [0, 2, 0], [-1, 0, 1]]
        p = {(0,): 1, (4,): 1}
        self.assertTrue(gram(1, p, b, a))
        self.assertFalse(gram(1, {}, b, a))
        # Both alternative representations expand to p.
        for bad in ([[1, 1, -1], [-1, 2, 0], [-1, 0, 1]],
                    [[1, 0, 1], [0, -2, 0], [1, 0, 1]]):
            self.assertEqual(gram_map(1, b, bad), p)
            self.assertFalse(gram(1, p, b, bad))
        y = {(0,): 7, (1,): 3, (2,): Q(-1, 5), (4,): 2}
        m = moment_matrix(1, 2, y)
        self.assertEqual(pairing(p, y), sum(a[i][j] * m[j][i]
                                            for i, j in product(range(3), repeat=2)))
        self.assertFalse(separator(1, 2, {(2,): 1}, y))
        self.assertFalse(separator(1, 2, p, {}))

    def test_preordering(self):
        one = {(0,): 1}
        gs = [{(1,): 1}, {(0,): 1, (1,): -1}]
        p = {(1,): Q(1, 2), (2,): Q(-1, 2)}
        self.assertTrue(preordering(1, p, gs, [(Q(1, 2), 3, one)]))
        self.assertFalse(preordering(1, p, gs, [(Q(1, 2), 1, one)]))
        for terms in ([], [(0, 3, one)], [(1, 4, one)], [(1, -1, one)]):
            self.assertRaises(ValueError, preordering, 1, p, gs, terms)

    def test_classics(self):
        expected = {"motzkin": (2, 3, -1, 7), "robinson": (2, 3, -3, 7),
                    "choi-lam": (3, 2, -1, 6)}
        cases = classics()
        self.assertEqual(set(cases), set(expected))
        for name, (n, d, value, rank) in expected.items():
            with self.subTest(name=name):
                p, y, r, squares = cases[name]
                self.assertEqual(pairing(p, y), value)
                self.assertTrue(separator(n, d, p, y))
                self.assertEqual(r, 1)
                self.assertTrue(lift(n, p, r, squares))
                self.assertFalse(lift(n, p, 0, squares))
                basis, a = square_gram(n, squares)
                self.assertTrue(gram(n, multiply(p, norm(n)), basis, a))

                # Build the entire moment matrix independently from multi-indices.
                b = [e for e in product(range(d+1), repeat=n) if sum(e) <= d]
                m = tuple(tuple(y.get(tuple(map(sum, zip(e, f))), 0) for e in b)
                          for f in b)
                self.assertEqual(m, moment_matrix(n, d, y))
                checks = list(principal_minors(m))
                self.assertEqual(len(checks), 1023)
                self.assertGreaterEqual(min(v for _, v in checks), 0)
                self.assertEqual(max(k for k, v in checks if v), rank)
                self.assertEqual(len(ldl(m).pivots), rank)
