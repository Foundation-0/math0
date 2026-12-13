"""Exact algebra, root isolation, and independent uncertainty decisions."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations
from math import prod
import unittest

from symplectic import quantum, spectrum
from symplectic.matrix import (
    J, add, bareiss, diag, eye, inverse, matrix, matvec, mul, omega,
    projection_area_sq, scale, symplectic, transpose,
)


def permutation_det(a):
    """Small independent determinant oracle via the Leibniz formula."""
    total = Q(0)
    for p in permutations(range(len(a))):
        inversions = sum(x > y for i, x in enumerate(p) for y in p[i + 1:])
        total += (-1) ** inversions * prod(row[j] for row, j in zip(a, p))
    return total


def from_roots(roots):
    coeffs = [Q(1)]
    for r in roots:
        coeffs = [u - r * v for u, v in zip(coeffs + [0], [0] + coeffs)]
    return tuple(coeffs)


def reconstruct_entry(lower, d, i, j):
    """One entry of L diag(d) L* expanded over the rationals."""
    re = im = Q(0)
    for pivot, (x, y), (u, v) in zip(d, lower[i], lower[j]):
        re += pivot * (x * u + y * v)
        im += pivot * (y * u - x * v)
    return re, im


SHEAR = matrix(((1, 0, 0, 1), (0, 1, 1, 0), (0, 0, 1, 0), (0, 0, 0, 1)))


class LinearAlgebra(unittest.TestCase):
    def test_bareiss_with_denominators_swaps_and_singularities(self):
        for n in range(1, 6):
            for seed in range(4):
                a = matrix(tuple(Q((i * j + i + seed * j + seed) % 5 - 2, i + j + 1)
                                 for i in range(n)) for j in range(n))
                self.assertEqual(bareiss(a), permutation_det(a))
                if bareiss(a):
                    self.assertEqual(mul(a, inverse(a)), eye(n))
        self.assertEqual(bareiss(((0, 2), (Q(1, 3), 1))), Q(-2, 3))
        self.assertEqual(bareiss(((0, 1), (0, 2))), 0)
        with self.assertRaises(ValueError):
            inverse(((1, 2), (2, 4)))

    def test_shape_and_exact_entry_checks(self):
        for a in ((), ((),), ((1,), (1, 2))):
            with self.assertRaises(ValueError):
                matrix(a)
        with self.assertRaises(TypeError):
            matrix((("1",),))
        with self.assertRaises(ValueError):
            mul(eye(2), eye(3))
        with self.assertRaises(ValueError):
            omega((1, 2), (1, 2, 3))
        with self.assertRaises(ValueError):
            spectrum.ldl(((1, 2), (2, 1)))
        with self.assertRaises(ValueError):
            spectrum.ldl(((1, 0), (1, 1)))

    def test_form_bracket_and_linear_capacity(self):
        s = mul(J(2), SHEAR)
        u, v = (1, 2, -3, 0), (2, 3, 4, 5)
        self.assertTrue(symplectic(s))
        self.assertEqual(bareiss(s), 1)
        self.assertEqual(omega(u, v), 20)
        for transform in (s, transpose(s)):
            self.assertEqual(omega(matvec(transform, u), matvec(transform, v)), omega(u, v))
        for mode in range(2):
            self.assertEqual(projection_area_sq(eye(4), mode), 1)
            self.assertEqual(projection_area_sq(s, mode), 2)
        volume_only = diag((Q(1, 2), 2, Q(1, 2), 2))
        self.assertEqual(bareiss(volume_only), 1)
        self.assertFalse(symplectic(volume_only))
        with self.assertRaises(ValueError):
            projection_area_sq(volume_only, 0)

    def test_rational_williamson_and_independent_polynomial(self):
        s = mul(SHEAR, diag((2, Q(1, 3), Q(1, 2), 3)))
        inv = inverse(s)
        nu = (Q(1, 2), Q(7, 5))
        v = mul(transpose(inv), mul(diag(nu * 2), inv))
        lower, d = spectrum.ldl(v)
        self.assertEqual(mul(lower, mul(diag(d), transpose(lower))), v)
        self.assertTrue(spectrum.williamson(v, s, nu))
        self.assertFalse(spectrum.williamson(v, s, nu[::-1]))
        self.assertFalse(spectrum.williamson(v, eye(4), nu))
        self.assertEqual(spectrum.characteristic(v), from_roots(nu + tuple(-x for x in nu)))
        self.assertTrue(quantum.physical(v))
        self.assertTrue(spectrum.physical(v))

    def test_dense_covariances(self):
        for n in (2, 4, 6):
            a = matrix(tuple(Q((i * j + j + 1) % 7 - 3, i + j + 2)
                             for i in range(n)) for j in range(n))
            gram = mul(transpose(a), a)
            for scale_factor in (Q(1, 200), 1):
                v = scale(scale_factor, add(gram, eye(n)))
                self.assertEqual(spectrum.physical(v), quantum.physical(v))
                p = spectrum.characteristic(v)
                for t in (-5, 4):
                    # Recover det(tI-JV) from the even coefficients of p.
                    value = sum((-1) ** (j // 2) * x * t ** (n - j) for j, x in enumerate(p))
                    self.assertEqual(value, bareiss(add(scale(t, eye(n)), scale(-1, mul(J(n // 2), v)))))


class SturmTests(unittest.TestCase):
    def test_repeated_roots_at_both_limits(self):
        values = (-1, 0, Q(1, 3), Q(1, 2), 1)
        for roots in combinations_with_replacement(values, 4):
            p = from_roots(roots)
            for a, b in ((-1, 1), (0, Q(1, 2)), (Q(1, 3), 1), (-2, 3)):
                expected = len({x for x in roots if a < x < b})
                self.assertEqual(spectrum.sturm_count(p, a, b), expected, (roots, a, b))
            positive = sorted({x for x in roots if x > 0})
            brackets = spectrum.isolate(p, 8)
            self.assertEqual(len(brackets), len(positive))
            previous = 0
            for (a, b), root in zip(brackets, positive):
                self.assertTrue(previous <= a < root < b)
                self.assertLessEqual(b - a, Q(1, 256))
                self.assertNotEqual(spectrum.evaluate(p, a) * spectrum.evaluate(p, b), 0)
                previous = b
        with self.assertRaises(ValueError):
            spectrum.sturm_count((0,), 0, 1)
        with self.assertRaises(ValueError):
            spectrum.sturm_count((1, 0), 1, 1)

    def test_two_irrational_modes(self):
        p = spectrum.characteristic(diag((2, 3, 1, 1)))
        self.assertEqual(p, (1, 0, -5, 0, 6))
        brackets = spectrum.isolate(p, 18)
        self.assertEqual(len(brackets), 2)
        for (lo, hi), square in zip(brackets, (2, 3)):
            self.assertTrue(lo ** 2 < square < hi ** 2)
            self.assertLessEqual(hi - lo, Q(1, 1 << 18))
            self.assertEqual(spectrum.sturm_count(p, lo, hi), 1)


class UncertaintyTests(unittest.TestCase):
    def test_hermitian_zero_pivot_and_bad_symmetry(self):
        z, e, i = (0, 0), (1, 0), (0, 1)
        _, d = quantum.hermitian_ldl(((z, z), (z, e)))
        self.assertEqual(d, (0, 1))
        for h in (((z, e), (e, e)), ((e, i), (i, e)), ((i,),)):
            with self.assertRaises(ValueError):
                quantum.hermitian_ldl(h)
        for invalid in (diag((0, 1)), diag((-1, -1)), ((1, 1), (0, 1))):
            self.assertFalse(quantum.physical(invalid))
            self.assertFalse(spectrum.physical(invalid))

    def test_signed_squeezing_and_reconstruction(self):
        for b in range(-4, 5):
            v = quantum.tmsv(5, b)
            pt = quantum.partial_transpose(v)
            self.assertEqual(quantum.partial_transpose(pt), v)
            self.assertEqual(spectrum.characteristic(v), (1, 0, Q(-1, 2), 0, Q(1, 16)))
            for oracle in (quantum.physical, spectrum.physical):
                self.assertTrue(oracle(v))
                self.assertEqual(oracle(pt), b == 0)
            h = quantum.uncertainty(v)
            lower, d = quantum.hermitian_ldl(h)
            for i in range(4):
                for j in range(4):
                    self.assertEqual(reconstruct_entry(lower, d, i, j), h[i][j])
            sign = -1 if b > 0 else 1
            w = ((1, 0), (sign, 0), (0, 1), (0, sign))
            self.assertEqual(quantum.witness(pt, w), Q(-4 * abs(b), 5 + abs(b)))
        with self.assertRaises(ValueError):
            quantum.tmsv(2, -2)

    def test_physicality_and_ppt_boundaries(self):
        for epsilon in (0, Q(1, 10_000_000)):
            one_mode = diag((Q(1, 2) - epsilon,) * 2)
            c, s = Q(3, 4), Q(1, 4) + epsilon
            v = ((c, s, 0, 0), (s, c, 0, 0), (0, 0, c, -s), (0, 0, -s, c))
            pt = quantum.partial_transpose(v)
            for oracle in (quantum.physical, spectrum.physical):
                self.assertEqual(oracle(one_mode), epsilon == 0)
                self.assertTrue(oracle(v))
                self.assertEqual(oracle(pt), epsilon == 0)
            w = ((1, 0), (-1, 0), (0, 1), (0, -1))
            self.assertEqual(quantum.witness(pt, w), -4 * epsilon)
