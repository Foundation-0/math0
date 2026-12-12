"""Signing identities, weak interlacing, and explicit spectral obstructions."""

import unittest
from itertools import combinations_with_replacement, product

from ramcert.graphs import biclique, complete, from_edges, lift_bases, validate
from ramcert.lifts import census, interlace, lift, matching
from ramcert.spectral import bounds, charpoly


def _product(p, q):
    result = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            result[i + j] += a * b
    return tuple(result)


def _poly(roots):
    result = (1,)
    for x in roots:
        result = _product(result, (1, -x))
    return result


class InterlacingTests(unittest.TestCase):
    def test_against_known_root_lists(self):
        samples = combinations_with_replacement((-2, 0, 1), 4)
        for a, b in product(samples, repeat=2):
            expected = all(max(a[i], b[i]) <= min(a[i + 1], b[i + 1])
                           for i in range(3))
            self.assertEqual(interlace(_poly(a), _poly(b)), expected, (a, b))

    def test_nonreal_and_close_repeated_roots(self):
        self.assertFalse(interlace((1, 0, 1), (1, 0, 1)))
        p, q = (1, -(10**40), 1), (1, -(10**40), 2)
        self.assertTrue(interlace(p, q))
        self.assertFalse(interlace(_product(p, p), _product(q, q)))


class LiftTests(unittest.TestCase):
    def test_all_signings_without_switching(self):
        for g in (complete(4), complete(5), biclique(3)):
            count = 1 << (len(g) * validate(g) // 2)
            sums = [0] * (len(g) + 1)
            for mask in range(count):
                for i, coeff in enumerate(charpoly(g, mask)):
                    sums[i] += coeff
            self.assertEqual(sums, [c * count for c in matching(g)])

    def test_irregular_and_disconnected(self):
        path = from_edges(4, [(0, 1), (1, 2), (2, 3)])
        self.assertEqual(matching(path), (1, 0, -3, 0, 1))
        triangles = from_edges(6, [(i, (i + 1) % 3) for i in range(3)] +
                               [(i + 3, (i + 1) % 3 + 3) for i in range(3)])
        result = census(triangles)
        self.assertEqual((result.total, result.both, len(result.path)), (64, 64, 3))

    def test_census_and_splitting(self):
        # Reference counts from signed walk traces and translated coefficients.
        expected = {
            "K4": (64, 56, 48, 8),
            "K5": (1024, 1008, 992, 16),
            "K6": (32768, 30336, 27904, 608),
            "K3_3": (512, 480, 480, 16),
            "K4_4": (65536, 63360, 63360, 96),
            "Petersen": (32768, 32256, 31744, 256),
            "Heawood": (2097152, 1916928, 1916928, 9216),
        }
        for name, g in lift_bases():
            with self.subTest(name=name):
                d = validate(g)
                r = census(g)
                self.assertEqual((r.total, r.upper, r.both, r.mask), expected.pop(name))
                self.assertEqual(r.path[0], matching(g))
                self.assertEqual(r.path[-1], r.signed)
                self.assertEqual(r.signed, charpoly(g, r.mask))
                self.assertEqual(charpoly(lift(g, r.mask)), _product(charpoly(g), r.signed))
                self.assertEqual(len(r.path), len(g) * d // 2 - len(g) + 2)
                for parent, child in zip(r.path, r.path[1:]):
                    sibling = tuple(2 * a - b for a, b in zip(parent, child, strict=True))
                    self.assertTrue(interlace(child, sibling))
                    self.assertEqual(bounds(child, d)[3], 0)
                self.assertEqual(bounds(r.signed, d)[0], 0)
        self.assertEqual(expected, {})

    def test_upper_bound_alone_can_fail(self):
        # All edges except the first are negative. The lowest new eigenvalue
        # is -1 - 2 sqrt(3), strictly between -5 and -4, hence nontrivial.
        p = charpoly(complete(6), (1 << 15) - 2)
        self.assertEqual(p, _product(_poly((-1, 1, 1, 1)), (1, 2, -11)))
        self.assertEqual(bounds(p, 5), (1, 0, 0, 0))

    def test_invalid_signings(self):
        for bad in (-1, 64, True, "0"):
            with self.assertRaises(ValueError):
                lift(complete(4), bad)
