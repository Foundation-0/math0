"""Oracles for marked subdivisions, tropical expansions and planar regions."""

from fractions import Fraction as Q
from itertools import product
from random import Random
from unittest import TestCase

from tropical import encode, verify
from tropical.geometry import newton, relu


class SubdivisionTests(TestCase):
    def test_square_circuit(self):
        for a, b, c, d in product((-1, 0, 1), repeat=4):
            proof = newton([(0, 0, a), (1, 0, b), (0, 1, c), (1, 1, d)])
            verify(encode(proof))
            k = proof.index("CELLS") + 2
            # The higher of the two diagonal midpoints lies on the upper hull.
            if a + d == b + c:
                self.assertEqual(proof[k:], [15, a - b, a - c, 0, "DUAL", 0])
            else:
                masks = [11, 13] if a + d > b + c else [7, 14]
                self.assertEqual(proof[k:k + 8:4], masks)
                self.assertEqual(proof[k + 3:k + 8:4], [1, 1])
                self.assertEqual(proof[k + 8:], ["DUAL", 1, 0, 1])

    def test_cayley_mixed_cell(self):
        # Two triangular supports. Mask 30 selects one edge of each.
        proof = newton([(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0),
                        (0, 0, 1, 0), (1, 0, 1, -1), (0, 1, 1, -2)])
        verify(encode(proof))
        self.assertEqual(proof[proof.index("CELLS") + 1:],
                         [3, 15, 0, 0, 0, 1, 30, 1, 1, 1, 1, 60, 1, 2, 2, 1,
                          "DUAL", 2, 0, 1, 1, 2])

    def test_marks_and_adjacency(self):
        box = [(0, 0, 0), (2, 0, 0), (2, 2, 0), (0, 2, 0)]
        for height, mask in [(-1, 15), (0, 31)]:
            proof = newton([*box, (1, 1, height)])
            verify(encode(proof))
            self.assertEqual(proof[-6:], [mask, 0, 0, 0, "DUAL", 0])
        proof = newton([*box, (1, 1, Q(1, 2))])
        verify(encode(proof))
        # Opposite cells share the center but no edge.
        self.assertEqual(proof[-10:], ["DUAL", 4, 0, 1, 0, 2, 1, 3, 2, 3])

    def test_missing_cell(self):
        proof = newton([(0, 0, 0), (3, 0, 0), (0, 1, 0), (3, 1, Q(2, 7))])
        verify(encode(proof))
        # The remaining vertex is valid, and the truncated edge list is
        # consistent with the alleged subdivision. Completeness must fail.
        k = proof.index("CELLS") + 1
        proof[k:] = [1, *proof[k + 1:k + 5], "DUAL", 0]
        with self.assertRaisesRegex(ValueError, "missing upper cell"):
            verify(encode(proof))

    def test_collinear_maximizers(self):
        # Three maximizers at (0,-1) span only an edge.
        proof = newton([(0, 0, 0), (1, 0, 0), (2, 0, 0), (0, 1, 0)])
        proof[-6:-2] = [7, 0, -1, 0]
        with self.assertRaisesRegex(ValueError, "dependent ties"):
            verify(encode(proof))

    def test_invalid_support(self):
        for terms in [[], [(0, 0, 0), (1, 1, 0), (2, 2, 0)],
                      [(0, 0, 0), (0, 0, 1), (1, 1, 0)],
                      [(0, 0, 0), (0, 1, 0), (Q(1, 2), 1, 0)]]:
            with self.assertRaises(ValueError):
                newton(terms)


def _feasible(lines, mask):
    """Eliminate y then x in an open system by Fourier–Motzkin."""
    lower, upper, constraints = [], [], []
    for i, line in enumerate(lines):
        sign = 1 if mask & (1 << i) else -1
        a, b, c = (sign * z for z in line[:3])
        if b:
            (lower if b > 0 else upper).append((Q(-a, b), Q(-c, b)))
        else:
            constraints.append((a, c))
    for (a, c), (b, d) in product(lower, upper):
        constraints.append((b - a, d - c))
    lo = [Q(-c, a) for a, c in constraints if a > 0]
    hi = [Q(-c, a) for a, c in constraints if a < 0]
    return (all(a or c > 0 for a, c in constraints)
            and all(x < y for x, y in product(lo, hi)))


class RegionTests(TestCase):
    def test_strict_feasibility_oracle(self):
        rng = Random(237)
        for n in range(1, 7):
            for _ in range(4):
                lines = [(1, i, Q(rng.randrange(-3, 4), 2), (-1) ** i)
                         for i in range(n)]
                proof = relu(lines)
                verify(encode(proof))
                k = proof.index("REGIONS") + 2
                masks = [m for m in range(1 << n) if _feasible(lines, m)]
                self.assertEqual(proof[k::6], masks)

    def test_tropical_identity(self):
        units = [(2, -1, Q(1, 2), 3), (-4, 2, -1, Q(-3, 2)),
                 (0, 0, 1, 3), (1, 0, 0, -5), (0, 1, 0, 0)]
        proof = relu(units)
        verify(encode(proof))
        f, g, lines = (proof.index(name) for name in ("F", "G", "LINES"))
        self.assertEqual(proof[lines + 1], 1)
        for x, y in product((-1, 0, Q(1, 2)), repeat=2):
            def evaluate(first, stop):
                return max(proof[i] * x + proof[i + 1] * y + proof[i + 2]
                           for i in range(first + 2, stop, 3))
            value = sum(w * max(0, a * x + b * y + c) for a, b, c, w in units)
            self.assertEqual(evaluate(f, g) - evaluate(g, lines), value)

    def test_canceled_hinge(self):
        proof = relu([(1, 0, 0, 1), (-1, 0, 0, -1)])
        self.assertEqual(proof[-8:-5], ["REGIONS", 1, 0])
        proof[-5] = 0  # an interior point even on the canceled hinge
        verify(encode(proof))
        proof[-3] = 0  # zero value at the origin cannot certify a zero slope
        with self.assertRaises(ValueError):
            verify(encode(proof))

    def test_ties_and_parallel_lines(self):
        for units, count in [
                ([(1, 0, 0, 1), (0, 1, 0, 1), (1, 1, 0, -1)], 6),
                ([(0, 1, i, 1) for i in range(6)], 7),
                ([(0, 0, 1, -1)], 1)]:
            proof = relu(units)
            verify(encode(proof))
            self.assertEqual(proof[proof.index("REGIONS") + 1], count)

    def test_thin_strip(self):
        # The gap is much narrower than the spacing of binary64 near one.
        gap = Q(1, 10**24)
        proof = relu([(1, 0, -1, 1), (1, 0, -1 - gap, -1)])
        verify(encode(proof))
        k = proof.index("REGIONS") + 1
        self.assertEqual(proof[k], 3)
        self.assertEqual(proof[k + 7], 1)
        self.assertTrue(1 < proof[k + 8] < 1 + gap)

    def test_boundary_point(self):
        proof = relu([(1, 0, 0, 1)])
        proof[-5] = 0
        with self.assertRaisesRegex(ValueError, "point on a bend"):
            verify(encode(proof))

    def test_equal_lengths(self):
        tangent = [(Q(1 - i * i, 1 + i * i), Q(2 * i, 1 + i * i), -1,
                    -1 if i % 2 else 2) for i in range(8)]
        coincident = [(1, 0, c, w) for _, _, c, w in tangent]
        for (a, b, c, w), unit in zip(tangent, coincident, strict=True):
            self.assertEqual(a * a + b * b + c * c + w * w,
                             sum(t * t for t in unit))
        for units, count in [(tangent, 37), (coincident, 2)]:
            proof = relu(units)
            verify(encode(proof))
            self.assertEqual(proof[proof.index("REGIONS") + 1], count)
