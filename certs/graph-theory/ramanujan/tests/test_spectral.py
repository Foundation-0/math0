"""Exact comparison with elimination, directed walks and rational brackets."""

from itertools import combinations
from math import comb
import unittest

from ramcert import examples, graphs, incidence, spectral
from ramcert.certificate import analyze


def determinant(matrix):
    """Bareiss elimination with row exchanges on an integer square matrix."""
    rows = [list(row) for row in matrix]
    n = len(rows)
    sign = divisor = 1
    for i in range(n - 1):
        k = next((k for k in range(i, n) if rows[k][i]), None)
        if k is None:
            return 0
        if i != k:
            rows[i], rows[k] = rows[k], rows[i]
            sign = -sign
        pivot = rows[i][i]
        for j in range(i + 1, n):
            for t in range(i + 1, n):
                num = pivot * rows[j][t] - rows[j][i] * rows[i][t]
                rows[j][t], rem = divmod(num, divisor)
                if rem:
                    raise ArithmeticError("inexact Bareiss division")
        divisor = pivot
    return sign * rows[-1][-1]


def rank(matrix, n):
    """Rank over Q by integer row operations, including rectangular inputs."""
    rows = [list(row) for row in matrix]
    i = 0
    for j in range(n):
        k = next((k for k in range(i, len(rows)) if rows[k][j]), None)
        if k is not None:
            rows[i], rows[k] = rows[k], rows[i]
            for t in range(i + 1, len(rows)):
                a, b = rows[i][j], rows[t][j]
                rows[t] = [a * x - b * y for x, y in zip(rows[t], rows[i])]
            i += 1
    return i


def evaluate(p, a, b=1):
    """Integer b^deg(p) p(a/b) for descending p and positive b."""
    return sum(c * a**(len(p) - 1 - i) * b**i for i, c in enumerate(p))


class MatrixTests(unittest.TestCase):
    def test_signed_characteristic_by_determinants(self):
        g = graphs.complete(4)
        for mask in range(64):
            p = spectral.charpoly(g, mask)
            matrix = [[0] * 4 for _ in g]
            for k, (i, j) in enumerate(combinations(range(4), 2)):
                matrix[i][j] = matrix[j][i] = 1 if mask & (1 << k) else -1
            # Five values determine the entire polynomial of degree four.
            for x in range(-2, 3):
                for i in range(4):
                    matrix[i][i] = x
                self.assertEqual(evaluate(p, x), determinant(matrix))

    def test_full_bass_formula(self):
        for g in (graphs.complete(3), graphs.complete(4), graphs.biclique(3)):
            arcs = [(i, j) for i in range(len(g)) for j in range(len(g))
                    if g[i] & (1 << j)]
            walk = [[int(j == k and i != t) for k, t in arcs] for i, j in arcs]
            poly = spectral.inverse_zeta(spectral.charpoly(g), graphs.validate(g))
            self.assertEqual(len(poly), len(arcs) + 1)
            # Compare det(I-uB) at 2m+1 points, including the singular u=1.
            for u in range(-len(arcs) // 2, len(arcs) // 2 + 1):
                matrix = [[int(i == j) - u * a for j, a in enumerate(row)]
                          for i, row in enumerate(walk)]
                self.assertEqual(evaluate(poly[::-1], u), determinant(matrix))

    def test_incidence_all_graphs_on_four_vertices(self):
        pairs = list(combinations(range(4), 2))
        for mask in range(64):
            links = [e for k, e in enumerate(pairs) if mask & (1 << k)]
            g = graphs.from_edges(4, links)
            m = [[int(i in e) for i in range(4)] for e in links]
            result = incidence.kernel(g)
            self.assertEqual(result.rank, rank(m, 4))
            self.assertEqual(rank(result.basis, 4), 4 - result.rank)
            for v in result.basis:
                for i, j in links:
                    self.assertEqual(v[i] + v[j], 0)
            for unsigned in (True, False):
                x = (-2, 1, 4, -3)
                diag = sum(g[i].bit_count() * x[i]**2 for i in range(4))
                cross = 2 * sum(x[i] * x[j] for i, j in links)
                self.assertEqual(incidence.energy(g, x, unsigned=unsigned),
                                 diag + (cross if unsigned else -cross))

    def test_mixed_components_and_forests(self):
        g = next(g for name, g, _ in examples.corpus() if name == "Mixed10")
        result = analyze(g)
        self.assertTrue(result.ramanujan)
        self.assertFalse(result.gap)
        self.assertEqual(result.incidence.components, 2)
        self.assertEqual(result.incidence.rank, 9)
        self.assertEqual(len(result.incidence.basis), 1)
        self.assertEqual(result.nontrivial, (1, 3, 3, 1, 0, 0, 0, 0))
        for g in ((0, 0, 0), (2, 1, 8, 4)):
            a = analyze(g)
            self.assertEqual(a.nontrivial, (1,))
            self.assertIsNone(a.graph_rh)
            self.assertEqual(spectral.inverse_zeta(a.characteristic, a.degree), (1,))

    def test_nonbipartite_signless_gap(self):
        for g in (graphs.complete(4), graphs.petersen(), graphs.coxeter(),
                  graphs.paley(13), graphs.hoffman_singleton()):
            a = analyze(g)
            d = a.degree
            self.assertTrue(a.gap)
            self.assertEqual(a.incidence.rank, len(g))
            # d - 2 sqrt(d-1) > (d-2)^2/(2d). Prove the weaker rational
            # bound independently by strict positivity of all coefficients
            # of det(t I + 2d Q - (d-2)^2 I), expanded by the binomial theorem.
            n = len(g)
            shift = 2*d*d - (d-2)**2
            coeff = tuple(c * (-2*d)**i for i, c in enumerate(a.characteristic))
            for k in range(n + 1):
                value = sum(c * comb(n-i, k) * shift**(n-i-k)
                            for i, c in enumerate(coeff[:n-k+1]))
                self.assertGreater(value, 0)


class PolynomialTests(unittest.TestCase):
    def test_repeated_algebraic_endpoints(self):
        # Triple endpoints, a double exterior root and a simple zero.
        for d, left in ((3, -3), (5, -5)):
            factor = (1, 0, -4 * (d - 1))
            p = (1, 0)
            for _ in range(3):
                p = spectral.product(p, factor)
            self.assertTrue(spectral.jury(p, d))
            self.assertEqual(spectral.bounds(p, d), (0, 1, 1, 0))
            p = spectral.product(p, (1, -2 * left, left**2))
            self.assertEqual(spectral.bounds(p, d), (1, 1, 1, 0))
            self.assertFalse(spectral.jury(p, d))
            self.assertEqual(list(spectral.squarefree(p)),
                             [(1, (1, 0)), (2, (1, -left)), (3, factor)])

    def test_close_roots_at_a_square_endpoint(self):
        # p(4) = +/-1. Both roots are positive and the larger exceeds 4.
        scale = 10**80
        for delta, count in ((1, 2), (-1, 1)):
            p = (1, -scale, 4 * scale - 16 + delta)
            self.assertEqual(spectral.bounds(p, 5), (0, 0, 0, count))
            self.assertFalse(spectral.jury(p, 5))

    def test_invalid_inputs(self):
        for p in ((1, 0, 1), (1, 0, 2, 0, 1)):
            self.assertFalse(spectral.real(p))
            with self.assertRaises(ValueError):
                spectral.jury(p, 3)
        for p in ((), (2, 1), (True, 0), (1, "0")):
            with self.assertRaises(ValueError):
                spectral.sturm(p)
        for q in ((), (0,), (2,), (1, 2), (1, 1, 1)):
            with self.assertRaises(ValueError):
                spectral.divexact((1, 0), q)
        for mask in (-1, 8, True):
            with self.assertRaises(ValueError):
                spectral.charpoly(graphs.complete(3), mask)
        with self.assertRaises(ValueError):
            incidence.energy(graphs.complete(3), (1, -1))
        with self.assertRaises(ValueError):
            spectral.bounds((1, 0), 1)


class BoundaryTests(unittest.TestCase):
    def test_binary64_square_at_boundary(self):
        result = analyze(examples.boundary())
        self.assertEqual(result.counts, (0, 1, 1, 0))
        self.assertTrue(result.ramanujan and result.graph_rh)
        spectral.divexact(result.nontrivial, (1, 0, -8))

        # In [2,4) consecutive binary64 values are 2^-51 apart. Strict
        # midpoint comparisons uniquely select m/2^51 for sqrt(8).
        m = 6369051672525773
        self.assertTrue(2**52 < m < 2**53)
        self.assertTrue((2*m - 1)**2 < 8 * 2**104 < (2*m + 1)**2)
        # In [8,16) spacing is 2^-49. The square lies closer to 8+2^-49
        # than to either neighbor, so squaring and comparing to 8 rejects.
        excess = m*m - 8 * 2**102
        self.assertTrue(2**52 < excess < 3 * 2**52)

    def test_tolerance_false_positives(self):
        den = 10**15
        for graph, lo in ((examples.outside(), 2516710785),
                          (examples.closer(), 1665889517)):
            a = analyze(graph)
            self.assertEqual(a.counts, (1, 0, 0, 1))
            self.assertFalse(a.ramanujan)
            self.assertFalse(a.graph_rh)
            p = a.nontrivial
            self.assertFalse(any(p[1::2]))
            # Even p(x) = q(x^2). Bracket the sole outside squared value
            # at 8 + delta by direct integer evaluation.
            self.assertLess(evaluate(p[::2], 8 * den + lo, den), 0)
            self.assertGreater(evaluate(p[::2], 8 * den + lo + 1, den), 0)
            self.assertTrue(0 < lo < lo + 1 < 3 * 10**9)  # delta < 3/10^6
