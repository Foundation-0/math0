"""Independent small oracles and corner cases for witness constructors."""

import unittest
from fractions import Fraction as Q
from functools import lru_cache
from random import Random

from transport_certs.solve import decompose, quantile, solve


def _atoms(counts):
    return tuple(i for i, count in enumerate(counts) for _ in range(count))


def _unit_optimum(rows, columns, cost):
    # Clear marginal denominators and assign one unit at a time. Total
    # unimodularity ensures that a minimum occurs among these assignments.
    atoms = _atoms(rows)

    @lru_cache(None)
    def minimum(remaining):
        units = sum(remaining)
        if not units:
            return Q(0)
        i = atoms[len(atoms) - units]
        return min(
            cost[i][j] + minimum(remaining[:j] + (count - 1,) + remaining[j + 1:])
            for j, count in enumerate(remaining)
            if count
        )

    return minimum(tuple(columns)) / len(atoms)


def _counts(random, size, total):
    counts = [0] * size
    for _ in range(total):
        counts[random.randrange(size)] += 1
    return counts


class TransportTests(unittest.TestCase):
    def test_signed_costs_against_unit_assignments(self):
        random = Random(703)
        for m in range(1, 5):
            for n in range(1, 5):
                for total in range(1, 10):
                    rows = _counts(random, m, total)
                    cols = _counts(random, n, total)
                    mu = [Q(r, total) for r in rows]
                    nu = [Q(c, total) for c in cols]
                    cost = [
                        [Q(random.randrange(-3, 4), random.randrange(1, 6)) for _ in nu]
                        for _ in mu
                    ]
                    plan, f, g = solve(mu, nu, cost)
                    self.assertEqual([sum(row) for row in plan], mu)
                    self.assertEqual([sum(col) for col in zip(*plan)], nu)
                    primal = Q(0)
                    for i, row in enumerate(plan):
                        for j, mass in enumerate(row):
                            self.assertGreaterEqual(mass, 0)
                            self.assertLessEqual(f[i] + g[j], cost[i][j])
                            if mass:
                                self.assertEqual(f[i] + g[j], cost[i][j])
                            primal += mass * cost[i][j]
                    self.assertEqual(primal, _unit_optimum(rows, cols, cost))

                    expected = [[Q(0)] * n for _ in mu]
                    for i, j in zip(_atoms(rows), _atoms(cols)):
                        expected[i][j] += Q(1, total)
                    self.assertEqual(quantile(mu, nu), expected)

    def test_rerouting_through_occupied_columns(self):
        masses = (Q(1, 3),) * 3
        cost = ((0, 1, 3), (3, 0, 1), (0, 3, 3))
        plan, _, _ = solve(masses, masses, cost)
        self.assertEqual(plan, [[0, masses[0], 0], [0, 0, masses[0]], [masses[0], 0, 0]])

    def test_large_denominator_and_ties(self):
        small = Q(1, 10**50 + 1)
        rows = [small, 1 - small]
        cols = [1 - small, 0, small]
        plan, f, g = solve(rows, cols, [[0, 0, 0], [0, 0, 0]])
        self.assertEqual([sum(row) for row in plan], rows)
        self.assertEqual([sum(col) for col in zip(*plan)], cols)
        self.assertEqual(f + g, [0] * 5)
        self.assertEqual(quantile(rows, cols), [[small, 0, 0], [1 - 2 * small, 0, small]])

    def test_invalid_data(self):
        for bad in ([], [0], [-1, 2], [True], ["1"], [1, None], 1):
            with self.assertRaises(ValueError):
                quantile(bad, [1])
            with self.assertRaises(ValueError):
                solve([1], bad, [[0]])
        for bad in ([], [0], [[]], [[False]], [["0"]], [[1, 2]], [[0], [1]]):
            with self.assertRaises(ValueError):
                solve([1], [1], bad)


class DecompositionTests(unittest.TestCase):
    def test_mixtures(self):
        random = Random(158)
        for n in range(3, 9):
            for count in (1, n, n * n * 2):
                matrix = [[Q(0)] * n for _ in range(n)]
                weights = [random.randrange(1, 1000) for _ in range(count)]
                total = sum(weights)
                for weight in weights:
                    for i, j in enumerate(random.sample(range(n), n)):
                        matrix[i][j] += Q(weight, total)
                original = [row[:] for row in matrix]
                terms = decompose(matrix)
                self.assertEqual(matrix, original)
                self.assertLessEqual(len(terms), (n - 1) ** 2 + 1)
                self.assertEqual(len({p for _, p in terms}), len(terms))
                rebuilt = [[Q(0)] * n for _ in range(n)]
                for weight, permutation in terms:
                    self.assertGreater(weight, 0)
                    self.assertEqual(sorted(permutation), list(range(n)))
                    for i, j in enumerate(permutation):
                        rebuilt[i][j] += weight
                self.assertEqual(rebuilt, original)

    def test_invalid_matrices(self):
        for bad in (None, [], [[1]], [[1]] * 3, [[1, 0, 0]] * 3,
                    [[0, 0, 0]] * 3, [[-1, 1, 1], [1, 0, 0], [1, 0, 0]]):
            with self.assertRaises(ValueError):
                decompose(bad)
