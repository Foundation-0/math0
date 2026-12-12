"""Small exhaustive oracles independent of dynamic programming and LP duals."""

from fractions import Fraction as Q
from itertools import permutations, product
from math import gcd, lcm
from random import Random
from unittest import TestCase

from tropical import encode, verify
from tropical.opt import assignment, spectral, verify_bound


def _simple_walks(n, graph, extreme):
    """Enumerate all simple paths and all simple cycles including loops."""
    cycles = []
    paths = {(i, i): Q(0) for i in range(n)}
    for size in range(1, n + 1):
        for path in permutations(range(n), size):
            pairs = tuple(zip(path, path[1:]))
            if not all(e in graph for e in pairs):
                continue
            value = sum((graph[e] for e in pairs), Q(0))
            ends = path[0], path[-1]
            paths[ends] = extreme(value, paths.get(ends, value))
            back = ends[::-1]
            if back in graph and path[0] == min(path):
                cycles.append(((value + graph[back]) / size, (*pairs, back)))
    return cycles, paths


def _period(cycles, mean):
    """Group maximizing simple cycles by overlap, then take their length gcds."""
    groups = []
    for value, cycle in cycles:
        if value != mean:
            continue
        vertices = {i for i, j in cycle}
        period = len(cycle)
        separate = []
        for other, g in groups:
            if vertices.intersection(other):
                vertices.update(other)
                period = gcd(period, g)
            else:
                separate.append((other, g))
        groups = [*separate, (vertices, period)]
    return lcm(*(g for _, g in groups)) if groups else 0


class SpectralTests(TestCase):
    def compare(self, n, graph):
        edges = [(i, j, w) for (i, j), w in graph.items()]
        for mode, extreme in (("max", max), ("min", min)):
            proof = spectral(n, edges, mode)
            verify(encode(proof))
            cycles, paths = _simple_walks(n, graph, extreme)
            mean = extreme((v for v, _ in cycles), default="X")
            self.assertEqual(proof[proof.index("MEAN") + 1], mean)
            critical = sorted({edge for v, cycle in cycles if v == mean for edge in cycle})
            k = proof.index("CRITICAL") + 1
            self.assertEqual(proof[k:proof.index("PERIOD")],
                             [len(critical), *(v for e in critical for v in e)])
            self.assertEqual(proof[proof.index("PERIOD") + 1], _period(cycles, mean))
            if mean == "X" or extreme(mean, 0) == 0:
                self.assertEqual(proof[proof.index("STAR") + 1:],
                                 [paths.get(e, "X") for e in product(range(n), repeat=2)])
            else:
                self.assertEqual(proof[-1], "DIVERGES")

    def test_graph_oracle(self):
        for weights in product((None, -1, 0, 1), repeat=4):
            self.compare(2, {divmod(k, 2): w for k, w in enumerate(weights)
                             if w is not None})
        rng = Random(379)
        for n in range(1, 6):
            for _ in range(15):
                graph = {e: Q(rng.randrange(-7, 8), rng.randrange(1, 5))
                         for e in product(range(n), repeat=2) if rng.randrange(2)}
                self.compare(n, graph)

    def test_tight_bridge_and_periods(self):
        # A one-way bridge is tight but belongs to no maximizing cycle.
        edges = [(0, 1, 0), (1, 0, 0), (1, 2, 0), (2, 3, 0), (3, 4, 0), (4, 2, 0)]
        proof = spectral(5, edges)
        verify(encode(proof))
        self.assertEqual(proof[proof.index("PERIOD") + 1], 6)
        self.assertEqual(proof[proof.index("CRITICAL") + 1], 5)
        # A tight return bridge merges both components and the period drops.
        proof = spectral(5, edges + [(2, 1, 0)])
        verify(encode(proof))
        self.assertEqual(proof[proof.index("PERIOD") + 1], 1)

    def test_false_star_fixed_point(self):
        proof = spectral(2, [(1, 1, 0)])
        proof[-3] = 5  # finite, Bellman-consistent, unreachable
        with self.assertRaises(ValueError):
            verify(encode(proof))

    def test_cycle_bound(self):
        edges = [(0, 1, 1), (1, 0, 0), (1, 1, -2)]
        self.assertTrue(verify_bound(2, edges, "max", Q(1, 2), [0, 1], [Q(1, 2), 0]))
        self.assertTrue(verify_bound(2, edges, "min", -2, [1], [0, 0]))
        for mean, cycle, pot in [(1, [1], [0, 0]), (-2, [1], [0, 0]),
                                 (Q(1, 2), [0, 1, 0, 1], [Q(1, 2), 0])]:
            with self.assertRaises(ValueError):
                verify_bound(2, edges, "max", mean, cycle, pot)

    def test_inputs(self):
        for edges in [[(1, 0, 0)], [(0, 0, 1), (0, 0, 2)], [(0, 0, True)]]:
            with self.assertRaises(ValueError):
                spectral(1, edges)
        with self.assertRaises(ValueError):
            spectral(0, [])


class AssignmentTests(TestCase):
    def compare(self, matrix):
        n = len(matrix)
        values = sorted((sum(matrix[i][j] for i, j in enumerate(p))
                         for p in permutations(range(n))), reverse=True)
        proof = assignment(matrix)
        verify(encode(proof))
        self.assertEqual(proof[proof.index("BEST") + 1], values[0])
        if n == 1:
            self.assertEqual(proof[-1], "SINGLE")
        elif values[0] == values[1]:
            self.assertIn("TIE", proof)
        else:
            self.assertEqual(proof[proof.index("GAP") + 1], values[0] - values[1])

    def test_permutation_oracle(self):
        for entries in product((-1, 0, 1), repeat=4):
            self.compare([entries[:2], entries[2:]])
        rng = Random(437)
        for n in range(1, 7):
            for _ in range(12):
                self.compare([[Q(rng.randrange(-5, 6), rng.randrange(1, 5))
                               for _ in range(n)] for _ in range(n)])

    def test_repeated_permutation(self):
        proof = assignment([[0, 0], [0, 0]])
        k = proof.index("BEST") + 2
        proof[-2:] = proof[k:k + 2]
        with self.assertRaises(ValueError):
            verify(encode(proof))

    def test_dual_infeasible_despite_correct_sum(self):
        proof = assignment([[4, 1], [0, 3]])
        k = proof.index("BAN") + 2
        proof[k] -= 100
        proof[k + 1] += 100
        with self.assertRaises(ValueError):
            verify(encode(proof))

    def test_shape(self):
        for matrix in [[], [[0], [1]], [[True]]]:
            with self.assertRaises(ValueError):
                assignment(matrix)
