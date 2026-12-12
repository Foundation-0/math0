"""Structural checks independent of the spectral certificates."""

from itertools import combinations, product
import unittest

from ramcert import graphs


def layers(g, root):
    """BFS layers represented by vertex sets."""
    remaining = set(range(len(g))) - {root}
    frontier = {root}
    while frontier:
        yield frontier
        frontier = {v for v in remaining if any(g[u] & (1 << v) for u in frontier)}
        remaining.difference_update(frontier)


class Constructions(unittest.TestCase):
    def test_edge_round_trip(self):
        for name, g in graphs.families():
            with self.subTest(name=name):
                d = graphs.validate(g)
                links = list(graphs.edges(g))
                self.assertEqual(len(links) * 2, d * len(g))
                self.assertTrue(all(i < j for i, j in links))
                self.assertEqual(links, sorted(links))
                self.assertEqual(graphs.from_edges(len(g), links), g)
                self.assertEqual(sum(map(len, layers(g, 0))), len(g))

    def test_strong_regularity(self):
        cases = [
            (graphs.petersen(), 10, 3, 0, 1),
            (graphs.hoffman_singleton(), 50, 7, 0, 1),
            (graphs.higman_sims(), 100, 22, 0, 6),
        ]
        for q in (5, 13, 17, 29, 37, 41):
            cases.append((graphs.paley(q), q, (q - 1) // 2, (q - 5) // 4, (q - 1) // 4))
        for g, n, d, lam, mu in cases:
            with self.subTest(n=n):
                self.assertEqual((len(g), graphs.validate(g)), (n, d))
                for i, j in combinations(range(n), 2):
                    expected = lam if g[i] & (1 << j) else mu
                    self.assertEqual((g[i] & g[j]).bit_count(), expected)

    def test_witt_design(self):
        # Recover all blocks from graph incidence and check every triple once.
        g = graphs.higman_sims()
        blocks = [row & ((1 << 22) - 1) for row in g[23:]]
        self.assertEqual(len(blocks), 77)
        self.assertTrue(all(b.bit_count() == 6 for b in blocks))
        for triple in combinations(range(22), 3):
            mask = sum(1 << i for i in triple)
            self.assertEqual(sum(b & mask == mask for b in blocks), 1)

    def test_intersection_arrays(self):
        for g, outward, inward in (
            (graphs.heawood(), (3, 2, 2, 0), (0, 1, 1, 3)),
            (graphs.coxeter(), (3, 2, 2, 1, 0), (0, 1, 1, 1, 2)),
        ):
            for root in range(len(g)):
                shells = list(layers(g, root))
                self.assertEqual(len(shells), len(outward))
                masks = [sum(1 << v for v in level) for level in shells] + [0]
                for i, shell in enumerate(shells):
                    for v in shell:
                        self.assertEqual((g[v] & masks[i - 1]).bit_count(), inward[i])
                        self.assertEqual((g[v] & masks[i + 1]).bit_count(), outward[i])

    def test_lps_groups(self):
        for p, q, n, bipartite in (
            (5, 3, 24, True), (13, 5, 120, True),
            (17, 5, 120, True), (29, 7, 168, False),
        ):
            g = graphs.lps(p, q)
            self.assertEqual((len(g), graphs.validate(g)), (n, p + 1))
            color = {v: k % 2 for k, level in enumerate(layers(g, 0)) for v in level}
            self.assertEqual(len(color), n)
            self.assertEqual(all(color[i] != color[j] for i, j in graphs.edges(g)), bipartite)

    def test_classic_lps_generators(self):
        # The conventional embedding for q=5 uses sqrt(-1)=2.
        # Compare all scalar representatives to avoid sharing normalization.
        for p in (13, 17):
            expected = set()
            for a, b, c, d in product((1, 3), range(-4, 5, 2), range(-4, 5, 2), range(-4, 5, 2)):
                if a*a + b*b + c*c + d*d == p:
                    matrix = (a + 2*b, c + 2*d, -c + 2*d, a - 2*b)
                    for k in range(1, 5):
                        expected.add(tuple(k * x % 5 for x in matrix))
            observed = {tuple(k * x % 5 for x in matrix)
                        for matrix in graphs._lps_generators(p, 5) for k in range(1, 5)}
            self.assertEqual(len(expected), 4 * (p + 1))
            self.assertEqual(observed, expected)

    def test_invalid_inputs(self):
        for bad in ((), (1,), (2,), (-1,), (2, 4, 1), (2, 1, 0), (True,)):
            with self.assertRaises(ValueError):
                graphs.validate(bad)
        for bad in ([(0, 0)], [(0, 1), (1, 0)], [(-1, 1)], [(0, 2)], [(0, True)]):
            with self.assertRaises(ValueError):
                graphs.from_edges(2, bad)
        for q in (1, 3, 9, 21):
            with self.assertRaises(ValueError):
                graphs.paley(q)
        for p, q in ((5, 5), (3, 5), (5, 2), (9, 7), (5, 9), (29, 5)):
            with self.assertRaises(ValueError):
                graphs.lps(p, q)
