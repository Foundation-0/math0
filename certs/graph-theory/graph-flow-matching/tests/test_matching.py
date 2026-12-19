"""Cross-check matching certificates against exhaustive small graph search."""

import sys
import unittest
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from common import Invalid
from matching import verify
from matching_cases import records


def _subsets(items):
    for k in range(len(items) + 1):
        for subset in combinations(items, k):
            yield list(subset)


def _maximum(graph):
    return max((chosen for chosen in _subsets(graph)
                if len({v for e in chosen for v in e}) == 2 * len(chosen)), key=len)


def _partition(n, graph, removed):
    # Union by edge, independent of the verifier's graph traversal.
    parts = [{i} for i in range(n) if i not in removed]
    for u, v in graph:
        if u not in removed and v not in removed:
            left = next(p for p in parts if u in p)
            right = next(p for p in parts if v in p)
            if left is not right:
                parts.remove(right)
                left.update(right)
    return [sorted(p) for p in parts if len(p) % 2], [sorted(p) for p in parts if not len(p) % 2]


def _hamiltonian(n, graph, removed=None):
    adj = [set() for _ in range(n)]
    for i, j in graph:
        adj[i].add(j)
        adj[j].add(i)
    remaining = set(range(n)) - {removed}
    start = remaining.pop()

    def search(at):
        if not remaining:
            return start in adj[at]
        for vertex in adj[at] & remaining:
            remaining.remove(vertex)
            if search(vertex):
                return True
            remaining.add(vertex)
        return False

    return search(start)


class MatchingTests(unittest.TestCase):
    def test_examples(self):
        for record in records():
            verify(record)

    def test_all_bipartite_three_by_three(self):
        left = [0, 1, 2]
        possible = [list(pair) for pair in product(left, range(3, 6))]
        for graph in _subsets(possible):
            base = dict(n=6, left=left, edges=graph)
            best = _maximum(graph)
            maximum_deficiency = 0
            for subset in _subsets(left):
                neighbors = sorted({v for u, v in graph if u in subset})
                deficiency = len(subset) - len(neighbors)
                if deficiency > 0:
                    verify(dict(kind="hall_obstruction", subset=subset,
                                neighbors=neighbors, **base))
                if deficiency >= maximum_deficiency:
                    maximum_deficiency = deficiency
                    cover = sorted(set(left) - set(subset)) + neighbors
            self.assertEqual(len(best), 3 - maximum_deficiency)
            if len(best) == 3:
                verify(dict(kind="hall", matching=best, **base))
            else:
                with self.assertRaises(Invalid):
                    verify(dict(kind="hall", matching=best, **base))
            verify(dict(kind="konig", matching=best, cover=cover, **base))

    def test_all_four_vertex_graphs_and_barriers(self):
        for graph in _subsets([list(p) for p in combinations(range(4), 2)]):
            best = _maximum(graph)
            tight = 0
            for barrier in _subsets(range(4)):
                odd, even = _partition(4, graph, barrier)
                record = dict(kind="tutte_berge", n=4, edges=graph, matching=best,
                              barrier=barrier, odd=odd, even=even)
                bound = 4 + len(barrier) - len(odd)
                self.assertGreaterEqual(bound, 2 * len(best))
                if bound == 2 * len(best):
                    tight += 1
                    verify(record)
                else:
                    with self.assertRaises(Invalid):
                        verify(record)
            self.assertGreater(tight, 0)

    def test_hypohamiltonian_examples(self):
        for n in (10, 22):
            graph = next(r["edges"] for r in records()
                         if r["kind"] == "tutte_berge" and r["n"] == n)
            self.assertFalse(_hamiltonian(n, graph))
            for removed in range(n):
                self.assertTrue(_hamiltonian(n, graph, removed))

    def test_forged_parity_with_tight_arithmetic(self):
        # A false split of the even pair lowers the claimed bound from two to one.
        record = next(r for r in records() if r["kind"] == "tutte_berge" and r["n"] == 6)
        record["odd"].extend([[4], [5]])
        record["even"] = []
        record["matching"].pop()
        with self.assertRaises(Invalid):
            verify(record)

        # The claimed parts now have the right sizes and parities, but mix components.
        forged = dict(record, odd=[[1], [2], [4]], even=[[3, 5]],
                      matching=[[0, 1], [4, 5]])
        with self.assertRaises(Invalid):
            verify(forged)

    def test_forged_cover_misses_one_edge(self):
        record = dict(kind="konig", n=4, left=[0, 1], edges=[[0, 2], [1, 3], [3, 0]],
                      matching=[[2, 0], [1, 3]], cover=[1, 2])
        with self.assertRaises(Invalid):
            verify(record)
        verify(dict(record, cover=[2, 3]))

    def test_hall_neighborhood_in_both_orientations(self):
        record = dict(kind="hall_obstruction", n=4, left=[0, 1], subset=[0, 1],
                      edges=[[0, 2], [2, 1]], neighbors=[2])
        verify(record)
        with self.assertRaises(Invalid):
            verify(dict(record, edges=record["edges"] + [[3, 0]]))
        with self.assertRaises(Invalid):
            verify(dict(record, subset=[0]))

    def test_matching_requires_disjoint_graph_edges(self):
        record = dict(kind="hall", n=4, left=[0, 1], edges=[[0, 2], [1, 3], [3, 0]])
        for invalid in ([[0, 2], [0, 3]], [[1, 2], [0, 3]], [[0, 2], [2, 0]]):
            with self.assertRaises(Invalid):
                verify(dict(record, matching=invalid))

    def test_fractional_cycle_gap(self):
        for record in records():
            if record["kind"] == "fractional":
                value = sum(map(Fraction, record["weights"]))
                self.assertEqual(value - len(record["matching"]), Fraction(record["n"] % 2, 2))

        square = next(r for r in records() if r["kind"] == "fractional" and r["n"] == 4)
        verify(dict(square, weights=["1/3", "2/3"] * 2, prices=[1, 0, 1, 0]))
        with self.assertRaises(Invalid):
            verify(dict(square, weights=["1/3"] * 4))

    def test_fractional_equal_totals_do_not_imply_feasibility(self):
        triangle = next(r for r in records() if r["kind"] == "fractional")
        for field in ("weights", "prices"):
            with self.assertRaises(Invalid):
                verify(dict(triangle, **{field: [1, "1/2", 0]}))


if __name__ == "__main__":
    unittest.main()
