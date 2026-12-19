"""Exhaustive small graph checks and adversarial connectivity witnesses."""

import sys
import unittest
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from common import Invalid, rational
from connectivity import verify
from connectivity_cases import _flow, _gomory_hu, records


def _subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def _graphs():
    return _subsets(list(combinations(range(4), 2)))


def _brute_cut(graph, capacities, s, t):
    best = None
    for extras in _subsets(sorted(set(range(4)) - {s, t})):
        side = {s, *extras}
        cut = sum(c for (u, v), c in zip(graph, capacities) if (u in side) != (v in side))
        best = cut if best is None else min(cut, best)
    return best


class CutTreeTests(unittest.TestCase):
    def test_all_four_vertex_topologies(self):
        for graph in _graphs():
            capacities = [Fraction(2 * u + 1, v + 1) for u, v in graph]
            witness = _gomory_hu(4, graph, capacities)
            verify(witness)
            expected = [_brute_cut(graph, capacities, s, t)
                        for s, t in combinations(range(4), 2)]
            self.assertEqual([rational(x) for x in witness["values"]], expected)

    def test_correct_values_but_wrong_partition(self):
        # On K4, a path of weight 3 on every edge gets all six values right.
        # Removing its middle edge instead cuts four graph edges.
        graph = list(combinations(range(4), 2))
        witness = _gomory_hu(4, graph, [1] * 6)
        self.assertEqual(witness["values"], [3] * 6)
        witness["tree"] = [[0, 1], [1, 2], [2, 3]]
        witness["flows"] = [_flow(4, graph, [1] * 6, u, v)[2]
                            for u, v in witness["tree"]]
        with self.assertRaisesRegex(Invalid, "fundamental cut"):
            verify(witness)

    def test_cycle_and_isolate(self):
        witness = _gomory_hu(4, [], [])
        witness["tree"] = [[0, 1], [1, 2], [2, 0]]
        with self.assertRaisesRegex(Invalid, "spanning tree"):
            verify(witness)

    def test_flow_orientation_and_capacity(self):
        witness = _gomory_hu(2, [(0, 1)], [3])
        self.assertEqual(witness["flows"], [[-3]])
        for bad in (3, -2, -4, "-7/2", False, -3.0):
            with self.subTest(bad=bad), self.assertRaises(Invalid):
                verify(dict(witness, flows=[[bad]]))

    def test_rounded_pair_value(self):
        witness = _gomory_hu(3, [(0, 1), (0, 2), (1, 2)], [10**16, 1, 1])
        self.assertEqual(witness["values"][0], 10**16 + 1)
        witness["values"][0] -= 1
        with self.assertRaisesRegex(Invalid, "pair minimum"):
            verify(witness)


def _paths(graph):
    for size in range(3):
        for interior in permutations((1, 2), size):
            path = [0, *interior, 3]
            links = {tuple(sorted(pair)) for pair in zip(path, path[1:])}
            if links.issubset(graph):
                yield path, links


class MengerTests(unittest.TestCase):
    def test_all_four_vertex_topologies(self):
        # Brute-force set packing and hitting sets over every possible path.
        for graph in _graphs():
            for mode in ("menger_edge", "menger_vertex"):
                if mode == "menger_vertex" and (0, 3) in graph:
                    continue
                routes = list(_paths(graph))
                if mode == "menger_vertex":
                    routes = [(p, set(p[1:-1])) for p, _ in routes]
                universe = sorted(set().union(*(r for _, r in routes)))
                cut = next(c for c in _subsets(universe)
                           if all(not r.isdisjoint(c) for _, r in routes))
                packing = max((p for p in _subsets(routes)
                               if sum(len(r) for _, r in p) ==
                               len(set().union(*(r for _, r in p)))), key=len)
                self.assertEqual(len(cut), len(packing))
                separator = list(cut) if mode == "menger_vertex" else [list(e) for e in cut]
                verify(dict(kind=mode, n=4, edges=[list(e) for e in graph], s=0, t=3,
                            paths=[p for p, _ in packing], separator=separator))

    def test_shared_resources(self):
        example = dict(n=5, s=0, t=4, edges=[[0, 1], [1, 2], [1, 3], [2, 4], [3, 4]],
                       paths=[[0, 1, 2, 4], [0, 1, 3, 4]])
        for mode, cut in (("menger_vertex", [2, 3]), ("menger_edge", [[4, 2], [4, 3]])):
            with self.assertRaisesRegex(Invalid, "overlap"):
                verify(dict(example, kind=mode, separator=cut))

    def test_vertex_separator(self):
        example = dict(kind="menger_vertex", n=4, s=0, t=3, edges=[[0, 1], [1, 3]],
                       paths=[[0, 1, 3]], separator=[1])
        verify(example)
        for cut in ([0], [2], [3], [True], [1, 1]):
            with self.subTest(cut=cut), self.assertRaises(Invalid):
                verify(dict(example, separator=cut))
        with self.assertRaises(Invalid):
            verify(dict(example, edges=example["edges"] + [[0, 3]]))

    def test_invalid_paths(self):
        for path in ([], [0, 3], [0, 1, 0, 1, 3], [3, 1, 0], [0, True, 3]):
            with self.subTest(path=path), self.assertRaises(Invalid):
                verify(dict(kind="menger_edge", n=4, s=0, t=3, edges=[[0, 1], [1, 3]],
                            paths=[path], separator=[[1, 3]]))


class RecordTests(unittest.TestCase):
    def test_every_example(self):
        for record in records():
            verify(record)
            with self.assertRaises(Invalid):
                verify(dict(record, n=10**20))


if __name__ == "__main__":
    unittest.main()
