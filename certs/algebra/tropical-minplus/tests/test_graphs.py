"""Check graph witnesses against exhaustive simple walks on small graphs."""

import sys
import unittest
from fractions import Fraction
from itertools import permutations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import graphs


def enumerate_walks(n, edges):
    """Return simple-path minima and all elementary cycle means."""
    costs = {(u, v): w for u, v, w in edges}
    best = [[None] * n for _ in range(n)]
    means = []
    for length in range(1, n + 1):
        for path in permutations(range(n), length):
            arcs = list(zip(path, path[1:]))
            if any(e not in costs for e in arcs):
                continue
            u, v = path[0], path[-1]
            price = sum((costs[e] for e in arcs), Fraction())
            if best[u][v] is None or price < best[u][v]:
                best[u][v] = price
            if (v, u) in costs:
                means.append((price + costs[v, u]) / length)
    return best, means


class GraphTests(unittest.TestCase):
    def test_examples(self):
        for record in graphs.records():
            graphs.verify(record)

    def test_all_three_vertex_supports(self):
        # All 512 supports, including every choice of loops, with fixed
        # rational costs yielding both feasible and infeasible instances.
        costs = [0, -2, 1, 3, -1, -3, 4, 1, 2]
        for mask in range(512):
            edges = [(i // 3, i % 3, Fraction(w, 1 + i % 3))
                     for i, w in enumerate(costs) if mask & (1 << i)]
            paths, means = enumerate_walks(3, edges)
            record = graphs.star(3, edges)
            graphs.verify(record)
            if means and min(means) < 0:
                self.assertEqual(record["kind"], "negative")
            else:
                self.assertEqual(record["dist"],
                                 [[None if x is None else str(x) for x in row]
                                  for row in paths])
            if means:
                proof = graphs.karp(3, edges)
                graphs.verify(proof)
                self.assertEqual(Fraction(proof["mean"]), min(means))
            else:
                with self.assertRaises(ValueError):
                    graphs.karp(3, edges)
            if all(None not in row for row in paths):
                pair = graphs.eigen(3, edges)
                graphs.verify(pair)
                self.assertEqual(Fraction(pair["value"]), max(means))

    def test_zero_cost_predecessor_cycle(self):
        record = graphs.star(3, [(0, 1, -1), (1, 2, 0), (2, 1, 0)])
        # Every selected predecessor edge remains tight.
        record["parent"][0][1] = 2
        with self.assertRaisesRegex(ValueError, "predecessor loop"):
            graphs.verify(record)
        record["parent"][0][1] = 0
        record["tree"][1] = 2
        with self.assertRaisesRegex(ValueError, "predecessor loop"):
            graphs.verify(record)

    def test_unattainable_fixed_point(self):
        # A zero loop permits spurious finite solutions to the fixed point
        # equation. No path can justify this off-diagonal label.
        record = graphs.star(2, [(0, 0, 0), (1, 1, 0)])
        record["dist"][0][1] = "0"
        record["parent"][0][1] = 1
        with self.assertRaises(ValueError):
            graphs.verify(record)

    def test_missing_and_nontight_predecessors(self):
        record = graphs.star(3, [(0, 1, 1), (1, 2, 2), (0, 2, 8)])
        for bad in (None, 0, 2):
            record["parent"][0][2] = bad
            with self.assertRaises(ValueError):
                graphs.verify(record)

    def test_zero_cycle_is_no_obstruction(self):
        record = graphs.star(2, [(0, 1, -3), (1, 0, 3), (1, 1, -1)])
        record.update(cycle=[0, 1, 0], weight="0")
        with self.assertRaises(ValueError):
            graphs.verify(record)

    def test_noncritical_karp_cycle(self):
        record = graphs.karp(2, [(0, 1, -1), (1, 0, 2), (1, 1, 3)])
        record["cycle"] = [1, 1]
        with self.assertRaisesRegex(ValueError, "misses mean"):
            graphs.verify(record)
        record["mean"] = "3"
        with self.assertRaises(ValueError):
            graphs.verify(record)

    def test_karp_dual_and_dp(self):
        record = graphs.karp(3, [(0, 1, -1), (1, 0, 2), (1, 2, 0)])
        record["potential"][1] = "0"
        with self.assertRaises(ValueError):
            graphs.verify(record)
        record["potential"][1] = "-3/2"
        graphs.verify(record)
        record["dp"][2][2] = "0"
        with self.assertRaises(ValueError):
            graphs.verify(record)

    def test_forged_eigenvector(self):
        record = graphs.eigen(3, [(0, 1, -2), (1, 0, 3), (2, 1, 0)])
        record["vector"][2] = "100"  # Satisfies all upper bounds, lacks equality.
        with self.assertRaisesRegex(ValueError, "missing tight path"):
            graphs.verify(record)

    def test_critical_circuits_and_minimal_period(self):
        edges = [(0, 1, -2), (1, 0, 0), (1, 2, 0), (2, 0, -1)]
        record = graphs.eigen(3, edges)
        # Circuits of lengths 2 and 3 both have mean -1.
        self.assertEqual((record["transient"], record["period"]), (5, 1))
        graphs.verify(dict(record, cycle=[0, 1, 2, 0]))
        for t, p in [(4, 1), (6, 1), (5, 2), (5, True), (5, 0), (0, 257)]:
            with self.assertRaises(ValueError):
                graphs.verify(dict(record, transient=t, period=p))

    def test_pure_cycle(self):
        edges = [(i, (i + 1) % 5, Fraction(i, 7)) for i in range(5)]
        record = graphs.eigen(5, edges)
        self.assertEqual(record["value"], "2/7")
        self.assertEqual((record["transient"], record["period"]), (0, 5))
        graphs.verify(record)
        with self.assertRaises(ValueError):
            graphs.verify(dict(record, period=4))

    def test_constructor_domains(self):
        for edges in [[(0, 0, True)], [(0, 0, 0.5)], [(0, True, 1)],
                      [(0, 0, 0), (0, 0, 1)], [(1, 2, 0)]]:
            with self.assertRaises(ValueError):
                graphs.star(2, edges)
        with self.assertRaises(ValueError):
            graphs.eigen(2, [(0, 0, 1)])
        with self.assertRaises(ValueError):
            graphs.star(0, [])
        with self.assertRaises(ValueError):
            graphs.star(1, [(0, 0, 10 ** graphs.MAX_RATIONAL_CHARS)])

    def test_noncanonical_encodings(self):
        record = graphs.star(1, [(0, 0, -1)])
        for bad in ("-01", "-2/2", "-1/1", "-1/0", "-1.0", "-1e0", "-1\n", -1, True):
            with self.assertRaises(ValueError):
                graphs.verify(dict(record, weight=bad))
        for wrong in (dict(n=True), dict(cycle=[False, 0]), dict(name="added"),
                      dict(kind=[]), dict(edges=[[0, 0, "-1"]] * 2)):
            with self.assertRaises(ValueError):
                graphs.verify(dict(record, **wrong))


if __name__ == "__main__":
    unittest.main()
