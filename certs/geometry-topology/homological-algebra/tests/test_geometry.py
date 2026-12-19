"""Exact simplicial, ring and homotopy checks."""

import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import geometry


class SimplicialTests(unittest.TestCase):
    def test_oriented_closure(self):
        cells, boundaries = geometry.simplicial([(3, 1, 2), (2, 3)])
        self.assertEqual(cells, [[(1,), (2,), (3,)], [(1, 2), (1, 3), (2, 3)], [(1, 2, 3)]])
        self.assertEqual(boundaries, [[[-1, -1, 0], [1, 0, -1], [0, 1, 1]], [[1], [-1], [1]]])

    def test_invalid_simplices(self):
        for facets in ([], [()], [(0, 1, 0)]):
            with self.subTest(facets=facets), self.assertRaises(ValueError):
                geometry.simplicial(facets)

    def test_cell_counts_and_identity_maps(self):
        for facets, ranks in ((geometry.sphere(), [4, 6, 4]), (geometry.torus(), [9, 27, 18]),
                              (geometry.wedge(), [8, 12, 4]), ([(0, 1, 2, 3)], [4, 6, 4, 1])):
            cells, boundaries = geometry.simplicial(facets)
            self.assertEqual(list(map(len, cells)), ranks)
            source = (ranks, boundaries)
            identity = [[[int(i == j) for j in range(n)] for i in range(n)] for n in ranks]
            geometry.verify_chain_map(source, source, identity)


class CupTests(unittest.TestCase):
    def test_dual_pairings(self):
        certs = json.loads(json.dumps(geometry.examples()))
        for name, c in certs.items():
            geometry.verify(name, c)
        self.assertEqual(certs["torus"]["cup_z"], [[0, 1], [-1, 0]])
        self.assertEqual(certs["torus"]["cup_f2"], [[0, 1], [1, 0]])
        for key in ("cup_z", "cup_f2"):
            self.assertEqual(certs["wedge"][key], [[0, 0], [0, 0]])

    def test_cochain_leibniz_rule(self):
        cells, (_, d2, d3) = geometry.simplicial([(0, 1, 2, 3)])

        def delta(matrix, cochain):
            return [sum(x * y for x, y in zip(cochain, col)) for col in zip(*matrix)]

        a = [1, -3, 2, 8, 0, 5]
        b = [-7, 0, 1, 3, 2, 9]
        ab = geometry.cup_product(cells, 1, 1, a, b)
        left = geometry.cup_product(cells, 2, 1, delta(d2, a), b)
        right = geometry.cup_product(cells, 1, 2, a, delta(d2, b))
        self.assertEqual(delta(d3, ab), [x - y for x, y in zip(left, right)])
        self.assertEqual(geometry.cup_product(cells, 1, 1, a, b, "F2"), [x % 2 for x in ab])
        self.assertEqual(geometry.cup_product(cells, 0, 1, [1] * 4, b), b)
        self.assertEqual(geometry.cup_product(cells, 2, 2, ab, ab), [])
        with self.assertRaises(ValueError):
            geometry.cup_product(cells, 1, 1, a, b, "unknown")

    def test_change_of_representative(self):
        cert = geometry.examples()["torus"]
        (_, edges, faces), (d1, _) = geometry.simplicial(geometry.torus())
        # A large integral coboundary changes cochains, preserving pairings.
        a, b = cert["cocycles"]
        a[:] = [x + (2**85 + 1) * y for x, y in zip(a, d1[0])]
        for i, p in enumerate([a, b]):
            for j, q in enumerate([a, b]):
                for k, (u, v, w) in enumerate(faces):
                    cert["products"][i][j][k] = p[edges.index((u, v))] * q[edges.index((v, w))]
        geometry.verify("torus", cert)

    def test_nonprimitive_cycles_and_tree(self):
        c = geometry.examples()["torus"]
        c["cycles"][0] = [2 * x for x in c["cycles"][0]]
        with self.assertRaisesRegex(ValueError, "non-unimodular"):
            geometry.verify("torus", c)
        c = geometry.examples()["wedge"]
        c["tree"][0] = c["tree"][1]
        with self.assertRaisesRegex(ValueError, "basis"):
            geometry.verify("wedge", c)

    def test_corrupt_ring_data(self):
        for field, path in (("fundamental", [0]), ("cocycles", [0, 0]),
                            ("products", [0, 1, 0]), ("cup_z", [0, 1]), ("cup_f2", [1, 0])):
            with self.subTest(field=field):
                cert = geometry.examples()["torus"]
                item = cert[field]
                for index in path[:-1]:
                    item = item[index]
                item[path[-1]] += 1
                with self.assertRaises(ValueError):
                    geometry.verify("torus", cert)

    def test_record_shape_and_types(self):
        cert = geometry.examples()["wedge"]
        cert["cup_f2"][0][0] = False
        with self.assertRaises(ValueError):
            geometry.verify("wedge", cert)
        for name in ("torus", "wedge", "retraction", "unknown"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                geometry.verify(name, {})


class ChainMapTests(unittest.TestCase):
    def test_fold_reverses_edge(self):
        cert = geometry.examples()["retraction"]
        self.assertEqual(cert["projection"][1][0][-1], -1)
        cert["projection"][1][0][-1] = 1
        with self.assertRaisesRegex(ValueError, "commute"):
            geometry.verify("retraction", cert)

    def test_false_homotopies(self):
        for k, i, j in ((0, 2, 3), (1, 0, 4)):
            cert = geometry.examples()["retraction"]
            cert["homotopy"][k][i][j] = 0
            with self.subTest(degree=k), self.assertRaisesRegex(ValueError, "false chain homotopy"):
                geometry.verify("retraction", cert)

    def test_reduced_dunce_contraction(self):
        cert = geometry.examples()["dunce"]
        geometry.verify("dunce", cert)
        cert["homotopy"][0][0][0] = 7
        geometry.verify("dunce", cert)
        cert["homotopy"][1][0][0] = 0
        with self.assertRaisesRegex(ValueError, "false chain homotopy"):
            geometry.verify("dunce", cert)

    def test_different_top_degrees(self):
        point = ([1], [])
        edge = ([2, 1], [[[-1], [1]]])
        f, g = [[[0], [1]], [[]]], [[[1], [0]], [[]]]
        geometry.verify_homotopy(point, edge, f, g, [[[1]]])
        with self.assertRaisesRegex(ValueError, "false chain homotopy"):
            geometry.verify_homotopy(point, edge, f, g, [[[-1]]])
        geometry.verify_chain_map(edge, point, [[[1, 1]], []])
        geometry.verify_chain_map(point, ([0, 0, 0], [[], []]), [[], [], []])

    def test_chain_and_map_failures(self):
        point = ([1], [])
        with self.assertRaisesRegex(ValueError, "boundary square"):
            geometry.verify_chain_map(([1, 1, 1], [[[1]], [[1]]]), point, [[[0]], [], []])
        for f in ([], [[[True]]], [[[1.0]]], [[]], [[[]]]):
            with self.subTest(f=f), self.assertRaises(ValueError):
                geometry.verify_chain_map(point, point, f)
        with self.assertRaisesRegex(ValueError, "false chain homotopy"):
            geometry.verify_homotopy(point, point, [[[1]]], [[[2]]], [])


if __name__ == "__main__":
    unittest.main()
