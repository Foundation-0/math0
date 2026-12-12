"""Exact checks of boundary conventions, rank thresholds and lattice counts."""

import sys
import unittest
from fractions import Fraction
from itertools import product
from math import comb, factorial, prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import geometry


class GeometryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = {item["id"]: item for item in geometry.records()}

    def test_corpus(self):
        self.assertEqual(list(self.cases), geometry.ids())
        for label, record in self.cases.items():
            with self.subTest(label=label):
                geometry.verify(record)

    def test_invalid_records(self):
        record = self.cases["pick-primitive"]
        for bad in (
            None, {}, dict(record, id="unknown"), dict(record, extra=1),
            dict(record, interior=False), dict(record, counts=[True, 3, 6, 10, 15]),
            dict(record, volume="2/4"), dict(record, vertices=[[0, 0], [1, 0], [1, 1]]),
        ):
            with self.assertRaises(ValueError):
                geometry.verify(bad)

    def test_equal_volume_boundary(self):
        for n in range(1, 9):
            cube = self.cases[f"cube-open-{n}"]
            self.assertEqual(cube["volume"], str(2**n))
            self.assertEqual(cube["comparison"], "equal")
            self.assertEqual(cube["inside_count"], 0)
            self.assertEqual(cube["point"], [])
            self.assertEqual(cube["minima"], ["1"] * n)
        self.assertEqual(self.cases["cube-closed-2"]["inside_count"], 8)

    def test_strict_volume_witness(self):
        for n in range(1, 9):
            cube = self.cases[f"cube-strict-{n}"]
            self.assertEqual(cube["comparison"], "strict")
            self.assertEqual(cube["inside_count"], 3**n - 1)
            self.assertEqual(cube["point"], cube["coefficients"])
            self.assertEqual(sum(map(abs, cube["point"])), 1)
            self.assertEqual(cube["minima"], [str(Fraction(n + 1, n + 2))] * n)

    def test_second_theorem(self):
        for item in self.cases.values():
            if item["kind"] != "minkowski":
                continue
            minima = list(map(Fraction, item["minima"]))
            self.assertEqual(minima, sorted(minima))
            n = len(item["lattice"])
            ratio = prod(minima) * Fraction(item["volume"]) / (2**n * item["determinant"])
            self.assertEqual(ratio, Fraction(item["second_ratio"]))
            self.assertLessEqual(Fraction(1, factorial(n)), ratio)
            self.assertLessEqual(ratio, 1)
        self.assertEqual(self.cases["octahedron"]["second_ratio"], "1/6")
        self.assertEqual(self.cases["skew-box"]["second_ratio"], "1")

    def test_planar_minima(self):
        box = self.cases["skew-box"]
        self.assertEqual(box["comparison"], "below")
        self.assertEqual(box["minima"], ["1", "4/3"])
        self.assertEqual(box["point"], [3, 0])
        self.assertEqual(box["coefficients"], [1, -1])
        self.assertEqual(box["inside_count"], 2)

        # Both gauges of each lattice column are <= 2. Here the inverse
        # lattice basis has entries <= 1 in magnitude, so a radius of 2
        # requires coefficient magnitudes at most 2*(1+1+2) = 8.
        body = [[1, 1], [0, 2]]
        vectors = [(x, y) for x, y in product(range(-8, 9), repeat=2) if x or y]
        for a, b, c, d in product(range(-1, 2), repeat=4):
            if a*d == b*c:
                continue
            basis = [[a, b], [c, d]]
            for shape, norm in (("box", max), ("cross", sum)):
                result = geometry._minkowski("plane", basis, body, shape, "closed")
                lengths = []
                for x, y in vectors:
                    u, v = a*x + b*y, c*x + d*y
                    lengths.append((norm((abs(2*u - v), abs(v))), x, y))
                first, x, y = min(lengths)
                second = min(q for q, i, j in lengths if x*j != i*y)
                expected = [str(Fraction(q, 2)) for q in (first, second)]
                self.assertEqual(result["minima"], expected)
                self.assertEqual(result["inside_count"], sum(q <= 2 for q, _, _ in lengths))

    def test_skew_octahedron(self):
        octahedron = self.cases["skew-octahedron"]
        # Direct substitution into the three linear forms for 49 A^-1 Bz.
        short = {}
        for a, b, c in product(range(-4, 5), repeat=3):
            x, y, z = 2 * a + b, a + 2 * b + c, 2 * c
            value = abs(z - 4*x + 16*y) + abs(12*x + y - 3*z) + abs(x - 4*y + 12*z)
            if 0 < value < 49:
                short[a, b, c] = value
        self.assertEqual(sorted(short.values()), [33, 33, 35, 35, 36, 36, 43, 43])
        self.assertEqual(len(short), octahedron["inside_count"])
        self.assertEqual(octahedron["minima"], ["33/49", "5/7", "36/49"])
        self.assertEqual([short[tuple(v)] for v in octahedron["witnesses"]], [33, 35, 36])
        self.assertEqual(octahedron["second_ratio"], "165/343")

    def test_pick(self):
        for item in self.cases.values():
            if item["kind"] == "pick":
                self.assertEqual(2 * Fraction(item["volume"]),
                                 2 * item["interior"] + item["boundary"] - 2)
                reverse = geometry._pick(item["id"], item["vertices"][::-1])
                self.assertEqual(reverse["counts"], item["counts"])
        self.assertEqual(self.cases["pick-primitive"]["counts"], [1, 3, 6, 10, 15])
        self.assertEqual(self.cases["pick-collinear"]["boundary"], 16)

    def test_reentrant_corner(self):
        item = self.cases["pick-concave"]
        edges = geometry._edges(item["vertices"])
        self.assertEqual(geometry._classify(edges, (2, 2)), "boundary")
        self.assertEqual(geometry._classify(edges, (1, 2)), "interior")
        self.assertEqual(geometry._classify(edges, (3, 3)), "outside")
        for t, count in enumerate(item["counts"]):
            self.assertEqual(count, (5*t + 1)**2 - (3*t)**2)

    def test_invalid_polygons(self):
        for vertices in (
            [[0, 0], [1, 1]],
            [[0, 0], [1, 1], [0, 0]],
            [[0, 0], [2, 2], [0, 2], [2, 0]],
            [[0, 0], [2, 0], [1, 0], [1, 2]],
            [[0, 0], [2, 0], [0, 2], [1, 0]],
            [[0, 0], [3, 0], [3, 3], [1, 0], [0, 3]],
        ):
            with self.assertRaises(ValueError):
                geometry._pick("invalid", vertices)

    def test_reeve_obstruction(self):
        heights = [1, 2, 6, 11, 37, 10**60 + 1]
        tetrahedra = [geometry.reeve(r) for r in heights]
        self.assertEqual({(t["interior"], t["boundary"]) for t in tetrahedra}, {(0, 4)})
        self.assertEqual([Fraction(t["volume"]) for t in tetrahedra],
                         [Fraction(r, 6) for r in heights])
        self.assertEqual([t["r"] for t in tetrahedra if t["volume"] == "1"], [6])

    def test_reeve_ehrhart_and_reciprocity(self):
        for r in (1, 2, 7, 12, 101, 10**80):
            certificate = geometry.reeve(r)
            geometry.verify(certificate)
            polynomial = list(map(Fraction, certificate["ehrhart"]))
            self.assertEqual(certificate["h_star"], [1, 0, r - 1, 0])
            for t in range(1, 11):
                interior, boundary = geometry._reeve_counts(r, t)
                self.assertEqual(interior + boundary, comb(t + 3, 3) + (r - 1)*comb(t + 1, 3))
                self.assertEqual(interior, -sum(c * (-t)**i for i, c in enumerate(polynomial)))

    def test_invalid_height(self):
        for r in (0, -1, True, "1", Fraction(2)):
            with self.assertRaises(ValueError):
                geometry.reeve(r)


if __name__ == "__main__":
    unittest.main()
