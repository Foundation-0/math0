"""Independent determinant expansion, embedding checks and flip obstructions."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from delaunay_cert import lawson, mesh
from delaunay_cert.predicates import incircle, insphere, orient2d, orient3d
from delaunay_cert.records import PREDICATES, load, number, sites


def leibniz(points, lifted):
    """Factorial-time reference with no elimination or pivoting."""
    rows = [(*p, sum(x*x for x in p), 1) if lifted else (*p, 1) for p in points]
    value = 0
    for perm in permutations(range(len(rows))):
        inversions = sum(x > y for x, y in combinations(perm, 2))
        value += (-1)**inversions * prod(row[j] for row, j in zip(rows, perm))
    return value


class Predicates(unittest.TestCase):
    def test_corpus_against_expansion(self):
        checked = 0
        for item in load(ROOT / "data" / "certificates.jsonl"):
            if item["kind"] in PREDICATES:
                expected = leibniz(sites(item), item["kind"] in ("incircle", "insphere"))
                self.assertEqual(number(item["det"]), expected)
                self.assertEqual(item["sign"], (expected > 0) - (expected < 0))
                checked += 1
        self.assertEqual(checked, 256)

    def test_sphere_orientation_convention(self):
        base = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
        self.assertEqual(orient3d(*base), -1)
        for order in permutations(base):
            direction = orient3d(*order)
            self.assertEqual(insphere(*order, (1, 1, 1)), 0)
            self.assertEqual(insphere(*order, (Q(1, 2),)*3), direction * Q(3, 4))
            self.assertLess(insphere(*order, (2, 2, 2)) * direction, 0)

    def test_translation_and_cancellation(self):
        n = 10**300
        thin = [(0, 0), (n, n - 1), (n + 1, n)]
        self.assertEqual(orient2d(*thin), 1)
        points = [(2, -1), (-3, 2), (1, Q(1, 3)), (0, Q(-1, 2))]
        shifted = [(x + n, y - n) for x, y in points]
        self.assertEqual(incircle(*shifted), leibniz(points, True))
        self.assertEqual(incircle(*thin, thin[1]), 0)

    def test_inexact_coordinates(self):
        for point in [(False, 0), (1.0, 0), ("1", 0), (0, 1, 2), (0,), None]:
            with self.assertRaises(ValueError):
                orient2d((1, 1), point, (2, 3))


class Mesh(unittest.TestCase):
    quad = [(0, 0), (4, 0), (4, 3), (0, 2)]
    illegal = [(0, 1, 2), (0, 2, 3)]
    legal = [(1, 2, 3), (3, 0, 1)]

    def test_strict_repair(self):
        with self.assertRaisesRegex(ValueError, "non-Delaunay"):
            mesh.certify(self.quad, self.illegal)
        trace = [{"remove": [0, 2], "insert": [1, 3], "before": 24, "after": -24}]
        self.assertEqual(lawson.triangulate(self.quad), (self.illegal, trace, self.legal))
        proof = lawson.replay(self.quad, self.illegal, trace, self.legal)
        self.assertEqual(proof["circles"], [(Q(9, 4), Q(3, 2), Q(85, 16)), (2, 1, 5)])
        self.assertEqual(proof["global"], 2)
        self.assertEqual(proof["local_ties"], 0)
        for bad in ([], trace*2, [dict(trace[0], before=23)], [dict(trace[0], after=24)],
                    [dict(trace[0], remove=[0, 1])], [dict(trace[0], insert=[2, 3])]):
            with self.assertRaises(ValueError):
                lawson.replay(self.quad, self.illegal, bad, self.legal)

    def test_cocircular_no_flip(self):
        square = [(0, 0), (2, 0), (2, 2), (0, 2)]
        for faces in (self.legal, self.illegal):
            proof = mesh.certify(square, faces)
            self.assertEqual(proof["local_ties"], 1)
            self.assertEqual(proof["global_ties"], 2)
            self.assertEqual(proof["circles"], [(1, 1, 2)] * 2)
        self.assertEqual(lawson.triangulate(square)[1], [])
        with self.assertRaisesRegex(ValueError, "trace"):
            lawson.replay(square, self.illegal, [], self.legal)
        trace = [{"remove": [0, 2], "insert": [1, 3], "before": 0, "after": 0}]
        with self.assertRaisesRegex(ValueError, "strictly illegal"):
            lawson.replay(square, self.illegal, trace, self.legal)

    def test_invalid_faces(self):
        for faces in ([], [(1, 2, 3)], [(1, 2, 3), (3, 1, 0)], [(1, 2, 3), (2, 3, 1)],
                      [(0, 0, 1), (1, 2, 3)], [(1, 2, 3), (3, False, 1)],
                      [(1, 2, 3), (3, -1, 1)], [(1, 2, 3), (3, 4, 1)],
                      [(1, 2, 3), (3, 0, 1, 2)], [(1, 2, 3), (0, 1, 2)]):
            with self.subTest(faces=faces), self.assertRaises(ValueError):
                mesh.certify(self.quad, faces)

    def test_holes_overlaps_and_unused_sites(self):
        pts = self.quad + [(2, 1)]
        fan = [(i, (i+1) % 4, 4) for i in range(4)]
        for faces in (self.legal, fan[1:], fan + [(1, 2, 3)],
                      [(0, 1, 2), (1, 2, 3), (3, 0, 4)],
                      [(0, 1, 4), (1, 2, 4), (0, 2, 3)]):
            with self.assertRaises(ValueError):
                mesh.certify(pts, faces)
        with self.assertRaises(ValueError):
            mesh.circumcenter((0, 0), (1, 1), (2, 2))

    def test_rational_center(self):
        eps = Q(1, 2**200)
        center = mesh.circumcenter((0, 0), (2, 0), (1, eps))
        self.assertEqual(center, (1, (eps - 1/eps) / 2))

    def test_grid_subsets_against_distances(self):
        # An independent global test using radial distances for every site.
        grid = list(product(range(3), repeat=2))
        for points in combinations(grid, 5):
            initial, trace, final = lawson.triangulate(points)
            proof = lawson.replay(points, initial, trace, final)
            edges = {tuple(sorted(pair)) for face in final for pair in combinations(face, 2)}
            self.assertEqual(len(points) - len(edges) + len(final) + 1, 2)
            self.assertEqual(proof["local"], 3 * len(final) - len(edges))
            self.assertEqual(proof["global"], len(final) * 2)
            dual = {edge: [] for edge in edges}
            for face, (x, y, r2) in zip(final, proof["circles"]):
                for pair in combinations(face, 2):
                    dual[tuple(sorted(pair))].append((x, y))
                for j, (u, v) in enumerate(points):
                    residual = (x - u)**2 + (y - v)**2 - r2
                    self.assertGreaterEqual(residual, 0)
                    if j in face:
                        self.assertEqual(residual, 0)
            for (u, v), centers in dual.items():
                self.assertIn(len(centers), (1, 2))
                if len(centers) == 2:
                    (ax, ay), (bx, by) = centers
                    (x, y), (s, t) = points[u], points[v]
                    self.assertEqual((ax - bx)*(x - s), (by - ay)*(y - t))


if __name__ == "__main__":
    unittest.main()
