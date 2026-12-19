"""Half-plane, simple polygon and lattice certificate tests."""

import sys
import unittest
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from delaunay_cert.planar import (
    area2, hull, intersects, on_segment, pick, verify_hull, verify_pick,
)


def _enumerate(polygon):
    """Independently classify every lattice point using signed winding."""
    xs, ys = zip(*polygon)
    inside = edge = 0
    for x in range(min(xs), max(xs) + 1):
        for y in range(min(ys), max(ys) + 1):
            winding = 0
            for i, (bx, by) in enumerate(polygon):
                ax, ay = polygon[i - 1]
                side = (bx - ax) * (y - ay) - (by - ay) * (x - ax)
                if (side == 0 and min(ax, bx) <= x <= max(ax, bx)
                        and min(ay, by) <= y <= max(ay, by)):
                    edge += 1
                    break
                if ay <= y < by and side > 0:
                    winding += 1
                if by <= y < ay and side < 0:
                    winding -= 1
            else:
                inside += int(winding != 0)
    return inside, edge


class PlanarTests(unittest.TestCase):
    def test_strict_extremes(self):
        points = [(3, 3), (3, 0), (0, 0), (0, 3), (2, 0), (2, 1), (3, 2)]
        ring = hull(points)
        self.assertEqual(ring, [2, 1, 0, 3])
        for i in range(len(ring)):
            verify_hull(points, ring[i:] + ring[:i])

    def test_forged_hulls(self):
        points = [(0, 0), (4, 0), (4, 4), (0, 4), (2, 0), (2, 2)]
        for ring in ([0, 1, 2], [0, 3, 2, 1], [0, 1, 2, 3, 0], [0, 4, 1, 2, 3],
                     [0, 1, 2, 5, 3], [0, 1, 3, 2], [0, 1], [0, 1, 2, -1],
                     [False, 1, 2, 3], [0, 1, 2, 6], [0, 1, 2, [3]]):
            with self.subTest(ring=ring), self.assertRaises(ValueError):
                verify_hull(points, ring)
        with self.assertRaisesRegex(ValueError, "outside"):
            verify_hull(points + [(5, 2)], [0, 1, 2, 3])

    def test_invalid_input(self):
        for points in ([], [(0, 0), (0, 1)], [(0, 0), (1, 0), (1, 0)],
                       [(0, 0), (1, 0), (2, 0)], [(0, 0), (1, 0), (0, 1.0)],
                       [(0, 0), (1, 0), (0, True)], [(0, 0), (1, 0), (0,)]):
            for fn in (hull, pick):
                with self.subTest(points=points, fn=fn), self.assertRaises(ValueError):
                    fn(points)

    def test_thin_rational_hull(self):
        epsilon = Fraction(1, 2 ** 240)
        points = [(1, 1), (3, 3), (2, 2), (2, 2 + epsilon)]
        self.assertEqual(hull(points), [0, 1, 3])
        verify_hull(points, [0, 1, 3])
        self.assertEqual(area2([points[i] for i in hull(points)]), 2 * epsilon)
        with self.assertRaises(ValueError):
            pick(points)

    def test_segments(self):
        a, b = (0, 0), (4, 4)
        for c, d, expected in (
            ((0, 1), (1, 0), True), ((2, 2), (5, 5), True),
            ((2, 2), (2, 2), True), ((4, 4), (8, 8), True),
            ((6, 6), (7, 7), False), ((4, 3), (6, 5), False),
            ((0, 1), (0, 3), False), ((2, 2), (2, 6), True),
        ):
            self.assertEqual(intersects(a, b, c, d), expected)
            self.assertEqual(intersects(d, c, b, a), expected)
        self.assertTrue(on_segment(b, a, b))
        self.assertFalse(on_segment(a, b, (5, 5)))

    def test_rectangular_polygon(self):
        box = [(0, 0), (2, 0), (4, 0), (4, 4), (0, 4)]
        self.assertEqual(area2(box), 32)
        self.assertEqual(area2(box[::-1]), -32)
        claim = {"area2": 32, "interior": 9, "boundary": 16}
        for ring in (box, box[::-1]):
            self.assertEqual(pick(ring), claim)
            verify_pick(ring, claim)

    def test_concave_sections(self):
        for ring in (
            [(0, 0), (7, 0), (7, 5), (5, 5), (5, 2), (2, 2), (2, 5), (0, 5)],
            [(-5, -4), (-2, -1), (3, -4), (6, 1), (1, 4), (-3, 0), (-6, 1)],
            [(0, 0), (2, 0), (4, 2), (6, 0), (9, 0), (7, 4), (3, 3), (0, 4)],
        ):
            for polygon in (ring, ring[::-1], [(y, x) for x, y in ring]):
                result = pick(polygon)
                self.assertEqual((result["interior"], result["boundary"]),
                                 _enumerate(polygon))

    def test_non_simple_polygons(self):
        for ring in (
            [(0, 0), (3, 4), (0, 3), (5, 0)],
            [(0, 0), (4, 0), (2, 0), (0, 3)],
            [(0, 0), (4, 0), (4, 3), (2, 0), (0, 3)],
            [(0, 0), (4, 0), (4, 3), (0, 3), (0, 0)],
        ):
            with self.subTest(ring=ring), self.assertRaises(ValueError):
                pick(ring)

    def test_forged_pick(self):
        triangle = [(0, 0), (1, 0), (0, 1)]
        claim = {"area2": 1, "interior": 0, "boundary": 3}
        verify_pick(triangle, claim)
        for edits in ({"area2": True}, {"area2": 3, "interior": 1},
                      {"interior": 0.0}, {"boundary": 4}, {"other": 0}):
            with self.subTest(edits=edits), self.assertRaises(ValueError):
                verify_pick(triangle, {**claim, **edits})

    def test_scan_limit(self):
        with self.assertRaisesRegex(ValueError, "work limit"):
            pick([(0, 0), (10**20, 0), (0, 10**20)])

    def test_narrow_large_polygon(self):
        height = 10**90
        result = pick([(0, 0), (2, 0), (2, height), (0, height)])
        self.assertEqual(result["interior"], height - 1)
        self.assertEqual(result["boundary"], 2 * height + 4)

    def test_all_small_triangles(self):
        checked = 0
        for triangle in combinations(product(range(-1, 2), repeat=2), 3):
            if area2(triangle) == 0:
                continue
            result = pick(triangle)
            self.assertEqual((result["interior"], result["boundary"]),
                             _enumerate(triangle))
            checked += 1
        self.assertEqual(checked, 76)


if __name__ == "__main__":
    unittest.main()
