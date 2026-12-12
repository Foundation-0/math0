"""Finite permutation, quadratic field and partition checks."""

import sys
import unittest
from fractions import Fraction
from math import lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import torus


class TorusTests(unittest.TestCase):
    def test_records(self):
        rows = list(torus.records())
        self.assertEqual(len(rows), 72)
        self.assertEqual({r[0] for r in rows}, torus.KINDS)
        self.assertEqual([r[1] for r in rows if r[0] == "cat"], list(range(2, 65)))
        for row in rows:
            self.assertIsNone(torus.verify(row))

    def test_reject_malformed(self):
        for row in (None, (), ("other",), ("split", 5), ("cat", 2, 3, 3, 0),
                    ("cat", 2.0, 3, 3), ("cat", 1, 1, 1), ("cat", 65, 1, 1),
                    ("baker", True, 2, 1, 1), ("baker", 3, 18, 8, 10)):
            with self.subTest(row=row), self.assertRaises(ValueError):
                torus.verify(row)

    def test_integer_area_and_inverse(self):
        self.assertEqual(torus.cat_power(0, 5), (1, 0, 0, 1))
        self.assertEqual(torus.cat_power(1, 5), (2, 1, 1, 1))
        self.assertEqual(torus.cat_power(-1, 5), (1, 4, 4, 2))
        with self.assertRaises(ValueError):
            torus.verify(("area", 2, 1, 1, 1, 1, -1, -1, 1))

    def test_split(self):
        # Swapping the lines while leaving eigenvalues fixed breaks Av = λv.
        with self.assertRaises(ValueError):
            torus.verify(("split", 3, 1, 5, 2, -1, -1, 2))
        # Swapping both preserves the trace and norm but reverses expansion.
        with self.assertRaises(ValueError):
            torus.verify(("split", 3, -1, 5, 2, -1, -1, 2))
        with self.assertRaises(ValueError):
            torus.verify(("split", 3, 1, 6, 2, -1, 1, 2))

    def test_permutation_orders(self):
        # Find every cycle by walking the grid, independent of matrix powering.
        for n in range(2, 65):
            remaining = {(x, y) for x in range(n) for y in range(n)}
            order = 1
            while remaining:
                start = x, y = remaining.pop()
                length = 0
                while True:
                    x, y = (2*x + y) % n, (x + y) % n
                    length += 1
                    if (x, y) == start:
                        break
                    remaining.remove((x, y))
                order = lcm(order, length)
            self.assertEqual(torus.cat_order(n), order)
            self.assertEqual(torus.cat_power(order, n), torus.IDENTITY)

    def test_pisano_odd_even(self):
        self.assertEqual(torus.pisano_period(2), 3)
        self.assertEqual(torus.cat_order(2), 3)
        self.assertEqual(torus.pisano_period(50), 300)
        self.assertEqual(torus.cat_order(50), 150)
        self.assertEqual(torus.pisano_period(64), 96)
        self.assertEqual(torus.cat_order(64), 48)

    def test_nonminimal_returns(self):
        # Doubling both orders preserves the relation between them.
        for row in (("cat", 8, 12, 24), ("cat", 8, 6, 24), ("cat", 8, 3, 6),
                    ("cat", 8, 0, 0), ("cat", 8, 6, 10**100)):
            with self.subTest(row=row), self.assertRaises(ValueError):
                torus.verify(row)

    def test_invalid_inputs(self):
        for bad in (-1, 0, 1, True, Fraction(3, 2)):
            for function in (torus.pisano_period, torus.cat_order):
                with self.assertRaises(ValueError):
                    function(bad)
        with self.assertRaises(ValueError):
            torus.cat_power(Fraction(1, 2), 5)
        with self.assertRaises(ValueError):
            torus.cat_power(-1, 1)

    def test_collision_depends_on_modulus(self):
        for n, size in ((5, 25), (6, 18)):
            images = {(2*x % n, y) for x in range(n) for y in range(n)}
            self.assertEqual(len(images), size)
        for x, y in ((0, 0), (3, 1), (9, 0)):
            with self.assertRaises(ValueError):
                torus.verify(("collision", 2, 0, 0, 1, 6, x, y))


class BakerTests(unittest.TestCase):
    def test_cut_assignment(self):
        half = Fraction(1, 2)
        self.assertEqual(torus.baker(half, 0), (0, half))
        self.assertEqual(torus.baker_inverse(0, half), (half, 0))
        self.assertEqual(torus.baker(0, 0), (0, 0))

    def test_partition_corners(self):
        for n in torus.PARTITIONS:
            images = set()
            for i in range(2*n):
                for j in range(n):
                    point = Fraction(i, 2*n), Fraction(j, n)
                    image = torus.baker(*point)
                    self.assertEqual(torus.baker_inverse(*image), point)
                    images.add(image)
            self.assertEqual(images, {(Fraction(i, n), Fraction(j, 2*n))
                                      for i in range(n) for j in range(2*n)})

    def test_cell_scaling(self):
        dx, dy = Fraction(1, 64), Fraction(1, 17)
        for x in (Fraction(1, 3), Fraction(2, 3)):
            y = Fraction(4, 7)
            u, v = torus.baker(x, y)
            x_edge = torus.baker(x + dx, y)
            y_edge = torus.baker(x, y + dy)
            self.assertEqual(x_edge, (u + 2*dx, v))
            self.assertEqual(y_edge, (u, v + dy/2))
            self.assertEqual((x_edge[0] - u)*(y_edge[1] - v), dx*dy)

    def test_domain(self):
        for bad in (1, -1, Fraction(4, 3), 0.25, True):
            for function in (torus.baker, torus.baker_inverse):
                with self.assertRaises(ValueError):
                    function(0, bad)
                with self.assertRaises(ValueError):
                    function(bad, 0)


if __name__ == "__main__":
    unittest.main()
