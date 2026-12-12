"""Independent small boxes, boundary cases and shell invariants."""

import itertools
import sys
import unittest
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import roots


class RootTests(unittest.TestCase):
    def test_complete_small_balls(self):
        for g, limit in [
            (roots.cartan("A2"), 8), (roots.cartan("A3"), 6),
            (roots.cartan("D4"), 4), ([[Q(1, 2), Q(1, 3)], [Q(1, 3), Q(3, 4)]], Q(7, 3)),
        ]:
            with self.subTest(gram=g):
                # q(z) <= R implies z_i^2 <= R * (G^-1)_ii by Cauchy-Schwarz.
                _, inv = roots.dual(g)
                self.assertTrue(all(limit * row[i] < 25 for i, row in enumerate(inv)))
                box = itertools.product(range(-4, 5), repeat=len(g))
                expected = {(roots.form(g, z), z) for z in box
                            if any(z) and roots.form(g, z) <= limit}
                self.assertCountEqual(roots.ball(g, limit), expected)

    def test_deep_cancellation(self):
        k = 2**85 + 17
        g = [[1, k], [k, k*k + 1]]
        self.assertCountEqual(roots.ball(g, 1),
                              [(1, z) for z in [(1, 0), (-1, 0), (-k, 1), (k, -1)]])
        self.assertEqual(list(roots.ball(g, Q(99, 100))), [])

    def test_invalid_forms(self):
        for g in ([], [[0]], [[-1]], [[2, 3], [3, 2]], [[3, 2], [0, 1]], [[1, 2]]):
            with self.assertRaises(ValueError):
                list(roots.ball(g, 2))
        with self.assertRaises(ValueError):
            list(roots.ball([[1]], -1))
        with self.assertRaises(ValueError):
            roots.dual([[1, 1], [1, 1]])

    def test_exact_inputs(self):
        for x in (True, 1.0, "1"):
            with self.assertRaises(ValueError):
                roots.dual([[x]])
            with self.assertRaises(ValueError):
                list(roots.ball([[1]], x))
            with self.assertRaises(ValueError):
                roots.form([[1]], [x])
            with self.assertRaises(ValueError):
                roots.density(1, x, 1)
        with self.assertRaises(ValueError):
            roots.form([[1]], [1, 2])
        with self.assertRaises(ValueError):
            roots.cartan("E4")

    def test_shells(self):
        for row in roots.records():
            with self.subTest(name=row["name"]):
                roots.verify(row)
                for points in [row["roots"], row.get("norm4", []), row["dual"]["vectors"]]:
                    self.assertEqual(len(set(map(tuple, points))), len(points))
                    self.assertEqual(points, [[-x for x in z] for z in reversed(points)])

    def test_dual_packing(self):
        dual = [row["dual"] for row in roots.records()]
        self.assertEqual([len(d["vectors"]) for d in dual], [6, 8, 24, 54, 56, 240])
        self.assertEqual([d["minimum"] for d in dual], ["2/3", "3/4", "1", "4/3", "3/2", "2"])
        self.assertEqual([d["density"]["squared_coefficient"] for d in dual],
                         ["1/12", "3/64", "1/256", "1/8748", "243/5017600", "1/147456"])

    def test_d3_embedding(self):
        # These span an index-two sublattice of Z^3 inside the even sum lattice.
        vectors = [(0, 1, -1), (1, -1, 0), (0, 1, 1)]
        self.assertTrue(all(sum(v) % 2 == 0 for v in vectors))
        gram = [[sum(a * b for a, b in zip(v, w)) for w in vectors] for v in vectors]
        self.assertEqual(gram, roots.cartan("A3"))
        self.assertEqual(roots.dual(gram)[0], 2**2)
        expected = {z for z in itertools.product(range(-1, 2), repeat=3)
                    if sum(x*x for x in z) == 2}
        relevant = roots.certificate("A3")["relevant"]
        images = {tuple(sum(a * b for a, b in zip(z, col)) for col in zip(*vectors))
                  for z in relevant}
        self.assertEqual(images, expected)

    def test_coset_obstructions(self):
        for name, ties in [("A2", []), ("A3", [6]), ("D4", [8, 8, 8])]:
            row = roots.certificate(name)
            self.assertEqual(row["roots"], row["relevant"])
            self.assertEqual([len(c["vectors"]) for c in row["cosets"]
                              if not c["relevant"]], ties)
            v = row["obstruction"]["candidate"]
            w = row["obstruction"]["shorter"]
            self.assertEqual(roots.mask(v), roots.mask(w))
            self.assertLess(roots.form(row["gram"], w), roots.form(row["gram"], v))
            self.assertNotIn(v, row["relevant"])

    def test_duplicate_in_complete_shell(self):
        row = roots.certificate("E8")
        row["norm4"][1] = row["norm4"][0][:]
        with self.assertRaises(ValueError):
            roots.verify(row)


if __name__ == "__main__":
    unittest.main()
