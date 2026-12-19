"""Regression anchors and obstruction witnesses for the integer certificates."""

import sys
import unittest
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import sequences as seq


class BareissTests(unittest.TestCase):
    def test_pivot_and_singularity(self):
        # Compare every ternary 3-by-3 matrix against cofactor expansion.
        for entries in product((-1, 0, 1), repeat=9):
            a, b, c, d, e, f, g, h, i = entries
            determinant = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
            matrix = [entries[:3], entries[3:6], entries[6:]]
            self.assertEqual(seq.bareiss(matrix), determinant, entries)

    def test_integer_domain(self):
        self.assertEqual(seq.bareiss([]), 1)
        self.assertEqual(seq.bareiss([[-7]]), -7)
        for invalid in ([[1, 2]], [[1.0]], [[True]], [[1, 2], [3]]):
            with self.assertRaises(ValueError):
                seq.bareiss(invalid)
        with self.assertRaises(ArithmeticError):
            seq._divide(-7, 3)

    def test_modified_hankel(self):
        for shift in (0, 1):
            matrix = [[seq.catalan(i + j + shift) for j in range(13)] for i in range(13)]
            original = [row[:] for row in matrix]
            self.assertEqual(seq.bareiss(matrix), 1)
            self.assertEqual(matrix, original)
            # The last diagonal cofactor is the previous size's determinant.
            matrix[-1][-1] += 1
            self.assertEqual(seq.bareiss(matrix), 2)


class SequenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = {(family, n): payload for family, n, payload in seq.records()}

    def test_coverage(self):
        limits = {
            "paths": 40, "lagrange": 40, "hankel": 12, "domino": 40,
            "stirling": 25, "bell": 25, "lah": 25, "derangements": 25,
        }
        expected = {(family, n) for family, limit in limits.items() for n in range(limit + 1)}
        self.assertEqual(set(self.rows), expected)
        for k in range(13):
            self.assertEqual(self.rows["hankel", k]["determinants"], [1, 1])

    def test_paths(self):
        self.assertEqual(self.rows["paths", 5], {
            "catalan": 42, "touchard": 132, "motzkin": 21,
            "narayana": [0, 1, 10, 20, 10, 1], "schroeder": 394,
        })

    def test_invalid_lagrange(self):
        self.assertEqual(self.rows["lagrange", 0]["coefficients"], [1] * 8)
        self.assertEqual(self.rows["lagrange", 3]["coefficients"],
                         [5, 14, 28, 48, 75, 110, 154, 208])
        with self.assertRaisesRegex(ValueError, "Lagrange n=4"):
            seq.check_lagrange([1, 2, 5, 14, 41], 2)
        for coefficients, power in (([], 2), ([True], 2), ([1], 0), ([1], 1.0)):
            with self.assertRaises(ValueError):
                seq.check_lagrange(coefficients, power)

    def test_forged_stirling(self):
        first, second = seq.stirling_tables(25)
        self.assertEqual(first[4], [0, -6, 11, -6, 1])
        self.assertEqual(second[4], [0, 1, 7, 6, 1])
        seq.check_inverse(first, second)
        second[25][13] += 1
        with self.assertRaisesRegex(ValueError, r"matrix product \(25, 13\)"):
            seq.check_inverse(first, second)

    def test_invalid_triangles(self):
        for fn in (seq.catalan, seq.stirling_tables):
            for invalid in (-1, True, 2.0):
                with self.assertRaises(ValueError):
                    fn(invalid)
        with self.assertRaises(ValueError):
            seq.check_inverse([[1]], [[1], [0, 1]])
        with self.assertRaises(ValueError):
            seq.check_inverse([[1, 0]], [[1]])
        with self.assertRaises(ValueError):
            seq.check_inverse([[True]], [[1]])

    def test_bell_lah_derangements(self):
        self.assertEqual(self.rows["bell", 0], {"bell": 1, "egf": [1, 1]})
        self.assertEqual(self.rows["bell", 5], {"bell": 52, "egf": [13, 30]})
        self.assertEqual(self.rows["bell", 25]["bell"], 4638590332229999353)
        self.assertEqual(self.rows["lah", 5]["signed"], [0, -120, -240, -120, -20, -1])
        self.assertEqual(self.rows["derangements", 8]["count"], 14833)

    def test_domino_profiles(self):
        two = [self.rows["domino", n]["two_by_n"] for n in range(7)]
        three = [self.rows["domino", n]["three_by_2n"] for n in range(7)]
        self.assertEqual(two, [1, 1, 2, 3, 5, 8, 13])
        self.assertEqual(three, [1, 3, 11, 41, 153, 571, 2131])
        with self.assertRaisesRegex(ValueError, "strip 3, n=2"):
            seq._strip(3, 2, [1, -1], [1, -4, -1])


if __name__ == "__main__":
    unittest.main()
