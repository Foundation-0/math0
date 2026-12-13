"""Make numerical error demonstrations reproducible without trusting them."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import drift


class DriftTests(unittest.TestCase):
    def test_hankel_methods(self):
        for k in (10, 11, 12):
            exact, condition, expanded, pivoted = drift.hankel_drift(k)
            self.assertEqual(exact, 1)
            self.assertGreater(condition, 2**53)
            self.assertGreater(abs(expanded - exact), 10**12)
            self.assertGreater(abs(pivoted - exact), 1e-6)
            self.assertLess(abs(pivoted - exact), 0.2)

    def test_determinant_controls(self):
        for matrix, expected in (([[1, 2], [2, 4]], 0), ([[0, 1], [1, 0]], -1)):
            self.assertEqual(drift.pivoted_det(matrix), expected)
            self.assertEqual(drift.cofactor_det(matrix, 1.0), expected)
            with self.assertRaises(ValueError):
                drift.unit_det_condition(matrix)

    def test_roundoff_and_overflow(self):
        p = drift.partitions(1000)
        self.assertEqual(next(i for i, n in enumerate(p) if int(float(n)) != n), 301)
        self.assertEqual(next(i for i, n in enumerate(p) if n >= 2**64), 417)
        cases = [
            (5, 4, 199, (60, 304, -1, 4), 112, 112),
            (7, 5, 142, (43, 306, -1, 6), 85, 79),
            (11, 6, 90, (28, 314, -2, 9), 62, 40),
        ]
        for m, r, last, first, count, late in cases:
            failures = drift.false_rejections(p, m, r, last)
            self.assertEqual(failures[0], first)
            self.assertEqual(len(failures), count)
            self.assertEqual(sum(n >= 50 for n, *_ in failures), late)
            self.assertTrue(all(float(p[i]) % m == residue for _, i, _, residue in failures))


if __name__ == "__main__":
    unittest.main()
