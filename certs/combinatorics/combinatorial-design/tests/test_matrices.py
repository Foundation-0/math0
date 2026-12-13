"""Independent determinant, field, Gram and obstruction checks."""

from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import matrices, roundoff


def leibniz(rows):
    n = len(rows)
    total = 0
    for p in permutations(range(n)):
        inversions = sum(a > b for i, a in enumerate(p) for b in p[i + 1:])
        term = (-1) ** inversions
        for i, j in enumerate(p):
            term *= rows[i][j]
        total += term
    return total


class MatrixTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.catalog = {r["name"]: r for r in matrices.records()}

    def test_bareiss_with_singular_and_swapped_pivots(self):
        self.assertEqual(matrices.bareiss([]), 1)
        self.assertEqual(matrices.bareiss([[-7]]), -7)
        for entries in product((-1, 0, 1), repeat=4):
            rows = [entries[:2], entries[2:]]
            self.assertEqual(matrices.bareiss(rows), leibniz(rows))
        for n in (3, 4, 5):
            for seed in range(12):
                rows = [[((i+2)**(j+1) + seed) % 7 - 3 for j in range(n)] for i in range(n)]
                self.assertEqual(matrices.bareiss(rows), leibniz(rows))
        for wrong in ([[1, 2]], [[True]], [[1.0]]):
            with self.assertRaises(ValueError):
                matrices.bareiss(wrong)

    def test_all_bounds_and_row_orthogonality(self):
        for r in self.catalog.values():
            matrices.verify(r)
            if "matrix" not in r:
                continue
            n = r["order"]
            weight = n - int(r["kind"] == "conference")
            self.assertEqual(r["determinant"] ** 2, weight ** n)
            for i, row in enumerate(r["matrix"]):
                for j, other in enumerate(r["matrix"]):
                    self.assertEqual(sum(x*y for x, y in zip(row, other)), weight * (i == j))

    def test_extension_fields(self):
        for q in (9, 27):
            squares, difference = matrices._field(q)
            self.assertEqual(len(squares), (q-1)//2)
            for i in range(q):
                self.assertNotIn(difference(i, i), squares)
                self.assertEqual(len({difference(i, j) for j in range(q)}), q)
                for j in range(i):
                    self.assertEqual(difference(i, j) in squares,
                                     (difference(j, i) in squares) == (q == 9))

    def test_conference_symmetry(self):
        for n in (6, 10, 14, 18, 12, 20, 24, 28):
            c = matrices.conference(n)
            sign = 1 if n % 4 == 2 else -1
            for i in range(n):
                self.assertEqual(c[i][i], 0)
                for j in range(i):
                    self.assertEqual(c[i][j], sign * c[j][i])
            with self.assertRaisesRegex(ValueError, "symmetry"):
                matrices.check_matrix(c, "symmetric" if sign < 0 else "skew")

    def test_nonorthogonal_sign_forgery(self):
        h = matrices.hadamard(24, "Paley I")
        h[0][1] *= -1
        with self.assertRaisesRegex(ValueError, "Gram"):
            matrices.check_matrix(h)
        self.assertLess(abs(matrices.bareiss(h)), 24**12)

    def test_equivalent_matrix_wrong_construction(self):
        record = self.catalog["Sylvester-4"]
        h = [row.copy() for row in record["matrix"]]
        h[0], h[1] = h[1], h[0]
        det = matrices.check_matrix(h)
        self.assertEqual(det, -record["determinant"])
        with self.assertRaisesRegex(ValueError, "construction"):
            matrices.verify(dict(record, matrix=h, determinant=det))

    def test_bad_alphabet_and_shape(self):
        for wrong in (True, None, 1.0, -2, 0):
            with self.assertRaises(ValueError):
                matrices.check_matrix([[wrong, 1], [1, -1]])
        for wrong in ([], [[1]], [[1], [1]], [[1, 1], [1, 1]]):
            with self.assertRaises(ValueError):
                matrices.check_matrix(wrong)

    def test_balanced_rows_cannot_be_orthogonal(self):
        for n in (6, 10, 14, 18):
            witness = matrices.obstruction(n, "skew conference")
            self.assertEqual(Fraction(witness["required_overlap"]), Fraction(n, 4))
            for overlap in range(n // 2 + 1):
                agreements = 2 * overlap
                self.assertNotEqual(agreements, n - agreements)
            if n in (6, 10):
                self.assertEqual(matrices.obstruction(n, "hadamard")["row_pluses"], n // 2)
        for n in (1, 2, 3, 4, 12, 20):
            with self.assertRaises(ValueError):
                matrices.obstruction(n, "hadamard")

    def test_roundoff_is_separate_from_overflow(self):
        for name, conversion in (("Paley I-28", 0), ("Paley II-28", 0),
                                 ("Paley II-36", 1030792151040)):
            cast, lu = roundoff.comparison(self.catalog[name])
            self.assertEqual(cast, conversion)
            self.assertNotEqual(lu, 0)


if __name__ == "__main__":
    unittest.main()
