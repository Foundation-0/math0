"""Recover every inclusion rank directly from differential submatrices."""

from fractions import Fraction
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import experiments, persistence


def rank(rows, field):
    """Dense forward row elimination. Never use persistence column operations."""
    if not rows:
        return 0
    pivot = 0
    for j in range(len(rows[0])):
        found = next((i for i in range(pivot, len(rows)) if rows[i][j]), None)
        if found is None:
            continue
        rows[found], rows[pivot] = rows[pivot], rows[found]
        for i in range(pivot + 1, len(rows)):
            if rows[i][j]:
                if field == "F2":
                    rows[i] = [x ^ y for x, y in zip(rows[i], rows[pivot])]
                else:
                    factor = Fraction(rows[i][j], rows[pivot][j])
                    rows[i] = [x - factor * y for x, y in zip(rows[i], rows[pivot])]
        pivot += 1
    return pivot


def inclusion_ranks(cells, field):
    """Compute ranks of H_k(prefix i) -> H_k(prefix j), counting cells from 1."""
    d = persistence.boundary(cells, field)
    size = len(cells)

    def block(k, stop, first_row=0):
        columns = [d[c] for c in range(stop) if cells[c].degree == k]
        return rank([[col.get(r, 0) for col in columns]
                     for r in range(first_row, stop) if cells[r].degree == k - 1], field)

    for k in range(max(c.degree for c in cells) + 1):
        boundaries = [block(k + 1, j) for j in range(size + 1)]
        for i in range(1, size + 1):
            cycles = sum(c.degree == k for c in cells[:i]) - block(k, i)
            for j in range(i, size + 1):
                # Boundaries at j supported entirely in prefix i are exactly
                # the kernel of the projection onto rows i through j-1.
                killed = boundaries[j] - block(k + 1, j, i)
                yield k, i, j, cycles - killed


class RankTests(unittest.TestCase):
    def test_all_prefix_pairs(self):
        for name, cells in experiments.filtrations().items():
            for field in experiments.FIELDS:
                bars = persistence.certify(cells, field)["bars"]
                for k, i, j, expected in inclusion_ranks(cells, field):
                    actual = sum(p == k and birth < i and (death is None or death >= j)
                                 for p, birth, death, _, _ in bars)
                    self.assertEqual(actual, expected, (name, field, k, i, j))


if __name__ == "__main__":
    unittest.main()
