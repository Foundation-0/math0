"""Exercise all compiled F2 paths and the separate certificate checker."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from bench import dense, grid
from src.native import available, pair_indices, reduce_native, verify_native
from src.persistence import boundary, certify, reduce_bits, rips


def bits(columns):
    return [sum(1 << i for i in col) for col in columns]


class NativeTests(unittest.TestCase):
    def parity(self, columns, degrees):
        reference = reduce_bits(columns)
        pivots = [x.bit_length() - 1 for x in reference]
        deaths = {i: j for j, i in enumerate(pivots) if i >= 0}
        expected = [(i, deaths.get(i)) for i, x in enumerate(reference) if not x]
        self.assertIn("scalar", available())
        for isa in available():
            for clearing in (False, True):
                with self.subTest(isa=isa, clearing=clearing, n=len(columns)):
                    result, lows = reduce_native(columns, degrees, isa, clearing)
                    self.assertEqual(len(result), len(reference))
                    self.assertEqual(sum((x ^ y).bit_count() for x, y in zip(result, reference)), 0)
                    self.assertEqual(lows, pivots)
                    self.assertEqual(pair_indices(lows), expected)

    def test_empty(self):
        self.parity([], [])
        verify_native([], [], [], [], [])

    def test_word_and_vector_tails(self):
        for size in (63, 64, 65, 255, 256, 257, 511, 512, 513):
            # A collision at row size-1 forces an XOR through that word.
            top = 1 << (size - 1)
            self.parity([0] * size + [top | 1, top | 2], [0] * size + [1, 1])

    def test_dense_attaching_maps(self):
        self.parity(*dense(2048))

    def test_lower_star_grid(self):
        self.parity(*grid(41))

    def test_rips_all_dimensions(self):
        cells = rips([(i, i * i % 13) for i in range(11)])
        columns = bits(boundary(cells, "F2"))
        degrees = [cell.degree for cell in cells]
        self.parity(columns, degrees)
        certificate = certify(cells, "F2")
        v, r = (bits(dict(col) for col in certificate[key]) for key in ("V", "R"))
        verify_native(columns, degrees, v, r, certificate["low"])
        self.assertEqual(reduce_native(columns, degrees), (r, certificate["low"]))
        for isa in available():
            _, lows = reduce_native(columns, degrees, isa)
            bars = [[degrees[i], i, j, str(cells[i].time),
                     str(cells[j].time) if j is not None else None]
                    for i, j in pair_indices(lows)]
            self.assertEqual(bars, certificate["bars"])

    def test_pair_order_and_essential(self):
        self.assertEqual(pair_indices([-1, -1, 1, -1, 0, -1]),
                         [(0, 4), (1, 2), (3, None), (5, None)])

    def test_invalid_pairing(self):
        for lows in ([0], [1, -1], [-1, 0, 1], [-1, 0, 0], [-2], [False], [2**32]):
            with self.subTest(lows=lows), self.assertRaises(ValueError):
                pair_indices(lows)
        with self.assertRaises(ValueError):
            pair_indices([-1] * 32769)

    def test_invalid_chain(self):
        for columns, degrees, message in (
            ([1], [0], "upper triangular"),
            ([0, 1], [0, 2], "lower degree"),
            ([0, 1, 2], [0, 1, 2], "squared"),
        ):
            with self.assertRaisesRegex(ValueError, message):
                reduce_native(columns, degrees)
            n = len(columns)
            with self.assertRaisesRegex(ValueError, message):
                verify_native(columns, degrees, [1 << j for j in range(n)], columns, [-1] * n)

    def test_bad_arguments(self):
        for columns, degrees in (([-1], [0]), ([0], []), ([2], [0]), ([False], [0]),
                                 ([0], [-1]), ([0], [2**32]), ([0], [1.0])):
            with self.assertRaises(ValueError):
                reduce_native(columns, degrees)
        with self.assertRaises(ValueError):
            reduce_native([0], [0], "unknown")
        with self.assertRaises(ValueError):
            reduce_native([0], [0], clearing=1)
        with self.assertRaises(ValueError):
            reduce_native([0] * 32769, [0] * 32769)

    def test_bad_witnesses(self):
        columns = [0, 0, 3, 3]
        degrees = [0, 0, 1, 1]
        basis = [1, 2, 4, 12]
        reduced = [0, 0, 3, 0]
        lows = [-1, -1, 1, -1]
        verify_native(columns, degrees, basis, reduced, lows)
        for v, r, p, message in (
            ([1, 2, 4, 8], columns, [-1, -1, 1, 1], "repeated pivot"),
            ([1, 2, 5, 12], reduced, lows, "graded"),
            ([1, 2, 4, 4], reduced, lows, "unit upper"),
            (basis, columns, lows, "times basis"),
            (basis, reduced, [-1, -1, 0, -1], "pivot index"),
            (basis[:-1], reduced, lows, "square"),
            (basis, reduced, lows[:-1], "per column"),
        ):
            with self.assertRaisesRegex(ValueError, message):
                verify_native(columns, degrees, v, r, p)


if __name__ == "__main__":
    unittest.main()
