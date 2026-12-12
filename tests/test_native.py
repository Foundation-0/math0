"""Cross-language checks of the matrix witnesses, vector batches and C ABI."""

from ctypes import c_int64
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import designs, graphs, matrices, native


class NativeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        native.ensure_build()
        cls.lib = native.library()
        cls.isas = native.available(cls.lib)
        records = matrices.records() + designs.records() + graphs.records()
        cls.catalog = {record["name"]: record for record in records}

    def test_catalog(self):
        self.assertIn(0, self.isas)
        self.assertEqual(native.cross_check(self.catalog.values(), self.lib), (31, 275, 15204))

    def test_scalar_build(self):
        lib = native.library(native.LIBRARY.with_name("libscalar.so"))
        self.assertEqual(native.available(lib), [0])
        self.assertEqual(native.cross_check(self.catalog.values(), lib), (31, 275, 15204))
        _, args = native.matrix_args(self.catalog["Sylvester-4"])
        batch = native.transform_args([[0] * 12])
        for isa in (-1, 1, 2, 3):
            self.assertEqual(lib.cd_available(isa), 0)
            self.assertEqual(lib.cd_verify(isa, *args), -2)
            self.assertEqual(lib.cd_paley(isa, *batch), -2)

    def test_max_dimension_and_repeat(self):
        n = 128
        rows = [[(-1) ** (i & j).bit_count() for j in range(n)] for i in range(n)]
        _, args = native.matrix_args({"kind": "hadamard", "matrix": rows})
        expected = [n * (i == j) for i in range(n) for j in range(n)]
        for isa in self.isas:
            self.assertEqual(self.lib.cd_verify_repeat(isa, *args, 3), 1)
            self.assertEqual(list(args[-1]), expected)
            args[-2][0] = -1
            self.assertEqual(self.lib.cd_verify_repeat(isa, *args, 2), 0)
            args[-2][0] = 1

    def test_bounds_before_native_conversion(self):
        graph = self.catalog["petersen"]
        design = self.catalog["PG(2,2)"]
        for record in (
            dict(graph, parameters=[10, 2**32 + 3, 0, 1]),
            dict(graph, parameters=[9, 3, 0, 1]),
            dict(graph, parameters=[10, 3, False, 1]),
            dict(design, parameters=[2**32 + 7, 7, 3, 3, 1]),
            dict(design, parameters=[7, 6, 3, 3, 1]),
            dict(design, blocks=[[False, 1, 3]] * 7),
            dict(design, blocks=[[0, 0, 3]] * 7),
            {"kind": "hadamard", "matrix": []},
        ):
            with self.assertRaises(ValueError):
                native.matrix_args(record)

    def test_invalid_abi(self):
        _, args = native.matrix_args(self.catalog["Sylvester-4"])
        for index, value in ((0, -1), (0, 5), (1, 0), (2, -1), (1, 129), (2, 129),
                             (2, 3), (3, 1), (4, -1), (5, 129), (6, None),
                             (7, None), (7, args[6])):
            bad = list(args)
            bad[index] = value
            self.assertEqual(self.lib.cd_verify(0, *bad), -1)
        for count in (0, -1, 2**20 + 1):
            self.assertEqual(self.lib.cd_verify_repeat(0, *args, count), -1)
        vector = (c_int64 * 24)()
        for n, count in ((4, 1), (28, 1), (12, 0), (12, -1), (12, 2**20 + 1)):
            self.assertEqual(self.lib.cd_paley(0, n, count, vector, vector), -1)
        self.assertEqual(self.lib.cd_paley(0, 12, 1, None, vector), -1)
        self.assertEqual(self.lib.cd_paley(0, 12, 1, vector, None), -1)

    def test_bad_vector_types_and_shapes(self):
        for rows in ([], [[1]], [[1] * 12, [1] * 11], [[True] * 12], [[0.0] * 12],
                     [[2**63] * 12], [[-2**63 - 1] * 12]):
            with self.assertRaises(ValueError):
                native.transform_args(rows)

    def test_transform_bounds(self):
        for n in (12, 20, 24):
            limit = native.I64_MAX // n
            for bad in (-2**63, -limit - 1, limit + 1, native.I64_MAX):
                batch = native.transform_args([[1] * n, [1] * (n - 1) + [bad]])
                for isa in self.isas:
                    self.assertEqual(self.lib.cd_paley(isa, *batch), -1)
                    self.assertEqual(list(batch[-1]), [0] * (2 * n))

    def test_extreme_vectors_in_place(self):
        # Signed multiples of every row attain both worst-case output bounds.
        for n in (12, 20, 24):
            matrix = self.catalog[f"Paley I-{n}"]["matrix"]
            bound = native.I64_MAX // n
            inputs = [[s*x for x in row] for s in (bound, -bound) for row in matrix]
            expected = [s*n*(i == j) for s in (bound, -bound)
                        for i in range(n) for j in range(n)]
            for isa in self.isas:
                _, count, buf, _ = native.transform_args(inputs)
                self.assertEqual(self.lib.cd_paley(isa, n, count, buf, buf), 1)
                self.assertEqual(list(buf), expected)

    def rejected(self, *args):
        for isa in self.isas:
            self.assertEqual(self.lib.cd_verify(isa, *args), 0)

    def test_sign_forgeries(self):
        _, args = native.matrix_args(self.catalog["Paley II-36"])
        matrix = args[-2]
        for value in (-matrix[0], 0, matrix[0] + 2**32):
            matrix[0] = value
            self.rejected(*args)
        for name in ("symmetric-10", "skew-12"):
            _, args = native.matrix_args(self.catalog[name])
            self.rejected(3 - args[0], *args[1:])
            matrix = args[-2]
            matrix[1] *= -1
            self.rejected(*args)
            matrix[args[1]] *= -1  # Restore symmetry while breaking the Gram.
            self.rejected(*args)
            matrix[1] = -2**63
            self.rejected(*args)

    def test_regular_non_srg(self):
        # A 10-cycle with opposite vertices joined is cubic, as is Petersen.
        matrix = [[int((i-j) % 10 in (1, 5, 9)) for j in range(10)] for i in range(10)]
        record = dict(self.catalog["petersen"], matrix=matrix)
        self.rejected(*native.matrix_args(record)[1])
        _, args = native.matrix_args(self.catalog["petersen"])
        self.rejected(*args[:5], 2, *args[6:])
        args[-2][0] = 1
        self.rejected(*args)

    def test_incidence_counts_and_gram(self):
        rows, args = native.matrix_args(self.catalog["AG(2,3)"])
        for i in (3, 4, 5):
            self.rejected(*args[:i], args[i] + 1, *args[i + 1:])
        # Exchange two entries in each of two rows. All margins survive.
        a = rows[0].index(1)
        i = next(i for i, row in enumerate(rows) if not row[a])
        b = next(j for j, x in enumerate(rows[i]) if x and not rows[0][j])
        for point in (0, i):
            for block in (a, b):
                args[-2][point * args[2] + block] ^= 1
        self.rejected(*args)


if __name__ == "__main__":
    unittest.main()
