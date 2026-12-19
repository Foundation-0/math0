"""Exact product, progression, obstruction and constructive bijection checks."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import partitions as part


def odd_partitions(n, minimum=1):
    if n == 0:
        yield []
    for k in range(minimum, n + 1, 2):
        for rest in odd_partitions(n - k, k):
            yield [k, *rest]


class PartitionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = {(family, n): row for family, n, row in part.records()}

    def test_product_and_anchors(self):
        anchors = {0: 1, 1: 1, 5: 7, 10: 42, 50: 204226, 100: 190569292,
                   200: 3972999029388, 1000: 24061467864032622473692149727991}
        for n, p in anchors.items():
            self.assertEqual(self.rows["euler", n]["p"], p)
        product = [self.rows["euler", n]["product"] for n in range(1001)]
        self.assertEqual(product, [1] + [0] * 1000)

    def test_boundary_pentagons(self):
        for n in range(80):
            self.assertEqual(part.pentagonal(n), part.euler_product(n))
        self.assertEqual(part.pentagonal(1000)[-6:], [0, 0, 0, 0, 0, 0])
        for fn in (part.pentagonal, part.partitions, part.euler_product,
                   part.jacobi_product, part.odd_distinct):
            for bad in (-1, 1.5, True):
                with self.assertRaises(ValueError):
                    fn(bad)

    def test_truncated_multiply(self):
        with self.assertRaises(ValueError):
            part.multiply([1], [1], -1)
        self.assertEqual(part.multiply([], [1], 1), [0, 0])
        self.assertEqual(part.multiply([1, -1], [1, 1, 1], 2), [1, 0, 0])
        self.assertEqual(part.multiply([1, -1], [1, 1, 1], 4), [1, 0, 0, -1, 0])

    def test_all_quotients(self):
        for mod, r, count in ((5, 4, 200), (7, 5, 143), (11, 6, 91)):
            for n in range(count):
                row = self.rows[f"ramanujan_{mod}", n]
                index = mod * n + r
                self.assertEqual(row["index"], index)
                self.assertEqual(row["p"], self.rows["euler", index]["p"])
                self.assertEqual(mod * row["quotient"], row["p"])

    def test_obstructions(self):
        for mod, omitted in ((5, 4), (7, 5), (11, 6), (13, None)):
            for r in range(mod):
                key = (f"obstruction_{mod}", r)
                if omitted == r:
                    self.assertNotIn(key, self.rows)
                    continue
                row = self.rows[key]
                index = row["index"]
                self.assertEqual(index % mod, r)
                self.assertEqual(self.rows["euler", index]["p"], row["p"])
                self.assertEqual(row["remainder"], row["p"] % mod)
                self.assertGreater(row["remainder"], 0)
        self.assertEqual(self.rows["obstruction_11", 8]["index"], 19)

    def test_false_partition_table(self):
        invalid = part.partitions(1000)
        invalid[996] += 1
        with self.assertRaisesRegex(ArithmeticError, "remainder at 996"):
            list(part.progression_records(invalid))
        with self.assertRaisesRegex(ArithmeticError, "reciprocal at 996"):
            list(part.euler_records(invalid, part.euler_product(1000)))

    def test_glaisher_map(self):
        for n in range(31):
            images = set()
            for odd in odd_partitions(n):
                image = part.to_distinct(odd)
                self.assertEqual(sum(image), n)
                self.assertEqual(len(image), len(set(image)))
                self.assertEqual(part.to_odd(image), odd)
                images.add(tuple(image))
            self.assertEqual(len(images), self.rows["glaisher", n]["distinct"])
        for bad in ([0], [-1], [1, 1.0], [1, True], [2]):
            with self.assertRaises(ValueError):
                part.to_distinct(bad)
        for bad in ([1, 1], [False], [-1], [3.0]):
            with self.assertRaises(ValueError):
                part.to_odd(bad)

    def test_jacobi_support(self):
        for n in range(301):
            powers = [m for m in range(-17, 18) if m*m == n]
            row = self.rows["jacobi", n]
            self.assertEqual(row["powers"], powers)
            self.assertEqual(row["coefficients"], [1] * len(powers))
        self.assertEqual(self.rows["triangular", 300]["cube"], 49)


if __name__ == "__main__":
    unittest.main()
