"""Independent checks on block incidence and impossibility witnesses."""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import designs


class DesignTests(unittest.TestCase):
    def setUp(self):
        self.catalog = {r["name"]: r for r in designs.records()}

    def test_counting_by_subsets(self):
        for record in self.catalog.values():
            with self.subTest(name=record["name"]):
                designs.verify(record)
                if record["kind"] != "design":
                    continue
                v, b, r, k, lam = record["parameters"]
                blocks = record["blocks"]
                self.assertLessEqual(v, b)
                self.assertEqual([len(x) for x in blocks], [k] * b)
                for size, count in ((1, r), (2, lam)):
                    observed = Counter(s for x in blocks for s in combinations(x, size))
                    self.assertEqual(observed, dict.fromkeys(combinations(range(v), size), count))

    def test_projective_duality(self):
        for q in (2, 3, 4, 5):
            lines = self.catalog[f"PG(2,{q})"]["blocks"]
            self.assertEqual(len(lines), q * q + q + 1)
            for a, b in combinations(lines, 2):
                self.assertEqual(len(set(a).intersection(b)), 1)

    def test_affine_parallel_axiom(self):
        lines = self.catalog["AG(2,3)"]["blocks"]
        for line in lines:
            for point in set(range(9)).difference(line):
                self.assertEqual(sum(point in x and set(x).isdisjoint(line)
                                     for x in lines), 1)

    def test_quadruple_system(self):
        record = self.catalog["S(3,4,8)"]
        self.assertEqual((record["t"], record["lambda_t"]), (3, 1))
        triples = [s for x in record["blocks"] for s in combinations(x, 3)]
        self.assertEqual(sorted(triples), list(combinations(range(8), 3)))

    def test_block_order(self):
        record = self.catalog["S(3,4,8)"]
        record["blocks"] = [block[::-1] for block in reversed(record["blocks"])]
        designs.check_design(record["parameters"], record["blocks"], 3, 1)
        with self.assertRaisesRegex(ValueError, "construction"):
            designs.verify(record)

    def test_pair_balance_does_not_imply_triple_balance(self):
        # A Pasch trade in the derived Fano plane at 0 preserves all pair counts.
        record = self.catalog["S(3,4,8)"]
        blocks = record["blocks"]
        for block in blocks:
            if 0 in block and 7 not in block:
                swap = {3: 4, 4: 3}
                block[:] = sorted(swap.get(p, p) for p in block)
        blocks.sort()
        designs.check_design(record["parameters"], blocks)
        with self.assertRaisesRegex(ValueError, "triple coverage"):
            designs.verify(record)

    def test_invalid_gram(self):
        record = self.catalog["PG(2,2)"]
        record["blocks"][0] = [0, 1, 2]
        with self.assertRaisesRegex(ValueError, "Gram"):
            designs.verify(record)

    def test_strict_types(self):
        record = self.catalog["AG(2,3)"]
        for change in ({"lambda_t": True}, {"parameters": [9, 12, 4, 3, True]},
                       {"t": 2.0}, {"unused": 0}, {"name": []}):
            with self.assertRaises(ValueError):
                designs.verify(record | change)
        record["blocks"][0][0] = False
        with self.assertRaises(ValueError):
            designs.verify(record)

    def test_fisher_counting_trap(self):
        record = self.catalog["Fisher-16"]
        v, b, r, k, lam = record["parameters"]
        self.assertEqual(b * k, r * v)
        self.assertEqual(r * (k - 1), lam * (v - 1))
        self.assertLess(b, v)
        self.assertEqual(record["gram_determinant"], 589824)
        with self.assertRaisesRegex(ValueError, "Fisher"):
            designs.check_design(record["parameters"], [])
        with self.assertRaises(ValueError):
            designs._fisher(self.catalog["PG(2,2)"]["parameters"])

    def test_brc_local_obstruction(self):
        for n, p in ((6, 3), (14, 7)):
            witness = self.catalog[f"BRC-{n}"]
            self.assertEqual(witness["prime"], p)
            self.assertEqual(n % p, 0)
            self.assertNotEqual(n % (p * p), 0)
            zeros = [(a, b) for a, b in product(range(p), repeat=2)
                     if (a * a + b * b) % p == 0]
            self.assertEqual(zeros, [(0, 0)])
            with self.assertRaises(ValueError):
                designs.verify(witness | {"valuation": True})

    def test_minus_one_must_be_a_nonsquare(self):
        self.assertEqual(designs._residue_witness(7), [0, 1, 2, 4])
        for p in (5, 13, 17):
            with self.assertRaisesRegex(ValueError, "minus one"):
                designs._residue_witness(p)

    def test_brc_applicability_and_parity(self):
        for n in (3, 4, 7, 9, 10, 18):
            with self.assertRaises(ValueError):
                designs._brc(n)
        witness = designs._brc(54)
        self.assertEqual(witness["squarefree_part"], 6)
        self.assertEqual(witness["valuation"], 3)


if __name__ == "__main__":
    unittest.main()
