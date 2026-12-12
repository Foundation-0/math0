"""Independent identities and negative controls for the field witnesses."""

import sys
import unittest
from fractions import Fraction
from itertools import combinations, permutations
from math import prod
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from matroid import obstructions as obs
from matroid.core import CertificateError, linear_rank


class FieldTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.records = {r["name"]: r for r in obs.obstruction_records()}

    def test_projective_line_counts(self):
        for entry in self.records["U24"]["searches"]:
            p = entry["p"]
            # Assign four distinct projective points, then scale each.
            points = p + 1
            expected = prod(points - k for k in range(4)) * (p - 1)**4
            self.assertEqual(entry["representations"], expected)
            self.assertEqual(entry["tested"], p**8)
        self.assertEqual([s["p"] for s in self.records["U24"]["searches"]], [2, 3])

    def test_fano_lines(self):
        lines = self.records["F7"]["lines"]
        pairs = [pair for line in lines for pair in combinations(line, 2)]
        self.assertCountEqual(pairs, combinations(range(7), 2))
        for i, j, k in lines:
            for row in zip(*obs.FANO_COLUMNS):
                self.assertEqual(row[i] ^ row[j] ^ row[k], 0)

    def test_fano_characteristic(self):
        witness = self.records["F7"]
        mask = sum(1 << i for i in witness["forced_line"])
        self.assertEqual(witness["determinants"], {"F2": 0, "F3": 1, "F5": 3, "Q": -2})
        for p in (0, 2, 3, 5, 7):
            self.assertEqual(linear_rank(obs.FANO_COLUMNS, p, mask), 2 if p == 2 else 3)

    def test_dual_basis_complements(self):
        # In characteristic two every determinant sign is +1.
        dual = self.records["F7-dual"]["columns_F2"]
        lines = self.records["F7"]["lines"]
        for chosen in combinations(range(7), 4):
            permanent = sum(prod(dual[i][j] for i, j in zip(chosen, p))
                            for p in permutations(range(4)))
            complement = sorted(set(range(7)) - set(chosen))
            self.assertEqual(permanent % 2, complement not in lines)

    def test_pappus_incidence(self):
        record = self.records["Non-Pappus"]
        lines = {tuple(line) for line in record["lines"]}
        pairs = [pair for line in lines for pair in combinations(line, 2)]
        self.assertEqual(len(pairs), len(set(pairs)))
        self.assertFalse(lines.intersection(combinations(record["frame"], 3)))
        self.assertGreater(len(set(record["axis"])), max(record["degree_bounds"]))
        # A specialization with exactly the eight prescribed incidences
        # plus the ninth. Check via rational elimination, without cross products.
        points = obs._pappus_points(2, 3)
        collinear = {t for t in combinations(range(9), 3)
                     if linear_rank(points, 0, sum(1 << i for i in t)) == 2}
        self.assertEqual(collinear - lines, {(6, 7, 8)})
        self.assertEqual(len(collinear), 9)
        self.assertEqual(record["forced_basis_on_line"], [6, 7, 8])

    def test_binary32_rounding_distance(self):
        witness = self.records["binary32"]
        (a, c), (b, d) = witness["columns"]
        exact_product = Fraction(c*b, a)
        self.assertEqual(d, 2**13)
        # Below 2^13 the spacing is 2^(12-23). Rounding crosses the
        # remaining gap to d, so separate multiply and subtract lose a pivot.
        self.assertLess(0, d - exact_product)
        self.assertLess(d - exact_product, Fraction(1, 2**12))
        self.assertEqual(d - exact_product, Fraction(witness["exact_second_pivot"]))
        self.assertEqual((witness["rational_rank"], witness["binary32_rank"]), (2, 1))

    def test_false_witnesses_rejected(self):
        invalid = {
            "U24_COLUMNS": obs.U24_COLUMNS[:3] + (obs.U24_COLUMNS[0],),
            "FANO_COLUMNS": obs.FANO_COLUMNS[:6] + ((0, 0, 0),),
            "FANO_DUAL_COLUMNS": obs.FANO_DUAL_COLUMNS[:6] + ((1, 0, 0, 1),),
            "NON_PAPPUS_LINES": obs.NON_PAPPUS_LINES[:-1] + ((6, 7, 8),),
            "_binary32": float,
        }
        for key, value in invalid.items():
            with self.subTest(key=key), patch.object(obs, key, value):
                with self.assertRaises(CertificateError):
                    obs.obstruction_records()


if __name__ == "__main__":
    unittest.main()
