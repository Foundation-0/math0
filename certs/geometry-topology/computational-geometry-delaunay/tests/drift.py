"""Check floating failures against integer simulation of nearest-even rounding."""

from itertools import permutations
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from delaunay_cert import drift, lawson, mesh


def quantizer(bits):
    # All operations on these inputs have integer results before rounding.
    # Discard low bits beyond the significand, keeping even on a midpoint.
    def nearest(x):
        spacing = 1 << max(0, abs(x).bit_length() - bits)
        quotient, remainder = divmod(x, spacing)
        if 2 * remainder > spacing or (2 * remainder == spacing and quotient % 2):
            quotient += 1
        return quotient * spacing
    return nearest


class DriftTests(unittest.TestCase):
    def setUp(self):
        self.cases = {r["name"]: r for r in drift.records()}

    def test_round_trip(self):
        self.assertEqual(len(self.cases), 4)
        for record in self.cases.values():
            drift.verify(json.loads(json.dumps(record)))

    def test_nearest_even(self):
        # All 6 orders on the triangle and all 24 on the quadrilateral.
        for record in self.cases.values():
            fmt = record["name"].split("-")[0]
            m, cast = drift._FORMATS[fmt]
            points = record["points"]
            rounded = quantizer(m.bit_length() - 1)
            func = drift._orient if len(points) == 3 else drift._incircle
            for order in permutations(points):
                native = [tuple(map(cast, p)) for p in order]
                self.assertEqual(func(*native, cast), func(*order, rounded))

    def test_orientation_failure(self):
        for fmt in ("binary32", "binary64"):
            tri = self.cases[fmt + "-orient2d"]
            exact, rounded = tri["exact"], tri["rounded"]
            self.assertGreater(exact["ABC"], 0)
            self.assertLess(rounded["ABC"], 0)
            self.assertEqual(exact["ABC"], -exact["BAC"])
            self.assertLess(rounded["BAC"], 0)
            self.assertEqual(exact["CAB"], exact["ABC"])
            self.assertEqual(rounded["CAB"], 0)
            # Rewinding this triangle using the floating sign inverts it.
            mesh.certify(tri["points"], [(0, 1, 2)])
            with self.assertRaises(ValueError):
                mesh.certify(tri["points"], [(0, 2, 1)])

    def test_circle_failure(self):
        for fmt in ("binary32", "binary64"):
            quad = self.cases[fmt + "-incircle"]
            exact, rounded = quad["exact"], quad["rounded"]
            self.assertLess(exact["ABCD"], 0)
            self.assertEqual(exact["ABCD"], -exact["BCDA"])
            self.assertEqual(exact["BCDA"], exact["DABC"])
            self.assertGreater(rounded["ABCD"], 0)
            self.assertGreater(rounded["BCDA"], 0)
            self.assertEqual(rounded["DABC"], 0)

    def test_cycle_from_both_diagonals(self):
        for fmt in ("binary32", "binary64"):
            quad = self.cases[fmt + "-incircle"]
            self.assertEqual(quad["exact_walk"], ["AC"])
            self.assertEqual(quad["rounded_walk"], ["AC", "BD", "AC"])
            self.assertEqual(drift._walk(quad["exact"], "BD"), ["BD", "AC"])
            self.assertEqual(drift._walk(quad["rounded"], "BD"), ["BD", "AC", "BD"])
            # Certify the same quadrilateral through the full mesh verifier.
            bd = [(1, 2, 3), (3, 0, 1)]
            ac = [(2, 3, 0), (0, 1, 2)]
            step = {"remove": [1, 3], "insert": [0, 2],
                    "before": quad["exact"]["BCDA"], "after": quad["exact"]["ABCD"]}
            with self.assertRaises(ValueError):
                mesh.certify(quad["points"], bd)
            proof = lawson.replay(quad["points"], bd, [step], ac)
            self.assertEqual(proof["local_ties"], 0)

    def test_reject_forged_witnesses(self):
        tri = self.cases["binary64-orient2d"]
        for bad in (None, {}, dict(tri, name="binary16-orient2d"), dict(tri, extra=1),
                    dict(tri, exact=dict(tri["exact"], ABC=True)),
                    dict(tri, rounded=dict(tri["rounded"], CAB=0.0)),
                    dict(tri, points=list(reversed(tri["points"])))):
            with self.assertRaises(ValueError):
                drift.verify(bad)
        quad = self.cases["binary32-incircle"]
        with self.assertRaises(ValueError):
            drift.verify(dict(quad, rounded_walk=["AC"]))


if __name__ == "__main__":
    unittest.main()
