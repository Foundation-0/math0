#!/usr/bin/env python3
"""Unit tests for the GeodesicInterp exact-rational cross-oracle (zero floats, zero bare asserts)."""
from __future__ import annotations

from fractions import Fraction
import importlib.util
from pathlib import Path
import unittest


def _load_oracle():
    path = Path(__file__).resolve().parent / "verify_geodesic_interp.py"
    spec = importlib.util.spec_from_file_location("verify_geodesic_interp", path)
    if spec is None or spec.loader is None:
        raise RuntimeError("Failed to load verify_geodesic_interp.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


vgi = _load_oracle()


class TestGeodesicInterpOracle(unittest.TestCase):
    def test_full_oracle_payload(self) -> None:
        res = vgi.run_all()
        self.assertTrue(res["passed"])
        self.assertEqual(res["parallel_transport"]["pt_vector"], ["-4/13", "3/13", "12/13"])
        self.assertEqual(res["parallel_transport"]["flat_radial_leak"], "4/13")
        self.assertEqual(res["parallel_transport"]["flat_tangent_energy"], "153/169")
        self.assertEqual(res["parallel_transport"]["so3_defect"], "0/1")
        self.assertEqual(res["parallel_transport"]["gl3_lax_defect"], "53361/15625")
        self.assertEqual(res["fiberwise_domain"]["inhabited_fibers"], 1)
        self.assertEqual(res["fiberwise_domain"]["empty_fibers"], 10)
        self.assertEqual(res["holonomy"]["octant_det"], "1/1")
        self.assertEqual(res["holonomy"]["octant_hol_sq"], "2/1")
        self.assertEqual(res["holonomy"]["rational_triangle_det"], "256/625")
        self.assertEqual(res["holonomy"]["rational_triangle_hol_sq"], "64/185")
        self.assertEqual(res["holonomy"]["coplanar_null_det"], "0/1")
        self.assertEqual(res["holonomy"]["coplanar_null_hol_sq"], "0/1")
        self.assertEqual(res["covariant_accel"]["chord_radial_contam"], "-2/5")
        self.assertEqual(res["covariant_accel"]["flat_d2_sq"], "16/25")
        self.assertEqual(res["covariant_accel"]["covariant_accel_sq"], "0/1")
        self.assertEqual(res["wishart_pullback"]["singular_2x2_det"], "6009/400")
        self.assertEqual(res["wishart_pullback"]["singular_2x2_kappa"], "2003/3")
        self.assertEqual(res["wishart_pullback"]["illcond_kappa_a"], "1001500/1501")
        self.assertEqual(res["wishart_pullback"]["contrast_a_3_20"], "999999/1003001")
        self.assertEqual(res["wishart_pullback"]["contrast_a_1e4"], "999999/201000001")

    def test_universal_pt_tangency_and_norm_grid(self) -> None:
        triples = [
            (3, 4, 5),
            (5, 12, 13),
            (8, 15, 17),
            (7, 24, 25),
        ]
        for a, b, r in triples:
            u = [Fraction(1), Fraction(0), Fraction(0)]
            v = [Fraction(a, r), Fraction(b, r), Fraction(0)]
            w = [Fraction(0), Fraction(a, r), Fraction(b, r)]
            w_pt = vgi.q_pt_sphere(u, v, w)
            self.assertEqual(vgi.q_dot(w_pt, v), Fraction(0))
            self.assertEqual(vgi.q_norm_sq(w_pt), vgi.q_norm_sq(w))
            self.assertEqual(vgi.q_pt_sphere(v, u, w_pt), w)

    def test_universal_gram_equals_triple_sq(self) -> None:
        samples = [
            ([1, 2, 3], [4, -1, 2], [0, 5, -3]),
            ([3, 4, 0], [0, 3, 4], [5, 0, 0]),
            ([2, -3, 1], [-4, 6, -2], [1, 1, 1]),
        ]
        for ua, va, pa in samples:
            u = [Fraction(x) for x in ua]
            v = [Fraction(x) for x in va]
            p = [Fraction(x) for x in pa]
            tp = vgi.q_dot(u, vgi.q_cross(v, p))
            self.assertEqual(vgi.q_gram3_det(u, v, p), tp * tp)

    def test_universal_wishart_contraction_and_decay(self) -> None:
        for lmax, lmin in [(100, 1), (50, 0), (1000, 3)]:
            for a1, a2 in [(1, 2), (3, 20), (5, 100)]:
                self.assertLess(
                    Fraction(lmax + a2, lmin + a2),
                    Fraction(lmax + a1, lmin + a1),
                )
                self.assertLess(
                    Fraction(lmax - lmin, lmax + lmin + 2 * a2),
                    Fraction(lmax - lmin, lmax + lmin + 2 * a1),
                )


if __name__ == "__main__":
    unittest.main()
