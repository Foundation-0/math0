"""Run as a script for isolated unittest discovery with results on stdout."""

import importlib.util
from pathlib import Path
import sys
import unittest


HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("watson_certificate", HERE / "verify_sum_or_gap_tighten.py")
cert = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(cert)


class WatsonTests(unittest.TestCase):
    def test_tensor_partition(self):
        self.assertEqual(cert.partition(cert.RECTS), {
            "area": 225, "ones": 225, "overlaps": 0, "p": 63, "pq": 148,
            "q": 85, "rectangles": 24, "zeros": 400,
        })

    def test_exhaustive_rank(self):
        result = cert.watson_rank(tuple(cert.rectangle_masks(cert.B)))
        self.assertEqual((result["rank"], result["candidates"]), (5, 81))

    def test_exact_cover_boundary_cases(self):
        for matrix, rank in [(((1, 0), (0, 1)), 2), (((1, 1), (1, 1)), 1),
                             (((1, 1), (1, 0)), 2), (((0, 0), (0, 0)), 0)]:
            with self.subTest(matrix=matrix):
                library = tuple(cert.rectangle_masks(matrix))
                target = cert.matrix_mask(matrix)
                self.assertIsNotNone(cert.exact_cover(target, library, rank))
                if rank:
                    self.assertIsNone(cert.exact_cover(target, library, rank-1))

    def test_crossover(self):
        self.assertEqual([q for q in range(148, 158) if cert.prime_power(q)], [149, 151, 157])
        self.assertTrue(cert.prime_power(128))
        self.assertFalse(cert.prime_power(1))
        self.assertEqual([25*(q+1) - (24*(q+1)+148) for q in (146, 147, 148)], [-1, 0, 1])

    def test_dag_all_paths(self):
        for p, entries, wires in [(2, 30625, 1540), (3, 105625, 3172)]:
            with self.subTest(p=p):
                result = cert.audit_dag(p, cert.dag(p))
                self.assertEqual((result["checked_entries"], result["wires"]), (entries, wires))

    def test_projective_plane_charts(self):
        for p in (2, 3, 5, 7):
            with self.subTest(p=p):
                result = cert.audit_plane(p)
                self.assertEqual(result["k22_check"], "all_pairs")
                self.assertEqual(result["weight"], p**3 + 2*p**2 + 2*p + 1)

    def test_bounds_from_incidence_and_partition(self):
        part = cert.partition(cert.RECTS)
        for p, gap in ((149, 44702), (157, 248070)):
            with self.subTest(p=p):
                plane = cert.audit_plane(p)
                result = cert.bounds(plane, part, 5, cert.CLAIMS[p])
                self.assertEqual(result["gap"], gap)
                self.assertEqual(result["equal_gap"], result["equal_lower"] - result["equal_upper"])
                self.assertEqual(result["equal_gap"], gap*plane["size"])

    def test_planted_faults(self):
        plane = {"order": 149, "size": 22351, "weight": 3352650}
        errors = cert.controls(cert.partition(cert.RECTS), 5, plane)
        self.assertEqual(len(set(errors)), 12)
        self.assertIn("BOUND_EQUAL", errors)
        self.assertIn("DAG_PATH", errors)

    def test_fail_closed_controls(self):
        with self.assertRaises(cert.CertificateError) as accepted:
            cert.expect_fault("RECT_AREA", cert.partition, cert.RECTS)
        self.assertEqual(accepted.exception.code, "CONTROL_ACCEPTED")
        with self.assertRaises(cert.CertificateError) as wrong:
            cert.expect_fault("RECT_AREA", cert.partition, cert.RECTS[:-1])
        self.assertEqual(wrong.exception.code, "CONTROL_WRONG_ERROR")


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.discover(str(HERE), pattern=Path(__file__).name)
    outcome = unittest.TextTestRunner(stream=sys.stdout, verbosity=2).run(suite)
    sys.exit(0 if outcome.wasSuccessful() else 1)
