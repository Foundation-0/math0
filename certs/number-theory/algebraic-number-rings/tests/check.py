"""Regression, parser, domain-boundary and C interface tests."""

from ctypes import byref, c_int32, c_int64, c_size_t
from io import BytesIO
from math import gcd
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import certificates as cert
from forms import enumerate_forms, reduce_form, transform
from native import Kernel
from pell import binary64, norm

BUNDLE = cert.load()
INDEX = {cert.verify(r): r for r in BUNDLE}
KERNEL = Kernel.built()


class BundleTests(unittest.TestCase):
    def test_reproducible(self):
        self.assertEqual(len(INDEX), 178)
        self.assertEqual(cert.DATA.read_bytes(), cert.generate())

    def test_coverage(self):
        lines = cert.DATA.read_bytes().splitlines(keepends=True)
        for forged in (lines[:-1], lines + lines[-1:], lines[1:],
                       lines[:1] + lines[:1] + lines[2:], lines[::-1]):
            with self.assertRaises(ValueError):
                cert.read_bundle(BytesIO(b"".join(forged)))

    def test_parser(self):
        good = b'{"kind":"bernoulli","n":0,"numerator":1,"denominator":1}'
        self.assertEqual(cert.decode(good), INDEX["bernoulli", 0])
        for token in (b"true", b"false", b"1.0", b"1e0", b"NaN", b"Infinity",
                      b"null", b'"1"', b"[]", b"{}", b"1" + b"0"*100):
            with self.assertRaises(ValueError):
                cert.decode(good.replace(b":1,", b":" + token + b","))
        for line in (good[1:], good + b"{}", b"\xff", b"[]", b"{}", b"",
                     b"["*2000 + b"]"*2000, b" "*cert.MAX_LINE + good,
                     b'{"n":0,' + good[1:], b'{"extra":0,' + good[1:]):
            with self.assertRaises(ValueError):
                cert.decode(line)

    def test_record_schemas(self):
        for kind, index in cert.EXPECTED:
            r = INDEX[kind, index]
            with self.assertRaises(ValueError):
                cert.verify(dict(r, note="extra"))
            with self.assertRaises(ValueError):
                cert.verify(dict(r, kind="unknown"))
            with self.assertRaises(ValueError):
                cert.verify(dict(r, **{"n" if "n" in r else "d": True}))

    def test_native_cross_check(self):
        KERNEL.cross_check(BUNDLE)


class ArithmeticTests(unittest.TestCase):
    def test_heegner(self):
        for d in (-3, -4, -7, -8, -11, -19, -43, -67, -163):
            self.assertEqual(INDEX["class_group", d]["forms"],
                             [[1, d % 2, (d % 2 - d) // 4]])

    def test_class_groups(self):
        orders = {-20: [2], -23: [3], -39: [4], -47: [5], -71: [7],
                  -84: [2, 2], -120: [2, 2], -420: [2, 2, 2]}
        for d, factors in orders.items():
            self.assertEqual(INDEX["class_group", d]["invariants"], factors)
        tables = [r["table"] for r in BUNDLE if r["kind"] == "class_group"]
        self.assertEqual(sum(len(t)**2 for t in tables), 208)

    def test_imprimitive_exclusion(self):
        self.assertEqual(enumerate_forms(-12), [[1, 0, 3]])
        self.assertNotIn([2, 0, 2], enumerate_forms(-16))
        for d in (0, -1, -2, 5, -10, -3.0):
            with self.assertRaises(ValueError):
                enumerate_forms(d)

    def test_boundary_ties(self):
        for f, expected in (([1, -1, 1], [1, 1, 1]), ([2, -1, 2], [2, 1, 2]),
                            ([2, -2, 3], [2, 2, 3]), ([3, -2, 5], [3, -2, 5])):
            reduced, matrix = KERNEL.reduce(f)
            self.assertEqual(reduced, expected)
            self.assertEqual(transform(f, matrix), expected)
            self.assertEqual(reduce_form(f), (reduced, matrix))

    def test_factorization(self):
        r = INDEX["factorization", -20]
        self.assertEqual(r["norms"], [[4, 9], [6, 6]])
        self.assertEqual(KERNEL.batch("norms", 0, [0, 1, 2, 3, 4, 5, 6, 9]),
                         [1, 1, 0, 0, 1, 1, 1, 1])

    def test_hard_units(self):
        expected = {
            61: (11, 1766319049, 226153980, 29718, 3805),
            109: (15, 158070671986249, 15140424455100, 8890182, 851525),
            157: (17, 46698728731849, 3726964292220, 4832118, 385645),
            313: (17, 32188120829134849, 1819380158564160, 126862368, 7170685),
        }
        for d, values in expected.items():
            r = INDEX["pell", d]
            self.assertEqual((len(r["period"]), *r["positive"], *r["negative"]), values)
            for z, key in ((1, "positive"), (-1, "negative")):
                self.assertEqual(KERNEL.residual(d, *r[key]), z)

    def test_nonminimal_unit(self):
        x, y = INDEX["pell", 61]["positive"]
        square = [x*x + 61*y*y, 2*x*y]
        self.assertEqual(norm(61, *square), 1)
        self.assertEqual(KERNEL.residual(61, *square), 1)
        for checker in (cert.verify, KERNEL.solution):
            with self.assertRaises(ValueError):
                checker(dict(INDEX["pell", 61], positive=square))

    def test_negative_obstruction(self):
        for d, m in ((3, 3), (7, 4)):
            self.assertFalse(any((norm(d, x, y) + 1) % m == 0
                                 for x in range(m) for y in range(m)))
            self.assertEqual(INDEX["pell", d]["negative"], [])

    def test_roundoff(self):
        for d in (61, 109, 157, 313):
            r = INDEX["pell", d]
            self.assertEqual(binary64(d, *r["positive"])[0], 0 if d != 313 else -2**57)
            u, v, z = r["binary64"]["false_positive"]
            self.assertEqual(gcd(u, v), 1)
            self.assertNotEqual(abs(z), 1)
            self.assertTrue(binary64(d, u, v)[1])

    def test_first_nonflat(self):
        exceptional = [(n, i, c) for n in range(1, 106)
                       for i, c in enumerate(INDEX["cyclotomic", n]["coefficients"])
                       if abs(c) > 1]
        self.assertEqual(exceptional, [(105, 7, -2), (105, 41, -2)])

    def test_irregular_pairs(self):
        self.assertEqual([(r["n"], *pair) for r in BUNDLE if r["kind"] == "kummer"
                          for pair in r["obstructions"]],
                         [(37, 32, -208360028141), (59, 44, -471750331852559732797)])
        self.assertEqual(INDEX["bernoulli", 32]["numerator"], -7709321041217)

    def test_later_crt_modulus(self):
        rows = [r for r in BUNDLE if r["kind"] == "bernoulli"]
        rows[1] = dict(rows[1], numerator=1 + 6*1000000007)
        with self.assertRaises(ValueError):
            KERNEL.rationals(rows)


class KernelTests(unittest.TestCase):
    def test_isa_and_empty_inputs(self):
        self.assertIn(0, KERNEL.paths)
        for fn in (KERNEL.lib.rings_classes, KERNEL.lib.rings_norms,
                   KERNEL.lib.rings_discs, KERNEL.lib.rings_reductions):
            self.assertEqual(fn(0, None, None, 0), 0)
            self.assertEqual(fn(0, None, None, 1), -1)
            self.assertEqual(fn(99, None, None, 0), -4)

    def test_content_sieve_threshold(self):
        ds = [-3, -12, -16, -972, -1200, -9999, -10000]
        counts = [len(enumerate_forms(d)) for d in ds]
        for n in (255, 256, 257):
            for path in KERNEL.paths:
                self.assertEqual(KERNEL.batch("classes", path, (ds * 37)[:n]),
                                 (counts * 37)[:n])

    def test_small_capacity(self):
        count = c_size_t()
        buffer = (c_int64 * 4)(0, 0, 0, 123)
        self.assertEqual(KERNEL.lib.rings_forms(-420, buffer, 1, byref(count)), -3)
        self.assertEqual((count.value, buffer[3]), (8, 123))

    def test_invalid_domains(self):
        for path in KERNEL.paths:
            for op, inputs in (("classes", [-20]*20 + [-2]), ("classes", [-10003]),
                               ("norms", [10001]), ("norms", [-1]), ("discs", [3]),
                               ("reductions", [1, 2, 1]*20), ("classes", [2**32 - 3])):
                with self.assertRaises(ValueError):
                    KERNEL.batch(op, path, inputs)
        for f in ([0, 1, 1], [-1, 0, -1], [1, 2, 1], [1, -3, 1]):
            for reduce in (KERNEL.reduce, reduce_form):
                with self.assertRaises(ValueError):
                    reduce(f)

    def test_large_discriminant_cancellation(self):
        a = 1 << 61
        f = [a, 2*a - 1, a]
        self.assertEqual(KERNEL.disc(f), 1 - 4*a)
        self.assertEqual(KERNEL.reduce(f), reduce_form(f))
        self.assertEqual(KERNEL.disc([1, 0, a]), -(1 << 63))
        for f in ([1, 0, a + 1], [-2**63, 0, -2**63], [1, 2**63, 1]):
            with self.assertRaises(ValueError):
                KERNEL.disc(f)

    def test_pell_overflow(self):
        big = (1 << 63) - 1
        for bad in ((big, big, big), (1, big, 0), (1, -1, 1), (0, 0, 0)):
            with self.assertRaises(ValueError):
                KERNEL.residual(*bad)
        self.assertEqual(KERNEL.residual(1, big, big), 0)

    def test_vector_limits_and_tails(self):
        a = 2**30
        forms = [[a, 2*a - 1, a], [1, -2, 2], [2, -3, 2], [4, 0, 1]]
        for n in range(1, 34):
            triples = (forms * 9)[:n]
            flat = [v for f in triples for v in f]
            reductions = [v for f in triples for part in reduce_form(f) for v in part]
            for path in KERNEL.paths:
                self.assertEqual(KERNEL.batch("reductions", path, flat), reductions)
                self.assertEqual(KERNEL.batch("discs", path, flat),
                                 [b*b - 4*x*c for x, b, c in triples])
                self.assertEqual(KERNEL.batch("classes", path, [-420]*n), [8]*n)
                self.assertEqual(KERNEL.batch("norms", path, [2]*n), [0]*n)
        for path in KERNEL.paths:
            with self.assertRaises(ValueError):
                KERNEL.batch("discs", path, [-2**31, 0, -2**31]*16)

    def test_native_decimal_parser(self):
        for bad in (None, b"", b"--1", b"01", b"-0", b"2x", b"1"*45):
            self.assertEqual(KERNEL.lib.kummer_residue(bad, 37), -1)
        for p in (1, 2, 4, 49, 61):
            self.assertEqual(KERNEL.lib.kummer_residue(b"1", p), -1)

    def test_null_native_buffers(self):
        lib = KERNEL.lib
        self.assertEqual(lib.check_product(*([None]*7)), -1)
        self.assertEqual(lib.check_pell(2, None, 1, None, 2, None, None), -1)
        self.assertEqual(lib.check_bernoulli(None, None), -1)
        self.assertEqual(lib.check_cyclotomic(105, None, 49), -1)
        self.assertEqual(lib.check_cyclotomic(1, (c_int32*1)(1), 1), -1)


if __name__ == "__main__":
    unittest.main()
