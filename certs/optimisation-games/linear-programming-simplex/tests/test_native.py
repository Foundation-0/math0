"""Compare every available native backend with independent integer arithmetic."""

from fractions import Fraction
from math import lcm
from pathlib import Path
from random import Random
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "src"), str(ROOT / "tests")]
from examples import records
from native import array, backends, library


OK, INVALID, UNSUPPORTED, OVERFLOW, INEXACT, MISMATCH = range(6)
MAX = 2**63 - 1
MIN = -(2**63)
WIDTHS = (1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 257)


def inner(u, v):
    return sum(i * j for i, j in zip(u, v, strict=True))


class Native(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lib = library()
        cls.isas = backends(cls.lib)

    def test_dispatch(self):
        self.assertEqual(self.isas[:2], [0, 1])
        for isa in set(range(-1, 6)) - set(self.isas):
            buf = array([1])
            self.assertEqual(self.lib.lp_dot(isa, 1, buf, buf, array([0])), UNSUPPORTED)

    def compare(self, a, b, c, x, y, scale):
        m, n = len(b), len(c)
        p = [t * scale - inner(row, x) for row, t in zip(a, b, strict=True)]
        q = [inner(col, y) - v * scale for col, v in zip(zip(*a), c, strict=True)]
        left, right = inner(y, p), inner(x, q)
        self.assertEqual(left + right, scale * (inner(y, b) - inner(x, c)))
        valid = min(p + q + x + y) >= 0 and left == right == 0
        buffers = [array(t for row in a for t in row), *map(array, (b, c, x, y))]
        for isa in self.isas:
            rp, rq = array([0] * m), array([0] * n)
            args = (isa, m, n, scale, *buffers, rp, rq)
            self.assertEqual(self.lib.lp_residuals(*args), OK)
            self.assertEqual((list(rp), list(rq)), (p, q))
            for u, v, expected in ((y, rp, left), (x, rq, right)):
                result = array([0])
                self.assertEqual(self.lib.lp_dot(isa, len(u), array(u), v, result), OK)
                self.assertEqual(result[0], expected)
            self.assertEqual(self.lib.lp_verify_optimal(*args), OK if valid else MISMATCH)
        return valid

    def test_signed_residual_grid(self):
        rng = Random(271828)
        for m in (1, 3, 4, 7, 8, 9, 17, 32, 67):
            for n in WIDTHS:
                with self.subTest(m=m, n=n):
                    def values(size):
                        return [rng.randrange(-512, 513) for _ in range(size)]

                    self.compare([values(n) for _ in range(m)], values(m), values(n),
                                 values(n), values(m), 1 << ((m + n) % 14))

    def test_rational_optima(self):
        for r in records():
            if r["kind"] != "optimal" or not r["b"]:
                continue
            data = r["A"] + [r[k] for k in ("b", "c", "x", "y")]
            s = lcm(*(Fraction(v).denominator for row in data for v in row))
            units = [[int(s * Fraction(v)) for v in row] for row in data]
            self.assertTrue(self.compare(units[:-4], *units[-4:], s), r["name"])

    def test_scaled_rays(self):
        # Distinguish nonrepresentable inputs from overflow during certification.
        totals = {OK: 0, OVERFLOW: 0, "wide": 0}
        for r in records():
            m, n = len(r["b"]), len(r["c"])
            if r["kind"] == "optimal" or not m or not n:
                continue
            farkas = r["kind"] == "infeasible"
            keys = ("b", "y") if farkas else ("b", "c", "x0", "d")
            data = r["A"] + [r[k] for k in keys]
            s = lcm(*(Fraction(v).denominator for row in data for v in row))
            units = [[int(s * Fraction(v)) for v in row] for row in data]
            try:
                a = array(t for row in units[:m] for t in row)
                inputs = [array(row) for row in units[m:]]
            except OverflowError:
                totals["wide"] += 1
                continue
            if farkas:
                func = self.lib.lp_verify_farkas
                bound, y = units[m:]
                products = [b * t for b, t in zip(bound, y, strict=True)]
                expected = [[inner(col, y) for col in zip(*units[:m])]]
            else:
                func = self.lib.lp_verify_unbounded
                b, c, x0, d = units[m:]
                products = [v * t for v, t in zip(c, d, strict=True)]
                expected = [[s * t - inner(row, x0) for row, t in zip(units[:m], b, strict=True)],
                            [inner(row, d) for row in units[:m]]]
            code = OVERFLOW if any(v < MIN or v > MAX for v in products) else OK
            totals[code] += 1
            for isa in self.isas:
                outs = [array([0] * len(v)) for v in expected]
                self.assertEqual(func(isa, m, n, s, a, *inputs, *outs), code, r["name"])
                if code == OK:
                    self.assertEqual(list(map(list, outs)), expected)
        self.assertEqual(totals, {OK: 12, OVERFLOW: 8, "wide": 6})

    def test_ray_boundaries(self):
        for n in WIDTHS:
            s = 16
            a = array([s] * n + [-s] * n)
            y = array([s, s])
            b = array([-1, 0])
            q = array([0] * n)
            for isa in self.isas:
                for weight, rhs, result in ((y, b, OK), (array([s, -s]), b, MISMATCH),
                                            (y, array([-1, 1]), MISMATCH)):
                    self.assertEqual(self.lib.lp_verify_farkas(isa, 2, n, s, a, rhs, weight, q),
                                     result)
                a[-1] -= 1
                self.assertEqual(self.lib.lp_verify_farkas(isa, 2, n, s, a, b, y, q), MISMATCH)
                a[-1] += 1
                mat = array([-s] * n + [0] * n)
                p, ad = array([0, 0]), array([0, 0])
                unit = array([0] * (n - 1) + [s])
                cost = array([1] * n)
                args = (isa, 2, n, s, mat, b, cost, unit, unit, p, ad)
                self.assertEqual(self.lib.lp_verify_unbounded(*args), OK)
                self.assertEqual(list(ad), [-s * s, 0])
                self.assertEqual(list(p), [s * s - s, 0])
                mat[-1] = 1
                # Keep the start feasible. Only the direction violates this row.
                b[1] = 1
                self.assertEqual(self.lib.lp_verify_unbounded(*args), MISMATCH)
                mat[-1] = b[1] = 0
                cost[-1] = 0
                self.assertEqual(self.lib.lp_verify_unbounded(*args), MISMATCH)

    def test_nonnegative_witnesses(self):
        for n in WIDTHS:
            a = [[int(i == j) for j in range(n)] for i in range(n)]
            x, y = [3] * n, [2] * n
            self.assertTrue(self.compare(a, x, y, x, y, 1))
            for delta in (-1, 1):
                # Only the last row or column fails, including vector tails.
                self.assertFalse(self.compare(a, x[:-1] + [3 + delta], y, x, y, 1))
                self.assertFalse(self.compare(a, x, y[:-1] + [2 + delta], x, y, 1))
        for x, y in (([-1], [0]), ([0], [-1])):
            self.assertFalse(self.compare([[0]], [0], [0], x, y, 1))

    def test_pivots(self):
        rng = Random(314159)
        for n in WIDTHS:
            for prev in (1, -1, 3, -17, 64):
                k = rng.randrange(n)
                row = [prev * rng.randrange(-100000, 100001) for _ in range(n)]
                pivot = [rng.randrange(-100000, 100001) for _ in range(n)]
                pivot[k] = pivot[k] or 1
                answer = [Fraction(pivot[k] * r - row[k] * p, prev)
                          for r, p in zip(row, pivot, strict=True)]
                for isa in self.isas:
                    out = array([0] * n)
                    args = (isa, n, k, prev, array(row), array(pivot), out)
                    self.assertEqual(self.lib.lp_pivot(*args), OK)
                    self.assertEqual(list(out), answer)
                    self.assertEqual(self.lib.lp_verify_pivot(*args), OK)
                    out[-1] ^= 1
                    self.assertEqual(self.lib.lp_verify_pivot(*args), MISMATCH)

    def test_full_width(self):
        for large in (MIN, -(2**33), 2**31, 2**45, MAX):
            for index in (6, 8):
                row = [0] * 9
                row[index] = large
                self.compare([row], [large], [0] * 9, [1] * 9, [0], 1)
                self.compare([row], [0], row, [0] * 9, [1], 1)
                for isa in self.isas:
                    out = array([0] * 9)
                    pivot = array([1] + [0] * 8)
                    self.assertEqual(self.lib.lp_pivot(isa, 9, 0, 1, array(row), pivot, out), OK)
                    self.assertEqual(list(out), row)

    def test_overflow_contract(self):
        for isa in self.isas:
            out = array([0] * 4)
            for u, v in (([MIN], [-1]), ([2**32], [2**32]), ([MAX, 1, -1], [1] * 3),
                         ([MIN, -1, 1], [1] * 3)):
                self.assertEqual(self.lib.lp_dot(isa, len(u), array(u), array(v), out), OVERFLOW)
            for s, a, b, c, x, y in (
                (2, 0, MAX, 0, 0, 0), (2, 0, 0, MIN, 0, 0),
                (1, -1, MAX, 0, 1, 0), (1, 1, 0, MIN, 0, 1),
                (1, MIN, 0, 0, -1, 0), (1, MAX, 0, 0, 0, 2),
            ):
                args = [array([v]) for v in (a, b, c, x, y)]
                self.assertEqual(self.lib.lp_residuals(isa, 1, 1, s, *args, out, array([0])),
                                 OVERFLOW)
            for r, p, prev, code in (
                ([0, MIN], [1, 0], -1, OVERFLOW), ([0, MAX], [2, 0], 2, OVERFLOW),
                ([1, MAX], [1, -1], 1, OVERFLOW), ([0, 1], [1, 0], 2, INEXACT),
                ([0, 1], [0, 1], 1, INVALID), ([0, 1], [1, 0], 0, INVALID),
            ):
                for func in (self.lib.lp_pivot, self.lib.lp_verify_pivot):
                    self.assertEqual(func(isa, 2, 0, prev, array(r), array(p), out), code)


if __name__ == "__main__":
    unittest.main()
