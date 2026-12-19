"""Compare the C ABI directly with unbounded integers and rational averages."""

import ctypes as ct
import json
import subprocess
import tempfile
import unittest
from fractions import Fraction
from itertools import accumulate, chain
from math import lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ISA = ("auto", "scalar", "AVX2", "AVX-512F")
OK, ARGUMENT, UNSUPPORTED, OVERFLOW, FILTRATION, UNPREDICTABLE, CONDITIONAL = range(7)
LOW, HIGH = -(1 << 63), (1 << 63) - 1
I64, SIZE = ct.c_int64, ct.c_size_t
VECTOR = ct.POINTER(I64)


class Stats(ct.Structure):
    _fields_ = [("sum", I64), ("hits", SIZE)]


def load_library():
    target = ROOT / "build" / "libmartingale.so"
    inputs = [ROOT / "csrc" / f"kernel.{ext}" for ext in ("c", "h")]
    if target.is_file() and target.stat().st_mtime_ns >= max(p.stat().st_mtime_ns for p in inputs):
        lib = ct.CDLL(str(target))
    else:
        with tempfile.TemporaryDirectory() as temp:
            target = Path(temp) / target.name
            subprocess.run(
                ["cc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                 "-fPIC", "-shared", str(ROOT / "csrc" / "kernel.c"), "-o", str(target)],
                check=True,
            )
            lib = ct.CDLL(str(target))
    lib.mc_available.argtypes = [ct.c_int]
    lib.mc_best.argtypes = []
    lib.mc_paths.argtypes = [
        ct.c_int, SIZE, SIZE, I64, I64, VECTOR, VECTOR, VECTOR, ct.POINTER(Stats),
    ]
    lib.mc_drift.argtypes = [ct.c_int, SIZE, SIZE, VECTOR, VECTOR, VECTOR]
    return lib


def matrix(rows):
    return (I64 * sum(map(len, rows)))(*chain.from_iterable(rows))


def path_oracle(n, rows, initial, threshold):
    ends, peaks = [], []
    for i in range(n):
        path = list(accumulate((row[i] for row in rows), initial=initial))
        if min(path) < LOW or max(path) > HIGH:
            return OVERFLOW, None
        ends.append(path[-1])
        peaks.append(max(path))
    total = sum(ends)
    if not LOW <= total <= HIGH:
        return OVERFLOW, None
    hits = sum(x >= threshold for x in peaks)
    return OK, (ends, peaks, total, hits)


def drift_oracle(rows, atoms, drift):
    """Build fibers by label and condition on their uniform law."""
    for t, labels in enumerate(atoms):
        groups = {}
        for i, key in enumerate(labels):
            groups.setdefault(key, []).append(i)
        if sorted(labels) != labels or (t == 0 and len(groups) != 1):
            return FILTRATION
        for members in groups.values():
            if t and len({(atoms[t-1][i], rows[t-1][i]) for i in members}) > 1:
                return FILTRATION
        for members in groups.values():
            if len({drift[t][i] for i in members}) > 1:
                return UNPREDICTABLE
        for members in groups.values():
            mean = Fraction(sum(rows[t][i] for i in members), len(members))
            if mean != drift[t][members[0]]:
                return CONDITIONAL
    return OK


def tree(n, times):
    """Uneven binary splits, centered innovations and signed predictable drift."""
    rows, atoms, drift = [], [], []
    scale = 1 << 34
    for t in range(times):
        children = [(i << (t+1)) // n for i in range(n)]
        sizes = {}
        for child in children:
            sizes[child] = sizes.get(child, 0) + 1
        labels = [child // 2 for child in children]
        offsets = [scale * ((parent + t) % 5 - 2) for parent in labels]
        atoms.append(labels)
        drift.append(offsets)
        rows.append([
            offset + scale * (1 if child % 2 else -1) * sizes.get(child ^ 1, 0)
            for child, offset in zip(children, offsets)
        ])
    return rows, atoms, drift


class NativeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lib = load_library()
        cls.isas = [i for i in range(len(ISA)) if cls.lib.mc_available(i)]

    def check_paths(self, n, rows, initial=0, threshold=0):
        status, expected = path_oracle(n, rows, initial, threshold)
        steps = matrix(rows)
        for isa in self.isas:
            with self.subTest(isa=ISA[isa], n=n, times=len(rows), threshold=threshold):
                ends, peaks, stats = (I64 * n)(), (I64 * n)(), Stats()
                rc = self.lib.mc_paths(isa, n, len(rows), initial, threshold,
                                       steps, ends, peaks, ct.byref(stats))
                self.assertEqual(rc, status)
                if rc == OK:
                    self.assertEqual((list(ends), list(peaks), stats.sum, stats.hits), expected)
        return expected

    def check_drift(self, rows, atoms, drift, status):
        n, times = len(rows[0]), len(rows)
        self.assertEqual(drift_oracle(rows, atoms, drift), status)
        args = tuple(map(matrix, (rows, atoms, drift)))
        for isa in self.isas:
            with self.subTest(isa=ISA[isa], n=n, times=times):
                self.assertEqual(self.lib.mc_drift(isa, n, times, *args), status)

    def test_dispatch_and_arguments(self):
        self.assertIn(0, self.isas)
        self.assertIn(1, self.isas)
        self.assertEqual(self.lib.mc_best(), max(self.isas))
        out, peak, stats = I64(), I64(), Stats()
        for isa in set(range(-1, len(ISA) + 1)) - set(self.isas):
            self.assertEqual(self.lib.mc_drift(isa, 1, 0, None, None, None), UNSUPPORTED)
            self.assertEqual(self.lib.mc_paths(isa, 1, 0, 0, 0, None, ct.byref(out),
                                               ct.byref(peak), ct.byref(stats)), UNSUPPORTED)
        for n, times in ((0, 0), (1, 1), (2, SIZE(-1).value), (SIZE(-1).value, 0)):
            self.assertEqual(self.lib.mc_drift(0, n, times, None, None, None), ARGUMENT)
            self.assertEqual(self.lib.mc_paths(0, n, times, 0, 0, None, ct.byref(out),
                                               ct.byref(peak), ct.byref(stats)), ARGUMENT)
        self.assertEqual(self.lib.mc_paths(0, 1, 0, 0, 0, None, None, None, None), ARGUMENT)
        self.assertEqual(self.lib.mc_drift(0, 1, 0, None, None, None), OK)

    def test_paths_and_drift(self):
        for n in (1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 64, 127, 257, 1024):
            for times in (0, 1, 2, 5, 11, 31):
                rows, atoms, drift = tree(n, times)
                for threshold in (-9, 0, 7 << 34):
                    self.check_paths(n, rows, -9, threshold)
                if times:
                    self.check_drift(rows, atoms, drift, OK)

    def test_published_trees(self):
        data = (ROOT / "data" / "certificates.jsonl").read_text(encoding="utf-8")
        checked = 0
        for record in map(json.loads, data.splitlines()):
            if record["kind"] != "tree":
                continue
            law = list(map(Fraction, record["law"]))
            self.assertTrue(all(p > 0 for p in law))
            n = lcm(*(p.denominator for p in law))
            self.assertLessEqual(n, 16384)
            self.assertEqual(sum(law), 1)
            leaves = [i for i, p in enumerate(law) for _ in range(int(n * p))]
            process = [list(map(Fraction, row)) for row in record["process"]]
            drift = [list(map(Fraction, row)) for row in record["drift"]]
            level = Fraction(record["level"])
            scale = lcm(level.denominator, *(x.denominator for row in process + drift for x in row))

            def increments(table):
                result = []
                for before, after in zip(table, table[1:]):
                    changes = [int(scale * (b - a)) for a, b in zip(before, after)]
                    result.append([changes[i] for i in leaves])
                return result

            rows = increments(process)
            atoms = [[a[i] for i in leaves] for a in record["atoms"][:-1]]
            self.check_drift(rows, atoms, increments(drift), OK)
            _, _, total, hits = self.check_paths(
                n, rows, int(scale * process[0][0]), int(scale * level)
            )
            self.assertEqual(Fraction(total, scale * n), Fraction(record["terminal"]))
            self.assertEqual(Fraction(hits, n), Fraction(record["hit"]))
            checked += 1
        self.assertGreater(checked, 0)

    def test_signed_extremes_and_cancellation(self):
        for n in (1, 4, 8, 9, 17):
            for initial in (HIGH, LOW):
                self.check_paths(n, [[-initial - 1] * n], initial, initial)
                self.check_drift([[initial] * n], [[0] * n], [[initial] * n], OK)
                self.check_drift([[initial] * n], [[0] * n], [[-initial - 1] * n], CONDITIONAL)
        for threshold in (LOW, -1, 0, HIGH):
            self.check_paths(16, [[HIGH] * 8 + [LOW] * 8], 0, threshold)
        self.check_drift([[HIGH] * 9 + [-HIGH] * 9], [[0] * 18], [[0] * 18], OK)
        self.check_drift([[LOW] * 2 + [0] * 14], [[0] * 16], [[0] * 16], CONDITIONAL)

    def test_prefix_and_total_overflow(self):
        for extreme, step in ((LOW, -1), (HIGH, 1)):
            self.check_paths(17, [[extreme] * 17])
            for i in range(17):
                rows = [[0] * 17 for _ in range(3)]
                rows[0][i], rows[1][i], rows[2][i] = extreme, step, -step
                self.check_paths(17, rows)

    def test_predictability_and_conditional_means(self):
        rows, atoms, drift = tree(33, 4)
        for i in range(33):
            drift[0][i] += 1
            self.check_drift(rows, atoms, drift, UNPREDICTABLE)
            drift[0][i] -= 1
        # A zero global residual can conceal two wrong parent means.
        zeros = [0] * 16
        labels = [0] * 8 + [1] * 8
        self.check_drift([zeros, zeros], [zeros, labels], [zeros, [-1] * 8 + [1] * 8],
                         CONDITIONAL)
        self.check_drift([labels], [zeros], [zeros], CONDITIONAL)

    def test_filtration_and_adaptation(self):
        zeros = [0] * 17
        split = [0] * 8 + [1] * 9
        self.check_drift([zeros], [split], [zeros], FILTRATION)
        self.check_drift([zeros] * 2, [zeros, split[::-1]], [zeros] * 2, FILTRATION)
        self.check_drift([zeros] * 3, [zeros, split, zeros], [zeros] * 3, FILTRATION)
        for i in range(16):
            step = zeros.copy()
            step[i], step[i+1] = 1, -1
            self.check_drift([step, zeros], [zeros, zeros], [zeros, zeros], FILTRATION)


if __name__ == "__main__":
    unittest.main()
