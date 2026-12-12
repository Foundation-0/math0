"""Bitwise native checks against arbitrary precision arithmetic, plus timings."""

import ctypes as ct
import json
import math
import random
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path
from statistics import median
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import semiring

NAMES = ("scalar", "AVX2", "AVX-512F", "auto")
WIDTHS = {32: ct.c_int32, 64: ct.c_int64}


def library():
    path = ROOT / "build" / "libtropical.so"
    if not path.is_file():
        subprocess.run(["make", "-s", "build/libtropical.so"], cwd=ROOT, check=True)
    lib = ct.CDLL(str(path))
    lib.trop_supported.argtypes = [ct.c_int]
    for bits, elem in WIDTHS.items():
        ptr = ct.POINTER(elem)
        common = [ct.c_int, ct.c_int, ct.c_size_t]
        gemm = getattr(lib, f"trop_gemm{bits}")
        gemm.argtypes = common + [ct.c_size_t, ct.c_size_t, ptr, ptr, ptr]
        star = getattr(lib, f"trop_star{bits}")
        star.argtypes = common + [ptr, ptr]
    return lib


def limits(bits, high):
    mid = 1 << (bits - 1)
    return (-mid + 1, mid - 1, -mid) if high else (-mid, mid - 2, mid - 1)


def saturating_oracle(bits, high, m, n, k, a, b=None):
    """Flat input and output. b=None selects out-of-place Floyd recurrence."""
    lo, hi, inf = limits(bits, high)
    best = max if high else min

    def term(x, y):
        if x == inf or y == inf:
            return inf
        return max(lo, min(hi, x + y))

    if b is not None:
        return [best(term(x, y) for x, y in zip(a[i*k:(i+1)*k], b[j::n]))
                for i in range(m) for j in range(n)]
    d = [best(0, x) if p % (n+1) == 0 else x for p, x in enumerate(a)]
    for h in range(n):
        d = [best(d[i*n+j], term(d[i*n+h], d[h*n+j])) for i in range(n) for j in range(n)]
    return d


def array(bits, a):
    return (WIDTHS[bits] * len(a))(*a)


def inputs(rng, bits, high, n, extreme):
    lo, hi, inf = limits(bits, high)
    if extreme:
        # Acyclic, so even a saturated relaxation cannot create a cycle.
        return [rng.choice((lo, lo+1, -5, 0, 4, hi-1, hi, inf)) if i < j else inf
                for i in range(n) for j in range(n)]
    potential = [rng.randrange(-90, 91) for _ in range(n)]
    return [inf if rng.randrange(6) == 0 else
            potential[j] - potential[i] + (-1 if high else 1) * rng.randrange(51)
            for i in range(n) for j in range(n)]


class NativeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lib = library()
        cls.paths = [x for x in range(4) if cls.lib.trop_supported(x)]
        cls.count = {"gemm": 0, "star": 0}
        cls.words = 0
        cls.differing_bits = 0

    @classmethod
    def tearDownClass(cls):
        print(f"native paths={','.join(NAMES[x] for x in cls.paths)} "
              f"gemm={cls.count['gemm']} star={cls.count['star']} "
              f"words={cls.words} differing_bits={cls.differing_bits}")

    def check_case(self, bits, high, m, n, k, a, b=None):
        want = saturating_oracle(bits, high, m, n, k, a, b)
        expected = bytes(array(bits, want))
        op = "star" if b is None else "gemm"
        f = getattr(self.lib, f"trop_{op}{bits}")
        args = (n, array(bits, a)) if b is None else (m, n, k, array(bits, a), array(bits, b))
        for isa in self.paths:
            out = (WIDTHS[bits] * (m*n))()
            where = (op, bits, high, m, n, k, NAMES[isa])
            self.assertEqual(f(isa, high, *args, out), 0, where)
            actual = bytes(out)
            type(self).count[op] += 1
            type(self).words += m*n
            if actual != expected:
                type(self).differing_bits += sum((x ^ y).bit_count() for x, y in
                                                 zip(actual, expected, strict=True))
                self.assertEqual(actual, expected, where)
        return want

    def test_gemm(self):
        rng = random.Random(731)
        for bits in WIDTHS:
            for high in (False, True):
                lo, hi, inf = limits(bits, high)
                edges = [lo, lo+1, lo+2, -2, -1, 0, 1, 2, hi-2, hi-1, hi, inf]
                self.check_case(bits, high, len(edges), 3*len(edges), 1, edges, edges*3)
                for n in (1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 23, 31, 32, 33, 48, 65):
                    m, k = 1 + n % 11, 1 + n % 19
                    for extreme in (False, True):
                        def values(size):
                            return [rng.choice(edges) if extreme else rng.randrange(-500, 501)
                                    for _ in range(size)]

                        a, b = values(m*k), values(k*n)
                        want = self.check_case(bits, high, m, n, k, a, b)
                        if not extreme:
                            rows = semiring.matmul([a[i:i+k] for i in range(0, m*k, k)],
                                                   [b[j:j+n] for j in range(0, k*n, n)],
                                                   maximize=high)
                            self.assertEqual(want, sum(rows, []))

    def test_star(self):
        rng = random.Random(229)
        for bits in WIDTHS:
            for high in (False, True):
                inf = limits(bits, high)[2]
                for n in (1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 23, 31, 32, 33):
                    for extreme in (False, True):
                        a = inputs(rng, bits, high, n, extreme)
                        want = self.check_case(bits, high, n, n, n, a)
                        if not extreme:
                            rows = [[None if x == inf else x for x in a[i:i+n]]
                                    for i in range(0, n*n, n)]
                            exact = semiring.closure(rows, maximize=high)
                            self.assertEqual(want, [inf if x is None else x for row in exact
                                                    for x in row])

    def test_scaled_graphs(self):
        # Each certified rational closure also satisfies A times A* plus I = A*.
        path = ROOT / "data" / "certificates.jsonl"
        for record in map(json.loads, path.read_bytes().splitlines()):
            if record["kind"] not in ("star", "negative"):
                continue
            n = record["n"]
            edges = [(i, j, Fraction(w)) for i, j, w in record["edges"]]
            scale = math.lcm(*(w.denominator for _, _, w in edges))
            for high, sign in ((False, 1), (True, -1)):
                rational = [[None] * n for _ in range(n)]
                for i, j, w in edges:
                    rational[i][j] = sign * w
                if record["kind"] == "star":
                    exact = semiring.closure(rational, maximize=high)
                    self.assertEqual(exact, [[None if x is None else sign * Fraction(x)
                                              for x in row] for row in record["dist"]])
                for bits in WIDTHS:
                    inf = limits(bits, high)[2]
                    a = [inf if x is None else int(x * scale) for row in rational for x in row]
                    if record["kind"] == "negative":
                        for isa in self.paths:
                            star = getattr(self.lib, f"trop_star{bits}")
                            data = array(bits, a)
                            self.assertEqual(star(isa, high, n, data, data), 3)
                        continue
                    d = self.check_case(bits, high, n, n, n, a)
                    self.assertEqual([None if x == inf else Fraction(x, scale) for x in d],
                                     [x for row in exact for x in row])
                    step = self.check_case(bits, high, n, n, n, a, d)
                    choose = max if high else min
                    for i in range(n):
                        step[i*n+i] = choose(step[i*n+i], 0)
                    self.assertEqual(step, d)

    def test_saturation_is_order_sensitive(self):
        for bits in WIDTHS:
            _, hi, inf = limits(bits, False)
            # With this pivot order the path evaluates as (hi + 1) + (-1).
            a = [inf] * 16
            a[1], a[6], a[11] = hi, 1, -1
            self.assertEqual(self.check_case(bits, False, 4, 4, 4, a)[3], hi - 1)
            rows = [[None if x == inf else x for x in a[i:i+4]] for i in range(0, 16, 4)]
            self.assertEqual(semiring.closure(rows)[0][3], hi)

    def test_status(self):
        for bits in WIDTHS:
            star = getattr(self.lib, f"trop_star{bits}")
            for high in (False, True):
                for isa in self.paths:
                    a = array(bits, [0, 3, -2 if high else -4, 0])
                    self.assertEqual(star(isa, high, 2, a, a), 3)
                    self.assertEqual(star(isa, high, 0, a, a), 1)
                    self.assertEqual(star(-1, high, 2, a, a), 2)


def benchmark(n=192, repeats=7):
    """Median nanoseconds per call, excluding allocation and output comparisons."""
    lib = library()
    rng = random.Random(887)
    print("operation order bits n path ms Gupdates/s speedup")
    for op in ("gemm", "star"):
        for high in (False, True):
            for bits in WIDTHS:
                f = getattr(lib, f"trop_{op}{bits}")
                out = (WIDTHS[bits] * (n*n))()
                if op == "star":
                    a = array(bits, inputs(rng, bits, high, n, False))
                    args = (high, n, a, out)
                else:
                    a, b = (array(bits, [rng.randrange(-500, 501) for _ in range(n*n)])
                            for _ in range(2))
                    args = (high, n, n, n, a, b, out)
                paths = [x for x in range(3) if lib.trop_supported(x)]
                times = {x: [] for x in paths}
                if f(0, *args) != 0:
                    raise RuntimeError("scalar reference failed")
                reference = bytes(out)
                for trial in range(repeats + 1):
                    for isa in paths[trial % len(paths):] + paths[:trial % len(paths)]:
                        start = perf_counter_ns()
                        rc = f(isa, *args)
                        elapsed = perf_counter_ns() - start
                        if rc or bytes(out) != reference:
                            raise RuntimeError(f"{op} disagreement on {NAMES[isa]}")
                        if trial:
                            times[isa].append(elapsed)
                for isa in paths:
                    elapsed = median(times[isa])
                    print(op, "max" if high else "min", bits, n, NAMES[isa],
                          f"{elapsed/1e6:.3f} {n**3/elapsed:.3f} {median(times[0])/elapsed:.2f}x")


if __name__ == "__main__":
    if sys.argv[1:] == ["--bench"]:
        benchmark()
    else:
        unittest.main()
