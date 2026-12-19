"""Exercise every available ISA, including vector tails and guarded errors."""

import ctypes as ct
import os
import subprocess
import sys
import unittest
from copy import deepcopy
from fractions import Fraction
from math import factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

from src.certificates import DATA, gram_input, read
from src.oracle import discrete, mode, series, transform

I, X, Y = ct.c_int, ct.c_int32, ct.c_int64
SENTINEL = -8135161120870323
WIDTHS = (0, 1, 3, 4, 7, 8, 9, 16, 23, 64, 257)
NAMES = ("scalar", "AVX2", "AVX-512F", "auto")


def inputs(values):
    return (X*len(values))(*values)


def setUpModule():
    global corpus
    with DATA.open("rb") as stream:
        corpus = list(read(stream))
    subprocess.run(["make", "-s", "native"], cwd=ROOT, check=True)


class NativeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        lib = ct.CDLL(str(ROOT / "build" / "libop.so"))
        lib.op_supported.argtypes = [I]
        lib.op_clenshaw.argtypes = [I, I, I, I, ct.POINTER(X), ct.POINTER(X),
                                    ct.c_size_t, ct.POINTER(Y)]
        lib.op_transform.argtypes = [I, I, I, ct.POINTER(X), ct.c_size_t, ct.POINTER(Y)]
        cls.lib = lib
        cls.isas = [i for i in range(4) if lib.op_supported(i)]
        cls.calls = cls.values = 0

    @classmethod
    def tearDownClass(cls):
        print("Integer parity", ", ".join(NAMES[i] for i in cls.isas),
              f"({cls.calls} calls, {cls.values} values)")

    def compare(self, fn, args, expected):
        for isa in self.isas:
            buf = (Y*(len(expected)+2))(*([SENTINEL]*(len(expected)+2)))
            out = ct.cast(ct.byref(buf, ct.sizeof(Y)), ct.POINTER(Y))
            result = fn(isa, *args, out)
            self.assertEqual(result, 0, (NAMES[isa], args[:3]))
            self.assertEqual(list(buf), [SENTINEL, *expected, SENTINEL], NAMES[isa])
            type(self).calls += 1
            type(self).values += len(expected)

    def evaluate(self, f, q, coeff, x):
        self.compare(self.lib.op_clenshaw, (f, q, len(coeff)-1, inputs(coeff), inputs(x), len(x)),
                     [series(f, coeff, z, q) for z in x])

    def test_dispatch(self):
        self.assertIn(0, self.isas)
        self.assertIn(3, self.isas)
        self.assertFalse(self.lib.op_supported(-1))
        for isa in (1, 2):
            if isa not in self.isas:
                a, out = inputs([1]), Y(SENTINEL)
                self.assertEqual(self.lib.op_clenshaw(isa, 0, 1, 0, a, a, 1, ct.byref(out)), 2)
                self.assertEqual(out.value, SENTINEL)

    def test_scaled_series(self):
        for f in range(3):
            for d in (0, 1, 2, 3, 5, 8, 10):
                coefficients = [((k*37 + d*d + f*3) % 29)-14 for k in range(d+1)]
                for width in WIDTHS:
                    for q in (1, 2, 4):
                        x = [(i*i+3*i+d+7*i*i*i) % 9 - 4 for i in range(width)]
                        self.evaluate(f, q, coefficients, x)

    def test_long_and_wide(self):
        for d in (16, 23, 32, 40):
            self.evaluate(0, 1, [(-1)**i * (i+2) for i in range(d+1)], [-1, 0, 1]*29)
        self.evaluate(0, 1, [0]*64+[1], [0]*17)
        for f in range(3):
            for q in (8, 16, 256, 32768):
                self.evaluate(f, q, [9, -5, 17, -2], [i*q//8 for i in range(-8, 9)])
            self.evaluate(f, 1, [-2**31, 2**30-1], [-2**31, 2**31-1]*7)
            self.evaluate(f, 2, [2**30, -2**31, 2**31-1, -2**30], list(range(-64, 65)))

    def test_discrete_batch(self):
        for nodes, d in ((1, 0), (4, 3), (7, 5), (13, 8), (16, 8), (32, 5), (64, 4)):
            for width in WIDTHS:
                samples = [(i*i*3+5*i+7*(i//width)) % 79-39 for i in range(nodes*width)]
                self.compare(self.lib.op_transform, (nodes, d, inputs(samples), width),
                             transform(nodes, d, samples, width))

    def test_discrete_orthogonality(self):
        for n in (2, 7, 13):
            for k in range(n):
                v = [discrete(n, k, j) for j in range(n)]
                self.assertGreater(sum(x*x for x in v), 0)
                for lower in range(k):
                    self.assertEqual(sum(x*j**lower for j, x in enumerate(v)), 0)

    def test_guards_leave_output_untouched(self):
        for isa in self.isas:
            a = inputs([2**31-1]*65)
            buf = (Y*65)(*([SENTINEL]*65))
            for args, expected in (((0, 1, 64), 3), ((2, 32768, 5), 3), ((3, 1, 2), 1),
                                   ((1, 3, 2), 1), ((0, 0, 2), 1), ((0, 1, 65), 1)):
                self.assertEqual(self.lib.op_clenshaw(isa, *args, a, a, 9, buf), expected)
            for n, d, expected in ((64, 63, 3), (0, 0, 1), (2, 2, 1), (65, 0, 1)):
                self.assertEqual(self.lib.op_transform(isa, n, d, a, 1, buf), expected)
            self.assertEqual(list(buf), [SENTINEL]*65)

    def test_oracle_scalings(self):
        for r in corpus:
            if r["id"] in ("chebyshev-t", "legendre", "hermite-h"):
                family = ("chebyshev-t", "legendre", "hermite-h").index(r["id"])
                for k, p in enumerate(r["polynomials"]):
                    exact = sum(Fraction(a)*(-3)**j*4**(k-j) for j, a in enumerate(p))
                    self.assertEqual(mode(family, k, -3, 4),
                                     exact*(factorial(k) if family == 1 else 1))
            if r.get("rule") == "chebyshev":
                k = r["n"]
                for j in range(13):
                    v = sum(Fraction(a)*j**i for i, a in enumerate(r["node_poly"]))
                    self.assertEqual(discrete(13, k, j), v*factorial(2*k)/factorial(k))


class NativeGramTests(unittest.TestCase):
    def test_exact_integer_transport(self):
        cases = [deepcopy(r) for r in corpus
                 if r["kind"] == "family"]
        data = gram_input(cases)
        executable = ROOT / "build" / ("gram-san" if os.getenv("GRAM_SANITIZE") else "gram")
        result = subprocess.run([executable], input=data, stdout=subprocess.PIPE, check=True)
        print(result.stdout.decode("ascii").strip())
        cases[0]["polynomials"][3][1] = "-5/2"
        # A one-prime check would accept the second altered contraction.
        fooled = deepcopy(cases)
        fooled[0]["polynomials"][3][1] = str(Fraction(-3, 2)+100000007)
        for bad in (gram_input(cases), gram_input(fooled), data[:-5], data+b"1", b"1"*49+b" "+data,
                    b"-"+data, b"0"+data):
            result = subprocess.run([executable], input=bad, capture_output=True, check=False)
            self.assertEqual(result.returncode, 1)


if __name__ == "__main__":
    unittest.main()
