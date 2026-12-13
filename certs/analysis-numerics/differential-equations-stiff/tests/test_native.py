"""Differential tests for the batch ABI using integer Padé coefficients."""

import ctypes as ct
from fractions import Fraction
from math import comb, factorial
from pathlib import Path
from random import Random
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[1]
LIBRARY = ROOT / "build" / "libstiff.so"
PATHS = ("auto", "scalar", "avx2", "avx512f")
BDF2 = 3
LIMIT = (1 << 40) - 1
LOW, HIGH = -(1 << 63), (1 << 63) - 1
SIZES = (0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 65, 257, 1025)
WORD = ct.c_int64
BUFFER = ct.POINTER(WORD)


def library():
    if not LIBRARY.is_file():
        subprocess.run(["make", "build/libstiff.so"], cwd=ROOT, check=True)
    lib = ct.CDLL(str(LIBRARY))
    lib.stiff_supported.argtypes = [ct.c_int]
    batch = [ct.c_int, ct.c_int, ct.c_size_t]
    lib.stiff_step.argtypes = batch + [ct.c_uint32, BUFFER, BUFFER, BUFFER]
    lib.stiff_margin.argtypes = batch + [BUFFER, BUFFER]
    lib.stiff_nonnegative.argtypes = [ct.c_size_t, BUFFER]
    return lib


def pade(m, n):
    """Numerator and denominator in ascending order, both scaled by (m+n)!."""
    p = [comb(m, k) * factorial(m + n - k) for k in range(m + 1)]
    q = [(-1)**k * comb(n, k) * factorial(m + n - k) for k in range(n + 1)]
    return p, q


# BE, trapezoidal, two-stage Radau IIA, explicit Euler and classical RK4.
POLYS = tuple(pade(*degrees) for degrees in ((0, 1), (1, 1), (1, 2), (1, 0), (4, 0)))


def evaluate(coeffs, z):
    return sum(c * z**k for k, c in enumerate(coeffs))


def margin(method, y):
    def norm2(coeffs):
        real = evaluate(coeffs[::2], -y * y)
        imag = y * evaluate(coeffs[1::2], -y * y)
        return real**2 + imag**2

    p, q = POLYS[method]
    return norm2(q) - norm2(p)


def factor(method, x):
    p, q = POLYS[method]
    return Fraction(evaluate(p, -x), evaluate(q, -x))


def advance(method, x, current, previous, steps):
    if method == BDF2:
        for _ in range(steps):
            # Constant-step backward differences, with a supplied history.
            result = Fraction(4 * current - previous, 3 + 2 * x)
            current, previous = int(result), current
    else:
        ratio = factor(method, x)
        for _ in range(steps):
            current = int(current * ratio)
    return current, previous


def quotient_edges(method):
    """Large products exactly on, just above, and just below integer quotients."""
    for x in (0, 1, 2, 3, 4, 100, 1000, 4093, 4094, 8192, 16384, 32766, 32767):
        ratio = Fraction(4, 3 + 2 * x) if method == BDF2 else factor(method, x)
        p, q = ratio.as_integer_ratio()
        for residue in (0, 1, -1):
            base = residue * pow(p, -1, q) if q > 1 else 0
            large = LIMIT - (LIMIT - base) % q
            yield x, large, 0
            yield x, -large, 0


def ensembles(method):
    rng = Random(38109)
    extremes = [(0, LIMIT, -LIMIT), (32767, -LIMIT, LIMIT), (1, -1, 0),
                (2, 1, -1), (3, 0, 1), (100, LIMIT, LIMIT), (1000, -LIMIT, 0)]
    for n in SIZES:
        rows = extremes[:n]
        while len(rows) < n:
            rows.append((rng.randrange(32768), rng.randint(-LIMIT, LIMIT),
                         rng.randint(-LIMIT, LIMIT)))
        for steps in (0, 1, 2, 4, 17, 63):
            yield rows, steps
    yield list(quotient_edges(method)), 1
    yield [(x, rng.randint(-LIMIT, LIMIT), rng.randint(-LIMIT, LIMIT))
           for x in range(32768)], 1


def guarded(values):
    return (WORD * (len(values) + 2))(LOW, *values, HIGH)


def start(array):
    # Offset by one word, exercising unaligned vector loads and stores.
    return ct.cast(ct.byref(array, ct.sizeof(WORD)), BUFFER)


class NativeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lib = library()
        cls.paths = [isa for isa in range(len(PATHS)) if cls.lib.stiff_supported(isa)]

    def check_words(self, array, expected, label):
        wanted = [LOW, *expected, HIGH]
        if array[:] != wanted:
            for i, value in enumerate(wanted):
                if array[i] != value:
                    self.fail(f"{label}, lane {i - 1}: got {array[i]}, expected {value}")

    def test_step_parity(self):
        words = 0
        batches = 0
        for method in range(4):
            for rows, steps in ensembles(method):
                n = len(rows)
                expected = [advance(method, *row, steps) for row in rows]
                x, current, history = ([row[i] for row in rows] for i in range(3))
                for isa in self.paths:
                    label = (PATHS[isa], method, n, steps)
                    rates, state, prev = guarded(x), guarded(current), guarded(history)
                    rc = self.lib.stiff_step(isa, method, n, steps, start(rates),
                                             start(state), start(prev))
                    self.assertEqual(rc, 0, label)
                    self.check_words(state, [s for s, _ in expected], label)
                    self.check_words(prev, [h for _, h in expected], label)
                    self.check_words(rates, x, label)
                    words += n * (2 if method == BDF2 else 1)
                    batches += 1
        paths = ", ".join(PATHS[i] for i in self.paths)
        print(f"Step parity ({paths}) across {batches} batches, {words} exact output words")

    def test_margin_parity(self):
        words = 0
        batches = 0
        for method in range(len(POLYS)):
            for n in (*SIZES, 255):
                # Stride coprime to 255 covers every signed input in the final batch.
                values = [(i * 97) % 255 - 127 for i in range(n)]
                expected = [margin(method, y) for y in values]
                for isa in self.paths:
                    label = (PATHS[isa], method, n)
                    source, dest = guarded(values), guarded([HIGH] * n)
                    rc = self.lib.stiff_margin(isa, method, n, start(source), start(dest))
                    self.assertEqual(rc, 0, label)
                    self.check_words(dest, expected, label)
                    self.check_words(source, values, label)
                    self.assertEqual(self.lib.stiff_nonnegative(n, start(dest)),
                                     int(all(t >= 0 for t in expected)), label)
                    words += n
                    batches += 1
        print(f"Margin parity across {batches} batches, {words} exact output words")

    def test_dispatch_and_empty_inputs(self):
        self.assertEqual(self.paths[:2], [0, 1])
        for isa in range(len(PATHS)):
            self.assertIn(self.lib.stiff_supported(isa), (0, 1))
        self.assertEqual(self.lib.stiff_supported(-1), 0)
        self.assertEqual(self.lib.stiff_supported(4), 0)
        self.assertEqual(self.lib.stiff_nonnegative(0, None), 1)
        self.assertEqual(self.lib.stiff_nonnegative(1, None), -1)
        for i in range(17):
            batch = (WORD * 17)(HIGH)
            batch[i] = -1
            self.assertEqual(self.lib.stiff_nonnegative(17, batch), 0)
        for isa in self.paths:
            self.assertEqual(self.lib.stiff_step(isa, BDF2, 0, 4, None, None, None), 0)
            self.assertEqual(self.lib.stiff_margin(isa, 4, 0, None, None), 0)
            state = (WORD * 1)(-11)
            self.assertEqual(self.lib.stiff_step(isa, 0, 1, 1, (WORD * 1)(1), state, None), 0)
            self.assertEqual(state[0], -5)

    def rejected(self, rc, function, *args):
        snapshots = [(a, a[:]) for a in args if isinstance(a, ct.Array)]
        self.assertEqual(function(*args), rc)
        for buf, expected in snapshots:
            self.assertEqual(buf[:], expected)

    def test_invalid_arguments(self):
        step, check = self.lib.stiff_step, self.lib.stiff_margin
        x, state, prev = (WORD * 10)(1), (WORD * 10)(4), (WORD * 10)(-8)
        for isa in range(-1, 5):
            if isa not in self.paths:
                status = -2 if isa in range(4) else -1
                self.rejected(status, step, isa, 0, 9, 1, x, state, None)
                self.rejected(status, check, isa, 0, 9, x, state)
                continue
            oversized = ct.c_size_t(-1).value
            self.rejected(-1, step, isa, 0, oversized, 1, x, state, None)
            self.rejected(-1, check, isa, 0, oversized, x, state)
            self.rejected(-1, self.lib.stiff_nonnegative, oversized, state)
            for method in (-1, 4):
                self.rejected(-1, step, isa, method, 9, 1, x, state, prev)
            for method in (-1, 5):
                self.rejected(-1, check, isa, method, 9, x, state)
            for a, b in ((None, state), (x, None), (x, x), (state, start(state))):
                self.rejected(-1, step, isa, 0, 9, 1, a, b, None)
                self.rejected(-1, check, isa, 0, 9, a, b)
            for h in (None, x, state, start(state)):
                self.rejected(-1, step, isa, BDF2, 9, 1, x, state, h)

    def test_bad_final_lane_is_atomic(self):
        n = 17
        for isa in self.paths:
            x, state, prev = ((WORD * n)(*([k] * n)) for k in (1, -11, 17))
            for buf, bad in ((x, (-1, 32768)), (state, (-LIMIT - 1, LIMIT + 1)),
                             (prev, (-LIMIT - 1, LIMIT + 1))):
                original = buf[-1]
                for invalid in (*bad, LOW, HIGH):
                    buf[-1] = invalid
                    for method in ((BDF2,) if buf is prev else range(4)):
                        for steps in (0, 3):
                            self.rejected(-3, self.lib.stiff_step, isa, method, n,
                                          steps, x, state, prev)
                buf[-1] = original
            for invalid in (-128, 128, LOW, HIGH):
                x[-1] = invalid
                self.rejected(-3, self.lib.stiff_margin, isa, 4, n, x, state)


if __name__ == "__main__":
    unittest.main()
