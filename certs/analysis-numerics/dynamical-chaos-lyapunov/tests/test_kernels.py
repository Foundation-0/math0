"""Compare every available native path with direct integer dynamics."""

import ctypes as ct
from pathlib import Path
import subprocess
import unittest

AUTO, SCALAR, AVX2, AVX512F = range(4)
DOUBLING, TENT = range(2)
INVALID, UNSUPPORTED = -1, -2
MAX_Q = 2**32 - 1
GRIDS = range(1, 2049)
LONG_GRIDS = (7, 2**31 + 1, 4294967291, MAX_Q)
U32, BYTE = ct.c_uint32, ct.c_uint8
ROOT = Path(__file__).resolve().parents[1]


def load_library():
    lib = ct.CDLL(str(ROOT / "build" / "libkernels.so"))
    lib.chaos_select.argtypes = [ct.c_int]
    lib.chaos_cat.argtypes = [
        ct.c_int, U32, ct.c_size_t, ct.c_size_t, ct.POINTER(U32), ct.POINTER(U32)
    ]
    lib.chaos_shift.argtypes = [
        ct.c_int, ct.c_int, U32, ct.c_size_t, ct.c_size_t, ct.POINTER(U32),
        ct.POINTER(BYTE)
    ]
    for fn in (lib.chaos_select, lib.chaos_cat, lib.chaos_shift):
        fn.restype = ct.c_int
    return lib


def seeds(q, n):
    """Mix edge residues, both sides of the turn and interior points."""
    edge = [0, q - 1, 1, q - 2, q // 2, (q + 1) // 2, q // 2 - 1]
    x = [(edge[i] if i < len(edge) else 2654435761 * i) % q for i in range(n)]
    y = [(q - i * 65537 - 1) % q for i in range(n)]
    return x, y, x.copy(), [q] + x[1:]


def oracle(q, state, steps):
    x, y, d, t = state
    dbits, tbits = bytearray(), bytearray()
    for _ in range(steps):
        x, y = ([(2 * a + b) % q for a, b in zip(x, y)],
                [(a + b) % q for a, b in zip(x, y)])
        dbits.extend(2 * p >= q for p in d)
        tbits.extend(2 * p >= q for p in t)
        d = [(2 * p) % q for p in d]
        t = [min(2 * p, 2 * q - 2 * p) for p in t]
    return (x, y, d, t), dbits, tbits


class KernelTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(["make", "-s", "build/libkernels.so"], cwd=ROOT, check=True)
        cls.lib = load_library()
        cls.paths = [AUTO, SCALAR] + [
            path for path in (AVX2, AVX512F) if cls.lib.chaos_select(path) == path
        ]

    def test_dispatch(self):
        self.assertEqual(self.lib.chaos_select(AUTO), max(self.paths))
        self.assertEqual(self.lib.chaos_select(SCALAR), SCALAR)
        self.assertEqual(self.lib.chaos_select(-1), INVALID)
        self.assertEqual(self.lib.chaos_select(4), INVALID)
        x, y, symbols = U32(1), U32(2), BYTE(99)
        for path in (AVX2, AVX512F):
            if path in self.paths:
                continue
            self.assertEqual(self.lib.chaos_select(path), UNSUPPORTED)
            self.assertEqual(self.lib.chaos_cat(path, 7, 1, 1, x, y), UNSUPPORTED)
            self.assertEqual(self.lib.chaos_shift(path, TENT, 7, 1, 1, x, symbols),
                             UNSUPPORTED)
            self.assertEqual((x.value, y.value, symbols.value), (1, 2, 99))

    def compare(self, q, n, steps, blocks=1):
        state = seeds(q, n)
        buffers = {
            path: [(U32 * n)(*v) for v in state] for path in self.paths
        }
        dword, tword = (BYTE * (n * steps))(), (BYTE * (n * steps))()
        for block in range(blocks):
            state, dbits, tbits = oracle(q, state, steps)
            for path, (x, y, d, t) in buffers.items():
                context = (q, n, path, block)
                # Refill so a skipped output write cannot inherit an earlier bit.
                ct.memset(dword, 255, len(dword))
                ct.memset(tword, 255, len(tword))
                self.assertEqual(self.lib.chaos_cat(path, q, n, steps, x, y), 0, context)
                for which, p, word in ((DOUBLING, d, dword), (TENT, t, tword)):
                    result = self.lib.chaos_shift(path, which, q, n, steps, p, word)
                    self.assertEqual(result, 0, context)
                self.assertEqual((list(x), list(y), list(d), list(t)), state, context)
                self.assertEqual(bytes(dword), dbits, context)
                self.assertEqual(bytes(tword), tbits, context)

    def test_grid_sweep(self):
        for q in GRIDS:
            self.compare(q, 15 + q % 18, 3)

    def test_every_step(self):
        for q in LONG_GRIDS:
            self.compare(q, 33, 1, blocks=2048)

    def test_ten_thousand_steps(self):
        self.compare(7, 17, 10000)

    def test_lane_boundaries(self):
        for q in (2**31, MAX_Q - 1, MAX_Q):
            for count in (1, 7, 8, 9, 15, 16, 17, 23, 31, 32, 47, 64, 65):
                self.compare(q, count, 19)

    def test_invalid_and_empty_calls(self):
        x = (U32 * 3)(1, 3, 7)
        y = (U32 * 3)(2, 4, 6)
        bits = (BYTE * 3)(99, 99, 99)
        cat, shift = self.lib.chaos_cat, self.lib.chaos_shift
        self.assertEqual(cat(AUTO, 8, 3, 0, x, y), 0)
        self.assertEqual(shift(AUTO, TENT, 7, 3, 0, x, None), 0)
        self.assertEqual(cat(AUTO, 7, 3, 1, x, y), INVALID)
        self.assertEqual(cat(AUTO, 7, 3, 1, y, x), INVALID)
        self.assertEqual(cat(AUTO, 8, 3, 1, x, x), INVALID)
        self.assertEqual(cat(AUTO, 0, 3, 1, x, y), INVALID)
        self.assertEqual(cat(AUTO, 8, 0, 1, x, y), INVALID)
        self.assertEqual(cat(AUTO, 8, 3, 1, x, None), INVALID)
        self.assertEqual(shift(AUTO, DOUBLING, 7, 3, 1, x, bits), INVALID)
        self.assertEqual(shift(AUTO, TENT, 6, 3, 1, x, bits), INVALID)
        self.assertEqual(shift(AUTO, TENT, 8, 3, 1, x, None), INVALID)
        self.assertEqual(shift(AUTO, 2, 8, 3, 1, x, bits), INVALID)
        self.assertEqual((list(x), list(y), list(bits)), ([1, 3, 7], [2, 4, 6], [99] * 3))


if __name__ == "__main__":
    unittest.main()
