"""Thin, bounds-checked bindings. Buffers stay allocated between timed calls."""

import ctypes as c
from pathlib import Path

LIBRARY = Path(__file__).resolve().parents[1] / "build" / "libnt.so"
NAMES = {-1: "auto", 0: "scalar", 1: "avx2", 2: "avx512f"}


def load():
    lib = c.CDLL(str(LIBRARY))
    lib.nt_supported.argtypes = [c.c_int]
    lib.nt_supported.restype = c.c_int
    lib.nt_sieve.argtypes = [
        c.c_int, c.c_uint32, c.POINTER(c.c_uint8), c.POINTER(c.c_int8),
        c.POINTER(c.c_uint32), c.POINTER(c.c_uint64), c.POINTER(c.c_int64),
        c.POINTER(c.c_uint64),
    ]
    lib.nt_sieve.restype = c.c_int
    lib.nt_mr.argtypes = [c.c_int, c.c_int, c.POINTER(c.c_uint64),
                          c.c_size_t, c.POINTER(c.c_uint8)]
    lib.nt_mr.restype = c.c_int
    if not lib.nt_supported(0) or not lib.nt_supported(-1):
        raise RuntimeError("scalar and automatic dispatch must be available")
    return lib


def paths(lib):
    return [i for i in NAMES if lib.nt_supported(i)]


def _check_path(isa):
    if type(isa) is not int or isa not in NAMES:
        raise ValueError("unknown instruction set")


def _require_success(code):
    if code != 0:
        raise RuntimeError(f"native kernel returned {code}")


def _compare(label, actual, expected):
    if actual != expected:
        i = next((j for j, (a, b) in enumerate(zip(actual, expected)) if a != b),
                 min(len(actual), len(expected)))
        raise ValueError(f"{label} mismatch at byte {i}")


class SieveBatch:
    def __init__(self, lib, n):
        if type(n) is not int or not 0 <= n < 1 << 32:
            raise ValueError("expected a uint32 limit")
        self.lib, self.n = lib, n
        self.bits = (c.c_uint8 * (n // 8 + 1))()
        self.mu = (c.c_int8 * (n + 1))()
        self.phi = (c.c_uint32 * (n + 1))()
        self.pi, self.mertens, self.summatory = c.c_uint64(), c.c_int64(), c.c_uint64()

    def run(self, isa):
        _check_path(isa)
        _require_success(self.lib.nt_sieve(
            isa, self.n, self.bits, self.mu, self.phi,
            c.byref(self.pi), c.byref(self.mertens), c.byref(self.summatory)))

    def check(self, table):
        _compare("prime bitset", bytes(self.bits), table.bits)
        _compare("mu", bytes(self.mu), table.mu.tobytes())
        _compare("phi", bytes(self.phi), table.phi.tobytes())
        totals = (self.pi.value, self.mertens.value, self.summatory.value)
        if totals != table[3:]:
            raise ValueError(f"incorrect sieve totals {totals}")


class PrimeBatch:
    def __init__(self, lib, values):
        if any(type(n) is not int or not 0 <= n < 1 << 64 for n in values):
            raise ValueError("expected uint64 inputs")
        self.lib = lib
        self.values = (c.c_uint64 * len(values))(*values)
        self.flags = (c.c_uint8 * len(values))()

    def run(self, isa, bases):
        _check_path(isa)
        if type(bases) is not int or bases not in (7, 12):
            raise ValueError("expected 7 or 12 bases")
        _require_success(self.lib.nt_mr(isa, bases, self.values, len(self.values), self.flags))

    def check(self, expected):
        _compare("primality flags", bytes(self.flags), expected)
