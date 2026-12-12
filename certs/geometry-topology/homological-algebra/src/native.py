"""Checked F2 interface. Bit i of integer column j means row i is occupied."""

from array import array
import ctypes as ct
from functools import lru_cache
from pathlib import Path
import sys


_ISAS = ("scalar", "avx2", "avx512f")
_MAX_CELLS = 32768


@lru_cache(maxsize=1)
def _lib():
    path = Path(__file__).resolve().parents[1] / "build" / "libreduce.so"
    library = ct.CDLL(str(path))
    cells = ct.POINTER(ct.c_uint32)
    matrix = ct.POINTER(ct.c_uint64)
    lows = ct.POINTER(ct.c_int32)
    library.f2_message.argtypes = [ct.c_int]
    library.f2_message.restype = ct.c_char_p
    library.f2_available.argtypes = [ct.c_int]
    library.f2_available.restype = ct.c_int
    library.f2_reduce.argtypes = [
        ct.c_size_t, cells, matrix, matrix, lows, ct.c_int, ct.c_int,
    ]
    library.f2_reduce.restype = ct.c_int
    library.f2_verify.argtypes = [ct.c_size_t, cells, matrix, matrix, matrix, lows]
    library.f2_verify.restype = ct.c_int
    library.f2_pairing.argtypes = [ct.c_size_t, lows, lows, lows, ct.POINTER(ct.c_size_t)]
    library.f2_pairing.restype = ct.c_int
    return library


def available():
    """Return the compiled paths supported by the current processor and OS."""
    return tuple(s for i, s in enumerate(_ISAS) if _lib().f2_available(i))


def _check(status):
    if status:
        message = _lib().f2_message(status).decode("ascii")
        if status == 2:
            raise MemoryError(message)
        raise ValueError(message)


def _pack(columns, n):
    words = (n + 63) // 64
    if len(columns) != n:
        raise ValueError("matrix must be square")
    packed = array("Q")
    for x in columns:
        if type(x) is not int or x < 0 or x.bit_length() > n:
            raise ValueError("expected an unsigned n-bit column")
        packed.frombytes(x.to_bytes(words * 8, "little"))
    if len(packed) != n * words:
        raise ValueError("unexpected matrix length")
    if sys.byteorder != "little":
        packed.byteswap()
    return (ct.c_uint64 * len(packed)).from_buffer(packed)


class PackedBoundary:
    """Reuse packed input across reductions. Each call allocates fresh output."""

    def __init__(self, columns, degrees):
        n = len(columns)
        if n > _MAX_CELLS or len(degrees) != n:
            raise ValueError("one degree per column required, at most 32768 cells")
        if any(type(k) is not int or not 0 <= k < 2**32 for k in degrees):
            raise ValueError("expected unsigned 32-bit degrees")
        self._n = n
        self._degrees = (ct.c_uint32 * n)(*degrees)
        self._boundary = _pack(columns, n)

    def run(self, isa="scalar", clearing=True):
        """Validate and reduce, returning packed buffers in native word order."""
        if type(clearing) is not bool:
            raise ValueError("clearing must be a boolean")
        reduced = type(self._boundary)()
        lows = (ct.c_int32 * self._n)()
        _check(_lib().f2_reduce(
            self._n, self._degrees, self._boundary, reduced, lows,
            _ISAS.index(isa), int(clearing),
        ))
        return reduced, lows


def reduce_native(columns, degrees, isa="scalar", clearing=True):
    """Return (reduced columns, lows). A zero column has low -1."""
    n = len(columns)
    reduced, lows = PackedBoundary(columns, degrees).run(isa, clearing)
    if sys.byteorder != "little":
        reduced = array("Q", reduced)
        reduced.byteswap()
    raw = memoryview(reduced).cast("B")
    stride = 8 * ((n + 63) // 64)
    result = [int.from_bytes(raw[i * stride:(i + 1) * stride], "little") for i in range(n)]
    return result, list(lows)


def _pack_lows(lows, n):
    if n > _MAX_CELLS or len(lows) != n or any(type(i) is not int or not -1 <= i < n for i in lows):
        raise ValueError("expected one pivot index per column, at most 32768 cells")
    return (ct.c_int32 * n)(*lows)


def pair_indices(lows):
    """Check pivot pairing in C and return (birth, death or None) in birth order."""
    n = len(lows)
    pivots = _pack_lows(lows, n)
    births, deaths = (ct.c_int32 * n)(), (ct.c_int32 * n)()
    count = ct.c_size_t()
    _check(_lib().f2_pairing(n, pivots, births, deaths, ct.byref(count)))
    return [(births[k], None if deaths[k] == -1 else deaths[k]) for k in range(count.value)]


def verify_native(columns, degrees, basis, reduced, lows):
    """Check D, V, R and each pivot in C. Raise ValueError on invalid input."""
    packed = PackedBoundary(columns, degrees)
    n = len(columns)
    _check(_lib().f2_verify(
        n, packed._degrees, packed._boundary, _pack(basis, n), _pack(reduced, n),
        _pack_lows(lows, n),
    ))
