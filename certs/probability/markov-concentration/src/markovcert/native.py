"""Integer oracle and checked native bindings for Q30 stochastic matrices.

The step is a widening multiplication with no rounding. Divide the raw
result by SCALE**2 to interpret it as a distribution. Projection is separate
so the rounding error of a long, fixed-width rollout is explicit.
"""

import ctypes as ct
from fractions import Fraction
from functools import lru_cache
from math import isqrt
from pathlib import Path

SCALE = 1 << 30
MAX_STATES = 4096


def _probabilities(v, n, scale=SCALE):
    if (not 1 <= n <= MAX_STATES or len(v) != n
            or any(type(a) is not int or a < 0 for a in v) or sum(v) != scale):
        raise ValueError("invalid fixed-point distribution")


def step(P, v):
    """Compute the row-vector product exactly, returning Q60 numerators."""
    n = len(P)
    _probabilities(v, n)
    for row in P:
        _probabilities(row, n)
    return tuple(sum(a * b for a, b in zip(v, column)) for column in zip(*P))


def project(raw):
    """Convert a Q60 vector to Q30 by carrying fractional remainders forward."""
    _probabilities(raw, len(raw), SCALE**2)
    out = []
    carry = 0
    for x in raw:
        y, carry = divmod(x + carry, SCALE)
        out.append(y)
    return tuple(out)


def l1(v, w):
    """Return the numerator of twice the total variation distance in Q30."""
    _probabilities(v, len(v))
    _probabilities(w, len(v))
    return sum(abs(a - b) for a, b in zip(v, w))


def scan(P, pi, masks):
    """Return (Q60 flow, Q30 mass) for each specified subset."""
    n = len(P)
    masks = tuple(masks)
    if not 2 <= n <= 64 or not masks:
        raise ValueError("invalid scan size")
    if step(P, pi) != tuple(x * SCALE for x in pi) or min(pi) <= 0:
        raise ValueError("expected a positive stationary distribution")
    out = []
    for mask in masks:
        if type(mask) is not int or not 0 < mask < (1 << n) - 1:
            raise ValueError("invalid subset")
        inside = [i for i in range(n) if mask & (1 << i)]
        outside = [j for j in range(n) if not mask & (1 << j)]
        flow = sum(pi[i] * P[i][j] for i in inside for j in outside)
        out.append((flow, sum(pi[i] for i in inside)))
    return tuple(out)


def bottleneck(masks, cuts):
    """Return the least (conductance, mask) among supplied sets of mass <= 1/2."""
    masks, cuts = tuple(masks), tuple(cuts)
    if len(masks) != len(cuts):
        raise ValueError("each subset needs one cut")
    return min((Fraction(flow, mass * SCALE), mask)
               for mask, (flow, mass) in zip(masks, cuts) if 0 < mass <= SCALE // 2)


class _Cut(ct.Structure):
    _fields_ = (("flow", ct.c_int64), ("mass", ct.c_int64))


_ISAS = {"scalar": 0, "avx2": 1, "avx512f": 2}


@lru_cache(maxsize=1)
def _library():
    path = Path(__file__).resolve().parents[2] / "build" / "libmarkov.so"
    lib = ct.CDLL(str(path))
    i32 = ct.POINTER(ct.c_int32)
    i64 = ct.POINTER(ct.c_int64)
    size = ct.c_size_t
    lib.mc_supported.argtypes = [ct.c_int]
    lib.mc_step.argtypes = [ct.c_int, size, i32, i32, i64]
    lib.mc_l1.argtypes = [ct.c_int, size, i32, i32, i64]
    lib.mc_scan.argtypes = [ct.c_int, size, i32, i32, size, ct.POINTER(ct.c_uint64),
                            ct.POINTER(_Cut)]
    lib.mc_project.argtypes = [size, i64, i32]
    return lib


def available():
    """List the compiled instruction sets supported by the running machine."""
    lib = _library()
    return tuple(name for name, number in _ISAS.items() if lib.mc_supported(number))


def _packed(values, n, ctype=ct.c_int32):
    # Guard against implicit narrowing and modular wrap by ctypes.
    # Pack directly to avoid a second full matrix of references.
    packed = (ctype * n)()
    bits = 8 * ct.sizeof(ctype)
    lo = 0 if ctype is ct.c_uint64 else -(1 << (bits - 1))
    hi = lo + (1 << bits)
    count = 0
    for x in values:
        if count == n:
            raise ValueError("too many entries")
        if type(x) is not int or x < lo or x >= hi:
            raise ValueError("non-integer or out of range")
        packed[count] = x
        count += 1
    if count != n:
        raise ValueError("too few entries")
    return packed


class Kernel:
    """Keep a packed matrix and select an explicit runtime ISA.

    prepare_* freezes inputs and returns a callable that reuses its output
    buffer. The C code checks the distributions and matrix on each operation.
    The higher-level methods return independent, immutable integer results.
    """

    def __init__(self, isa, P):
        if isa not in available():
            raise ValueError("unsupported ISA")
        n = len(P)
        if not 1 <= n <= MAX_STATES or any(len(row) != n for row in P):
            raise ValueError("expected a square matrix")
        self._matrix = _packed((x for row in P for x in row), n * n)
        self._isa = _ISAS[isa]

    @property
    def n(self):
        return isqrt(len(self._matrix))

    def prepare_step(self, v):
        n = self.n
        out = (ct.c_int64 * n)()
        run = _library().mc_step
        args = self._isa, n, self._matrix, _packed(v, n), out

        def apply():
            if not run(*args):
                raise ValueError("invalid fixed-point step")
            return out

        return apply

    def step(self, v):
        return tuple(self.prepare_step(v)())

    def project(self, raw):
        n = self.n
        out = (ct.c_int32 * n)()
        if not _library().mc_project(n, _packed(raw, n, ct.c_int64), out):
            raise ValueError("invalid Q60 vector")
        return tuple(out)

    def prepare_l1(self, v, w):
        n = self.n
        result = ct.c_int64()
        run = _library().mc_l1
        args = self._isa, n, _packed(v, n), _packed(w, n), ct.byref(result)

        def apply():
            if not run(*args):
                raise ValueError("invalid L1 input")
            return result.value

        return apply

    def l1(self, v, w):
        return self.prepare_l1(v, w)()

    def prepare_scan(self, pi, masks):
        masks = tuple(masks)
        count = len(masks)
        out = (_Cut * count)()
        run = _library().mc_scan
        args = (self._isa, self.n, self._matrix, _packed(pi, self.n), count,
                _packed(masks, count, ct.c_uint64), out)

        def apply():
            if not run(*args):
                raise ValueError("invalid cut scan")
            return out

        return apply

    def scan(self, pi, masks):
        return tuple((cut.flow, cut.mass) for cut in self.prepare_scan(pi, masks)())
