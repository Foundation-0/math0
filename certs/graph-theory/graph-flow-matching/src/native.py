"""Checked binding to the dense integer kernel. Build with make native."""

import ctypes as ct
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
import subprocess
from threading import Lock

_ROOT = Path(__file__).resolve().parents[1]

_MODES = {"auto": 0, "scalar": 1, "avx2": 2, "avx512f": 3}
_I64 = ct.c_int64
_MAX = (1 << 63) - 1
_MAX_N = 2048


class _Summary(ct.Structure):
    _fields_ = [("value", _I64), ("cut", _I64), ("feasible", ct.c_int)]


def build():
    """Explicit build for tests run directly from a source checkout."""
    subprocess.run(["make", "--no-print-directory", "-s", "native"], cwd=_ROOT, check=True)


@lru_cache(maxsize=1)
def _library():
    lib = ct.CDLL(str(_ROOT / ".build" / "libnetwork.so"))
    lib.gf_available.argtypes = (ct.c_int,)
    lib.gf_available.restype = ct.c_int
    lib.gf_evaluate.argtypes = (
        (ct.c_int,) * 4 + (ct.POINTER(_I64),) * 5
        + (ct.POINTER(ct.c_uint64), ct.POINTER(_Summary))
    )
    lib.gf_evaluate.restype = ct.c_int
    return lib


def supported():
    """List explicit modes. The additional 'auto' mode selects the widest one."""
    lib = _library()
    return tuple(k for k, v in _MODES.items() if v and lib.gf_available(v))


@dataclass(frozen=True)
class Result:
    value: int
    cut: int
    feasible: bool
    forward: tuple
    net: tuple
    reachable: frozenset

    @property
    def certified(self):
        return self.feasible and self.value == self.cut


def _integer(x, low, high):
    if type(x) is not int or x < low or x > high:
        raise ValueError("integer outside kernel domain")
    return x


class Network:
    """Pack a directed graph with at most one arc per ordered pair.

    Arcs are (tail, head, capacity, flow). The side lists vertices on the
    source side of the cut. Each result contains the row-major
    forward residual, net outflow per vertex and full residual reachable set.
    """

    def __init__(self, n, source, sink, arcs, side):
        n = _integer(n, 2, _MAX_N)
        _integer(source, 0, n - 1)
        _integer(sink, 0, n - 1)
        mask = (_I64 * n)()
        for v in side:
            if mask[_integer(v, 0, n - 1)]:
                raise ValueError("duplicate cut vertex")
            mask[v] = 1
        if not mask[source] or mask[sink]:
            raise ValueError("cut must separate source and sink")
        matrix = _I64 * (n * n)
        cap, flow = matrix(), matrix()
        present = bytearray(n * n)
        for u, v, c, f in arcs:
            k = _integer(u, 0, n - 1) * n + _integer(v, 0, n - 1)
            if present[k]:
                raise ValueError("duplicate directed arc")
            present[k] = 1
            cap[k] = _integer(c, -_MAX - 1, _MAX)
            flow[k] = _integer(f, -_MAX - 1, _MAX)
        self._forward = matrix()
        self._net = (_I64 * n)()
        self._seen = (ct.c_uint64 * ((n + 63) // 64))()
        self._summary = _Summary()
        self._call = _library().gf_evaluate
        self._args = (n, source, sink, cap, flow, mask, self._forward, self._net,
                      self._seen, ct.byref(self._summary))
        self._lock = Lock()

    def _run(self, mode):
        if mode not in _MODES:
            raise ValueError("unknown kernel mode")
        status = self._call(_MODES[mode], *self._args)
        if status == 4:
            raise OverflowError("cut or vertex throughput exceeds int64")
        if status == 5:
            raise MemoryError("cannot allocate residual bitmaps")
        if status:
            raise ValueError({1: "invalid kernel arguments", 2: "unsupported kernel mode",
                              3: "flow outside capacity bounds"}.get(status, "kernel error"))
        r = self._summary
        return r.value, r.cut, bool(r.feasible)

    def summary(self, mode="auto"):
        """Run the full kernel, returning only value, cut and feasibility."""
        with self._lock:
            return self._run(mode)

    def evaluate(self, mode="auto"):
        with self._lock:
            summary = self._run(mode)
            reachable = frozenset(i * 64 + bit for i, word in enumerate(self._seen)
                                  for bit in range(64) if word >> bit & 1)
            return Result(*summary, tuple(self._forward), tuple(self._net), reachable)
