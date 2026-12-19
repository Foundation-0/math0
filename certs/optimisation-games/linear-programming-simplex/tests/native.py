"""Typed declarations for the C ABI used by the independent tests."""

import ctypes as ct
from pathlib import Path
import subprocess


def library():
    root = Path(__file__).resolve().parents[1]
    target = root / "build" / "liblp.so"
    # Also support invoking an individual test from a fresh checkout.
    if not target.exists() or any((root / "csrc" / name).stat().st_mtime_ns >
                                  target.stat().st_mtime_ns for name in ("lp.c", "lp.h")):
        subprocess.run(["make", "build/liblp.so"], cwd=root, check=True,
                       stdout=subprocess.DEVNULL)
    lib = ct.CDLL(str(target))
    isa, size, word = ct.c_int, ct.c_size_t, ct.c_int64
    ptr = ct.POINTER(word)
    lib.lp_supported.argtypes = [isa]
    lib.lp_dot.argtypes = [isa, size, ptr, ptr, ptr]
    for func in (lib.lp_residuals, lib.lp_verify_optimal):
        func.argtypes = [isa, size, size, word] + [ptr] * 7
    lib.lp_verify_farkas.argtypes = [isa, size, size, word] + [ptr] * 4
    lib.lp_verify_unbounded.argtypes = [isa, size, size, word] + [ptr] * 7
    for func in (lib.lp_pivot, lib.lp_verify_pivot):
        func.argtypes = [isa, size, size, word, ptr, ptr, ptr]
    return lib


def array(values):
    values = list(values)
    if not all(-(2**63) <= v < 2**63 for v in values):
        raise OverflowError("input does not fit int64")
    return (ct.c_int64 * len(values))(*values)


def backends(lib):
    return [isa for isa in range(4) if lib.lp_supported(isa)]
