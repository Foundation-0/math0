"""Checked data conversion for the C arithmetic entry points."""

from ctypes import (CDLL, POINTER, byref, c_char_p, c_int, c_int32, c_int64,
                    c_size_t, c_uint32, sizeof)
from os import environ
from pathlib import Path


LIBRARY = Path(__file__).resolve().parents[1] / "build" / (
    "libubsan.so" if environ.get("RINGS_UBSAN") == "1" else "librings.so"
)
ISA = ("scalar", "avx2", "avx512f")
I32 = POINTER(c_int32)
I64 = POINTER(c_int64)
U32 = POINTER(c_uint32)


def _checked(status):
    if status != 0:
        raise ValueError(f"native arithmetic rejected input ({status})")


def _array(ctype, values, size=None):
    if size is not None and len(values) != size:
        raise ValueError("wrong vector length")
    bits = sizeof(ctype) * 8
    lo = 0 if ctype is c_uint32 else -(1 << (bits - 1))
    hi = lo + (1 << bits)
    if any(type(x) is not int or not lo <= x < hi for x in values):
        raise ValueError("integer outside native domain")
    return (ctype * len(values))(*values)


def _triple(form):
    return _array(c_int64, form, 3)


def _pair(pair):
    return _array(c_int64, pair, 2)


def _matrix(matrix):
    return _array(c_int64, matrix, 4)


class Kernel:
    @classmethod
    def built(cls, library=LIBRARY):
        """Build a missing test library locally when running a test directly."""
        if not library.exists():
            import subprocess
            subprocess.run(["make", "-s", f"build/{library.name}"],
                           cwd=library.parents[1], check=True)
        return cls(library)

    def __init__(self, library=LIBRARY):
        lib = self.lib = CDLL(str(library))
        lib.rings_supported.argtypes = [c_int]
        lib.rings_disc.argtypes = [c_int64] * 3 + [I64]
        lib.rings_reduce.argtypes = [c_int64] * 3 + [I64]
        lib.rings_forms.argtypes = [c_int32, I64, c_size_t, POINTER(c_size_t)]
        lib.rings_pell.argtypes = [c_int64] * 3 + [I64]
        lib.rings_classes.argtypes = [c_int, I32, U32, c_size_t]
        lib.rings_norms.argtypes = [c_int, U32, U32, c_size_t]
        lib.rings_discs.argtypes = [c_int, I32, I64, c_size_t]
        lib.rings_reductions.argtypes = [c_int, I32, I64, c_size_t]
        lib.check_product.argtypes = [I64] * 7
        lib.check_pell.argtypes = [c_int64, I64, c_size_t, I64, c_size_t, I64, I64]
        lib.check_cyclotomic.argtypes = [c_int32, I32, c_size_t]
        lib.check_bernoulli.argtypes = [POINTER(c_char_p), U32]
        lib.kummer_residue.argtypes = [c_char_p, c_int32]
        lib.kummer_residue.restype = c_int32
        self.paths = tuple(i for i in range(len(ISA)) if lib.rings_supported(i) == 1)

    def forms(self, d):
        d, = _array(c_int32, [d])
        count = c_size_t()
        _checked(self.lib.rings_forms(d, None, 0, byref(count)))
        buf = (c_int64 * (3 * count.value))()
        _checked(self.lib.rings_forms(d, buf, count.value, byref(count)))
        return [buf[i:i+3] for i in range(0, len(buf), 3)]

    def disc(self, form):
        result = c_int64()
        _checked(self.lib.rings_disc(*_triple(form), byref(result)))
        return result.value

    def reduce(self, form):
        result = (c_int64 * 7)()
        _checked(self.lib.rings_reduce(*_triple(form), result))
        return result[:3], result[3:]

    def residual(self, d, x, y):
        result = c_int64()
        _checked(self.lib.rings_pell(*_triple([d, x, y]), byref(result)))
        return result.value

    def batch(self, operation, isa, values):
        function, in_type, stride, out_type, width = {
            "classes": (self.lib.rings_classes, c_int32, 1, c_uint32, 1),
            "norms": (self.lib.rings_norms, c_uint32, 1, c_uint32, 1),
            "discs": (self.lib.rings_discs, c_int32, 3, c_int64, 1),
            "reductions": (self.lib.rings_reductions, c_int32, 3, c_int64, 7),
        }[operation]
        if type(isa) is not int or isa not in self.paths or len(values) % stride:
            raise ValueError("unavailable path or incomplete input")
        n = len(values) // stride
        inputs = _array(in_type, values)
        outputs = (out_type * (n * width))()
        _checked(function(isa, inputs, outputs, n))
        return list(outputs)

    def product(self, f, g, proof, result):
        _checked(self.lib.check_product(
            _triple(f), _triple(g), _matrix(proof["left"]), _matrix(proof["right"]),
            _triple(proof["product"]), _matrix(proof["reduction"]), _triple(result)))

    def solution(self, r):
        d, = _array(c_int64, [r["d"]])
        period = _array(c_int64, r["period"])
        pairs = r["convergents"]
        if any(len(pair) != 2 for pair in pairs):
            raise ValueError("expected convergent pairs")
        flat = _array(c_int64, [z for pair in pairs for z in pair], 2 * len(pairs))
        _checked(self.lib.check_pell(
            d, period, len(period), flat, len(pairs), _pair(r["positive"]),
            None if r["negative"] == [] else _pair(r["negative"])))

    def polynomial(self, n, coefficients):
        n, = _array(c_int32, [n])
        coeff = _array(c_int32, coefficients)
        _checked(self.lib.check_cyclotomic(n, coeff, len(coeff)))

    def rationals(self, records):
        if len(records) != 31 or any(type(r["numerator"]) is not int for r in records):
            raise ValueError("expected 31 Bernoulli numerators")
        nums = (c_char_p * 31)(*(str(r["numerator"]).encode("ascii") for r in records))
        dens = _array(c_uint32, [r["denominator"] for r in records])
        _checked(self.lib.check_bernoulli(nums, dens))

    def cross_check(self, bundle):
        """Recheck arithmetic after the Python reader validates schema and coverage."""
        rationals = [r for r in bundle if r["kind"] == "bernoulli"]
        self.rationals(rationals)
        for r in bundle:
            kind = r["kind"]
            if kind == "class_group":
                if self.forms(r["d"]) != r["forms"]:
                    raise ValueError("different native representatives")
                for i, f in enumerate(r["forms"]):
                    for j, g in enumerate(r["forms"]):
                        result = r["forms"][r["table"][i][j]]
                        self.product(f, g, r["witnesses"][i][j], result)
            elif kind == "factorization":
                targets = [n for n, _ in r["obstructions"]]
                if any(self.batch("norms", 0, targets)):
                    raise ValueError("claimed norm obstruction has a solution")
            elif kind == "pell":
                self.solution(r)
                if r["binary64"]:
                    x, y, z = r["binary64"]["false_positive"]
                    if self.residual(r["d"], x, y) != z:
                        raise ValueError("different native Pell residual")
            elif kind == "cyclotomic":
                self.polynomial(r["n"], r["coefficients"])
            elif kind == "kummer":
                for k, residue in r["residues"]:
                    num = str(rationals[k // 2]["numerator"]).encode("ascii")
                    if self.lib.kummer_residue(num, r["n"]) != residue:
                        raise ValueError("different native Bernoulli residue")
