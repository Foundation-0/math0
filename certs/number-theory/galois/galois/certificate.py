"""Fixed mathematical problems, deterministic derivation and strict verification."""

from math import isqrt

from .finite import factors, shape
from .periods import rows as period_rows
from .poly import discriminant, square
from .proofs import CYCLES, classify_small, odd_part, quartic, _quintic

# Only inputs and witness primes are pinned. No group labels or answers.
CASES = (
    ("sqrt2", (-2, 0, 1), (3, 7)),
    ("real9", (-1, -3, 0, 1), (2, 17)),
    ("cube", (-2, 0, 0, 1), (5, 7, 31)),
    ("angle", (-1, -6, 0, 8), (5, 17)),
    ("gold", (5, 0, -5, 0, 1), (3, 11, 19)),
    ("biquad", (1, 0, -10, 0, 1), (5, 23)),
    ("fourth", (-2, 0, 0, 0, 1), (3, 5, 7, 73)),
    ("tetra", (12, 8, 0, 0, 1), (5, 17, 71)),
    ("mixed", (-1, -1, 0, 0, 1), (2, 7, 17, 71, 83)),
    ("gold2", (5, 5, 0, 0, 1), (2, 19, 31)),
    ("fourth2", (1, 6, -7, 0, 1), (5, 11, 19, 23)),
    ("trin1", (-1, -1, 0, 0, 0, 1), (3, 2)),
    ("trin2", (2, -4, 0, 0, 0, 1), (3, 7)),
    ("trin3", (3, -6, 0, 0, 0, 1), (5, 11, 17)),
    ("even", (16, 20, 0, 0, 0, 1), (3, 7, 23)),
    ("even2", (-2, -1, 2, 2, 0, 1), (3, 13, 43)),
    ("real11", (1, 3, -3, -4, 1, 1), (2, 23)),
    ("pent", (12, -5, 0, 0, 0, 1), (7, 3, 127)),
    ("fifth", (-2, 0, 0, 0, 0, 1), (11, 3, 19, 151)),
)
LIMIT = 16384


def _pack(parts):
    yield len(parts)
    for g in parts:
        yield len(g)-1
        yield from g


def _case(label, f, primes):
    n = len(f)-1
    yield "POLY", label, n, *f
    d = discriminant(f)
    yield "DISC", d, isqrt(abs(d)), int(square(d))
    shapes = set()
    for p in primes:
        if d % p == 0 or f[-1] % p == 0:
            raise ValueError("bad witness prime")
        parts = factors(f, p)
        shapes.add(shape(parts))
        yield "MOD", p, *_pack(parts)
    if n == 4:
        group, h, parts, block = quartic(f)
        yield "RES3", *h
        yield "ZFACT", *_pack(parts)
        yield "BLOCK", block
    elif n == 5:
        group, h, roots, tower = _quintic(f, shapes)
        yield "CAYLEY", *h
        yield "ROOTS", len(roots), *roots
        if tower:
            yield tower
    else:
        group = classify_small(f)
        if str(n) not in shapes:
            raise ValueError("missing full cycle")
    if not shapes <= CYCLES[group]:
        raise ValueError("forbidden cycle shape")
    yield "GROUP", group, int(group not in ("S5", "A5"))
    if label in ("cube", "angle"):
        if odd_part(n) == 1:
            raise ValueError("no degree obstruction")
        yield "WANTZEL", label, n, odd_part(n)


def rows():
    yield "GALOIS 1"
    for case in CASES:
        for row in _case(*case):
            yield " ".join(map(str, row))
    yield from period_rows()
    yield "END"


def generate():
    return "".join(row + "\n" for row in rows()).encode("ascii")


class Verifier:
    """Recompute once per batch. There is one canonical encoding of every row."""

    def __init__(self):
        self.expected = tuple(row.encode("ascii") + b"\n" for row in rows())

    def check(self, data):
        if type(data) is not bytes or not 0 < len(data) <= LIMIT:
            raise ValueError("expected nonempty bounded bytes")
        lines = data.splitlines(keepends=True)
        if len(lines) != len(self.expected):
            raise ValueError("wrong row count")
        for i, (line, target) in enumerate(zip(lines, self.expected), 1):
            if line != target:
                raise ValueError(f"incorrect record at line {i}")
