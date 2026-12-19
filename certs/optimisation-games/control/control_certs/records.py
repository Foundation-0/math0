"""Canonical finite records. Invalid evidence raises ValueError."""

import re
from fractions import Fraction as F
from itertools import product

from .interval import corners, imaginary_parts, kharitonov, segment_minimum
from .polynomial import hurwitz, hurwitz_minors, schur
from .state import verify_state

LIMIT = 16384
_RATIONAL = re.compile(r"-?[0-9]{1,39}(?:/[0-9]{1,39})?")
_MAX = 2**127 - 1


def _check(condition, reason):
    if not condition:
        raise ValueError(reason)


class Reader:
    def __init__(self, fields):
        self.fields = iter(fields)

    def q(self):
        s = next(self.fields, "")
        _check(_RATIONAL.fullmatch(s), "expected a rational")
        top, _, bottom = s.partition("/")
        _check(bottom != "0" and (not bottom or not bottom.startswith("0")), "denominator")
        x = F(int(top), int(bottom or "1"))
        _check(str(x) == s, "noncanonical number")
        _check(max(abs(x.numerator), x.denominator) <= _MAX, "input out of range")
        return x

    def integer(self, lo, hi):
        x = self.q()
        _check(x.denominator == 1 and lo <= x <= hi, "integer outside domain")
        return int(x)

    def vector(self, size):
        return tuple(self.q() for _ in range(size))

    def bit(self):
        return bool(self.integer(0, 1))


def _box(r):
    n = r.integer(1, 8)
    lo, hi = r.vector(n + 1), r.vector(n + 1)
    flags = kharitonov(lo, hi)
    _check(flags == tuple(r.bit() for _ in range(4)), "corner claim")
    count = sum(hurwitz(v) for v in product(*zip(lo, hi, strict=True)))
    size = 2**(n + 1)
    _check(r.integer(0, size) == count, "vertex count")
    _check((count == size) == all(flags), "corner theorem disagreement")
    index, w2 = r.integer(0, 4), r.q()
    if index:
        a = corners(lo, hi)[index - 1]
        _check(imaginary_parts(a, w2) == (0, 0), "no crossing at this frequency")
    else:
        _check(w2 == 0, "missing crossing index")


def _segment(tag, r):
    lo, hi = r.vector(4), r.vector(4)
    minimum, _ = segment_minimum(lo, hi)
    _check(minimum == r.q() and (minimum > 0 if tag == "SEG" else minimum < 0),
           "wrong segment minimum")
    _check(hurwitz(lo) and hurwitz(hi), "unstable endpoint")
    flags = kharitonov(lo, hi)
    _check(not all(flags) and flags == tuple(r.bit() for _ in range(4)), "box claim")


def _edge(r):
    d, a, rounded = r.q(), r.vector(4), r.vector(4)
    scale = 2**16
    _check(abs(d) == F(1, 2**39), "damping")
    _check(a == (scale**3, scale**2 + scale*d, scale+d, 1), "factorization")
    _check(rounded == (scale**3, scale**2, scale, 1), "rounded companions")
    for x, y in zip(a, rounded, strict=True):
        _check(abs(x-y) * 2**54 < y, "outside binary64 rounding cell")
    _check(hurwitz(a) == (d > 0) == r.bit(), "edge verdict")
    _check(not hurwitz(rounded) and imaginary_parts(rounded, scale**2) == (0, 0),
           "missing boundary root")


def _flip(r):
    c, x, stored, before, after = r.vector(5)
    _check(c in (4, 5) and 1 < x < 2, "cubic domain")
    # Nearest integer scaled significand, excluding ties.
    lower, fraction = divmod(x * 2**52, 1)
    _check(fraction != F(1, 2), "rounding midpoint")
    _check(stored == F(lower + (fraction > F(1, 2)), 2**52), "rounding failed")
    p, q = (c, x, 3, 1), (c, stored, 3, 1)
    _check((before, after) == (hurwitz_minors(p)[1], hurwitz_minors(q)[1]),
           "second determinants")
    _check(before * after < 0 and hurwitz(p) != hurwitz(q), "no strict reversal")
    _check(abs(before) == F(1, 2**55) and abs(after) == F(1, 2**52), "wrong margins")

    # Real-part extraction for this pair of rounded companions. The shift
    # t = lambda+3 gives t^3-6t^2+(9+stored)t-after = 0.
    d, n = r.integer(1, _MAX), r.integer(2**52 + 1, 2**53 - 1)
    h = 9 + stored
    derivative = F(d, 2**52)
    _check(d % 8 == 0 and abs(h - derivative) < F(1, 2**50), "derivative rounding")
    step = F(n, 2**108) * (1 if after > 0 else -1)
    _check(abs(step - after / derivative) < F(1, 2**109), "Newton rounding")
    _check(abs(step - after / h) < F(1, 2**110), "insufficient accuracy")
    _check((-step / 2 < 0) != hurwitz(p), "wrong companion reversal")


def verify_line(line: bytes) -> None:
    """Verify one canonical ASCII record, including its final LF."""
    _check(type(line) is bytes and line.endswith(b"\n") and len(line) <= LIMIT + 1,
           "record framing")
    body = line[:-1]
    _check(all(32 <= b <= 126 for b in body), "expected printable ASCII")
    tag, *fields = body.decode("ascii").split(" ")
    r = Reader(fields)
    if tag in ("CT", "DT"):
        a = r.vector(r.integer(1, 10) + 1)
        decide = hurwitz if tag == "CT" else schur
        _check(decide(a) == r.bit(), "wrong stability claim")
    elif tag == "BOX":
        _box(r)
    elif tag in ("SEG", "DIP"):
        _segment(tag, r)
    elif tag == "EDGE":
        _edge(r)
    elif tag == "FLIP":
        _flip(r)
    else:
        _check(verify_state(tag, r), "unknown certificate")
    _check(next(r.fields, None) is None, "extra field")
