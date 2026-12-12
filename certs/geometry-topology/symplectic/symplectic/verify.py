"""Fail-closed reader for the versioned, line-oriented certificate format."""

from fractions import Fraction as Q
import re

from . import flow, quantum, spectrum
from .matrix import (J, bareiss, matvec, mul, omega, projection_area_sq,
                     symplectic, transpose)

LIMIT = (1 << 127) - 1
MAX_BYTES = 257 * 16384
_NAME = re.compile(r"[a-z][a-z0-9_]{0,39}")
_RATIONAL = re.compile(r"-?[0-9]{1,39}(/[0-9]{1,39})?")


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Reader:
    """Consume exactly one record, requiring canonical reduced fractions."""

    def __init__(self, tokens):
        self.tokens = iter(tokens)

    def scalar(self):
        text = next(self.tokens, "")
        require(_RATIONAL.fullmatch(text), "missing or malformed scalar")
        value = Q(text)
        require(str(value) == text and abs(value.numerator) <= LIMIT
                and value.denominator <= LIMIT, "noncanonical or oversized scalar")
        return value

    def number(self, low, high):
        x = self.scalar()
        require(x.denominator == 1 and low <= x <= high, "expected bounded integer")
        return int(x)

    def vector(self, n):
        return tuple(self.scalar() for _ in range(n))

    def matrix(self, n):
        return tuple(self.vector(n) for _ in range(n))

    def dimension(self):
        d = self.number(2, 8)
        require(d % 2 == 0, "expected even dimension")
        return d

    def expect(self, *values):
        for x in values:
            require(self.scalar() == x, "incorrect claim")

    def done(self):
        require(next(self.tokens, None) is None, "unexpected trailing field")


def _group(r):
    d = r.dimension()
    s, u, v = r.matrix(d), r.vector(d), r.vector(d)
    require(symplectic(s), "not symplectic")
    j = J(d//2)
    require(mul(s, mul(j, transpose(s))) == j, "Poisson tensor")
    value = omega(u, v)
    for a in (s, transpose(s)):
        require(omega(matvec(a, u), matvec(a, v)) == value, "pairing")
    r.expect(bareiss(s), value)
    for i in range(d//2):
        r.expect(projection_area_sq(s, i))


def _williamson(r):
    d = r.dimension()
    v = r.matrix(d)
    spectrum.ldl(v)
    p = spectrum.characteristic(v)
    r.expect(*p)
    bound = 2 + max(abs(x) for x in p[1:])
    count = spectrum.sturm_count(p, 0, bound)
    require(1 <= count <= d//2, "positive spectrum")
    r.expect(count)
    previous = Q(0)
    for _ in range(count):
        lo, hi = r.vector(2)
        require(previous <= lo < hi and spectrum.evaluate(p, lo)
                and spectrum.evaluate(p, hi), "invalid isolation interval")
        require(spectrum.sturm_count(p, lo, hi) == 1, "failed root isolation")
        previous = hi
    if r.number(0, 1):
        s, nu = r.matrix(d), r.vector(d//2)
        require(spectrum.williamson(v, s, nu) and all(spectrum.evaluate(p, x) == 0 for x in nu),
                "Williamson basis or spectrum")


def _uncertainty(r, v):
    spectrum.ldl(v)
    p = spectrum.characteristic(v)
    hits = spectrum.sturm_count(p, 0, Q(1, 2))
    psd = quantum.physical(v)
    require(psd == (hits == 0), "uncertainty decisions disagree")
    r.expect(*p, hits, int(psd))
    return psd


def _quantum(r):
    d = r.dimension()
    v = r.matrix(d)
    a, b = r.vector(2)
    if a or b:
        require(d == 4 and a.denominator == b.denominator == 1 and v == quantum.tmsv(a, b),
                "squeezed covariance")
    if _uncertainty(r, v) and d == 4:
        pt = quantum.partial_transpose(v)
        if not _uncertainty(r, pt):
            w = tuple(r.vector(2) for _ in range(4))
            value = quantum.witness(pt, w)
            require(value < 0, "nonnegative witness")
            r.expect(value)


def _flow(r):
    method, n = r.number(0, 3), r.number(1, 4)
    k, h = r.matrix(n), r.scalar()
    t, d, positive = flow.step(method, k, h)
    r.expect(*sum(t, ()))
    r.expect(bareiss(t), sum(t[i][i] for i in range(2*n)), int(positive))
    r.expect(*sum(d, ()))
    steps = r.number(0, 100000)
    if steps:
        end, initial, final = flow.replay(method, t, d, r.vector(2*n), steps)
        r.expect(*end, initial, final)


def _yoshida(r):
    n = r.number(1, 2)
    for m in flow.yoshida(r.scalar(), n):
        for element in m:
            r.expect(*element)


_CHECKS = {"S": _group, "W": _williamson, "Q": _quantum, "F": _flow, "Y": _yoshida}


def verify(data):
    """Verify a complete bytes object. Produce output only on total success."""
    require(type(data) is bytes and 0 < len(data) <= MAX_BYTES, "expected bounded bytes")
    require(data.endswith(b"\n") and data.count(b"\n") <= 257, "framing")
    lines = data[:-1].decode("ascii").split("\n")
    require(all(len(line) < 16384 for line in lines), "oversized line")
    header = lines[0].split(" ")
    require(len(header) == 2 and header[0] == "SC1", "expected SC1")
    require(Reader(header[1:]).number(1, 256) == len(lines)-1, "record count")
    seen, output = set(), []
    for pos, line in enumerate(lines[1:], 2):
        fields = line.split(" ")
        require(len(fields) > 2 and fields[0] in _CHECKS, f"line {pos} invalid record")
        kind, name = fields[:2]
        require(_NAME.fullmatch(name) and name not in seen, f"line {pos} invalid label")
        seen.add(name)
        reader = Reader(fields[2:])
        try:
            _CHECKS[kind](reader)
            reader.done()
        except (ValueError, ArithmeticError) as exc:
            raise ValueError(f"line {pos} ({name}) {exc}") from exc
        output.append(f"OK {kind} {name}\n")
    return "".join(output).encode("ascii")
