"""Sparse polynomials. The current coefficient field and arity are record-local."""

import re
from fractions import Fraction
from math import gcd, isqrt


def check(condition, message):
    if not condition:
        raise ValueError(message)


def nat(s, maximum):
    check(re.fullmatch(r"0|[1-9][0-9]*", s) and len(s) <= len(str(maximum))
          and int(s) <= maximum, "invalid natural number")
    return int(s)


def ring(n, p=0):
    global _n, _p
    check(type(n) is int and type(p) is int, "integer ring parameters")
    check(1 <= n <= 32, "variable count")
    check(p == 0 or (2 <= p <= 65521 and
                     all(p % d for d in range(2, isqrt(p) + 1))), "field")
    _n, _p = n, p


def nvars():
    return _n


def modulus():
    return _p


def coefficient(c):
    check(isinstance(c, (int, Fraction)), "non-exact coefficient")
    if not _p:
        return Fraction(c)
    return Fraction(c.numerator * pow(c.denominator, -1, _p) % _p)


def rational(token):
    parts = token.split("/")
    check(len(parts) == 2, "expected fraction")
    a, b = parts
    m = (1 << 127) - 1
    x = -nat(a[1:], m) if a.startswith("-") else nat(a, m)
    y = nat(b, m)
    check(a != "-0" and y > 0 and gcd(x, y) == 1, "noncanonical fraction")
    check(not _p or (y == 1 and 0 <= x < _p), "field residue")
    return Fraction(x, y)


def fraction_text(c):
    return f"{c.numerator}/{c.denominator}"


class Poly(dict):
    """Values are treated as immutable. Zero is the empty mapping."""

    def __init__(self, terms=None):
        super().__init__()
        for e, v in (terms or {}).items():
            check(len(e) == _n and all(type(i) is int for i in e)
                  and min(e) >= 0 and max(e) <= 65535,
                  "monomial out of range")
            c = coefficient(v)
            if c:
                self[e] = c

    def __add__(self, other):
        terms = dict(self)
        for e, c in as_poly(other).items():
            terms[e] = terms.get(e, 0) + c
        return Poly(terms)

    __radd__ = __add__

    def __neg__(self):
        return Poly({e: -c for e, c in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        terms = {}
        other = as_poly(other)
        check(len(self) * len(other) <= 131072, "product too large")
        for a, c in self.items():
            for b, d in other.items():
                e = tuple(i + j for i, j in zip(a, b))
                terms[e] = terms.get(e, 0) + c * d
        return Poly(terms)

    __rmul__ = __mul__

    def __pow__(self, k):
        check(isinstance(k, int) and k >= 0, "exponent")
        a, b = const(1), self
        while k:
            if k & 1:
                a = a * b
            k >>= 1
            if k:
                b = b * b
        return a

    def degree(self):
        return max(map(sum, self), default=-1)


def as_poly(x):
    return x if isinstance(x, Poly) else const(x)


def const(value):
    return Poly({(0,) * _n: value})


def var(i):
    check(type(i) is int and 0 <= i < _n, "variable")
    return Poly({tuple(int(j == i) for j in range(_n)): 1})


def exact_div(a, b):
    check(b, "division by zero")
    result = {}
    lead = max(b)
    while a:
        top = max(a)
        e = tuple(i - j for i, j in zip(top, lead))
        check(min(e) >= 0, "inexact division")
        result[e] = coefficient(a[top] / b[lead])
        a = a - Poly({e: result[e]}) * b
    return Poly(result)


def parse(s):
    if s == "0":
        return Poly()
    terms = {}
    prev = None
    for term in s.split(";"):
        c, exp = term.split(":")
        e = tuple(nat(t, 65535) for t in exp.split(","))
        check(len(e) == _n and (prev is None or prev > e), "term ordering")
        terms[e] = rational(c)
        check(terms[e], "zero term")
        prev = e
    return Poly(terms)


def fmt(poly):
    return ";".join(f"{fraction_text(poly[e])}:" + ",".join(map(str, e))
                    for e in sorted(poly, reverse=True)) or "0"


class Reader:
    def __init__(self, data):
        check(len(data) <= 16777216 and data.endswith(b"\n"), "size or final LF")
        check(all(b == 10 or 32 <= b <= 126 for b in data), "invalid input byte")
        lines = data.decode("ascii")[:-1].split("\n")
        check(lines[0] == "CERT1", "version")
        self.lines = lines
        self.line = 1

    def next(self, tag, count):
        check(self.line < len(self.lines), "unexpected end")
        tokens = self.lines[self.line].split(" ")
        self.line += 1
        check(len(tokens) == count + 1 and tokens[0] == tag and all(tokens),
              f"expected {tag} with {count} arguments")
        return tokens[1:]

    def records(self):
        seen = set()
        while self.line < len(self.lines):
            kind, name, size, field = self.next("@", 4)
            for token in (kind, name):
                check(re.fullmatch(r"[a-zA-Z0-9_-]{1,64}", token), "invalid identifier")
            check(name not in seen and len(seen) < 4096, "duplicate or excess records")
            seen.add(name)
            ring(nat(size, 32), nat(field, 65521))
            yield kind, name
            self.next("end", 0)
        check(seen, "empty corpus")
