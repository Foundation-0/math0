"""Strict representations shared by the Python certificate readers."""

from fractions import Fraction
from math import gcd


class Invalid(ValueError):
    """A malformed instance, invalid witness or unsupported record."""


def require(condition, message):
    if not condition:
        raise Invalid(message)


def fields(obj, *names):
    require(type(obj) is dict and obj.keys() == set(names), "unexpected or missing field")


def integer(x, lo=0, hi=None):
    require(type(x) is int, "expected an integer")
    require(x >= lo and (hi is None or x <= hi), "integer out of range")
    return x


def rational(x):
    """Read a JSON integer or a reduced p/q with q > 1, without rounding."""
    if type(x) is int:
        return Fraction(x)
    require(type(x) is str and x.count("/") == 1, "expected an exact rational")
    num, den = x.split("/")
    try:
        p, q = int(num), int(den)
    except ValueError as exc:
        raise Invalid("malformed rational") from exc
    require(q > 1 and gcd(p, q) == 1, "expected a non-integral reduced fraction")
    require(x == f"{p}/{q}", "noncanonical fraction")
    return Fraction(p, q)


def encode(x):
    """Encode an exact number in the same format."""
    require(type(x) in (int, Fraction), "inexact number")
    return x.numerator if x.denominator == 1 else str(x)


def vertices(x, n):
    require(type(x) is list, "expected a vertex list")
    result = {integer(v, 0, n - 1) for v in x}
    require(len(x) == len(result), "duplicate vertex")
    return result


def edges(x, n, directed=False):
    """Preserve orientation and order for parallel arrays of edge attributes."""
    require(type(x) is list, "expected an edge list")
    result = []
    seen = set()
    for pair in x:
        require(type(pair) is list and len(pair) == 2, "expected a vertex pair")
        u, v = (integer(i, 0, n - 1) for i in pair)
        require(u != v, "loop")
        key = (u, v) if directed or u < v else (v, u)
        require(key not in seen, "duplicate edge")
        seen.add(key)
        result.append((u, v))
    return result
