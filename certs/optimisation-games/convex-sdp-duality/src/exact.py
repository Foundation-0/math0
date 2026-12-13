"""Small exact linear algebra primitives. All public matrices are row-major."""

from fractions import Fraction
import re


class ExactExtension:
    """Marker for the suite's ordered algebraic number fields."""

    __slots__ = ()


def _exact(x):
    return type(x) in (int, Fraction) or isinstance(x, ExactExtension)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def encode(q):
    check(type(q) in (int, Fraction), "expected an exact rational")
    return str(q)


def decode(s):
    """Only the unique reduced n or n/d spelling is valid on the wire."""
    check(type(s) is str and 0 < len(s) <= 160 and s.isascii(), "bad rational")
    check(re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", s), "invalid rational spelling")
    try:
        q = Fraction(s)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("invalid rational") from exc
    check(str(q) == s, "noncanonical rational")
    return q


def square(a, n):
    check(type(a) is list and len(a) == n and n > 0 and
          all(type(row) is list and len(row) == n for row in a), "bad matrix shape")


def _symmetric(a):
    check(type(a) is list, "expected a matrix")
    n = len(a)
    square(a, n)
    check(all(_exact(x) for row in a for x in row), "inexact scalar")
    check(all(a[i][j] == a[j][i] for i in range(n) for j in range(i)), "asymmetric matrix")
    return n


def ldl(a):
    """Generate an LDLᵀ witness by residual elimination over an ordered field."""
    n = _symmetric(a)
    r = [[Fraction(x) if type(x) is int else x for x in row] for row in a]
    lower = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    d = []
    for j in range(n):
        pivot = r[j][j]
        check(pivot >= 0, "negative pivot")
        d.append(pivot)
        if pivot == 0:
            check(all(r[i][j] == 0 for i in range(j+1, n)), "nonzero column at zero pivot")
            continue
        for i in range(j+1, n):
            lower[i][j] = r[i][j] / pivot
            for k in range(j+1, n):
                r[i][k] -= lower[i][j] * r[j][k]
    return lower, d


def verify_ldl(a, lower, d):
    """Check a supplied witness by entrywise reconstruction, without elimination."""
    n = _symmetric(a)
    square(lower, n)
    check(type(d) is list and len(d) == n, "wrong diagonal size")
    check(all(_exact(x) for row in lower + [d] for x in row),
          "inexact scalar")
    check(all(x >= 0 for x in d), "negative diagonal weight")
    for i in range(n):
        check(lower[i][i] == 1 and all(x == 0 for x in lower[i][i+1:]), "not unit lower")
        for j in range(i+1):
            v = sum(lower[i][k] * d[k] * lower[j][k] for k in range(j+1))
            check(v == a[i][j], "LDL reconstruction mismatch")
