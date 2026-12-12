"""Exact Hoffman coordinates, in increasing order of summation indices."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache, lru_cache
from itertools import product
from math import gcd, isqrt, lcm
import os
from pathlib import Path
import subprocess
from types import MappingProxyType


LIMIT = 12
PRIMES = (2147483647, 1000000007, 1000000009, 998244353, 1004535809)


def dimension(w):
    if w < 0:
        return 0
    a, b, c = 0, 0, 1
    for _ in range(w):
        a, b, c = b, c, a + b
    return c


def encode(index):
    return "".join("1" + "0" * (k - 1) for k in index)


def decode(bits):
    return tuple(len(run) + 1 for run in bits.split("1")[1:])


@cache
def indices(w):
    if type(w) is not int or not 0 <= w <= LIMIT:
        raise ValueError(f"weight must be in 0..{LIMIT}")
    if w == 0:
        return ((),)
    if w == 1:
        return ()
    return tuple(decode("1" + "".join(t) + "0") for t in product("01", repeat=w - 2))


@cache
def dual(index):
    return decode(encode(index)[::-1].translate(str.maketrans("01", "10")))


@lru_cache(maxsize=2048)
def merge(u, v, stuffle):
    """Products with multiplicities. Binary strings shuffle, index tuples stuffle."""
    if not u or not v:
        return Counter({u + v: 1})
    terms = Counter()
    for a, b in ((u, v), (v, u)):
        for suffix, mult in merge(a[1:], b, stuffle).items():
            terms[a[:1] + suffix] += mult
    if stuffle:
        for suffix, mult in merge(u[1:], v[1:], True).items():
            terms[(u[0] + v[0],) + suffix] += mult
    return terms


def relations(w):
    """Duality, finite double shuffle and the regularized product by (1)."""
    for u in indices(w):
        if u < dual(u):
            yield {u: 1, dual(u): -1}
    for k in range(1, w // 2 + 1):
        left = ((1,),) if k == 1 else indices(k)
        for u in left:
            for v in indices(w - k):
                if k == w - k and u > v:
                    continue
                row = Counter({decode(a): n for a, n in merge(encode(u), encode(v), False).items()})
                row.subtract(merge(u, v, True))
                relation = {a: n for a, n in row.items() if n}
                if any(a[-1] < 2 for a in relation):
                    raise ArithmeticError("regularization did not cancel the divergent term")
                yield relation


def _rational(r, m):
    """Rational reconstruction in the symmetric box |numerator|, denominator <= sqrt(m/2)."""
    bound = isqrt(m // 2)
    a, b, s, t = m, r, 0, 1
    while b > bound:
        q, rem = divmod(a, b)
        a, b, s, t = b, rem, t, s - q * t
    if abs(t) > bound or gcd(t, b) != 1 or gcd(t, m) != 1 or (b - t * r) % m:
        raise ArithmeticError("failed rational reconstruction")
    return Fraction(b, t)


def _lift(w, basis):
    exe = Path(os.getenv("ENGINE_BIN", Path(__file__).parent)).resolve() / "hoffman"
    lines = iter(subprocess.check_output([exe, str(w)], text=True).splitlines())
    data = {u: [0] * len(basis) for u in indices(w)}
    modulus = 1
    for p in PRIMES:
        scale = pow(modulus, -1, p)
        if list(map(int, next(lines).split())) != [p] + [int(encode(u), 2) for u in basis]:
            raise ArithmeticError("unexpected prime or basis")
        for u, row in data.items():
            word, *values = map(int, next(lines).split())
            if word != int(encode(u), 2) or len(values) != len(basis):
                raise ArithmeticError("unexpected index or coordinate count")
            for j, value in enumerate(values):
                if not 0 <= value < p:
                    raise ArithmeticError("invalid residue")
                row[j] += modulus * ((value - row[j]) * scale % p)
        modulus *= p
    if next(lines, None) is not None:
        raise ArithmeticError("trailing data")
    return {u: tuple(_rational(x, modulus) for x in row) for u, row in data.items()}


def _pivot(row, shifts, pivots, mask):
    """Independent rank lower bound modulo 127, packed in 14-bit lanes."""
    # Each lane holds a residue 0..127 (127 also represents zero).
    # A scaled addition fits because 127 + 126*127 < 2**14. Fold twice using 2**7 = 1 mod 127.
    x = sum((n % 127) << shifts[u] for u, n in row.items() if u in shifts)
    for shift in range(0, 14 * len(shifts), 14):
        a = (x >> shift) & 127
        if a in (0, 127):
            continue
        if shift not in pivots:
            pivots[shift] = x, pow(a, -1, 127)
            return
        y, inverse = pivots[shift]
        x += (-a * inverse % 127) * y
        x = (x & mask) + ((x >> 7) & mask)
        x = (x & mask) + ((x >> 7) & mask)


def verify(w, basis, rows):
    """Check every coordinate against independently generated relations after clearing denominators."""
    expected = tuple(u for u in indices(w) if set(u) <= {2, 3})
    if basis != expected or len(basis) != dimension(w):
        raise ArithmeticError("unexpected Hoffman basis")
    if set(rows) != set(indices(w)) or any(len(v) != len(basis) for v in rows.values()):
        raise ArithmeticError("unexpected table shape")
    for b in basis:
        if rows[b] != tuple(int(b == u) for u in basis):
            raise ArithmeticError("basis coordinates are not the identity")
    scale = lcm(*(v.denominator for row in rows.values() for v in row))
    integers = {u: tuple(x.numerator * (scale // x.denominator) for x in row) for u, row in rows.items()}
    unknowns = [u for u in indices(w) if u not in basis]
    shifts = {u: 14 * i for i, u in enumerate(unknowns)}
    mask = sum(127 << shift for shift in shifts.values())
    pivots = {}
    for relation in relations(w):
        if len(pivots) < len(shifts):
            _pivot(relation, shifts, pivots, mask)
        terms = [(integers[u], n) for u, n in relation.items()]
        if any(sum(r[i] * n for r, n in terms) for i in range(len(basis))):
            raise ArithmeticError("nonzero exact residual")
    if len(pivots) != len(shifts):
        raise ArithmeticError("relation rank below target")


@cache
def table(w):
    """Return the ordered Hoffman basis and read-only coordinate map for a weight."""
    basis = tuple(u for u in indices(w) if set(u) <= {2, 3})
    rows = _lift(w, basis) if w >= 2 else {u: (Fraction(1),) for u in indices(w)}
    verify(w, basis, rows)
    return basis, MappingProxyType(rows)


def normal_form(index):
    """Return nonzero rational coefficients keyed by Hoffman words."""
    index = tuple(index)
    if any(type(k) is not int or k < 1 for k in index) or (index and index[-1] < 2):
        raise ValueError("positive integer indices ending in at least 2 required")
    basis, rows = table(sum(index))
    return {u: c for u, c in zip(basis, rows[index]) if c}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=int, nargs="*")
    args = parser.parse_args()
    try:
        for word, coefficient in normal_form(args.index).items():
            print(f"{coefficient} * zeta{word}")
    except ValueError as error:
        parser.error(str(error))
