"""Export checked data and additional arithmetic challenges to the C11 reader."""

from array import array
from hashlib import shake_256
from itertools import accumulate
from math import isqrt, prod
import sys

from stirling import COMPOSITES, PRIMES

P = 2**61 - 1
BELL_ROWS = 512
HARPER_ROWS = 2048


def _check_prime():
    # A unit of order P - 1 accounts for every non-zero residue, so P is prime.
    factors = (2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321)
    if prod(factors) != P - 1 or pow(37, P - 1, P) != 1:
        raise ValueError("invalid order certificate")
    for q in set(factors):
        if q < 2 or any(q % j == 0 for j in range(2, isqrt(q) + 1)):
            raise ValueError("invalid prime factor")
        if pow(37, (P - 1) // q, P) == 1:
            raise ValueError("order is too small")


def _words(stream, values):
    words = array("Q", values)
    if words.itemsize != 8:
        raise RuntimeError("expected eight-byte unsigned words")
    if sys.byteorder != "little":
        words.byteswap()
    stream.write(words.tobytes())


def _numbers(label, count, modulus):
    # Deterministic test operands. No statistical property is assumed.
    raw = shake_256(label.encode("ascii")).digest(16 * count)
    return [int.from_bytes(raw[i:i+16], "little") % modulus
            for i in range(0, len(raw), 16)]


def _scaled_pair(stream, left, right, variants, label):
    """Conjugation by a diagonal unit preserves both inverse products."""
    n = len(left)
    stride = (n + 7) // 8 * 8
    for v in range(variants):
        d = ([1] * n if v == 0 else
             [1 + x for x in _numbers(f"{label}/{v}", n, P - 1)])
        inv = [pow(x, -1, P) for x in d]
        for table in (left, right):
            for i, row in enumerate(table):
                values = [x * d[i] * inv[j] % P for j, x in enumerate(row[:i+1])]
                _words(stream, values + [0] * (stride - i - 1))


def _dense(stream):
    """A non-inverse pair stresses large residues and non-zero outputs."""
    n, stride = 33, 40
    edges = [0, 1, 2**29, 2**31 - 1, 2**32, P - 2, P - 1]
    matrices = []
    for label in ("left", "right"):
        values = iter(_numbers(label, n * n, P))
        table = []
        for i in range(n):
            row = [next(values) if (i + j) % 3 else edges[(i - j) % len(edges)]
                   for j in range(i + 1)]
            row[i] = P - 1
            table.append(row + [0] * (stride - i - 1))
            _words(stream, table[-1])
        matrices.append(table)
    for a, b in (matrices, reversed(matrices)):
        for i in range(n):
            _words(stream, (sum(a[i][k] * b[k][j] for k in range(n)) % P
                            for j in range(stride)))


def _bell(stream, tables):
    # Extend the checked prefix by the Bell triangle, with unbounded integers.
    row, bell = [1], [1]
    for _ in range(BELL_ROWS - 1 + max(PRIMES)):
        row = list(accumulate([row[-1], *row]))
        bell.append(row[0])
    if bell[:len(tables["bell"])] != tables["bell"]:
        raise ValueError("Bell triangle mismatch")
    rows = []
    for p in PRIMES + COMPOSITES:
        for n in range(BELL_ROWS):
            x, y, z = bell[n+p], bell[n], bell[n+1]
            residue = (x - y - z) % p
            if p in PRIMES and residue:
                raise ValueError("unexpected prime residual")
            rows.append((x % p, y % p, z % p, p, residue))
    # Extra changes of modulus within SIMD blocks, including the upper limit.
    for i in range(BELL_ROWS):
        p = (2, 3, 7, 11, 2**32 - 1, 2**32 + 1, P - 1, P)[i % 8]
        x, y, z = _numbers(f"residues/{i}", 3, p)
        if i < 16:
            x, y, z = (0, p-1, p-1) if i < 8 else (p-1, 0, 0)
        rows.append((x, y, z, p, (x - y - z) % p))
    for plane in zip(*rows):
        _words(stream, plane)


def _harper(stream, tables):
    triples = [row[k-1:k+2] for name in ("S", "c")
               for row in tables[name] for k in range(1, len(row)-1)]
    triples.extend(row[:3] for _, _, row in tables["valleys"])
    limit = 2**90 - 1
    for i in range(HARPER_ROWS - len(triples)):
        a, b, c = _numbers(f"digits/{i}", 3, limit + 1)
        x = limit - 1 if i < 4 else 1 + b % (limit - 1)
        # Include exact ties and differences of one at nearly full precision.
        triples.append(((x, x, x), (x - 1, x, x + 1), (x, x - 1, x),
                        (a, b, c))[i % 4])
    for column in zip(*triples):
        if not all(0 <= x <= limit for x in column):
            raise ValueError("Harper input exceeds three limbs")
        for shift in (0, 30, 60):
            _words(stream, ((x >> shift) & (2**30 - 1) for x in column))
    _words(stream, (int(b*b > a*c) for a, b, c in triples))


def write(stream, tables, orders):
    _check_prime()
    stream.write(b"SBICv001")
    _scaled_pair(stream, tables["s"], tables["S"], 48, "stirling")
    for order in orders:
        # Reverse the linear extension to use the lower triangular kernel.
        zeta, mu = ([[*reversed(row)] for row in reversed(order[key])] for key in ("zeta", "mu"))
        _scaled_pair(stream, zeta, mu, 4, order["kind"] + str(order["n"]))
    _dense(stream)
    _bell(stream, tables)
    _harper(stream, tables)
