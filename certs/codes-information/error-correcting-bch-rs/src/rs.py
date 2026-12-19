"""Exact evaluation Reed–Solomon codes. Polynomial coefficients start at x^0."""

from dataclasses import dataclass
from functools import reduce
from itertools import combinations
from math import comb
from operator import xor

if __package__:
    from .field import MUL, POINTS, inv, require
else:
    if __name__ == "__main__":
        import sys
        from pathlib import Path
        sys.path.insert(0, str(Path(__file__).resolve().parent))
    from field import MUL, POINTS, inv, require


class DecodeError(ValueError):
    """No consistent bounded-distance solution was found."""


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def add(a, b):
    out = list(a) + [0] * (len(b) - len(a))
    for i, x in enumerate(b):
        out[i] ^= x
    return trim(out)


def scale(a, c):
    return trim([MUL[c][x] for x in a])


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        row = MUL[x]
        for j, y in enumerate(b):
            out[i + j] ^= row[y]
    return trim(out)


def divide(a, b):
    """Return quotient and remainder. The zero polynomial is []."""
    if not b or not b[-1]:
        raise ZeroDivisionError("bad divisor")
    r = trim(list(a))
    q = [0] * (len(r) - len(b) + 1)
    reciprocal = inv(b[-1])
    while len(r) >= len(b):
        shift = len(r) - len(b)
        q[shift] = MUL[r[-1]][reciprocal]
        r = add(r, [0] * shift + scale(b, q[shift]))
    return q, r


def evaluate(a, x):
    v = 0
    for c in reversed(a):
        v = MUL[x][v] ^ c
    return v


def locator(points):
    result = [1]
    for x in points:
        result = multiply(result, [1, x])
    return result


def dot(a, b):
    return reduce(xor, (MUL[x][y] for x, y in zip(a, b, strict=True)), 0)


def product(values):
    acc = 1
    for x in values:
        acc = MUL[acc][x]
    return acc


def determinant(matrix):
    a = [list(row) for row in matrix]
    det = 1
    for j in range(len(a)):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return 0
        a[j], a[pivot] = a[pivot], a[j]
        det = MUL[det][a[j][j]]
        reciprocal = inv(a[j][j])
        for i in range(j + 1, len(a)):
            row = MUL[MUL[a[i][j]][reciprocal]]
            for c in range(j, len(a)):
                a[i][c] ^= row[a[j][c]]
    return det


def berlekamp_massey(s):
    """Shortest recurrence of a finite syndrome sequence, constant term one."""
    c, previous = [1], [1]
    length, shift, last = 0, 1, 1
    for i, symbol in enumerate(s):
        delta = symbol
        for j in range(1, min(i + 1, len(c))):
            delta ^= MUL[c[j]][s[i - j]]
        if delta == 0:
            shift += 1
            continue
        factor = MUL[delta][inv(last)]
        old = c
        c = add(c, [0] * shift + scale(previous, factor))
        if 2 * length <= i:
            previous, last = old, delta
            length, shift = i + 1 - length, 1
        else:
            shift += 1
    if len(c) != length + 1 or 2 * length > len(s):
        raise DecodeError("no admissible recurrence")
    return c


def sugiyama(s):
    """Partial extended Euclid on x^m and S. Return normalized (lambda, omega)."""
    m = len(s)
    a, b = [0] * m + [1], trim(list(s))
    u, v = [], [1]
    while b and 2 * (len(b) - 1) >= m:
        q, r = divide(a, b)
        a, b = b, r
        u, v = v, add(u, multiply(q, v))
    if not v or not v[0] or 2 * (len(v) - 1) > m or len(b) >= len(v):
        raise DecodeError("Euclidean degree or normalization failure")
    factor = inv(v[0])
    return scale(v, factor), scale(b, factor)


def valid_key(s, lam, omega):
    """Check canonical degrees and the full congruence modulo x^len(s)."""
    for coefficients in (s, lam, omega):
        if not isinstance(coefficients, (tuple, list, bytes, bytearray)):
            return False
        if any(type(c) is not int or not 0 <= c <= 255 for c in coefficients):
            return False
    omega = list(omega)
    return bool(lam and lam[0] == 1 and lam[-1] and len(lam) <= len(s) + 1
                and len(omega) < len(lam) and (not omega or omega[-1])
                and trim(multiply(s, lam)[:len(s)]) == omega)


def symbols(values, size):
    out = list(values)
    require(len(out) == size, "wrong symbol count")
    require(all(type(x) is int and 0 <= x <= 255 for x in out), "invalid symbol")
    return out


@dataclass(frozen=True)
class Decoded:
    word: tuple
    syndrome: tuple
    bm: tuple
    euclid: tuple
    locator: tuple
    evaluator: tuple
    positions: tuple
    magnitudes: tuple


class ReedSolomon:
    """Unweighted evaluations on the first n powers of 3, systematic at 0..k-1."""

    def __init__(self, n, k):
        require(type(n) is int and type(k) is int and 1 <= k < n <= 255, "invalid n,k")
        self.n, self.k, self.r = n, k, n - k
        self.x = POINTS[:n]
        self.weights = tuple(inv(product(a ^ b for b in self.x if b != a)) for a in self.x)
        rows = [self.weights]
        for _ in range(1, self.r):
            rows.append(tuple(MUL[w][x] for w, x in zip(rows[-1], self.x)))
        self.h = tuple(rows)
        # Barycentric interpolation. Each parity column evaluates k basis polynomials.
        xs = self.x[:k]
        denom = [inv(product(x ^ y for y in xs if y != x)) for x in xs]
        columns = []
        for z in self.x[k:]:
            numer = product(z ^ x for x in xs)
            columns.append(tuple(MUL[MUL[numer][inv(x ^ z)]][d] for x, d in zip(xs, denom)))
        self.parity = tuple(columns)
        self.g = tuple(tuple(int(i == j) for j in range(k)) + tail
                       for i, tail in enumerate(zip(*columns)))

    def encode(self, message):
        data = symbols(message, self.k)
        return data + [dot(data, col) for col in self.parity]

    def syndromes(self, word):
        values = symbols(word, self.n)
        return [dot(row, values) for row in self.h]

    def decode(self, received, erasures=()):
        """Accept a byte at each erased coordinate, including its original value."""
        word = symbols(received, self.n)
        erased = list(erasures)
        require(all(type(i) is int and 0 <= i < self.n for i in erased), "bad erasure")
        require(len(set(erased)) == len(erased), "duplicate erasure")
        e = len(erased)
        if e > self.r:
            raise DecodeError("too many erasures")
        s = self.syndromes(word)
        gamma = locator(self.x[i] for i in erased)
        # Gamma annihilates erased contributions from coefficient e onward.
        modified = (multiply(s, gamma) + [0] * self.r)[e:self.r]
        bm = berlekamp_massey(modified)
        euclid, remainder = sugiyama(modified)
        if bm != euclid or not valid_key(modified, bm, remainder):
            raise DecodeError("inconsistent key solvers")
        lam = multiply(gamma, bm)
        omega = trim(multiply(s, lam)[:self.r])
        if not valid_key(s, lam, omega) or 2 * (len(lam) - 1) - e > self.r:
            raise DecodeError("invalid full key")
        # Chien search over precisely the transmitted coordinates.
        positions = [i for i, x in enumerate(self.x) if evaluate(lam, inv(x)) == 0]
        if len(positions) != len(lam) - 1 or not set(erased).issubset(positions):
            raise DecodeError("locator did not split into distinct allowed roots")
        derivative = [c if i % 2 else 0 for i, c in enumerate(lam) if i]
        magnitudes = []
        for i in positions:
            x, w = self.x[i], self.weights[i]
            z = inv(x)
            # S begins at moment zero. Undo both the derivative factor and dual weight.
            numerator = MUL[x][evaluate(omega, z)]
            denominator = MUL[w][evaluate(derivative, z)]
            if not denominator or (not numerator and i not in erased):
                raise DecodeError("invalid Forney quotient")
            magnitude = MUL[numerator][inv(denominator)]
            magnitudes.append(magnitude)
            word[i] ^= magnitude
        if any(self.syndromes(word)):
            raise DecodeError("nonzero residual syndrome")
        return Decoded(*(tuple(a) for a in (word, s, bm, euclid, lam, omega, positions, magnitudes)))

    def certificate(self):
        """Exhaust the minors on small profiles and prove the general factorization."""
        n, k = self.n, self.k
        require(len(set(self.x)) == n and 0 not in self.x, "bad evaluation set")
        for i, row in enumerate(self.g):
            basis = [int(i == j) for j in range(k)]
            require(self.encode(basis) == list(row), "systematic generator")
        require(all(dot(u, v) == 0 for u in self.g for v in self.h), "G H^T")
        # Interpolating each monomial independently verifies G = V_first^-1 V.
        values = [1] * n
        for _ in range(k):
            require(self.encode(values[:k]) == values, "monomial interpolation")
            values = [MUL[x][v] for x, v in zip(self.x, values)]
        witness = list(self.g[0])
        require(sum(x != 0 for x in witness) == self.r + 1, "distance witness")
        result = {"id": f"rs{n}_{k}", "n": n, "k": k, "d": self.r + 1,
                  "points": list(self.x), "weights": list(self.weights),
                  "minimum_word": witness, "minor_count": comb(n, k)}
        if comb(n, k) <= 10000 and k <= 16:
            def vandermonde(indices):
                return product(self.x[i] ^ self.x[j] for i, j in combinations(indices, 2))
            normalization = inv(vandermonde(range(k)))
            determinants = []
            for cols in combinations(range(n), k):
                det = determinant([[row[j] for j in cols] for row in self.g])
                require(det == MUL[normalization][vandermonde(cols)] != 0, "Vandermonde minor")
                determinants.append(det)
            require(len(determinants) == comb(n, k), "minor count")
            result.update(G=[list(row) for row in self.g], H=[list(row) for row in self.h],
                          determinants=determinants)
        return result


if __name__ == "__main__":
    for n, k in ((8, 4), (11, 5)):
        code = ReedSolomon(n, k)
        certificate = code.certificate()
        print(f"RS [{n},{k}] checked {len(certificate['determinants'])} minors")
