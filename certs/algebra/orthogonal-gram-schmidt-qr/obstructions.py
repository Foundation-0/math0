"""Emit binary32 and binary64 witnesses as columns of exact hexadecimal values.

Each elementary operation has an explicit rounding point. The independent
checker replays these cases with rational arithmetic, including every square
root, so the host's intermediate precision cannot silently change a witness.
"""

import hashlib
import json
from math import sqrt
from struct import Struct


SINGLE = Struct(">f")


def single(x):
    return SINGLE.unpack(SINGLE.pack(x))[0]


def encode(x):
    if isinstance(x, list):
        return [encode(a) for a in x]
    return (x or 0.0).hex()  # The certificates identify both signs of zero.


class Arithmetic:
    def __init__(self, bits):
        self.cast = {32: single, 64: float}[bits]
        self.trace = hashlib.sha256()

    def fl(self, x):
        value = self.cast(x)
        self.trace.update((encode(value) + "\n").encode("ascii"))
        return value

    def dot(self, x, y):
        total = 0.0
        for a, b in zip(x, y, strict=True):
            total = self.fl(total + self.fl(a * b))
        return total

    def subtract(self, x, alpha, y):
        return [self.fl(a - self.fl(alpha * b)) for a, b in zip(x, y, strict=True)]

    def norm(self, x):
        return self.fl(sqrt(self.dot(x, x)))

    def gram_schmidt(self, columns, method):
        q = []
        for column in columns:
            x = column
            for _ in range(2 if method == "cgs2" else 1):
                start = x
                for u in q:
                    # CGS freezes the input for all coefficients in this pass.
                    alpha = self.dot(u, x if method == "mgs" else start)
                    x = self.subtract(x, alpha, u)
            length = self.norm(x)
            q.append([self.fl(a / length) for a in x])
        return q

    def reflect(self, column, start, v, beta):
        tail = column[start:]
        alpha = self.fl(beta * self.dot(v, tail))
        return column[:start] + self.subtract(tail, alpha, v)

    def householder(self, columns):
        work = columns.copy()
        reflectors = []
        for j, column in enumerate(work):
            v = column[j:]
            length = self.norm(v)
            v[0] = self.fl(v[0] + (length if v[0] >= 0 else -length))
            beta = self.fl(2.0 / self.dot(v, v))
            reflectors.append((j, v, beta))
            for i in range(j + 1, len(work)):
                work[i] = self.reflect(work[i], j, v, beta)

        q = [[float(i == j) for i in range(len(work[0]))] for j in range(len(work))]
        for j, v, beta in reversed(reflectors):
            q = [self.reflect(column, j, v, beta) for column in q]
        return q

    def cholesky_pivots(self, gram):
        """Record the radicands, stopping at the first nonpositive pivot."""
        pivots = []
        lower = [[0.0] * len(gram) for _ in gram]
        for j, column in enumerate(gram):
            for i in range(j, len(gram)):
                t = column[i]
                for k in range(j):
                    t = self.fl(t - self.fl(lower[i][k] * lower[j][k]))
                if i == j:
                    pivots.append(t)
                    if t <= 0:
                        return pivots
                    lower[i][j] = self.fl(sqrt(t))
                else:
                    lower[i][j] = self.fl(t / lower[j][j])
        return pivots


def record(bits, kind, k, columns):
    arithmetic = Arithmetic(bits)
    gram = [[arithmetic.dot(x, y) for y in columns] for x in columns]
    result = {
        "bits": bits,
        "kind": kind,
        "k": k,
        "a": encode(columns),
        "gram": encode(gram),
        "pivots": encode(arithmetic.cholesky_pivots(gram)),
        "householder": encode(arithmetic.householder(columns)),
    }
    for method in ("cgs", "mgs", "cgs2"):
        result[method] = encode(arithmetic.gram_schmidt(columns, method))
    result["trace"] = arithmetic.trace.hexdigest()
    return result


def cases():
    for bits, p, exponent in ((32, 24, 13), (64, 53, 27)):
        e = 2.0 ** -exponent
        yield record(bits, "lauchli", exponent, [
            [1.0, e, 0.0, 0.0],
            [1.0, 0.0, e, 0.0],
            [1.0, 0.0, 0.0, e],
        ])
        for k in range(4, p - 6):
            d = 2.0 ** -k
            yield record(bits, "pair", k, [
                [1.0, 2.0, 0.0],
                [2.0, 4.0 + d, 0.0],
                [0.0, 0.0, 1.0],
            ])


if __name__ == "__main__":
    for case in cases():
        print(json.dumps(case, sort_keys=True, separators=(",", ":"), ensure_ascii=True))
