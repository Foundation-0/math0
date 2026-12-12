"""Read the bounded certificate interchange format with unbounded arithmetic."""

import re
from fractions import Fraction as Q

from .algebra import determinant
from .dispersion import check_moments
from .polynomial import gram, lift, preordering, separator

MAX_LINE = 1 << 20


def require(condition):
    if not condition:
        raise ValueError("invalid record")


class Reader:
    def __init__(self, line):
        require(type(line) is str and line.isascii() and len(line) <= MAX_LINE)
        words = re.split(r"[ \t\r]+", line.strip(" \t\r"))
        self.kind = words[0]
        self.tokens = iter(words[1:])

    def number(self, low=None, high=None):
        token = next(self.tokens, None)
        require(token is not None)
        require(re.fullmatch("-?[0-9]+", token))
        digits = token.removeprefix("-").lstrip("0") or "0"
        value = (-1 if token.startswith("-") else 1) * int(digits)
        require(low is None or low <= value)
        require(high is None or high >= value)
        return value

    def exponent(self, n, degree):
        e = tuple(self.number(0, degree) for _ in range(n))
        require(sum(e) <= degree)
        return e

    def polynomial(self, n, degree=16):
        p = {}
        for _ in range(self.number(0, 128)):
            c = self.number()
            e = self.exponent(n, degree)
            require(c != 0 and e not in p)
            p[e] = c
        return p

    def matrix(self, b):
        return [[self.number() for _ in range(b)] for _ in range(b)]

    def evaluate(self):
        op = self.kind
        if op == "D":
            b, claim = self.number(1, 32), self.number()
            return claim == determinant(self.matrix(b))
        if op == "E":
            scale, grid = self.number(1), self.number(0, 16)
            values = [Q(self.number(), scale) for _ in range(10)]
            return check_moments(values[:5], values[5:], grid).ok

        require(op in ("S", "G", "L", "P"))
        n = self.number(1, 4)
        if op == "S":
            d = self.number(0, 4)
            p = self.polynomial(n, 2*d)
            return separator(n, d, p, self.polynomial(n, 2*d))

        r = self.number(0, 4) if op == "L" else 0
        scale = self.number(1)
        target = {e: v * scale for e, v in self.polynomial(n).items()}
        if op == "G":
            b = self.number(1, 32)
            basis = [self.exponent(n, 8) for _ in range(b)]
            require(len(set(basis)) == b)
            return gram(n, target, basis, self.matrix(b))

        size = self.number(1, 8) if op == "P" else 0
        constraints = [self.polynomial(n) for _ in range(size)]
        terms = []
        for _ in range(self.number(1, 32)):
            w = self.number(1)
            mask = self.number(0, (1 << size) - 1) if size else 0
            q = self.polynomial(n, 8)
            degree = 2 * max(map(sum, q), default=0)
            for j, g in enumerate(constraints):
                if mask & (1 << j):
                    degree += max(map(sum, g), default=0)
            require(degree <= 16)
            terms.append((w, mask, q))
        if op == "L":
            return lift(n, target, r, [(w, q) for w, _, q in terms])
        return preordering(n, target, constraints, terms)


def verify_line(line):
    """Consume exactly one record, without its trailing newline."""
    try:
        reader = Reader(line)
        ok = reader.evaluate()
        require(next(reader.tokens, None) is None)
    except (StopIteration, ValueError):
        return "INVALID"
    return "PASS" if ok else "FAIL"
