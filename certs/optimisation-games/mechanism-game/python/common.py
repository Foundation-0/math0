"""Canonical certificate fields and explicit verification failures."""

import re
from fractions import Fraction


def require(condition, message):
    if not condition:
        raise ValueError(message)


LIMIT = (1 << 127) - 1
LINE = 65536
LABEL = re.compile(r"[a-z][a-z0-9-]{0,62}")
RATIONAL = re.compile(r"-?[0-9]{1,39}(?:/[0-9]{1,39})?")


class Reader:
    def __init__(self, fields):
        self.fields = fields
        self.pos = 0

    def q(self):
        require(self.pos < len(self.fields), "missing rational")
        token = self.fields[self.pos]
        self.pos += 1
        require(RATIONAL.fullmatch(token), "invalid rational")
        a, slash, b = token.partition("/")
        n, d = int(a), int(b) if slash else 1
        require(abs(n) <= LIMIT and 0 < d <= LIMIT, "rational out of range")
        value = Fraction(n, d)
        require(str(value) == token, "noncanonical rational")
        return value

    def integer(self, lo, hi):
        value = self.q()
        require(value.denominator == 1 and lo <= value.numerator <= hi,
                "integer out of range")
        return value.numerator

    def finish(self):
        require(self.pos == len(self.fields), "trailing field")
