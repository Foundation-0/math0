"""Canonical one-line certificates. No implicit conversions or numeric coercions."""

from fractions import Fraction
from math import gcd
import re

LIMIT = 1 << 20
MAX_FIELD = (1 << 127) - 1
_NUMBER = re.compile(r"(0|-?[1-9][0-9]{0,38})(?:/([1-9][0-9]{0,38}))?")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rational(value):
    require(type(value) in (int, Fraction), "expected an integer or Fraction")
    return Fraction(value)


def encode(tokens):
    """Serialize typed tokens with a single LF terminator."""
    return " ".join(map(str, tokens)) + "\n"


class Reader:
    def __init__(self, text):
        require(type(text) is str and 1 < len(text) <= LIMIT, "invalid record length")
        require(text.endswith("\n") and text[:-1].isascii()
                and text[:-1].isprintable(), "expected one ASCII line")
        self.fields = text[:-1].split(" ")
        require(all(self.fields) and len(self.fields) <= 65536, "invalid fields")
        self.pos = 0

    def token(self):
        require(self.pos < len(self.fields), "missing field")
        field = self.fields[self.pos]
        self.pos += 1
        return field

    def expect(self, word):
        require(self.token() == word, f"expected {word}")

    def integer(self, low, high):
        x = self.q()
        require(x.denominator == 1 and low <= x <= high, "invalid integer")
        return x.numerator

    def q(self):
        match = _NUMBER.fullmatch(self.token())
        require(match is not None, "invalid rational")
        a, b = match.groups()
        n, d = int(a), int(b) if b else 1
        require(abs(n) <= MAX_FIELD and d <= MAX_FIELD, "field out of range")
        require(b is None or (d > 1 and gcd(n, d) == 1), "unreduced rational")
        return Fraction(n, d)

    def optional_q(self):
        if self.pos < len(self.fields) and self.fields[self.pos] == "X":
            self.pos += 1
            return None
        return self.q()

    def finish(self):
        require(self.pos == len(self.fields), "unexpected trailing fields")
