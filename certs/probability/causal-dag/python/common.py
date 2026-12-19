"""Canonical, bounded wire integers. Computation uses unbounded Fractions."""

from fractions import Fraction
import re


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fmt(value):
    return str(Fraction(value))


MAXIMUM = (1 << 127) - 1
DECIMAL = re.compile(r"0|[1-9][0-9]{0,38}")


def natural(token, maximum):
    require(DECIMAL.fullmatch(token), "noncanonical decimal")
    value = int(token)
    require(value <= maximum, "decimal outside range")
    return value


class Reader:
    def __init__(self, line):
        self.tokens = iter(line.split(" "))

    def take(self):
        token = next(self.tokens, "")
        require(token, "empty or missing token")
        return token

    def number(self, maximum):
        return natural(self.take(), maximum)

    def rat(self):
        token = self.take()
        signed, slash, den = token.partition("/")
        neg = signed.startswith("-")
        mag = natural(signed[1:] if neg else signed, MAXIMUM)
        divisor = natural(den, MAXIMUM) if slash else 1
        require(divisor, "zero denominator")
        value = Fraction(-mag if neg else mag, divisor)
        require(fmt(value) == token, "noncanonical rational")
        return value

    def finish(self):
        require(next(self.tokens, None) is None, "extra token")
