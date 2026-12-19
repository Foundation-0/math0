"""A bounded numeric wire format shared by the example witnesses."""

from fractions import Fraction
import re

LIMIT = 10**30
MAX_BYTES = 1 << 20
INTEGER = re.compile(r"0|-?[1-9][0-9]{0,30}")


class Invalid(ValueError):
    """Input fails a structural or mathematical check."""


def require(condition, message):
    if not condition:
        raise Invalid(message)


def _integer(s):
    require(INTEGER.fullmatch(s), "integer syntax")
    value = int(s)
    require(abs(value) <= LIMIT, "integer magnitude")
    return value


class Reader:
    def __init__(self, data):
        require(isinstance(data, str) and len(data) <= MAX_BYTES, "input size")
        require(re.fullmatch(r"[0-9/ \t\r\n-]*", data), "invalid input byte")
        self.tokens = iter(data.split())

    def token(self):
        result = next(self.tokens, None)
        require(result is not None, "truncated input")
        return result

    def integer(self):
        return _integer(self.token())

    def rational(self):
        s = self.token()
        num, sep, den = s.partition("/")
        a = _integer(num)
        b = _integer(den) if sep else 1
        require(b > 0, "nonpositive denominator")
        value = Fraction(a, b)
        require(str(value) == s, "noncanonical fraction")
        return value

    def finish(self):
        require(next(self.tokens, None) is None, "trailing data")
