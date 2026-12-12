"""A single JSON encoding per witness, with explicit rational and size checks."""

import json
from fractions import Fraction

MAX_LINE = 262144
MAX_DIGITS = 2048


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_q(value):
    """Read a reduced fraction with a positive denominator, or a decimal integer."""
    require(type(value) is str and 0 < len(value) <= MAX_DIGITS, "bad rational size or type")
    numerator, sep, denominator = value.partition("/")
    digits = numerator.removeprefix("-") + denominator
    require(digits.isascii() and digits.isdecimal() and (not sep or denominator),
            "bad rational digits")
    try:
        result = Fraction(int(numerator), int(denominator or "1"))
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("invalid rational") from exc
    require(str(result) == value, "noncanonical rational")
    return result


def same(left, right):
    """Compare parsed JSON values, keeping booleans distinct from integers."""
    if type(left) is not type(right):
        return False
    if isinstance(left, dict):
        return left.keys() == right.keys() and all(same(v, right[k]) for k, v in left.items())
    if isinstance(left, list):
        return len(left) == len(right) and all(same(a, b) for a, b in zip(left, right))
    return left == right


def encode(record):
    return (json.dumps(record, ensure_ascii=True, sort_keys=True, separators=(",", ":"),
                       allow_nan=False) + "\n").encode("ascii")


def _no_float(_value):
    raise ValueError("floating-point JSON number")


def _integer(token):
    require(len(token) <= MAX_DIGITS, "oversized integer")
    return int(token)


def decode(line):
    """Round-trip the wire format to reject duplicates, alternate spellings and junk."""
    require(type(line) is bytes and 0 < len(line) <= MAX_LINE, "bad record size or type")
    try:
        record = json.loads(line.decode("ascii"), parse_int=_integer,
                            parse_float=_no_float, parse_constant=_no_float)
        require(type(record) is dict and encode(record) == line, "noncanonical JSON line")
        return record
    except (RecursionError, UnicodeError) as exc:
        raise ValueError("bad JSON nesting or encoding") from exc
