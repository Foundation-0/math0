"""Strict wire format shared by the Python CLI and mutation harness."""

import json
import re

from . import curves, kakeya, slice_rank
from .algebra import check


def encode(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode()


def _integer(s):
    check(len(s) <= 11 and s != "-0", "integer syntax")
    value = int(s)
    check(abs(value) < 2**31, "integer range")
    return value


def _invalid(s):
    raise ValueError("unsupported numeric literal")


def _object(pairs):
    obj = dict(pairs)
    check(len(obj) == len(pairs) <= 64, "duplicate key or oversized object")
    return obj


def _shape(node, depth=0):
    check(depth <= 24, "nesting too deep")
    if type(node) is dict:
        for k in node:
            _shape(k, depth)
        return 1 + sum(_shape(v, depth+1) for v in node.values())
    if type(node) is list:
        return 1 + sum(_shape(v, depth+1) for v in node)
    if type(node) is str:
        check(re.fullmatch(r"[a-zA-Z0-9_-]{1,64}", node), "invalid string")
    else:
        check(type(node) is int, "integer expected")
    return 1


def verify(raw):
    """Reject malformed input and false certificates with ValueError."""
    check(len(raw) <= 2097152 and b"\\" not in raw, "length or escape")
    try:
        obj = json.loads(raw.decode("ascii"), parse_int=_integer, parse_float=_invalid,
                         parse_constant=_invalid, object_pairs_hook=_object)
        check(type(obj) is dict and _shape(obj) <= 250000, "document shape")
        validators = {"curve": curves.verify, "kakeya": kakeya.verify, "slice": slice_rank.verify}
        validators[obj["kind"]](obj)
    except (TypeError, KeyError, IndexError, RecursionError, OverflowError) as error:
        raise ValueError("invalid certificate structure") from error
    return obj


def read(path):
    with path.open("rb") as stream:
        return verify(stream.read(2097153))
