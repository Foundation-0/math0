"""A strict JSON Lines format for independently replayable certificates."""

from fractions import Fraction
import json
import re

from . import drift, lawson, planar, predicates

PREDICATES = {
    "orient2d": (predicates.orient2d, 3),
    "orient3d": (predicates.orient3d, 4),
    "incircle": (predicates.incircle, 4),
    "insphere": (predicates.insphere, 5),
}
_MAX_LINE = 262144
_MAX_POINTS = 64


def encode(value):
    """Use JSON integers or a reduced 'numerator/denominator' string."""
    if type(value) is Fraction:
        return value.numerator if value.denominator == 1 else str(value)
    if type(value) in (list, tuple):
        return [encode(x) for x in value]
    if type(value) is dict:
        return {k: encode(v) for k, v in value.items()}
    if type(value) in (str, int):
        return value
    raise ValueError("unsupported certificate value")


def number(value):
    if type(value) is int:
        return value
    if type(value) is str and re.fullmatch(r"-?[1-9][0-9]{0,511}/[1-9][0-9]{0,511}", value):
        q = Fraction(value)
        if encode(q) == value:
            return q
    raise ValueError("expected an integer or a reduced non-integral fraction")


def sites(record):
    raw = record.get("points")
    if type(raw) is not list or not 3 <= len(raw) <= _MAX_POINTS:
        raise ValueError("invalid site count")
    result = []
    for p in raw:
        if type(p) is not list or len(p) not in (2, 3):
            raise ValueError("invalid point")
        result.append(tuple(number(x) for x in p))
    return result


def _fields(record, *keys):
    if set(record) != {"kind", "points", *keys}:
        raise ValueError("unexpected or missing fields")


def verify(record):
    """Replay one decoded JSON object. An invalid claim raises ValueError."""
    if type(record) is not dict or type(record.get("kind")) is not str:
        raise ValueError("missing record kind")
    kind = record["kind"]
    points = sites(record)
    if kind in PREDICATES:
        _fields(record, "det", "sign")
        fn, arity = PREDICATES[kind]
        if len(points) != arity:
            raise ValueError("wrong determinant size")
        det = fn(*points)
        if (number(record["det"]) != det or type(record["sign"]) is not int
                or record["sign"] != (det > 0) - (det < 0)):
            raise ValueError("incorrect determinant or sign")
    elif kind == "hull":
        _fields(record, "cycle")
        planar.verify_hull(points, record["cycle"])
    elif kind == "pick":
        _fields(record, "counts")
        planar.verify_pick(points, record["counts"])
    elif kind == "mesh":
        _fields(record, "initial", "flips", "final", "proof")
        steps = record["flips"]
        if type(steps) is not list or any(type(s) is not dict for s in steps):
            raise ValueError("expected flip array")
        trace = [{**s, "before": number(s.get("before")), "after": number(s.get("after"))}
                 for s in steps]
        proof = lawson.replay(points, record["initial"], trace, record["final"])
        claim = record["proof"]
        if type(claim) is not dict or type(claim.get("circles")) is not list:
            raise ValueError("expected a circle array")
        for circle in claim["circles"]:
            if type(circle) is not list or len(circle) != 3:
                raise ValueError("expected center coordinates and squared radius")
            for x in circle:
                number(x)
        if encode(claim) != encode(proof):
            raise ValueError("incorrect mesh proof")
    elif kind == "drift":
        drift.verify(record)
    else:
        raise ValueError("unknown kind")


def _integer(token):
    if len(token.lstrip("-")) > 512 or token == "-0":
        raise ValueError("invalid integer")
    return int(token)


def _reject(token):
    raise ValueError("invalid JSON number")


def _unique(pairs):
    result = dict(pairs)
    if len(pairs) != len(result):
        raise ValueError("repeated field")
    return result


def parse(line):
    """Decode and verify one UTF-8 JSON record without lossy coercions."""
    if type(line) is bytes:
        line = line.decode("utf-8")
    if type(line) is not str or len(line.encode("utf-8")) > _MAX_LINE:
        raise ValueError("record too large")
    try:
        record = json.loads(line, object_pairs_hook=_unique, parse_int=_integer,
                            parse_float=_reject, parse_constant=_reject)
        verify(record)
    except RecursionError as exc:
        raise ValueError("record nesting too deep") from exc
    return record


def load(path):
    """Stream a nonempty file with bounded line reads and line diagnostics."""
    with path.open("rb") as stream:
        line_number = 0
        while line := stream.readline(_MAX_LINE + 1):
            line_number += 1
            try:
                yield parse(line)
            except ValueError as exc:
                raise ValueError(f"line {line_number}: {exc}") from exc
        if not line_number:
            raise ValueError("empty certificate file")
