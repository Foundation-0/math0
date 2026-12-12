"""Bounded JSON Lines reader and dispatch for the fixed collection of claims."""

import json
from pathlib import Path

if __name__ == "__main__" and not __package__:
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import graphs, sdp, sos
from src.exact import check

CORPUS = Path(__file__).resolve().parents[1] / "data" / "certificates.jsonl"
LIMIT = 65536
NAMES = frozenset(graphs.IDS) | {
    "fixed-diagonal", "trace-projector", "rank-one", "finite-gap", "reduced-face", "unattained",
    "quartic-one", "quartic-two", "quartic-three", "quartic-cyclic", "sextic-one",
    "motzkin-positive", "motzkin-obstruction",
}
VERIFIERS = {"sdp": sdp.verify, "graph": graphs.verify, "sos": sos.verify}


def serialize(record):
    return (json.dumps(record, sort_keys=True, separators=(",", ":"), allow_nan=False)
            + "\n").encode("ascii")


def generate():
    return b"".join(map(serialize, sdp.examples() + graphs.examples() + sos.examples()))


def _object(pairs):
    out = dict(pairs)
    check(len(out) == len(pairs), "duplicate key")
    return out


def _invalid(value):
    raise ValueError("unexpected JSON number")


def _integer(value):
    check(len(value) <= 9 and value != "-0", "invalid integer")
    return int(value)


def _wire(value, depth=0):
    check(depth <= 10, "excess nesting")
    if type(value) is dict:
        for key, item in value.items():
            check(type(key) is str and key.isascii(), "invalid field")
            _wire(item, depth+1)
    elif type(value) is list:
        check(len(value) <= 64, "array too long")
        for item in value:
            _wire(item, depth+1)
    elif type(value) is str:
        check(0 < len(value) <= 160 and value.isascii(), "invalid string")
    else:
        check(type(value) is int, "invalid scalar")


def read_one(raw):
    """Reject ambiguous encodings before performing any proof arithmetic."""
    check(type(raw) is bytes and 0 < len(raw) <= LIMIT, "wrong record size")
    try:
        r = json.loads(raw.decode("utf-8"), object_pairs_hook=_object, parse_int=_integer,
                       parse_float=_invalid, parse_constant=_invalid)
        _wire(r)
        check(type(r) is dict and r.get("id") in NAMES, "unknown claim")
        check(r.get("kind") in VERIFIERS, "unrecognized certificate kind")
        VERIFIERS[r["kind"]](r)
    except (KeyError, TypeError, IndexError, RecursionError, ArithmeticError) as exc:
        raise ValueError("malformed certificate") from exc
    return r


def read_all(path=CORPUS):
    seen = {}
    with path.open("rb") as stream:
        while line := stream.readline(LIMIT + 1):
            try:
                record = read_one(line)
                check(record["id"] not in seen, "repeated claim")
            except ValueError as exc:
                raise ValueError(f"line {len(seen)+1} failed ({exc})") from exc
            seen[record["id"]] = record
    check(seen.keys() == NAMES, "incomplete collection")
    return list(seen.values())
