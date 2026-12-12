"""Verify one canonical certificate stream and print SHA-256 on success."""

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "python"))

import geometry
import lifting
import local
import polygons
from common import check

FAMILIES = (geometry, polygons, lifting, local)
TAGS = {1: geometry, 2: polygons, 3: lifting, 4: local, 5: lifting}
MAX_BYTES = 1 << 20

# Reject arrays in scalar slots before arithmetic (Python also supports
# sequence repetition with "*"). Shapes additionally constrain empty arrays.
INTEGER = int
ORDER = None
VECTOR = [INTEGER]
MATRIX = [VECTOR]
SHAPES = {
    10: (int, int, VECTOR, ORDER),
    11: (int, int, VECTOR, VECTOR, VECTOR, [ORDER], int),
    12: (int, int, VECTOR, int, VECTOR, int, ORDER, int),
    13: (int, VECTOR, MATRIX),
    14: (int, int, int),
    20: (int, int, VECTOR, int, VECTOR, int, int, MATRIX, int, int),
    21: (int, int, VECTOR, int, int, int, VECTOR),
    30: (int, int, VECTOR, int, MATRIX),
    31: (int, int, VECTOR, int, int, int, int),
    32: (int, int, int, VECTOR),
    40: (int, int, int, int, int, MATRIX),
    41: (int, VECTOR, VECTOR, [(int, int, int, int, int, VECTOR)], VECTOR),
    50: (int, int, MATRIX, VECTOR, MATRIX, MATRIX, VECTOR, int),
    51: (int, int, MATRIX, VECTOR, MATRIX, MATRIX, VECTOR, int, int, MATRIX),
}


def shape(node, spec):
    if spec is int:
        check(type(node) is int, "expected integer")
    elif spec is ORDER:
        check(type(node) is int or node == [], "expected valuation")
    elif type(spec) is list:
        check(type(node) is list, "expected array")
        for item in node:
            shape(item, spec[0])
    else:
        check(type(node) is list and len(node) == len(spec), "wrong arity")
        for item, field in zip(node, spec):
            shape(item, field)


def canonical(r):
    return (json.dumps(r, separators=(",", ":")) + "\n").encode("ascii")


def noninteger(_):
    raise ValueError("expected integer")


def validate(node, depth=0):
    check(depth <= 16, "nesting limit")
    if type(node) is list:
        return 1 + sum(validate(x, depth + 1) for x in node)
    check(type(node) is int and abs(node) < 1 << 62, "integer outside wire domain")
    return 1


def decode(raw):
    check(0 < len(raw) <= MAX_BYTES and raw.endswith(b"\n"), "line length or terminator")
    value = json.loads(raw.decode("ascii"), parse_float=noninteger, parse_constant=noninteger)
    check(validate(value) <= 65536 and type(value) is list, "size or root type")
    check(raw == canonical(value), "noncanonical encoding")
    return value


def counts(header):
    marker, version, groups = header
    check(marker == version == 1 and 1 <= len(groups) <= 99, "header")
    last = 0
    for tag, count in groups:
        check(last < tag < 100 and count > 0, "group order or size")
        last = tag
        yield tag, count


def verify(stream):
    line = 0
    digest = hashlib.sha256()
    try:
        header = stream.readline(MAX_BYTES + 1)
        line += 1
        digest.update(header)
        for tag, count in counts(decode(header)):
            family = TAGS[tag // 10]
            previous = b""
            for _ in range(count):
                line += 1
                raw = stream.readline(MAX_BYTES + 1)
                r = decode(raw)
                check(raw > previous and r[0] == tag, "order or group mismatch")
                shape(r, SHAPES[tag])
                family.verify(r)
                digest.update(raw)
                previous = raw
        check(stream.read(1) == b"", "trailing data")
    except (ValueError, TypeError, IndexError, KeyError, RecursionError, ArithmeticError) as exc:
        raise ValueError(f"invalid certificate on line {line} ({exc})") from exc
    return digest.hexdigest()


def main():
    if len(sys.argv) > 2:
        raise SystemExit("usage: verify.py [file]")
    path = sys.argv[1] if len(sys.argv) == 2 else ROOT / "data/certificates.jsonl"
    try:
        with open(path, "rb") as stream:
            result = verify(stream)
    except (OSError, ValueError) as exc:
        raise SystemExit(str(exc)) from None
    print(result)


if __name__ == "__main__":
    main()
