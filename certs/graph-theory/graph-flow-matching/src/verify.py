"""Validate one certificate at a time from an exact JSON Lines file."""

import argparse
from collections import Counter
import json
from pathlib import Path
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import connectivity
import flow
import matching
from common import Invalid, require


CORPUS = Path(__file__).resolve().parents[1] / "data" / "certificates.jsonl"
LINE_LIMIT = 8 * 1024 * 1024


def verify(record):
    """Accept a proof or raise Invalid. Never dispatch on user-supplied code."""
    require(type(record) is dict, "expected an object")
    kind = record.get("kind")
    require(type(kind) is str, "expected a kind string")
    if kind in ("max_flow", "circulation", "hoffman", "augmentation", "drift"):
        flow.verify(record)
    elif kind in ("hall", "hall_obstruction", "konig", "tutte_berge", "fractional"):
        matching.verify(record)
    elif kind in ("menger_edge", "menger_vertex", "gomory_hu"):
        connectivity.verify(record)
    else:
        raise Invalid("unknown certificate kind")


def _object(pairs):
    obj = {}
    for key, value in pairs:
        require(key not in obj, "repeated key")
        obj[key] = value
    return obj


def _inexact(_):
    raise Invalid("inexact numeric literal")


def read(line):
    """Decode UTF-8 JSON without implicit float conversions or duplicate keys."""
    try:
        obj = json.loads(line.decode("utf-8"), object_pairs_hook=_object,
                         parse_constant=_inexact, parse_float=_inexact)
    except (ValueError, RecursionError) as exc:
        raise Invalid(f"invalid JSON ({exc})") from exc
    verify(obj)
    return obj


def check(stream):
    counts = Counter()
    number = 0
    while line := stream.readline(LINE_LIMIT + 1):
        number += 1
        try:
            require(len(line) <= LINE_LIMIT, "oversize record")
            counts[read(line)["kind"]] += 1
        except Invalid as exc:
            raise Invalid(f"line {number} rejected ({exc})") from exc
    require(number, "empty input")
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?", default=CORPUS, type=Path,
                        help="JSON Lines file (default is the included corpus)")
    args = parser.parse_args()
    try:
        if str(args.file) == "-":
            counts = check(sys.stdin.buffer)
        else:
            with args.file.open("rb") as stream:
                counts = check(stream)
    except (Invalid, OSError) as exc:
        parser.exit(1, f"{exc}\n")
    print(json.dumps({"verified": sum(counts.values()), "counts": counts}, sort_keys=True))


if __name__ == "__main__":
    main()
