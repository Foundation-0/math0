"""Generate the example corpus or verify JSON Lines from a file or stdin."""

import argparse
from collections import Counter
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

import exact
import examples
import obstructions
import paths
import unimodular


def corpus():
    return examples.records() + obstructions.records() + paths.records() + unimodular.records()


def encode(record):
    return json.dumps(record, allow_nan=False, sort_keys=True, separators=(",", ":"))


def _object(pairs):
    obj = dict(pairs)
    exact.require(len(obj) == len(pairs), "duplicate field")
    return obj


def _invalid_number(_):
    raise exact.Rejected("JSON floats and special values are forbidden")


def decode(line):
    try:
        record = json.loads(line, object_pairs_hook=_object,
                            parse_float=_invalid_number, parse_constant=_invalid_number)
    except RecursionError as exc:
        raise exact.Rejected("excessive nesting") from exc
    exact.require(type(record) is dict and type(record.get("kind")) is str, "record")
    kind = record["kind"]
    if kind == "path":
        paths.verify(record)
    elif kind == "tu":
        unimodular.verify(record)
    elif kind in ("forgery", "drift"):
        obstructions.verify(record)
    else:
        exact.verify(record)
    return record


def check(lines):
    names = set()
    counts = Counter()
    for number, line in enumerate(lines, start=1):
        try:
            record = decode(line)
            name = record["name"]
            exact.require(name not in names, "duplicate record name")
            names.add(name)
            counts[record["kind"]] += 1
        except ValueError as exc:
            raise exact.Rejected(f"line {number} rejected ({exc})") from exc
    exact.require(names, "empty input")
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("file", nargs="?", help="JSON Lines file, or - for stdin")
    source.add_argument("--generate", action="store_true", help="emit the canonical examples")
    args = parser.parse_args()
    if args.generate:
        for record in corpus():
            print(encode(record))
        return
    try:
        if args.file == "-":
            counts = check(sys.stdin)
        else:
            source = Path(args.file) if args.file else ROOT / "data" / "certificates.jsonl"
            with source.open(encoding="utf-8") as stream:
                counts = check(stream)
    except (OSError, ValueError) as exc:
        parser.exit(1, f"{exc}\n")
    print("verified", counts.total(), "records", *[f"{k}={v}" for k, v in sorted(counts.items())])


if __name__ == "__main__":
    main()
