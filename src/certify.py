"""Generate or check newline-delimited JSON proof records."""

import argparse
import json
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import geometry
import graphs
import semiring

CORPUS = HERE.parent / "data" / "certificates.jsonl"
VERIFIERS = {"semiring": semiring.verify, **dict.fromkeys(graphs.FIELDS, graphs.verify),
             **dict.fromkeys(("convex", "simplicial", "relu", "binary32"), geometry.verify)}
LINE_LIMIT = 1024 * 1024


def _object(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate field")
    return obj


def _invalid(_):
    raise ValueError("only integer JSON numbers allowed")


def _integer(word):
    if len(word) > 10 or word == "-0":
        raise ValueError("invalid integer")
    return int(word)


def verify(record):
    if type(record) is not dict or type(record.get("kind")) is not str:
        raise ValueError("expected a certificate object with a kind")
    check = VERIFIERS.get(record["kind"])
    if check is None:
        raise ValueError("unknown record kind")
    check(record)


def decode(line):
    """Parse and validate one UTF-8 JSON line. Reject ambiguous encodings."""
    if len(line) > LINE_LIMIT:
        raise ValueError("record exceeds byte limit")
    try:
        record = json.loads(line.decode("utf-8"), object_pairs_hook=_object,
                            parse_float=_invalid, parse_constant=_invalid, parse_int=_integer)
    except RecursionError as exc:
        raise ValueError("excessive nesting") from exc
    verify(record)
    return record


def read(stream):
    count = 0
    while line := stream.readline(LINE_LIMIT + 1):
        count += 1
        try:
            yield decode(line)
        except ValueError as exc:
            raise ValueError(f"line {count}: {exc}") from exc
    if not count:
        raise ValueError("empty certificate stream")


def generate():
    for module in (semiring, graphs, geometry):
        for record in module.records():
            verify(record)
            yield json.dumps(record, sort_keys=True, separators=(",", ":")) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--emit", action="store_true", help="write the reference corpus to stdout")
    inputs.add_argument("file", type=Path, nargs="?", help="JSON Lines file (default: bundled corpus)")
    args = parser.parse_args()
    try:
        if args.emit:
            sys.stdout.writelines(generate())
            return
        with (args.file or CORPUS).open("rb") as stream:
            counts = Counter(r["kind"] for r in read(stream))
        print(f"verified={sum(counts.values())}", *(f"{k}={counts[k]}" for k in sorted(counts)))
    except (ValueError, OSError) as exc:
        parser.exit(1, f"verification failed: {exc}\n")


if __name__ == "__main__":
    main()
