"""Build or verify the complete certificate corpus."""

import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import geometry
import reduction
import roots


def _object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate field")
        result[key] = value
    return result


def _invalid(_):
    raise ValueError("only integer JSON numbers are allowed")


def _integer(s):
    if len(s) > 256 or s == "-0":
        raise ValueError("invalid or oversized integer")
    return int(s)


def decode(raw):
    """Use a bounded, unambiguous UTF-8 wire format."""
    if len(raw) > 2**20:
        raise ValueError("oversized input")
    try:
        value = json.loads(raw.decode("utf-8"), object_pairs_hook=_object,
                           parse_float=_invalid, parse_constant=_invalid, parse_int=_integer)
    except RecursionError as exc:
        raise ValueError("excessive nesting") from exc

    def check_depth(node, depth):
        if depth > 24:
            raise ValueError("excessive nesting")
        if isinstance(node, (list, dict)):
            for child in node if type(node) is list else node.values():
                check_depth(child, depth + 1)

    check_depth(value, 0)
    return value


def encode(rows):
    pretty = json.dumps(rows, ensure_ascii=False, indent=2, allow_nan=False)
    # Put numeric vectors on single lines, keeping matrices easy to inspect.
    atom = r'(?:"-?\d+(?:/\d+)?"|-?\d+)'
    pattern = rf'\[\s*{atom}(?:,\s*{atom})*\s*\]'
    pretty = re.sub(pattern, lambda m: "[" + ", ".join(re.findall(atom, m[0])) + "]", pretty)
    return (pretty + "\n").encode("utf-8")


def inventory():
    return {"roots": list(roots.TARGETS), "reductions": reduction.ids(roots.grams()),
            "geometry": geometry.ids()}


def generate():
    return {"roots": roots.records(), "reductions": reduction.records(roots.grams()),
            "geometry": geometry.records()}


def verify_record(row):
    if type(row) is not dict or type(row.get("kind")) is not str:
        raise ValueError("expected a record with a kind")
    kind = row["kind"]
    if kind == "root":
        roots.verify(row)
    elif kind == "reduction":
        reduction.verify(row, roots.grams())
    elif kind in ("minkowski", "pick", "reeve"):
        geometry.verify(row)
    else:
        raise ValueError("unknown record kind")


def verify_file(group, rows):
    ids = inventory()[group]
    if type(rows) is not list or len(rows) != len(ids):
        raise ValueError(f"{group} record count")
    for label, row in zip(ids, rows, strict=True):
        if type(row) is not dict or row.get("id") != label:
            raise ValueError(f"{group} expected {label}")
        try:
            verify_record(row)
        except ValueError as exc:
            raise ValueError(f"{label} failed verification ({exc})") from exc


def read(directory, group):
    with (directory / (group + ".json")).open("rb") as stream:
        return decode(stream.read(2**20 + 1))


def run(directory, write=False, reproduce=False):
    counts = Counter()
    corpus = generate() if write or reproduce else {}
    for group in inventory():
        path = directory / (group + ".json")
        if write:
            rows = corpus[group]
            verify_file(group, rows)
            path.write_bytes(encode(rows))
        rows = read(directory, group)
        verify_file(group, rows)
        if reproduce and path.read_bytes() != encode(corpus[group]):
            raise ValueError(f"{group} regeneration differs")
        counts.update(row["kind"] for row in rows)
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=ROOT / "data", help="corpus directory")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="replace the generated corpus")
    mode.add_argument("--reproduce", action="store_true", help="also check byte-for-byte generation")
    args = parser.parse_args()
    try:
        counts = run(args.data, args.write, args.reproduce)
    except (OSError, ValueError) as exc:
        parser.exit(1, f"verification failed: {exc}\n")
    print(f"verified {sum(counts.values())} records",
          " ".join(f"{k}={v}" for k, v in sorted(counts.items())))


if __name__ == "__main__":
    main()
