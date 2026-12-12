"""Produce or verify the ordered, canonical JSON Lines certificate."""

import argparse
import json
import sys
from collections import Counter
from itertools import chain
from pathlib import Path
from tempfile import NamedTemporaryFile

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT / "src"))

import partitions
import sequences

DATA = ROOT / "data" / "certificates.jsonl"

# Fix coverage independently of the generation loops.
COUNTS = {
    "euler": 1001, "ramanujan_5": 200, "ramanujan_7": 143, "ramanujan_11": 91,
    "obstruction_5": 4, "obstruction_7": 6, "obstruction_11": 10, "obstruction_13": 13,
    "glaisher": 251, "jacobi": 301, "triangular": 301, "hankel": 13, "paths": 41,
    "lagrange": 41, "stirling": 26, "bell": 26, "lah": 26, "derangements": 26,
    "domino": 41,
}


def encode(record):
    text = json.dumps(record, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return (text + "\n").encode("ascii")


def reference():
    """Recompute every identity before accepting any bytes from a claimant."""
    lines = []
    counts = Counter()
    seen = set()
    for family, index, value in chain(partitions.records(), sequences.records()):
        key = (family, index)
        if key in seen:
            raise ValueError(f"duplicate output for {key}")
        seen.add(key)
        counts[family] += 1
        lines.append(encode({"family": family, "index": index, "value": value}))
    if counts != COUNTS:
        raise ValueError(f"incomplete or unexpected coverage: {counts}")
    return tuple(lines)


def verify_stream(stream, expected):
    """Read at most one byte past each expected line. Never parse untrusted JSON."""
    for number, line in enumerate(expected, 1):
        if stream.readline(len(line) + 1) != line:
            record = json.loads(line)
            family = record["family"]
            index = record["index"]
            raise ValueError(f"line {number} does not match {family}[{index}]")
    if stream.read(1):
        raise ValueError("trailing bytes after the last record")


def write_reference(lines):
    path = None
    try:
        with NamedTemporaryFile(dir=DATA.parent, delete=False) as out:
            path = Path(out.name)
            out.writelines(lines)
        path.chmod(0o644)
        path.replace(DATA)
    finally:
        if path is not None:
            path.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, nargs="?", help="candidate certificate")
    parser.add_argument("--write", action="store_true", help="rebuild the repository data")
    args = parser.parse_args()
    if args.write and args.file is not None:
        parser.error("--write only regenerates the repository data")
    expected = reference()
    if args.write:
        write_reference(expected)
    try:
        with (args.file or DATA).open("rb") as candidate:
            verify_stream(candidate, expected)
    except (ValueError, OSError) as exc:
        parser.exit(1, f"verification failed: {exc}\n")
    print(f"Verified {len(expected)} records in {len(COUNTS)} families")
    print(" ".join(f"{family}={count}" for family, count in COUNTS.items()))


if __name__ == "__main__":
    main()
