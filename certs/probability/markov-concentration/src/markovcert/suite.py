"""Build and check the complete, ordered JSON Lines corpus."""

import argparse
import sys
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from markovcert import chains, drift, probability
from markovcert.codec import MAX_LINE, decode, encode, require

DEFAULT = Path(__file__).resolve().parents[2] / "data" / "certificates.jsonl"
CHECKS = {
    **dict.fromkeys(chains.IDS, chains.verify),
    **dict.fromkeys(probability.CASES, probability.verify),
    **dict.fromkeys(drift.CASES, drift.verify),
}
ORDER = sorted(CHECKS)


def verify_record(record):
    """Route by a fixed case identifier. Malformed records always raise ValueError."""
    require(type(record) is dict and type(record.get("id")) is str
            and record["id"] in CHECKS, "unknown certificate id")
    try:
        CHECKS[record["id"]](record)
    except (ArithmeticError, IndexError, KeyError, TypeError, AttributeError, RecursionError) as exc:
        raise ValueError("invalid certificate structure") from exc


def verify_stream(stream):
    """Require one of each specimen, reading at most one bounded line ahead."""
    for index, name in enumerate(ORDER, 1):
        try:
            record = decode(stream.readline(MAX_LINE + 1))
            require(record.get("id") == name, "missing or out of order")
            verify_record(record)
        except ValueError as exc:
            raise ValueError(f"line {index} ({name}): {exc}") from exc
    require(not stream.read(1), "trailing data")
    return len(ORDER)


def generate():
    items = sorted(chains.records() + probability.records() + drift.records(),
                   key=lambda r: r["id"])
    require([r["id"] for r in items] == ORDER, "generator inventory mismatch")
    for record in items:
        line = encode(record)
        verify_record(decode(line))
        yield line


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", nargs="?", type=Path, help="certificate file to verify")
    parser.add_argument("--emit", action="store_true", help="emit canonical records on stdout")
    args = parser.parse_args()
    if args.emit and args.path:
        parser.error("--emit writes to stdout and takes no path")
    try:
        if args.emit:
            sys.stdout.buffer.writelines(generate())
        else:
            with (args.path or DEFAULT).open("rb") as stream:
                count = verify_stream(stream)
            print(f"Verified {count} certificates")
    except (OSError, ValueError) as exc:
        parser.exit(1, f"Certificate check failed: {exc}\n")


if __name__ == "__main__":
    main()
