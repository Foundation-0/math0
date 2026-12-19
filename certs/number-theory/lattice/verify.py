"""Run from any working directory, including with an isolated interpreter."""

import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from lattice_certs.certificate import MAX_BYTES, make_witness, summary, verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?", help="witness path, or - for stdin")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--details", action="store_true", help="include matrices and proofs")
    mode.add_argument("--generate", action="store_true", help="emit a fresh witness")
    args = parser.parse_args()
    if args.generate:
        if args.file:
            parser.error("--generate takes no input")
        sys.stdout.buffer.write(make_witness())
        return
    try:
        if args.file == "-":
            raw = sys.stdin.buffer.read(MAX_BYTES + 1)
        else:
            path = Path(args.file) if args.file else ROOT / "certificates/witness.txt"
            with path.open("rb") as source:
                raw = source.read(MAX_BYTES + 1)
        report = verify(raw)
    except (OSError, ValueError) as error:
        sys.exit(f"reject: {error}")
    print(json.dumps(report, sort_keys=True, indent=2) if args.details else summary(report))


if __name__ == "__main__":
    main()
