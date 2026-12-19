"""Recompute all claims, then compare or emit the canonical certificate stream."""

import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "src"))

from matroid.core import CertificateError
from matroid.corpus import records
from matroid.replay import check_stream, encode, native_input, summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--emit", action="store_true", help="write fresh JSON Lines to stdout")
    group.add_argument("--native", action="store_true", help="emit C input after verification")
    group.add_argument("--check", type=Path, metavar="FILE", help="verify this file instead")
    args = parser.parse_args()
    rows = list(records())
    lines = map(encode, rows)
    if args.emit:
        sys.stdout.buffer.writelines(lines)
        return
    with (args.check or ROOT / "data" / "certificates.jsonl").open("rb") as stream:
        check_stream(stream, lines)
    if args.native:
        sys.stdout.buffer.writelines(native_input(rows))
    else:
        print(json.dumps(summary(rows), sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (OSError, CertificateError) as exc:
        sys.exit(f"Verification failed ({exc})")
