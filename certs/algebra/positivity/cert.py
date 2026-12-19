#!/usr/bin/env python3
"""Run from an isolated interpreter with the source tree as the only local import."""

import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from positivity.corpus import corpus
from positivity.wire import MAX_LINE, verify_line


def verify(stream):
    count = 0
    rejected = False
    while line := stream.readline(MAX_LINE + 2):
        count += 1
        if len(line) > MAX_LINE and not line.endswith(b"\n"):
            while line and not line.endswith(b"\n"):
                line = stream.readline(MAX_LINE + 2)
            verdict = "INVALID"
        else:
            verdict = verify_line(line.removesuffix(b"\n").decode("ascii", errors="replace"))
        print(verdict)
        rejected |= verdict != "PASS"
    if not count:
        print("expected at least one certificate", file=sys.stderr)
        return 2
    return int(rejected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("verify", "examples", "report", "demo"),
                        default="demo", nargs="?")
    args = parser.parse_args()
    if args.command == "verify":
        return verify(sys.stdin.buffer)
    rows = corpus()
    if args.command == "examples":
        for row in rows:
            print(row.line)
    elif args.command == "report":
        print(json.dumps([dict(name=row.name, verdict=row.expected, **row.details)
                          for row in rows], default=str, sort_keys=True, indent=2))
    else:
        for row in rows:
            details = row.details
            suffix = ""
            if "pairing" in details:
                suffix = f"  rank {details['rank']}  pairing {details['pairing']}"
            elif "squares" in details:
                suffix = f"  r={details['r']}  {details['squares']} squares"
            elif details.get("violations"):
                w = details["violations"][0]
                suffix = f"  {w['test']} = {w['value']}"
            print(f"{row.name:24} {row.expected}{suffix}")
        print(f"{len(rows)} expected verdicts reproduced")
    return 0


if __name__ == "__main__":
    sys.exit(main())
