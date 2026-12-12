"""Rebuild the corpus deterministically and check byte-for-byte reproducibility."""

import argparse
import json
from pathlib import Path
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import connectivity_cases
import flow_cases
import matching_cases
from verify import CORPUS, read


def generate():
    seen = set()
    for module in (flow_cases, matching_cases, connectivity_cases):
        for record in module.records():
            line = json.dumps(record, sort_keys=True, separators=(",", ":"), allow_nan=False)
            if line in seen:
                raise ValueError("duplicate example")
            seen.add(line)
            data = (line + "\n").encode("utf-8")
            read(data)
            yield data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the bundled JSON Lines file")
    args = parser.parse_args()
    data = b"".join(generate())
    if args.write:
        CORPUS.write_bytes(data)
    elif CORPUS.read_bytes() != data:
        parser.exit(1, "generated data differs from the bundled corpus\n")
    print(f"reproduced {len(data.splitlines())} records")


if __name__ == "__main__":
    main()
