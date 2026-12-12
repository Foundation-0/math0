"""Regenerate the corpus in memory and compare, or write it explicitly."""

import argparse
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import bezier
import splines
import witnesses


def corpus():
    manifest = []
    for name, module in (("bezier", bezier), ("splines", splines), ("witnesses", witnesses)):
        path = f"data/{name}.jsonl"
        data = "".join(json.dumps(row, separators=(",", ":"), sort_keys=True, allow_nan=False)
                       + "\n" for row in module.records()).encode("ascii")
        manifest.append(f"{hashlib.sha256(data).hexdigest()}  {path}\n")
        yield ROOT / path, data
    yield ROOT / "SHA256SUMS", "".join(manifest).encode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the committed fixtures")
    args = parser.parse_args()
    if args.write:
        (ROOT / "data").mkdir(exist_ok=True)
    for path, content in corpus():
        if args.write:
            path.write_bytes(content)
        elif path.read_bytes() != content:
            raise ValueError(f"regeneration mismatch in {path.name}")
    print("corpus written" if args.write else "regeneration byte-identical")


if __name__ == "__main__":
    main()
