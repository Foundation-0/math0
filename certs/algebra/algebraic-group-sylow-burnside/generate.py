"""Write the deterministic JSON Lines corpus and its digest manifest."""

import argparse
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import actions
import exterior
import produce


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare bytes without overwriting")
    args = parser.parse_args()

    def output(path, content):
        if args.check:
            if path.read_bytes() != content:
                raise ValueError(f"regeneration mismatch for {path.name}")
        else:
            path.write_bytes(content)

    files = {**produce.datasets(), **actions.datasets(), "exterior": [exterior.certificate()]}
    directory = ROOT / "data"
    if not args.check:
        directory.mkdir(exist_ok=True)
    manifest = []
    for key, rows in sorted(files.items()):
        path = directory / (key + ".jsonl")
        data = b"".join((json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")
                        for row in rows)
        output(path, data)
        manifest.append(f"{hashlib.sha256(data).hexdigest()}  data/{path.name}\n")
        print(f"{path.name}  rows={len(rows)}  bytes={len(data)}")
    output(ROOT / "SHA256SUMS", "".join(manifest).encode("ascii"))


if __name__ == "__main__":
    main()
