"""Regenerate the three certificates in memory. Writing requires --write."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import cancellation
import certificates as files
import lattices
import stirling


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="replace certificates and hashes")
    mode.add_argument("--check", action="store_true", help="check every byte (default)")
    args = parser.parse_args()
    tables = stirling.generate()
    blobs = dict(stirling=files.encode(tables), lattices=files.encode(lattices.generate()),
                 cancellation=files.encode(cancellation.generate(tables)))
    outputs = {files.path(name): data for name, data in blobs.items()}
    outputs[files.ROOT / "SHA256SUMS"] = files.manifest(blobs)
    for path, data in outputs.items():
        if args.write:
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(data)
        elif data != path.read_bytes():
            raise ValueError(f"regeneration differs in {path.name}")
    print("Wrote certificates and manifest" if args.write else "Regeneration matches byte for byte")


if __name__ == "__main__":
    main()
