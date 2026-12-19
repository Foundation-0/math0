"""Regenerate the complete certificate set in memory. Only --write changes files."""

import argparse
from pathlib import Path
import sys

sys.path.append(str(Path(__file__).resolve().parent))
from proofs import cancellation, euler, produce, storage


def build():
    b = produce.binomial()
    return {
        "bernoulli": list(map(str, b)),
        "cancellation": cancellation.build(b),
        "clausen": produce.clausen(b),
        "euler": euler.build(b),
        "faulhaber": produce.faulhaber(b),
        "kummer": produce.kummer(b),
        "zeta": produce.zeta(b),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the stored certificates")
    args = parser.parse_args()
    files = {key: storage.encode(value) for key, value in build().items()}
    if args.write:
        storage.DIRECTORY.mkdir(exist_ok=True)
        for key, raw in files.items():
            (storage.DIRECTORY / f"{key}.json").write_bytes(raw)
        storage.MANIFEST.write_bytes(storage.manifest(files))
    stored = storage.read_files()
    for key, raw in files.items():
        if raw != stored[key]:
            raise ValueError(f"regeneration mismatch in {key}")
    print(f"Regenerated {len(files)} certificates and SHA256SUMS byte for byte")


if __name__ == "__main__":
    main()
