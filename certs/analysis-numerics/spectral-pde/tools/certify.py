"""Verify the archived records or rebuild them after verification."""

import argparse
from io import BytesIO
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from spectral import corpus, projection


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="regenerate the catalogue")
    mode.add_argument("--python-only", action="store_true", help="omit the native second pass")
    mode.add_argument("--wire", action="store_true", help="emit validated C input on stdout")
    args = parser.parse_args()
    if args.write:
        data = corpus.generate()
        records = corpus.read(BytesIO(data))
    else:
        with corpus.DATA.open("rb") as stream:
            records = corpus.read(stream)
    if not args.python_only:
        lines = [line for record in records if (line := projection.project(record))]
        wire = b"".join(lines)
        if args.wire:
            sys.stdout.buffer.write(wire)
            return
        subprocess.run(["make", "-s", "build/proof"], cwd=ROOT, check=True)
        result = subprocess.run([str(ROOT / "build" / "proof")], input=wire,
                                stdout=subprocess.PIPE, check=True)
        if result.stdout != f"C proofs verified: {len(lines)}\n".encode("ascii"):
            raise ValueError("native proof count mismatch")
        print(result.stdout.decode("ascii").strip())
    if args.write:
        out = corpus.DATA.with_suffix(".tmp")
        out.write_bytes(data)
        out.replace(corpus.DATA)
    groups = [sum(r["id"].startswith(group) for r in records)
              for group in ("space-", "time-", "fourier-", "drift-")]
    print(f"Verified {len(records)} records ({groups[0]} spatial, {groups[1]} temporal,"
          f" {groups[2]} spectral, {groups[3]} binary64)")


if __name__ == "__main__":
    main()
