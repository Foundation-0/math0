"""Recreate the complete, canonical certificate set without invoking a checker."""

import argparse
import hashlib
import json
import runpy
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def words():
    # Force every multi-bit boundary and all heap counts, including the empty sum.
    limit = (1 << 64) - 1
    for k in range(65):
        for sample in range(17):
            heaps = []
            for i in range(k):
                payload = bytes((k, sample, i))
                h = int.from_bytes(hashlib.sha256(payload).digest()[:8], "big")
                if sample == 0:
                    h = 0
                elif sample == 1:
                    h = limit
                elif sample == 2:
                    h = (1 << 63) if i == k - 1 else 1
                heaps.append(h)
            total = 0
            for h in heaps:
                total ^= h
            if k and sample == 3:
                heaps[-1] ^= total
                total = 0
            win = next(([i, h ^ total] for i, h in enumerate(heaps) if h ^ total < h), None)
            r = (k + sample) % 65
            high = int.from_bytes(hashlib.sha256(bytes((sample, k))).digest()[:8], "little")
            mask = ((high << (r + 1)) & limit) | ((1 << r) - 1)
            yield dict(heaps=heaps, xor=total, move=win, mask=mask, mex=r)


def produce():
    files = {"words.jsonl": list(words())}
    for family in ("impartial", "wythoff", "partisan"):
        output = runpy.run_path(str(ROOT / f"gen_{family}.py"))["generate"]()
        if files.keys() & output.keys():
            raise ValueError("reused filename")
        files.update(output)
    checksums = []
    for filename in sorted(files):
        payload = "".join(json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n"
                          for row in files[filename]).encode("ascii")
        path = "data/" + filename
        checksums.append(f"{hashlib.sha256(payload).hexdigest()}  {path}\n")
        yield path, payload
    yield "SHA256SUMS", "".join(checksums).encode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare bytes without writing")
    args = parser.parse_args()
    if not args.check:
        (ROOT / "data").mkdir(exist_ok=True)
    for name, payload in produce():
        if args.check:
            if (ROOT / name).read_bytes() != payload:
                raise SystemExit(f"regeneration mismatch in {name}")
        else:
            (ROOT / name).write_bytes(payload)
    print("regeneration identical" if args.check else "wrote certificates and SHA256SUMS")


if __name__ == "__main__":
    main()
