"""Verify the exact corpus and its canonical encoding in isolated Python."""

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from exact import checks, examples, mutations

SUITES = ("laws", "convolutions", "fractions", "nonsplit", "odes", "obstructions")


def encode(x):
    if type(x) is Fraction:
        return str(x)
    raise TypeError(f"unsupported value {x!r}")


def corpus(rows):
    files = {}
    hashes = []
    for name, suite in rows.items():
        filename = f"data/{name}.jsonl"
        files[filename] = b"".join(
            (
                json.dumps(
                    row, sort_keys=True, separators=(",", ":"), default=encode, allow_nan=False
                )
                + "\n"
            ).encode("ascii")
            for row in suite
        )
        hashes.append(f"{hashlib.sha256(files[filename]).hexdigest()}  {filename}\n")
    files["SHA256SUMS"] = "".join(sorted(hashes, key=lambda s: s.split()[1])).encode("ascii")
    return files


def compare(files, stored):
    if files.keys() != stored.keys():
        raise ValueError("missing or unexpected certificate file")
    for name, content in files.items():
        if stored[name] != content:
            raise ValueError(f"byte mismatch in {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-data", action="store_true")
    args = parser.parse_args()
    rows = {}
    for name in SUITES:
        suite = tuple(getattr(examples, name)())
        for i, row in enumerate(suite, start=1):
            try:
                getattr(checks, name)(row)
            except Exception as error:
                raise RuntimeError(f"{name} row {i}") from error
        rows[name] = suite
    files = corpus(rows)
    killed = mutations.run(rows)
    for name, data in files.items():
        try:
            compare(files, {**files, name: data[:-1] + b"!"})
        except ValueError:
            killed += 1
        else:
            raise RuntimeError(f"undetected corruption in {name}")
    if args.write_data:
        (ROOT / "data").mkdir(exist_ok=True)
        for name, data in files.items():
            (ROOT / name).write_bytes(data)
    paths = [ROOT / "SHA256SUMS", *(ROOT / "data").glob("*.jsonl")]
    compare(files, {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in paths})
    print(" ".join(f"{name}={len(v)}" for name, v in rows.items()))
    print(
        f"PASS cases={sum(map(len, rows.values()))} residuals=0 "
        f"mutations_rejected={killed} bytes_and_hashes=OK"
    )


if __name__ == "__main__":
    main()
