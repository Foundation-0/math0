"""Recompute exact certificates, run fault injections and check canonical files."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))  # Resolve this checkout even under isolated mode.
from src import conditioning, crosscheck, equispaced, families, gauss


COUNTS = {"families": 83, "gram": 82, "kernels": 25, "turan": 24,
          "gauss_rules": 5, "gauss_moments": 35, "newton_cotes": 12, "binary64": 3}


def encode(data):
    files = {}
    for table, rows in data.items():
        lines = [json.dumps(r, sort_keys=True, allow_nan=False, separators=(",", ":"))
                 for r in rows]
        files[f"data/{table}.jsonl"] = ("\n".join(lines) + "\n").encode("ascii")
    return files


def manifest(files):
    return "".join(f"{sha256(files[name]).hexdigest()}  {name}\n"
                   for name in sorted(files)).encode("ascii")


def compare(expected, actual, sums):
    if actual.keys() != expected.keys():
        raise ValueError("unexpected data file set")
    for name, content in expected.items():
        if actual[name] != content:
            raise ValueError(f"incorrect data in {name}")
    if sums != manifest(actual):
        raise ValueError("incorrect SHA256SUMS")


def file_mutations(files):
    """Try to substitute changes even with a matching, rewritten manifest."""
    killed = 0

    def reject(changed, sums):
        nonlocal killed
        try:
            compare(files, changed, sums)
        except ValueError:
            killed += 1
            return
        raise RuntimeError("undetected dataset corruption")

    reject(files, manifest(files)[:-1])
    for name, content in files.items():
        bad = files.copy()
        del bad[name]
        reject(bad, manifest(bad))
        rows = content.splitlines(keepends=True)
        for i, row in enumerate(rows):
            # Make a valid JSON change to each record in turn.
            rows[i] = b'{"extra":0,' + row[1:]
            bad[name] = b"".join(rows)
            reject(bad, manifest(bad))
            rows[i] = row
    return killed


def check_files(files, write):
    directory = ROOT / "data"
    sums = ROOT / "SHA256SUMS"
    if write:
        directory.mkdir(exist_ok=True)
        for name, content in files.items():
            (ROOT / name).write_bytes(content)
        sums.write_bytes(manifest(files))
    actual = {path.relative_to(ROOT).as_posix(): path.read_bytes()
              for path in directory.iterdir()}
    compare(files, actual, sums.read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate data and checksums")
    parser.add_argument("--native", type=Path, help="compare a native verifier's --dump")
    args = parser.parse_args()
    data = {}
    modules = (families, gauss, equispaced, conditioning)
    for module in modules:
        data.update(module.certificates())
    if {name: len(rows) for name, rows in data.items()} != COUNTS:
        raise ValueError("incomplete coverage")
    legendre = {r["n"]: r["coefficients"] for r in data["families"] if r["family"] == "P"}
    for rule in data["gauss_rules"]:
        if rule["P"] != legendre[rule["n"]]:
            raise ValueError("inconsistent Gauss polynomial")
    files = encode(data)
    kills = [module.mutations() for module in modules] + [file_mutations(files)]
    if kills != [1862, 86, 114, 3, sum(COUNTS.values()) + len(COUNTS) + 1]:
        raise ValueError(f"incomplete mutation coverage {kills}")
    check_files(files, args.write)
    if args.native:
        crosscheck.verify(args.native, data)
    print(f"Verified {len(files)} datasets, {sum(COUNTS.values())} rows, SHA256SUMS matched")
    print("Polynomial coefficients", sum(len(r["coefficients"]) for r in data["families"]))
    print("Exact Gram entries", sum(len(r["inner_products"]) for r in data["gram"]))
    print("CD degrees 0..24, Turan degrees 1..24, Gauss orders 1..5, closed panels 1..12")
    witness = data["binary64"][1]
    for method in ("horner", "bonnet"):
        error = Fraction(witness[method + "_relative_error"])
        print(f"P40 {method} relative error at {witness['x']} = {float(error):.12g}")
    print(f"Python rejected {sum(kills)} mutations {kills}")


if __name__ == "__main__":
    main()
