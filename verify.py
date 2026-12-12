"""Build or verify the committed certificate set. No external packages."""

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
# Isolated mode omits the script directory. Import only from this source tree
# and the interpreter's isolated search path, independent of the caller's cwd.
sys.path.insert(0, str(ROOT))

import bessel
import crosscheck
import kernel
import roundoff
import spectral

MODULES = (spectral, kernel, bessel)


def encode(row):
    return (json.dumps(row, sort_keys=True, separators=(",", ":"), allow_nan=False)
            + "\n").encode("ascii")


def manifest(files):
    return "".join(f"{sha256(data).hexdigest()}  {name}\n"
                   for name, data in sorted(files.items())).encode("ascii")


def compare(actual, expected, name):
    if actual != expected:
        raise ValueError(f"{name} differs (expected SHA-256 {sha256(expected).hexdigest()})")


def check_bundle(files, sums, expected):
    if files.keys() != expected.keys():
        raise ValueError("wrong set of JSONL files")
    compare(sums, manifest(files), "SHA256SUMS")
    for name in files:
        compare(files[name], expected[name], name)


def corruptions(files):
    """A recomputed manifest cannot legitimize missing or duplicated evidence."""
    name = "data/spectral.jsonl"
    lines = files[name].splitlines(keepends=True)
    broken = [
        (files, manifest(files)[:-1]),
        ({k: v for k, v in files.items() if k != name}, None),
        (files | {name: b"".join(lines[1:])}, None),
        (files | {name: lines[0] + files[name]}, None),
        (files | {name: lines[1] + lines[0] + b"".join(lines[2:])}, None),
    ]
    for changed, sums in broken:
        try:
            check_bundle(changed, sums if sums is not None else manifest(changed), files)
        except ValueError:
            continue
        raise ValueError("bundle corruption escaped verification")
    return len(broken)


def report(spectra, experiment):
    probes = [p for row in spectra for p in row["probes"]]
    comparisons = 2 * sum(len(row["separators"]) for row in spectra) + len(probes)
    signs = [v for row in spectra for v in row["signs"]]
    print("spectral", f"counts={comparisons}", f"singular_probes={sum(p[2] for p in probes)}",
          f"roots={sum(r['n'] for r in spectra)}", f"explicit_vectors={len(signs)}",
          f"vectors_with_zeros={sum(0 in v for v in signs)}")
    errors = []
    for key in ("forward", "miller", "taylor"):
        worst = 0
        for row in experiment:
            value = Fraction(row[key] if key == "taylor" else float.fromhex(row[key]))
            worst = max(worst, *(abs(value / Fraction(row[t]) - 1) for t in ("lo", "hi")))
        errors.append(f"{key}={float(worst):.6e}")
    print("peak relative error bounds (rounded)", *errors)


def run(engine, write):
    expected, counts = {}, Counter()
    binary64, spectra = [], []
    for module in MODULES:
        payload = bytearray()
        for record in module.records():
            line = encode(record)
            module.verify(json.loads(line))
            if record["kind"] == "binary64":
                binary64.append(record)
            elif record["kind"] == "spectrum":
                spectra.append(record)
            payload.extend(line)
            counts[record["kind"]] += 1
        if not payload:
            raise ValueError(f"empty suite in {module.__name__}")
        expected[f"data/{module.__name__}.jsonl"] = bytes(payload)

    roundoff.verify(binary64)
    name = "data/native.jsonl"
    native = (subprocess.run([engine.resolve(), "--dump"], check=True, stdout=subprocess.PIPE).stdout
              if engine else (ROOT / name).read_bytes())
    counts["native"] = crosscheck.verify(native)
    expected[name] = native
    faults = {m.__name__: m.mutations() for m in MODULES}
    faults["roundoff"] = roundoff.mutations(binary64)
    faults["native_rows"] = crosscheck.mutations(native)
    faults["bundle"] = corruptions(expected)
    if min(faults.values()) <= 0:
        raise ValueError("empty mutation suite")

    if write:
        (ROOT / "data").mkdir(exist_ok=True)
        for path, payload in expected.items():
            (ROOT / path).write_bytes(payload)
        (ROOT / "SHA256SUMS").write_bytes(manifest(expected))

    actual = {f"data/{path.name}": path.read_bytes() for path in (ROOT / "data").glob("*.jsonl")}
    check_bundle(actual, (ROOT / "SHA256SUMS").read_bytes(), expected)
    print("certificates", sum(counts.values()), *[f"{k}={v}" for k, v in sorted(counts.items())])
    report(spectra, binary64)
    print("mutations rejected", sum(faults.values()), *[f"{k}={v}" for k, v in faults.items()])
    print("PASS exact checks and SHA256SUMS")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", type=Path, help="also regenerate the native batch")
    parser.add_argument("--write", action="store_true", help="replace the checked data and hashes")
    args = parser.parse_args()
    if args.write and not args.engine:
        parser.error("--write requires --engine")
    run(args.engine, args.write)


if __name__ == "__main__":
    main()
