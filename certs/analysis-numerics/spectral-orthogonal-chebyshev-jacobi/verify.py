"""Rebuild every certificate in memory, then check the published byte streams."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))  # Isolated mode omits the script directory.

from spectral import drift, identities, minimax, quadrature, runge
from spectral.poly import reject, require


DATASETS = (
    ("polynomials", identities.polynomials, 342),
    ("orthogonality", identities.orthogonality, 3211),
    ("kernels", identities.kernels, 1938),
    ("chebyshev", identities.chebyshev, 306),
    ("clenshaw", identities.series, 170),
    ("minimax", minimax.records, 16),
    ("quadrature", quadrature.records, 63),
    ("runge", runge.records, 14),
    ("drift", drift.records, 146),
)


def encode(obj):
    if isinstance(obj, Fraction):
        return obj.numerator if obj.denominator == 1 else str(obj)
    if isinstance(obj, (list, tuple)):
        return [encode(v) for v in obj]
    if isinstance(obj, dict):
        return {k: encode(v) for k, v in obj.items()}
    if type(obj) in (int, str) or obj is None:
        return obj
    raise TypeError(f"unexpected certificate type {type(obj)}")


def generate():
    files = {}
    for name, rows, count in DATASETS:
        lines = [json.dumps(encode(row), sort_keys=True, separators=(",", ":"))
                 for row in rows()]
        require(len(lines) == count, f"{name} coverage")
        print(f"{name}={count}")
        files[f"data/{name}.jsonl"] = ("\n".join(lines) + "\n").encode("ascii")
    return files


def manifest(files):
    return "".join(f"{sha256(files[name]).hexdigest()}  {name}\n"
                   for name in sorted(files)).encode("ascii")


def check_files(expected, observed, digest):
    require(observed.keys() == expected.keys(), "unexpected or missing dataset")
    for name, data in expected.items():
        require(data == observed[name], f"certificate mismatch in {name}")
    require(manifest(observed) == digest, "checksum manifest mismatch")


def mutations(files):
    tests = (identities, minimax, quadrature, runge, drift)
    count = sum(module.mutations() for module in tests)
    digest = manifest(files)
    for name, body in files.items():
        # A matching replacement checksum must not legitimise changed data.
        changed = dict(files)
        changed[name] = body.replace(b'"n":', b'"n":9', 1)
        count += reject(check_files, files, changed, manifest(changed))
        changed[name] = body.split(b"\n", 1)[1]
        count += reject(check_files, files, changed, digest)
        del changed[name]
        count += reject(check_files, files, changed, digest)
    count += reject(check_files, files, files, digest[1:])
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate data and hashes")
    args = parser.parse_args()
    files = generate()
    killed = mutations(files)
    path = ROOT / "SHA256SUMS"
    if args.write:
        (ROOT / "data").mkdir(exist_ok=True)
        for name, content in files.items():
            (ROOT / name).write_bytes(content)
        path.write_bytes(manifest(files))
    observed = {p.relative_to(ROOT).as_posix(): p.read_bytes()
                for p in (ROOT / "data").glob("*.jsonl")}
    check_files(files, observed, path.read_bytes())
    total = sum(body.count(b"\n") for body in files.values())
    print(f"PASS rows={total} mismatches=0 faults_rejected={killed}")


if __name__ == "__main__":
    main()
