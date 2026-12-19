"""Verify the committed bytes, the complete input schedule and each certificate."""

import argparse
import hashlib
import json
import sys
from itertools import zip_longest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))  # Also locate sibling modules in isolated mode.

import primes
import pseudoprimes
import symbols
import vectors

# Each tuple specifies the generator, semantic checker, and independent inputs.
SUITES = {
    "primes": (primes.prime_rows, primes.check_prime, ("p", "a", "b")),
    "lattice": (primes.lattice_rows, primes.check_lattice, ("p", "q")),
    "jacobi": (symbols.jacobi_rows, symbols.check_jacobi, ("a", "b", "m", "n")),
    "obstructions": (symbols.obstruction_rows, symbols.check_obstruction, ("p", "q", "a")),
    "liars": (pseudoprimes.liar_rows, pseudoprimes.check_liar, ("n",)),
    "witnesses": (pseudoprimes.witness_rows, pseudoprimes.check_witness, ("n", "a")),
    "drift": (pseudoprimes.drift_rows, pseudoprimes.check_drift, ("n", "a")),
    "native": (vectors.native_rows, vectors.check_native, ("a", "base", "n", "other")),
}
MANIFEST = ROOT / "SHA256SUMS"


def encode(row):
    return (json.dumps(row, sort_keys=True, separators=(",", ":"), allow_nan=False)
            + "\n").encode("ascii")


def filename(name):
    return ROOT / "data" / (name + ".jsonl")


def checksums():
    return "".join(
        f"{hashlib.sha256(filename(name).read_bytes()).hexdigest()}  data/{name}.jsonl\n"
        for name in sorted(SUITES)
    ).encode("ascii")


def generate():
    (ROOT / "data").mkdir(exist_ok=True)
    for name, (rows, _, _) in SUITES.items():
        with filename(name).open("wb") as stream:
            for row in rows():
                stream.write(encode(row))
    MANIFEST.write_bytes(checksums())


def reject(check, row, label):
    try:
        check(row)
    except ValueError:
        return 1
    raise ValueError(f"undetected fault in {label}")


def corrupt(x):
    if x is None:
        return 1
    if isinstance(x, list):
        return [corrupt(x[0]), *x[1:]] if x else [[3, 1]]
    return -x if x in (-1, 1) else x ^ 1


def verify_file(name):
    rows, check, inputs = SUITES[name]
    count = mutations = roots = units = 0
    with filename(name).open("rb") as f:
        for count, (raw, reference) in enumerate(zip_longest(f, rows()), start=1):
            # Compare bytes before using any untrusted integer as a loop bound.
            if reference is None or raw != encode(reference):
                raise ValueError(f"{name} line {count}: schedule or encoding mismatch")
            row = json.loads(raw)
            check(row)
            units += row.get("phi", 0)
            if name in ("primes", "lattice", "drift"):
                roots += sum("root" in key and val is not None for key, val in row.items())
            # Test every derived field of every record independently.
            # These faults bypass both SHA-256 and canonical regeneration.
            fields = [key for key in row if key not in inputs]
            if count == 1:
                for bad in ({**row, "extra": 0}, {**row, inputs[0]: True},
                            {k: v for k, v in row.items() if k != fields[0]}):
                    mutations += reject(check, bad, f"{name} schema")
            for key in fields:
                bad = {**row, key: corrupt(row[key])}
                mutations += reject(check, bad, f"{name}[{count}].{key}")
    if not count:
        raise ValueError("empty suite")
    print(f"{name} rows={count} mutations={mutations}"
          + (f" roots={roots}" if roots else "") + (f" units={units}" if units else ""))
    return count, mutations


def arithmetic_faults():
    # Change the computation itself, leaving the stored certificate intact.
    prime = next(primes.prime_rows())
    cases = [
        (primes, "euler", -1, primes.check_prime, prime),
        (primes, "gauss", (1, 2), primes.check_prime, prime),
        (primes, "zolotarev", (1, 1), primes.check_prime, prime),
        (primes, "reciprocity", -1, primes.check_prime, prime),
        (symbols, "jacobi", -1, symbols.check_jacobi, next(symbols.jacobi_rows())),
        (symbols, "_local", 1, symbols.check_obstruction, next(symbols.obstruction_rows())),
        (pseudoprimes, "_outside", 1, pseudoprimes.check_liar, next(pseudoprimes.liar_rows())),
        (pseudoprimes, "_binary64_power", 1, pseudoprimes.check_drift,
         next(pseudoprimes.drift_rows())),
    ]
    for module, function, value, check, row in cases:
        with patch.object(module, function, return_value=value):
            reject(check, row, function)
    return len(cases)


def verify():
    if set((ROOT / "data").glob("*.jsonl")) != {filename(s) for s in SUITES}:
        raise ValueError("unexpected data inventory")
    if MANIFEST.read_bytes() != checksums():
        raise ValueError("incorrect SHA256SUMS")
    counts = [verify_file(name) for name in SUITES]
    faults = arithmetic_faults()
    print(f"Python PASS rows={sum(c for c, _ in counts)} "
          f"mutations={sum(m for _, m in counts)} arithmetic_faults={faults}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="replace data files first")
    if parser.parse_args().generate:
        generate()
    verify()
