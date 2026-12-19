"""Regenerate the proofs in memory and verify the committed certificates."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from census import census
from morse import require
from export import header
import mutations
import records


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("ascii")


def unique(items):
    value = dict(items)
    require(len(items) == len(value), "duplicate JSON key")
    return value


def invalid_number(value):
    raise ValueError(f"non-integral JSON number: {value}")


def regenerate(write):
    directory = ROOT / "certificates"
    proofs = records.generate()
    proofs["census"] = census()
    # Check the new proof before writing any files, even during regeneration.
    records.verify(proofs)
    encoded = {name: encode(proofs[name]) for name in sorted(proofs)}
    manifest = "".join(f"{sha256(raw).hexdigest()}  certificates/{name}.json\n"
                       for name, raw in encoded.items()).encode("ascii")
    sums = ROOT / "SHA256SUMS"
    if write:
        directory.mkdir(exist_ok=True)
        for name, raw in encoded.items():
            (directory / (name + ".json")).write_bytes(raw)
        sums.write_bytes(manifest)

    require({p.name for p in directory.iterdir()} == {n + ".json" for n in encoded},
            "unexpected certificate directory contents")
    data = {}
    for name, raw in encoded.items():
        path = directory / (name + ".json")
        require(path.is_file() and not path.is_symlink(), "expected regular proof file")
        actual = path.read_bytes()
        require(actual == raw, f"certificate byte mismatch: {name}")
        data[name] = json.loads(actual, object_pairs_hook=unique, parse_float=invalid_number,
                                parse_constant=invalid_number)
    require(sums.read_bytes() == manifest, "SHA256SUMS byte mismatch")
    print(f"regeneration: {len(data)} certificates and SHA256SUMS identical")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="write regenerated files")
    parser.add_argument("--header", action="store_true", help="export verified rows to C")
    args = parser.parse_args()
    data = regenerate(args.generate)
    records.verify(data)
    print(f"{len(records.MODELS)} triangulations, {len(data['cancellations'])} cancellations,"
          f" {len(records.OBSTRUCTIONS) + 2} counterexamples")
    if args.header:
        (ROOT / "build").mkdir(exist_ok=True)
        (ROOT / "build" / "named.h").write_bytes(header(data))
    totals = {key: sum(row[key] for row in data["census"]) for key in data["census"][0]}
    require((totals["complexes"], totals["gradients"], totals["cyclic"],
             totals["unique"], totals["nontrivial_unique"], totals["multiple"],
             totals["cyclic_reversals"]) == (126, 41025, 5756, 207024, 52200, 32706, 65412),
            "census regression")
    print(f"{totals['complexes']} complexes: {totals['gradients']} gradients,"
          f" {totals['cyclic']} cyclic fields")
    print(f"{totals['unique']} unique reversals ({totals['nontrivial_unique']} indirect),"
          f" {totals['multiple']} competing endpoint pairs,"
          f" {totals['cyclic_reversals']} cyclic reversals")
    mutations.edge_cases()
    proofs = mutations.proof_faults(data)
    code = mutations.code_faults()
    print(f"Python mutations killed: {proofs+code}/{proofs+code} (100%),"
          f" {proofs} proof edits and {code} code faults")


if __name__ == "__main__":
    main()
