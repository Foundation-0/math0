"""Verify the checked-in evidence without importing any certificate producer."""

import argparse
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import export
import verify_actions
import verify_groups


FILES = ("actions", "exterior", "groups", "obstructions", "precision", "sylow")


def exact_types(value):
    if isinstance(value, (list, dict)):
        for child in (value.values() if isinstance(value, dict) else value):
            exact_types(child)
    elif type(value) not in (int, str):
        raise ValueError("only strings and integers may occur as leaves")


def parse(data):
    if not data or not data.endswith(b"\n"):
        raise ValueError("empty dataset or missing final newline")
    rows = []
    for raw in data[:-1].split(b"\n"):
        row = json.loads(raw.decode("ascii"))
        if not isinstance(row, dict):
            raise ValueError("expected object")
        exact_types(row)
        if json.dumps(row, separators=(",", ":"), sort_keys=True).encode("ascii") != raw:
            raise ValueError("noncanonical record or duplicate key")
        rows.append(row)
    return rows


def read_data(root):
    directory = root / "data"
    names = [key + ".jsonl" for key in FILES]
    if sorted(p.name for p in directory.iterdir()) != names:
        raise ValueError("data file inventory")
    digests = []
    datasets = {}
    for name in names:
        path = directory / name
        content = path.read_bytes()
        digests.append(hashlib.sha256(content).hexdigest() + "  data/" + name + "\n")
        datasets[path.stem] = parse(content)
    if "".join(digests).encode("ascii") != (root / "SHA256SUMS").read_bytes():
        raise ValueError("SHA256SUMS mismatch")
    return datasets


def verify(data):
    verify_groups.verify(data["groups"], data["sylow"], data["obstructions"], data["exterior"])
    verify_actions.verify(data["actions"], data["precision"])


def report(data):
    groups = data["groups"]
    partitions = [p for g in groups for p in g["partitions"]]
    print("PASS groups", len(groups), "triples", sum(len(g["table"])**3 for g in groups),
          "classes", sum(len(g["classes"]) for g in groups),
          "subgroups", len(partitions), "cosets", sum(len(p["cosets"]) for p in partitions))
    sylow = data["sylow"]
    print("PASS primes", len(sylow), "Sylows", sum(s["count"] for s in sylow),
          "unique", sum(s["count"] == 1 for s in sylow),
          "split", sum(s["count"] > 1 for s in sylow),
          "conjugators", sum(s["count"]**2 for s in sylow))
    cases = [(a, c) for a in data["actions"] for c in a["counts"]]
    print("PASS actions", len(data["actions"]), "cases", len(cases),
          "colourings", sum(c["k"]**a["degree"] for a, c in cases),
          "orbits", sum(c["orbits"] for _, c in cases),
          "fixed counts", sum(len(c["fixed"]) for _, c in cases))
    print("PASS A4 subsets 924, A5 unions 14, derived A5 60/60 S4 24/12/4/1,"
          " Q8 normal 6/6, extension commutators 36, rounding witnesses 2")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, help="write verified native input to this file")
    args = parser.parse_args()
    data = read_data(ROOT)
    verify(data)
    if args.native:
        export.write(data, args.native)
    report(data)


if __name__ == "__main__":
    main()
