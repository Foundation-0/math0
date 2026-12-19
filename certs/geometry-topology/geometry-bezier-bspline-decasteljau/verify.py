"""Verify certificates and exercise semantic corruption tests in isolation."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import bezier_check
import native_check
import spline_check
import witness_check


SUITES = {
    "bezier": (bezier_check, {"bernstein": 13, "bezier": 39}),
    "splines": (spline_check, {"boehm": 24, "corner": 3, "nurbs": 3}),
    "witnesses": (witness_check, {"envelope": 3, "polynomial": 4, "cusp": 1,
                                  "loop": 1, "inflection": 3, "binary32": 4}),
}


def require(condition, name):
    if not condition:
        raise ValueError(name)


def read_inputs():
    paths = [ROOT / "data" / (s + ".jsonl") for s in SUITES]
    require(set((ROOT / "data").glob("*.jsonl")) == set(paths), "dataset file list")
    raw = [path.read_bytes() for path in paths]
    expected = "".join(f"{sha256(data).hexdigest()}  data/{path.name}\n"
                       for path, data in zip(paths, raw))
    require((ROOT / "SHA256SUMS").read_bytes() == expected.encode("ascii"), "manifest")
    return raw


def decode(data):
    lines = data.splitlines(keepends=True)
    require(len(set(lines)) == len(lines), "duplicate record")
    rows = []
    for line in lines:
        row = json.loads(line)
        canonical = json.dumps(row, sort_keys=True, separators=(",", ":"), allow_nan=False)
        require(line == (canonical + "\n").encode("ascii"), "noncanonical JSON line")
        rows.append(row)
    return rows


def coverage(name, rows):
    require(Counter(row["kind"] for row in rows) == SUITES[name][1], "record counts")
    if name == "bezier":
        bases = sorted(r["degree"] for r in rows if r["kind"] == "bernstein")
        curves = [r for r in rows if r["kind"] == "bezier"]
        require(bases == list(range(13)), "basis degrees")
        require({(r["degree"], r["u"], len(r["control"][0])) for r in curves}
                == {(n, u, d) for n in bases for d, u in enumerate(("1/5", "3/7", "17/19"), 1)},
                "dimensions and split parameters")
        require(sum(len(r["grid"]) for r in curves) == 445, "sample count")
    elif name == "splines":
        families = Counter((r["degree"], r["insert"]) for r in rows if r["kind"] == "boehm")
        require(families == {(p, t): p for p in (1, 2, 3) for t in ("1/9", "0", "5/8", "17/11")},
                "insertion cases")
        require({r["degree"] for r in rows if r["kind"] == "corner"} == {1, 2, 3},
                "corner degrees")
        require({r["quarters"] for r in rows if r["kind"] == "nurbs"} == {1, 2, 4},
                "arc lengths")
    else:
        originals = [r["polygons"][0]["controls"] for r in rows if r["kind"] == "envelope"]
        require([["-1", "0"], ["0", "1"], ["1", "0"]] in originals, "strict example")
        require([["0", "0"], ["1", "2"], ["2", "4"]] in originals, "affine example")
        require({len(r["controls"])-1 for r in rows if r["kind"] == "binary32"}
                == {24, 30, 32}, "binary32 degrees")


def verify():
    total = rejected = 0
    for name, data in zip(SUITES, read_inputs(), strict=True):
        module, counts = SUITES[name]
        rows = decode(data)
        coverage(name, rows)
        tested = Counter()
        for i, row in enumerate(rows, 1):
            module.check(row)
            total += 1
            for label, bad in module.mutations(row):
                where = f"{name}.jsonl line {i}, {label}"
                require(row != bad, "no-op mutation in " + where)
                try:
                    module.check(bad)
                except ValueError:
                    tested[row["kind"]] += 1
                else:
                    raise ValueError("accepted mutation in " + where)
        require(tested.keys() == counts.keys(), "missing mutation family")
        rejected += sum(tested.values())
        print(f"{name} records={len(rows)} mutations_rejected={sum(tested.values())}")
    print(f"python records={total} mutations_rejected={rejected} exact_residual=0")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", action="store_true", help="cross-check the compiled engine")
    args = parser.parse_args()
    verify()
    if args.native:
        native_check.check(ROOT / "build" / "engine")
