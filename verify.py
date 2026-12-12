"""Read and verify the published certificates, including negative controls."""

import argparse
import hashlib
import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import comparison_check
import topology
import mutations
from algebra import check_chain, check_elder, check_maps, check_reduction, integer, require

# Final rational Betti numbers. Each of the two closed nonorientable
# surfaces also has a single Z/2 summand in H1.
BETTI = {
    "free": [1, 1, 1], "circle": [1, 1, 0], "sphere": [1, 0, 1], "torus": [1, 2, 1],
    "rp2": [1, 0, 0], "klein": [1, 1, 0], "mobius": [1, 1, 0], "dunce": [1, 0, 0],
}
KINDS = {"rips": "rips", "perturbed": "rips", "wide": "rips", "lower_star": "lower_star",
         "exact": "weighted", "rounded": "weighted", "stepwise": "weighted"}


def check_types(obj, key=None):
    if isinstance(obj, list):
        for value in obj:
            check_types(value)
    elif isinstance(obj, dict):
        for field, value in obj.items():
            check_types(value, field)
    elif type(obj) is bool:
        require(key == "orientable", "boolean used in place of an integer")
    else:
        require(obj is None or integer(obj) or type(obj) is str, "inexact JSON value")


def read_data():
    names = ["chains", "comparisons", "inputs", "persistence"]
    paths = sorted((ROOT / "data").glob("*.jsonl"))
    require([f.stem for f in paths] == names, "unexpected dataset")
    manifest, data = [], {}
    for path in paths:
        raw = path.read_bytes()
        manifest.append(f"{hashlib.sha256(raw).hexdigest()}  data/{path.name}\n")
        rows = [json.loads(line) for line in raw.splitlines()]
        check_types(rows)
        # Also rules out duplicate keys, alternate number encodings and ragged lines.
        expected = "".join(json.dumps(row, sort_keys=True, separators=(",", ":"))+"\n"
                           for row in rows)
        require(raw == expected.encode(), "noncanonical JSONL")
        data[path.stem] = rows
    require((ROOT / "SHA256SUMS").read_bytes() == "".join(manifest).encode(), "digest mismatch")
    return data


def rational(x):
    q = Fraction(x)
    require(str(q) == x, "expected a canonical rational string")
    return q


def build_order(name, source):
    kind = source["kind"]
    require(kind == KINDS.get(name, "skeleton"), "wrong filtration kind")
    if kind == "skeleton":
        topology.validate(name, source["facets"], source["topology"])
    if kind in ("rips", "weighted"):
        d = [list(map(rational, row)) for row in source["distances"]]
        n = len(d)
        require(n > 0 and all(len(row) == n for row in d), "distance shape")
        for i, j in product(range(n), repeat=2):
            require(d[i][j] == d[j][i] and (d[i][j] > 0 if i != j else d[i][j] == 0),
                    "distance symmetry or sign")
            if kind == "rips":
                require(all(d[i][j] <= d[i][k]+d[k][j] for k in range(n)), "triangle inequality")
        simplices = {s for k in (1, 2, 3) for s in combinations(range(n), k)}
    else:
        simplices = {s for f in source["facets"] for k in range(1, len(f)+1)
                     for s in combinations(f, k)}
        n = sum(len(s) == 1 for s in simplices)
        require(all((i,) in simplices for i in range(n)), "vertex labels")
    heights = list(map(rational, source["heights"])) if "heights" in source else [Fraction(0)]*n
    require(len(heights) == n, "height count")
    order = []
    for s in simplices:
        require(1 <= len(s) <= 3 and sorted(set(s)) == list(s), "invalid simplex")
        if kind == "skeleton":
            t = Fraction(len(s)-1)
        elif kind == "lower_star":
            t = max(heights[v] for v in s)
        else:
            t = max([heights[v] for v in s] + [d[i][j] for i, j in combinations(s, 2)])
        order.append((t, s))
    return sorted(order, key=lambda item: (item[0], len(item[1]), item[1]))


def native_input(orders, pairings, persistence):
    rows = [str(len(orders))]
    for entry in persistence:
        name = entry["case"]
        order = orders[name]
        columns = entry["fields"]["2"]["R"]
        rows.append(str(len(order)))
        lows = {j: i for i, j in pairings[name]["2"] if j is not None}
        for j, (_, s) in enumerate(order):
            nz = [i for i, _ in columns[j]]
            row = [len(s)-1, *s, *([-1]*(3-len(s))), lows.get(j, -1), len(nz), *nz]
            rows.append(" ".join(map(str, row)))
    return "\n".join(rows) + "\n"


def check_ambiguity(persistence):
    """All graded F2 endpoints coincide despite different integral H1 groups."""
    records = {r["case"]: r["fields"] for r in persistence}
    for field in ("2", "3"):
        rp, free = (records[name][field]["bars"] for name in ("rp2", "free"))
        require((Counter(map(tuple, rp)) == Counter(map(tuple, free))) == (field == "2"),
                "incorrect coefficient-field obstruction")


def verify(data):
    names = sorted(set(BETTI) | set(KINDS))
    for key in ("inputs", "persistence"):
        require([row["case"] for row in data[key]] == names, "missing or repeated case")
    orders, pairings, sources = {}, {}, {}
    cursor = 0
    rank_tests = bars = pairs = 0
    for row, persistence in zip(data["inputs"], data["persistence"], strict=True):
        name = row["case"]
        source = row["source"]
        order = build_order(name, source)
        require(row["order"] == [[str(t), list(s)] for t, s in order], "filtration order mismatch")
        orders[name] = order
        sources[name] = source
        times = sorted(set(t for t, _ in order))
        states = data["chains"][cursor:cursor+len(times)]
        require([state["time"] for state in states] == list(map(str, times)), "threshold mismatch")
        cursor += len(states)
        for state, t in zip(states, times):
            require(state["case"] == name, "wrong chain label")
            check_chain(state, [entry for entry in order if entry[0] <= t])
        if name in BETTI:
            for field, actual in states[-1]["betti"].items():
                extra = int(field == "2" and name in ("rp2", "klein"))
                h0, h1, h2 = BETTI[name]
                require(actual == [h0, h1+extra, h2+extra], "wrong surface Betti numbers")
        pairings[name] = {}
        require(set(persistence["fields"]) == {"2", "3"}, "wrong persistence fields")
        for key, result in persistence["fields"].items():
            matched = check_reduction(result, order, int(key))
            check_elder(order, matched)
            check_maps(states, order, matched, int(key))
            pairings[name][key] = matched
            rank_tests += 3 * len(times)*(len(times)+1)//2
            pairs += len(matched)
            bars += len(result["bars"])
    require(cursor == len(data["chains"]), "unexpected chains")
    check_ambiguity(data["persistence"])
    require(len(data["comparisons"]) == 1, "expected a comparison record")
    args = [{k: d[k] for k in KINDS} for d in (sources, orders, pairings)]
    comparison_check.validate(*args, data["comparisons"][0])
    print(f"PASS cases={len(names)} simplices={sum(map(len, orders.values()))} thresholds={cursor} "
          f"induced_ranks={rank_tests} pairs={pairs} nonempty_bars={bars}")
    return orders, pairings, args


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, help="export verified orders, F2 columns and pivots")
    args = parser.parse_args()
    data = read_data()
    orders, pairings, comparisons = verify(data)
    mutations.run(data, orders, pairings, comparisons, build_order)
    if args.native:
        args.native.write_text(native_input(orders, pairings, data["persistence"]),
                               encoding="ascii")


if __name__ == "__main__":
    main()
