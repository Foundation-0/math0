"""Twelve distinct, well-formed JSON forgeries per certificate."""

import copy
import json
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import certify


def attacks(r):
    """Paths refer to actual mathematical claims, including nested witnesses."""
    if r["kind"] == "root":
        yield ("gram", 0, 1), 0
        yield ("determinant",), r["determinant"] + 1
        yield ("minimum",), 1
        yield ("kissing",), r["kissing"] // 2
        yield ("roots", 0), r["roots"][1]
        yield ("roots", -1, 0), r["roots"][-1][0] + 1
        yield ("hermite_power",), str(Fraction(r["hermite_power"]) + 1)
        yield ("dual", "minimum"), "0"
        yield ("dual", "gram", 0, 0), "0"
        yield ("dual", "vectors"), r["dual"]["vectors"][:-1]
        yield ("dual", "density", "squared_coefficient"), "1/128"
        if "cosets" in r:
            yield ("cosets", 0, "relevant"), False
        elif "norm4" in r:
            yield ("norm4", 1024), r["norm4"][1025]
        else:
            yield ("density", "pi_power"), 0
    elif r["kind"] == "reduction":
        yield ("basis", 0, 0), r["basis"][0][0] - 1
        yield ("metric", 0, 0), True  # true and 1 compare equal under loose typing
        yield ("reduced", 0, 1), r["reduced"][0][1] + 1
        yield ("U", 1, 0), r["U"][1][0] + 1
        yield ("inverse", 0, 1), r["inverse"][0][1] - 1
        yield ("det",), -r["det"]
        yield ("delta",), "1/4"
        yield ("mu", 1, 0), "3/4"
        yield ("norms", -1), "0"
        yield ("norms", 0), "-" + r["norms"][0]
        yield ("projected_counts",), r["projected_counts"] + [2]
        if r["drift"]:
            yield ("drift", "dot_hex"), "0x1.a0p+0"
        else:
            yield ("mu", 0, 0), "2/2"
    elif r["kind"] == "minkowski":
        yield ("lattice", 0, 0), 0
        yield ("body", 0, 0), "-1"
        yield ("shape",), "cross" if r["shape"] == "box" else "box"
        yield ("boundary",), "open" if r["boundary"] == "closed" else "closed"
        yield ("volume",), str(Fraction(r["volume"]) + 1)
        yield ("determinant",), -r["determinant"]
        yield ("minima", -1), "0"
        yield ("witnesses", 0), [0] * len(r["lattice"])
        yield ("bounds", 0), r["bounds"][0] - 1
        yield ("inside_count",), r["inside_count"] + 2
        yield ("point",), [0] * len(r["lattice"])
        yield ("second_ratio",), "2"
    else:
        yield ("vertices", 0), r["vertices"][1]
        yield ("vertices", -1, -1), r["vertices"][-1][-1] + 1
        yield ("volume",), str(Fraction(r["volume"]) + Fraction(1, 6))
        yield ("interior",), r["interior"] + 1
        yield ("boundary",), r["boundary"] - 1
        yield ("ehrhart", 0), "0"
        yield ("ehrhart", 1), str(Fraction(r["ehrhart"][1]) + 1)
        yield ("ehrhart", -1), "-" + r["ehrhart"][-1]
        yield ("counts", 0), True
        yield ("counts", 1), r["counts"][1] + 1
        yield ("counts", -1), r["counts"][-1] - 1
        if r["kind"] == "reeve":
            yield ("h_star", 2), r["r"]
        else:
            yield ("vertices",), r["vertices"][:-1]


def main():
    counts = Counter()
    for group in certify.inventory():
        rows = certify.read(certify.ROOT / "data", group)
        certify.verify_file(group, rows)
        for row in rows:
            seen = {json.dumps(row, sort_keys=True)}
            for path, replacement in attacks(row):
                forged = copy.deepcopy(row)
                parent = forged
                for k in path[:-1]:
                    parent = parent[k]
                parent[path[-1]] = replacement
                payload = json.dumps(forged, sort_keys=True)
                if payload in seen:
                    raise RuntimeError(f"duplicate attack {row['id']} {path}")
                seen.add(payload)
                decoded = certify.decode(payload.encode())
                try:
                    certify.verify_record(decoded)
                except ValueError:
                    counts[row["kind"]] += 1
                else:
                    raise RuntimeError(f"forgery accepted {row['id']} {path}")
            if len(seen) != 13:
                raise RuntimeError("incomplete corruption battery")
    print(f"rejected {sum(counts.values())} corrupt records",
          " ".join(f"{k}={v}" for k, v in sorted(counts.items())))


if __name__ == "__main__":
    main()
