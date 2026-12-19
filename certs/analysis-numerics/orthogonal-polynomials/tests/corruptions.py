"""Challenge the record verifier with distinct, canonical, false certificates."""

import sys
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src.certificates import DATA, decode, encode, read


def change(r, *path):
    result = deepcopy(r)
    parent = result
    for part in path[:-1]:
        parent = parent[part]
    key = path[-1]
    parent[key] = str(Q(parent[key])+1)
    return result


def forgeries(r):
    kind = r["kind"]
    if kind == "family":
        for path in (("moments", 12), ("polynomials", 4, 2), ("norms", 8),
                     ("recurrence", 2, 0), ("recurrence", 3, 1), ("recurrence", 4, 2),
                     ("pivots", 1), ("minors", 7), ("gram", 9, 2),
                     ("diagonal", 13), ("subdiagonal", 5)):
            yield change(r, *path)
    elif kind == "cd":
        yield change(r, "kernel", r["n"], 0)
        yield change(r, "diagonal", 2*r["n"])
        yield r | {"scale": str(-Q(r["scale"]))}
    elif kind == "sturm":
        intervals = r["intervals"]
        a = Q(intervals[0][0])
        # Disjoint pseudo-roots on the wrong side of the true spectrum.
        yield r | {"intervals": [[str(a-1000+2*i), str(a-999+2*i)]
                                 for i in range(len(intervals))]}
        yield r | {"intervals": [intervals[1], intervals[0], *intervals[2:]]}
        yield r | {"intervals": [*intervals[:-1], intervals[-2]]}
    elif kind == "quadrature":
        # Forge a rule that claims exactness one degree beyond its precision.
        m = r["moments"]
        yield r | {"moments": m[:-1]+[str(Q(m[-1])+Q(r["error"]))], "error": "0"}
        for path in (("node_poly", 0), ("numerator", 0), ("witness", 0),
                     ("moments", 2*r["n"]-1), ("integral",)):
            yield change(r, *path)
    elif kind == "drift":
        yield r | {"gram_cross": "0"}
    elif kind == "obstruction":
        for path in (("moments", 2), ("atoms", 1, 1), ("pivots", 1), ("det",),
                     ("polynomial", 0), ("norm",)):
            yield change(r, *path)
    else:
        raise RuntimeError("missing corruption strategy")


def main():
    rejected = Counter()
    seen = set()
    with DATA.open("rb") as stream:
        for record in read(stream):
            for forged in forgeries(record):
                data = encode(forged)
                if data in seen or forged == record:
                    raise RuntimeError("repeated or unchanged challenge")
                seen.add(data)
                try:
                    decode(data)
                except ValueError:
                    rejected[record["kind"]] += 1
                else:
                    raise RuntimeError(f"accepted forged {record['id']}")
    counts = dict(family=99, cd=351, sturm=324, quadrature=300, drift=5, obstruction=6)
    if rejected != counts:
        raise RuntimeError(f"unexpected challenge counts {rejected}")
    print(f"Corrupt records rejected {sum(rejected.values())}/{len(seen)}", dict(rejected))


if __name__ == "__main__":
    main()
