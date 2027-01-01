"""Test an obstruction and all direct proportional-pair merges on the 58 inputs."""

import gzip
import json
import sys
import runpy
import hashlib
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

analyze = runpy.run_path(str(Path(__file__).with_name("invariants.py")))["analyze"]


@lru_cache(maxsize=65536)
def ratio(value, first):
    return Fraction(value) / Fraction(first)


def mergers(obj):
    # Sparse rows normalized by a nonzero coefficient. Equality is exact.
    seen = [{} for _ in range(3)]
    table = {}
    hits = []
    for i in range(obj["m"]):
        ids = []
        for k, name in enumerate(("u_sparse", "v_sparse", "w_sparse")):
            row = sorted(obj[name][i])
            key = tuple((j, ratio(x, row[0][1])) for j, x in row)
            ids.append(seen[k].setdefault(key, len(seen[k])))
        for k in range(3):
            pair = (k, ids[k], ids[(k + 1) % 3])
            if pair in table:
                hits.append([table[pair], i, k])
            table[pair] = i
    return hits


if __name__ == "__main__":
    files = sorted(Path(sys.argv[1]).glob("schemes_*/*.json.gz"))
    if len(files) != 58:
        raise ValueError("wrong checkout")
    for path in files:
        raw = path.read_bytes()
        obj = json.loads(gzip.decompress(raw))
        print(
            json.dumps(
                dict(
                    file=path.name,
                    sha256=hashlib.sha256(raw).hexdigest(),
                    rank=obj["m"],
                    mergers=mergers(obj),
                    witness=analyze(obj, True),
                )
            ),
            flush=True,
        )
