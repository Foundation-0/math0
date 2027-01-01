"""Check every normalized input before substitution, including the two thin blocks."""

import csv
import gzip
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parent
verify = runpy.run_path(str(ROOT / "verify_fmm_wave2.py"))["verify"]
log = csv.writer(sys.stdout, lineterminator="\n")
log.writerow(
    ["block", "field", "rank", "entries", "scale", "bits", "nnz", "direct_adds"]
)
for name, lifted in [("data/blocks.json.gz", False), ("results/lifted.json.gz", True)]:
    blocks = json.loads(gzip.decompress((ROOT / name).read_bytes()))
    for key, rows in blocks.items():
        dims = key[:-1]
        a, b, c = map(int, dims.split("x") if "x" in dims else dims)
        field = {"F": "F2", "Q": "Q", "T": "T", "G": "T"}[key[-1]]
        terms = []
        for u, v, z in rows:
            if [len(u), len(v), len(z)] != [a * b, b * c, c * a]:
                raise ValueError(key)
            w = [z[j * a + i] for i in range(a) for j in range(c)]
            terms.append(
                [[[i, x] for i, x in enumerate(vec) if x] for vec in (u, v, w)]
            )
        value = verify(dict(shape=[a, b, c], rank=len(terms), terms=terms, field=field))
        log.writerow([key + ("_lifted" if lifted else ""), field, len(rows), *value])
