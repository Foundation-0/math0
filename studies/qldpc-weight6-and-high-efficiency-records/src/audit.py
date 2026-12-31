"""Reconcile both oracle transcripts with the exact search and the capacity table."""
from pathlib import Path
import csv
import json
from fractions import Fraction


def need(ok, where):
    if not ok:
        raise ValueError(where)


def transcript(name):
    return map(json.loads, Path("results", "oracle_"+name+".jsonl").read_text().splitlines())


def next_line(label):
    try:
        return next(stream)
    except StopIteration as err:
        raise ValueError(label) from err


stream = iter(Path("results/exact.txt").read_text().splitlines())
with Path("results/comparison.csv").open() as f:
    comparisons = list(csv.DictReader(f))
records = {(int(r["n"]), int(r["k"]), int(r["d"])): r for r in comparisons}
paths = sorted(Path("data/codes").glob("*.json"))
need(len(records) == len(paths) == len(comparisons) == 48, "code set")
print("n,k,d,w,rank_X,rank_Z,col_X,col_Z,combined,dx,dz,cpp_visits,A_visits,B_prefixes,B_lookups")
for file, a, b in zip(paths, transcript("a"), transcript("b"), strict=True):
    r = json.loads(file.read_bytes())
    n, k, d, w = [r[key] for key in "nkdw"]
    ident = file.stem
    table = records.pop((n, k, d))
    need(table["score"] == str(Fraction(k*d*d, n)) and int(table["w"]) == w, ident)
    need(a["k"] == b["k"] == k and a["n"] == b["n"] == n, ident)
    need(a["max_total_degree"] == b["degree"] <= w, ident)
    need(next_line(ident) == ident, ident)
    rx, rz = b["ranks"]
    need(next_line(ident) ==
         f"n {n} k {k} w {w} rankX {rx} rankZ {rz} period {r['period']}", ident)
    nodes = 0
    for i, t in enumerate("XZ"):
        delta = r["d"+t.lower()]
        need(next_line(ident) == t, t)
        need(a[t]["rank"] == b["ranks"][i], ident)
        need(a[t]["max_row"] == b["rows"][i] == w, ident)
        need(a[t]["max_col"] == b["cols"][i], ident)
        need(a[t]["d"] == b[t]["distance"] == delta == d, ident)
        need(bool(a[t]["visits"] or b[t]["prefixes"]), ident)
        for m in range(1, delta+1):
            words = next_line(ident).split()
            need(words[0:3] == ["limit", str(m), "visits"] and words[4] == "zero", ident)
            nodes += int(words[3])
            if m < delta:
                need(words[6:] == ["excluded"], ident)
            else:
                need(words[6] == "logical" and list(map(int, words[7:])) == r["witness"][t], ident)
    print(n, k, d, w, rx, rz, *b["cols"], b["degree"], r["dx"], r["dz"], nodes,
          sum(a[t]["visits"] for t in "XZ"), sum(b[t]["prefixes"] for t in "XZ"),
          sum(b[t]["lookups"] for t in "XZ"), sep=",")
need(not records and next(stream, None) is None, "extra claims")
