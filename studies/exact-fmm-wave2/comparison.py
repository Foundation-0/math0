"""Minimum previous published costs including split, Kronecker and restriction closure."""

from itertools import combinations_with_replacement, product
from math import prod
from pathlib import Path
from functools import cache
import json, gzip, csv
from collections import Counter

ROOT = Path(__file__).resolve().parent
R = ROOT / "results"
FMT = sorted(combinations_with_replacement(range(1, 33), 3), key=prod)
IMPLIES = {"T": "T Z F2 Q", "Z": "Z Q F2", "Q": "Q", "F2": "F2"}


def shape(key):
    return tuple(sorted(map(int, key.split("x"))))


def label(s):
    return "x".join(map(str, s))


def read(name):
    with (gzip.open if name.endswith(".gz") else open)(ROOT / name, "rt") as f:
        yield from csv.DictReader(f)


def raw_data():
    vals = {s: {f: prod(s) for f in IMPLIES} for s in FMT}

    def add(s, f, n):
        if n:
            for g in IMPLIES[f].split():
                vals[s][g] = min(vals[s][g], int(n))

    for file in ["data/previous.csv", "audit/ranks32.csv.gz"]:
        for r in read(file):
            s = tuple(int(r[k]) for k in "mnp")
            for f in IMPLIES:
                add(s, f, r.get("ZT" if f == "T" else f))
            for k, v in r.items():
                if k.endswith("_ZT"):
                    add(s, "T", v)
    for r in read("data/grouped_reference.csv.gz"):
        add(shape(r["format"]), "Q", r["before"])
    for file in ["references/records.csv", "data/pr457_baseline.csv"]:
        for r in read(file):
            add(shape(r["format"]), r["field"], r["rank"])
    return vals


@cache
def moves(s):
    norm = lambda t: tuple(sorted(t))
    cut = []
    mul = []
    sub = []
    for i, n in enumerate(s):
        put = lambda x: norm(s[:i] + (x,) + s[i + 1 :])
        if n > 1:
            sub.append(put(n - 1))
        for k in range(1, n // 2 + 1):
            cut.append((put(k), put(n - k)))
    for a in product(*[[k for k in range(1, n + 1) if n % k == 0] for n in s]):
        b = tuple(i // j for i, j in zip(s, a))
        if a <= b and prod(a) > 1 and prod(b) > 1:
            mul.append((norm(a), norm(b)))
    return cut, mul, sub


def close(d):
    while True:
        old = d.copy()
        for s in reversed(FMT):
            for t in moves(s)[2]:
                if d[t] > d[s]:
                    d[t] = d[s]
        for s in FMT:
            c, m, _ = moves(s)
            d[s] = min(
                [d[s]] + [d[x] + d[y] for x, y in c] + [d[x] * d[y] for x, y in m]
            )
        if old == d:
            return d


def bounds():
    vals = raw_data()
    maps = {f: close({s: v[f] for s, v in vals.items()}) for f in IMPLIES}
    with (R / "baseline.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["format", *("raw_" + k for k in IMPLIES), *IMPLIES])
        for s in sorted(FMT):
            if s[0] > 1:
                w.writerow(
                    [label(s), *vals[s].values(), *(v[s] for v in maps.values())]
                )


def thresholds():
    b = {}
    for row in read("results/baseline.csv"):
        s = row["format"]
        b[s] = {k: int(row[k]) for k in IMPLIES}
        if max(shape(s)) > 16:
            for k in IMPLIES:
                b[s][k] = min(b[s][k], b[s]["Q"])
    return b


if __name__ == "__main__":
    bounds()
    b = thresholds()
    wins = []
    for r in json.loads(gzip.decompress((R / "scan.json.gz").read_bytes())):
        n = r["format"]
        f = r["field"]
        v = r["rank"]
        if v < b[n][f]:
            wins.append((b[n][f] - v, n, f, v, r["shears"]))
    print(len(wins), Counter(w[2] for w in wins), Counter(w[-1] for w in wins))
    print(sorted(wins, reverse=True)[:20])
    print("<=16", [(a, n, f, v, k) for a, n, f, v, k in wins if max(shape(n)) <= 16])
