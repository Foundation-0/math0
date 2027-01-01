"""Contractions invariant under rational changes of basis and term scalings."""

from fractions import Fraction as F
from collections import Counter
from itertools import combinations, product
from math import gcd, lcm
from pathlib import Path
import json
import sys


def matrix(row, a, b):
    return [{j: x for j, x in enumerate(row[i * b : i * b + b]) if x} for i in range(a)]


def mul(x, y):
    out = []
    for row in x:
        d = {}
        for j, t in row.items():
            for k, v in y[j].items():
                d[k] = d.get(k, 0) + t * v
        out.append({k: v for k, v in d.items() if v})
    return out


def tr(x, y):
    return sum(v * y[j].get(i, 0) for i, row in enumerate(x) for j, v in row.items())


def primitive(row):
    den = lcm(*(x.denominator for x in row))
    ints = [int(x * den) for x in row]
    g = gcd(*ints)
    return F(g, den), [x // g for x in ints]


def analyze(data, first=False):
    dims = data["n"] if first else data["shape"]
    rank = data["m"] if first else data["rank"]
    mats = []
    mass = []
    single = {}
    for i in range(rank):
        term = []
        scalar = F(1)
        for mode, name in enumerate("UVW"):
            a, b = dims[mode], dims[(mode + 1) % 3]
            if first:
                row = [0] * (a * b)
                for j, v in data[name.lower() + "_sparse"][i]:
                    row[j if mode != 2 else (j % a) * b + j // a] = F(v)
            else:
                row = list(map(F, data[name][i]))
            s, row = primitive(row)
            scalar *= s
            term.append(matrix(row, a, b))
        mats.append(term)
        mass.append(scalar)
        t = scalar * tr(mul(*term[:2]), term[2])
        if t.denominator > 1:
            single[i] = str(t)
            if first:
                return dict(term=i, trace=str(t))
    edges = []
    for i, j in combinations(range(rank), 2):
        if i in single or j in single or (mass[i] * mass[j]).denominator == 1:
            continue
        for a, b in product([i, j], repeat=2):
            x = mul(mats[i][0], mats[a][1])
            y = mul(mats[j][0], mats[i + j - a][1])
            w, z = mats[b][2], mats[i + j - b][2]
            for kind, val in [
                ("two", tr(x, w) * tr(y, z)),
                ("one", tr(mul(x, w), mul(y, z))),
            ]:
                t = val * mass[i] * mass[j]
                if t.denominator > 1:
                    edges.append([i, j, a, b, kind, str(t)])
                    break
            else:
                continue
            break
        if first and edges:
            return dict(pair=edges[0])
    return dict(content=dict(Counter(map(str, mass))), singles=single, edges=edges)


if __name__ == "__main__":
    for s in sys.argv[1:]:
        d = analyze(json.loads(Path(s).read_text()))
        print(json.dumps(dict(file=Path(s).stem, **d)))
