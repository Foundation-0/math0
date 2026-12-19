"""Construct canonical integer certificates. No verifier algebra is imported."""

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import complexes
import filtrations


def smith(matrix):
    """Euclidean row/column reduction, recording unimodular operations and U."""
    a = [row[:] for row in matrix]
    m, n = len(a), len(a[0]) if a else 0
    u = [[int(i == j) for j in range(m)] for i in range(m)]
    operations = []
    factors = []

    def move(axis, dst, src, scale=0):
        # Zero denotes swap. Otherwise add scale times a distinct vector.
        if dst == src:
            return
        operations.append([axis, dst, src, scale])
        if axis == "r":
            for b in (a, u):
                if scale:
                    b[dst] = [x + scale*y for x, y in zip(b[dst], b[src])]
                else:
                    b[dst], b[src] = b[src], b[dst]
        else:
            for row in a:
                if scale:
                    row[dst] += scale * row[src]
                else:
                    row[dst], row[src] = row[src], row[dst]

    for k in range(min(m, n)):
        pos = next(((i, j) for i in range(k, m) for j in range(k, n) if a[i][j]), None)
        if pos is None:
            break
        move("r", k, pos[0])
        move("c", k, pos[1])
        while True:
            # A nonzero remainder becomes the strictly smaller pivot.
            for i in range(k+1, m):
                while a[i][k]:
                    q = a[i][k] // a[k][k]
                    if q:
                        move("r", i, k, -q)
                    if a[i][k]:
                        move("r", i, k)
            for j in range(k+1, n):
                while a[k][j]:
                    q = a[k][j] // a[k][k]
                    if q:
                        move("c", j, k, -q)
                    if a[k][j]:
                        move("c", j, k)
            if any(a[i][k] for i in range(k+1, m)):
                continue
            # A diagonal matrix alone is insufficient. Force divisibility.
            bad = next((i for i in range(k+1, m)
                        if any(x % a[k][k] for x in a[i][k+1:])), None)
            if bad is None:
                break
            move("r", k, bad, 1)
        if a[k][k] < 0:
            a[k][k] *= -1
            u[k] = [-x for x in u[k]]
            operations.append(["neg", k])
        factors.append(a[k][k])
    return {"diagonal": factors, "operations": operations}, u


def faces(simplex):
    if len(simplex) > 1:
        for i in range(len(simplex)):
            yield simplex[:i] + simplex[i+1:], (-1)**i


def incidence(rows, columns):
    matrix = [[0]*len(columns) for _ in rows]
    index = {face: i for i, face in enumerate(rows)}
    for j, simplex in enumerate(columns):
        for face, sign in faces(simplex):
            matrix[index[face]][j] = sign
    return matrix


def chain(name, order, time):
    basis = [[s for t, s in order if t <= time and len(s) == k] for k in (1, 2, 3)]
    v, e, f = map(len, basis)
    d1 = incidence(*basis[:2])
    d2 = incidence(*basis[1:])
    s1, _ = smith(d1)
    s2, u = smith(d2)
    fields = {}
    for field in ("2", "3", "Q"):
        r, s = (sum(field == "Q" or x % int(field) != 0 for x in form["diagonal"])
                for form in (s1, s2))
        fields[field] = [v-r, e-r-s, f-s]
    record = dict(case=name, time=str(time), counts=[v, e, f], d1=d1, d2=d2,
                  smith1=s1, smith2=s2, betti=fields, chi=v-e+f)
    if 2 in s2["diagonal"]:
        # For either closed nonorientable surface, take every triangle once.
        record["torsion"] = dict(w=[1]*f, z=[sum(row)//2 for row in d2],
                                 dual=[x % 2 for x in u[s2["diagonal"].index(2)]])
    return record


def axpy(target, source, scale, p):
    for i, x in source.items():
        y = (target.get(i, 0) + scale*x) % p
        if y:
            target[i] = y
        else:
            target.pop(i, None)


def reduce_columns(order, p):
    index = {s: j for j, (_, s) in enumerate(order)}
    reduced, change, owner = [], [], {}
    for j, (_, s) in enumerate(order):
        r = {index[f]: c % p for f, c in faces(s)}
        v = {j: 1}
        while r and max(r) in owner:
            pivot = max(r)
            i = owner[pivot]
            scale = -r[pivot] * pow(reduced[i][pivot], -1, p) % p
            axpy(r, reduced[i], scale, p)
            axpy(v, change[i], scale, p)
        if r:
            owner[max(r)] = j
        reduced.append(r)
        change.append(v)
    pairs = [(i, owner.get(i)) for i, r in enumerate(reduced) if not r]
    bars = [[len(order[i][1])-1, str(order[i][0]), None if j is None else str(order[j][0])]
            for i, j in pairs if j is None or order[i][0] < order[j][0]]
    return dict(R=[sorted(c.items()) for c in reduced], V=[sorted(c.items()) for c in change],
                pairs=pairs, bars=bars)


def generate():
    orders = filtrations.cases()
    all_orders = orders.copy()
    sources = filtrations.sources()
    for name, facets in complexes.examples().items():
        simplices = {s for f in facets for k in range(1, len(f)+1) for s in combinations(f, k)}
        all_orders[name] = sorted((Fraction(len(s)-1), s) for s in simplices)
        sources[name] = dict(kind="skeleton", facets=facets, topology=complexes.validate(name, facets))

    inputs, chains, persistence, pairs = [], [], [], {}
    for name, order in sorted(all_orders.items()):
        inputs.append(dict(case=name, source=sources[name], order=[(str(t), s) for t, s in order]))
        chains.extend(chain(name, order, t) for t in sorted({t for t, _ in order}))
        fields = {str(p): reduce_columns(order, p) for p in (2, 3)}
        persistence.append(dict(case=name, fields=fields))
        if name in orders:
            pairs[name] = {p: field["pairs"] for p, field in fields.items()}
    return {"inputs": inputs, "chains": chains, "persistence": persistence,
            "comparisons": [filtrations.certify(orders, pairs)]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace tracked data and SHA256SUMS")
    write = parser.parse_args().write
    artifacts = {}
    for stem, rows in sorted(generate().items()):
        artifacts[f"data/{stem}.jsonl"] = b"".join(
            (json.dumps(r, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()
            for r in rows)
    artifacts["SHA256SUMS"] = "".join(
        f"{hashlib.sha256(body).hexdigest()}  {path}\n" for path, body in artifacts.items()).encode()
    for path, body in artifacts.items():
        if write:
            (ROOT / path).write_bytes(body)
        elif (ROOT / path).read_bytes() != body:
            raise ValueError(f"non-reproducible file: {path}")
    print("Wrote certificates" if write else "Byte-for-byte regeneration passed")


if __name__ == "__main__":
    main()
