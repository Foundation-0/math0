"""Oracle B. Column operations for algebra, syndrome joins for the last two flips."""
import json
from pathlib import Path


def demand(test):
    if not test:
        raise ArithmeticError("bad claim or malformed matrix")


def transpose(supports, width):
    cols = [0] * width
    for i, support in enumerate(supports):
        demand(bool(support))
        for q in support:
            demand(type(q) is int and q in range(width))
            demand((cols[q] >> i) % 2 == 0)
            cols[q] += 2 ** i
    return cols


def nullspace(cols):
    # Track dependencies of columns. Each dependence has a distinct final index.
    store = {}
    relations = []
    for j, val in enumerate(cols):
        coef = 2 ** j
        while val:
            pivot = val & -val
            if pivot not in store:
                store[pivot] = val, coef
                break
            u, v = store[pivot]
            val ^= u
            coef ^= v
        else:
            relations.append(coef)
    return relations


def check(w, r, normal, dual, width):
    flips = [2 ** q for q in range(width)]
    word = sum(flips[j] for j in w)
    demand(len(w) == len(set(w)) == word.bit_count() and word < 2 ** width)
    s = 0
    for j in w:
        s ^= normal[j]
    demand(s == 0 and any((word & u).bit_count() & 1 for u in dual))
    # Every entry is kept, including degenerate and overlapping syndromes.
    table = {0: [0]}
    for u in range(width):
        table.setdefault(normal[u], []).append(flips[u])
        for v in range(u):
            table.setdefault(normal[u] ^ normal[v], []).append(flips[u] + flips[v])

    lines = [sorted(row, reverse=True) for row in r]
    cover = []
    for line in lines:
        occupied = 0
        for j in line:
            occupied |= normal[j]
        cover.append(occupied)
    # Descending roots. fixed is the set of unavailable columns.
    stack = [(normal[j], flips[j], -(2 ** j), len(w) - 2) for j in range(width)]
    prefixes = joins = matches = 0
    while stack:
        syndrome, picked, fixed, budget = stack.pop()
        prefixes += 1
        if not syndrome or budget <= 2:
            joins += 1
            for tail in table.get(syndrome, ()):
                if tail & fixed or tail.bit_count() > budget:
                    continue
                matches += 1
                candidate = picked | tail
                demand(all((candidate & u).bit_count() % 2 == 0 for u in dual))
            continue
        # Select a maximal family of checks with pairwise disjoint supports.
        residue = syndrome
        need = 0
        while residue and need <= budget:
            chosen = (residue & -residue).bit_length() - 1
            residue &= ~cover[chosen]
            need += 1
        if need > budget:
            continue
        # Last packed check, reverse lexicographic branching.
        for j in lines[chosen]:
            if fixed & flips[j]:
                continue
            fixed |= flips[j]
            stack.append((syndrome ^ normal[j], picked | flips[j], fixed, budget - 1))
    return dict(distance=len(w), prefixes=prefixes, lookups=joins, matched=matches)


def run(path):
    a = json.loads(path.read_bytes())
    n = a["n"]
    u, v = a["checks"]["X"], a["checks"]["Z"]
    cx, cz = transpose(u, n), transpose(v, n)
    for row in u:
        syndrome = 0
        for q in row:
            syndrome ^= cz[q]
        demand(syndrome == 0)
    dx, dz = nullspace(cx), nullspace(cz)
    k = len(dx) + len(dz) - n
    demand(k == a["k"] and k > 0)
    row_max = [max(map(len, block)) for block in (u, v)]
    demand(row_max == [a["w"]] * 2)
    x = check(a["witness"]["X"], v, cz, dx, n)
    z = check(a["witness"]["Z"], u, cx, dz, n)
    demand(x["distance"] == z["distance"] == a["d"])
    return dict(n=n, k=k, ranks=[n-len(dx), n-len(dz)], rows=row_max,
                cols=[max(map(int.bit_count, col)) for col in (cx, cz)],
                degree=max(i.bit_count()+j.bit_count() for i, j in zip(cx, cz)), X=x, Z=z)


if __name__ == "__main__":
    for f in sorted(Path("data/codes").glob("*.json")):
        print(json.dumps(run(f)), flush=True)
