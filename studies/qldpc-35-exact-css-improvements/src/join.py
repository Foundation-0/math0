"""Oracle B. Column operations for algebra, syndrome joins for the last two or three flips."""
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
    # Store every tail up to two flips. For deeper runs include all triples.
    depth = 3 if len(w) >= 12 else 2
    table = {0: 0}
    multiple = {}

    def register(key, value):
        if key in table:
            multiple.setdefault(key, []).append(value)
        else:
            table[key] = value

    for u in range(width):
        register(normal[u], flips[u])
        for v in range(u):
            mask = flips[u] + flips[v]
            sy = normal[u] ^ normal[v]
            register(sy, mask)
            if depth == 3:
                for i in range(v):
                    register(sy ^ normal[i], mask + flips[i])

    cover = []
    lines = []
    for line in r:
        occupied = 0
        positions = 0
        for j in line:
            occupied |= normal[j]
            positions |= flips[j]
        cover.append(~occupied)
        lines.append(positions)
    # Descending roots. live marks the lower indices still usable.
    stack = [(normal[j], flips[j], flips[j]-1, len(w)-2) for j in range(width)]
    prefixes = joins = matches = 0
    while stack:
        syndrome, picked, live, budget = stack.pop()
        prefixes += 1
        if not syndrome:
            matches += 1
            demand(all((picked & u).bit_count() % 2 == 0 for u in dual))
            continue
        # Pack disjoint odd checks, starting from the lowest index.
        rest = syndrome
        allowance = budget
        shortest = width + 1
        while rest and allowance:
            i = (rest & -rest).bit_length() - 1
            choices = lines[i] & live
            if not choices:
                break
            count = choices.bit_count()
            if count < shortest:
                shortest, branch = count, choices
            rest &= cover[i]
            allowance -= 1
        if rest:
            continue
        # Branch by the largest chosen member of a constrained check.
        while branch:
            j = branch.bit_length()-1
            q = flips[j]
            branch -= q
            live -= q
            target = syndrome ^ normal[j]
            if budget > depth + 1:
                stack.append((target,picked | q,live,budget - 1))
                continue
            joins += 1
            end = table.get(target)
            if end is None:
                continue
            for tail in (end,*multiple.get(target, ())):
                if tail & live == tail:
                    matches += 1
                    candidate = picked | q | tail
                    demand(all((candidate & u).bit_count() % 2 == 0 for u in dual))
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
