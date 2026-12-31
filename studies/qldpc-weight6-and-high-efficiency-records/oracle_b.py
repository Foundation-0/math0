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


def check(w, r, normal, dual, width, step, transfer=False):
    flips = [2 ** q for q in range(width)]
    demand(isinstance(w, list) and all(type(j) is int and j in range(width) for j in w))
    word = sum(flips[j] for j in w)
    demand(len(w) == len(set(w)) == word.bit_count() and word < 2 ** width)
    s = 0
    for j in w:
        s ^= normal[j]
    demand(s == 0 and any((word & u).bit_count() & 1 for u in dual))
    if transfer:
        return dict(distance=len(w), prefixes=0, lookups=0, matched=0, via="Z")
    degree = max(map(int.bit_count, normal))
    # Store every tail up to two flips.
    depth = 2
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
    limit = len(w) - 1
    if limit & 1 and not any(x.bit_count() % 2 == 0 for x in normal):
        limit -= 1
    stack = [(normal[j], flips[j], flips[j]-1, limit-1)
             for j in range(step-1, width, step)]
    prefixes = joins = matches = 0
    while stack:
        syndrome, picked, live, budget = stack.pop()
        prefixes += 1
        if not syndrome:
            matches += 1
            demand(all((picked & u).bit_count() % 2 == 0 for u in dual))
            continue
        if syndrome.bit_count() > degree * budget:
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
    step = a["period"]
    demand(set(a["checks"]) == {"X", "Z"} and sorted(a["witness"]) == ["X", "Z"])
    for key in "n k dx dz d w period".split():
        demand(type(a[key]) == int and a[key] >= 1)
    demand(n % step == 0 and a["w"] in range(5, 9) and a["d"] >= 8)
    cx, cz = transpose(u, n), transpose(v, n)
    # Translation one place backwards in every column block and row block.
    for block in (u, v):
        demand(len(block) % step == 0)
        for index, row in enumerate(block):
            demand(type(row) is list)
            before = index - 1 if index % step else index + step - 1
            demand(sorted(j-1 if j % step else j+step-1 for j in row) == sorted(block[before]))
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
    for side in ("X", "Z"):
        demand(a["d"+side.lower()] == len(a["witness"][side]))
    if "exchange" in a:
        permutation = a["exchange"]
        demand(len(permutation) == n and a["dx"] == a["dz"])
        for j, image in enumerate(permutation):
            demand(type(image) == int and 0 <= image < n and permutation[image] == j)
        # An involution taking the Z list onto the X list also maps X back to Z.
        demand(sorted(sorted(permutation[q] for q in r) for r in v) == sorted(map(sorted, u)))
    x = check(a["witness"]["X"], v, cz, dx, n, step, "exchange" in a)
    z = check(a["witness"]["Z"], u, cx, dz, n, step)
    demand((x["distance"], z["distance"]) == (a["dx"], a["dz"]))
    demand(min(x["distance"], z["distance"]) == a["d"])
    demand(all(l.bit_count()+r.bit_count() <= a["w"] for l, r in zip(cx, cz)))
    return dict(n=n, k=k, ranks=[n-len(dx), n-len(dz)], rows=row_max,
                cols=[max(map(int.bit_count, col)) for col in (cx, cz)],
                degree=max(i.bit_count()+j.bit_count() for i, j in zip(cx, cz)), X=x, Z=z)


if __name__ == "__main__":
    from sys import argv
    inputs = [Path(s) for s in argv[1:]] if len(argv) > 1 else sorted(Path("data/codes").glob("*.json"))
    demand(len(inputs) > 0)
    for f in inputs:
        print(json.dumps(run(f)), flush=True)
