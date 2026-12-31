"""Derive the free shift coordinates from publicly listed block templates."""
from collections import Counter, defaultdict
import json
from pathlib import Path


def expressions(spec, width):
    p = spec["period"]
    x, z = (spec["base"][t] for t in "XZ")
    rows = x+z
    edges = [(i, j, s) for i, row in enumerate(rows) for j, s in row]
    count = len(edges)
    # A forest in the row and column incidence graph fixes the cyclic origins.
    parent = list(range(len(rows)+width))

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    equations = []
    for pos, (i, j, _) in enumerate(edges):
        u, v = root(i), root(len(rows)+j)
        if u != v:
            parent[u] = v
            equations.append([int(q == pos) for q in range(count)])
    fixed = len(equations)
    # Equal differences in the parent specify cancelling pairs of terms.
    for i in range(len(x)):
        for j in range(len(x), len(rows)):
            groups = defaultdict(list)
            for a, (r, c, u) in enumerate(edges):
                if r != i:
                    continue
                for b, (t, k, v) in enumerate(edges):
                    if t == j and c == k:
                        groups[(u-v) % p].append((a, b))
            for pairs in groups.values():
                if len(pairs) % 2:
                    raise ValueError("parent does not commute")
                while pairs:
                    equation = [0] * count
                    for sign in (1, -1):
                        a, b = pairs.pop()
                        equation[a] += sign
                        equation[b] -= sign
                    equations.append(equation)
    # Only unit pivots permit the result to be used for every modulus.
    pivots = {}
    while True:
        rank = len(pivots)
        pivot = next(((i, j) for i in range(rank, len(equations))
                      for j, v in enumerate(equations[i]) if abs(v) == 1), None)
        if pivot is None:
            break
        i, j = pivot
        equations[rank], equations[i] = equations[i], equations[rank]
        row = equations[rank]
        if row[j] < 0:
            row = equations[rank] = [-a for a in row]
        for r, vec in enumerate(equations):
            if r != rank and vec[j]:
                equations[r] = [a-vec[j]*b for a, b in zip(vec, row)]
        pivots[j] = rank
    if any(any(eq) for eq in equations[len(pivots):]):
        raise ValueError("unresolved congruences")
    free = [j for j in range(count) if j not in pivots]
    forms = [[] for row in rows]
    for q, (i, c, _) in enumerate(edges):
        vector = [-equations[pivots[q]][j] if q in pivots else int(j == q) for j in free]
        forms[i].append((c, vector))
    # Independent symbolic check before substituting any coordinates.
    for left in forms[:len(x)]:
        for right in forms[len(x):]:
            differences = Counter(tuple(a-b for a, b in zip(u, v))
                                  for c, u in left for j, v in right if c == j)
            if any(n % 2 for n in differences.values()):
                raise ValueError("unpaired difference")
    return dict(X=forms[:len(x)], Z=forms[len(x):]), fixed, len(free)


def evaluate(forms, point, p):
    return {side: [[[c, sum(x*y for x, y in zip(point, vector, strict=True)) % p]
                    for c, vector in row] for row in rows] for side, rows in forms.items()}


if __name__ == "__main__":
    def load(name):
        return json.loads(Path("data", name+".json").read_bytes())
    templates, coordinates, specs = map(load, ["parents", "coordinates", "patterns"])
    if set(coordinates) != {name for name, s in specs.items() if "base" in s}:
        raise ValueError("incomplete coordinates")
    if {v["template"] for v in coordinates.values()} != set(templates):
        raise ValueError("template list")
    print("source,blocks,rows_X,rows_Z,fixed,free,children")
    for name, source in sorted(templates.items()):
        width, remainder = divmod(int(name.split("-")[0]), source["period"])
        if remainder:
            raise ValueError(name)
        forms, fixed, free = expressions(source, width)
        total = 0
        for key, record in coordinates.items():
            if record["template"] == name:
                pattern = specs[key]
                if evaluate(forms, record["point"], pattern["period"]) != pattern["base"]:
                    raise ValueError(key)
                total += 1
        print(name, width, len(forms["X"]), len(forms["Z"]), fixed, free, total, sep=",")
