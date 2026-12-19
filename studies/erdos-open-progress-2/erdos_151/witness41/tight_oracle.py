"""Independent, general solver for the displayed equality graph and its deletions."""
from itertools import combinations
import json
from pathlib import Path


def max_cliques(adj):
    def visit(q, p, x):
        if not (p or x):
            yield q
            return
        u = max(p | x, key=lambda u: len(p & adj[u]))
        for v in sorted(p - adj[u]):
            yield from visit(q | {v}, p & adj[v], x & adj[v])
            p.remove(v)
            x.add(v)
    return visit(frozenset(), set(adj), set())


def optimum(verts, edges):
    adj = {v: set() for v in verts}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    required = [q for q in max_cliques(adj) if len(q) >= 2]
    compatible = {v: verts - {v} for v in verts}
    large = []
    for q in required:
        if len(q) == 2:
            u, v = q
            compatible[u].remove(v)
            compatible[v].remove(u)
        else:
            large.append(q)
    best = frozenset()

    def shrink(s):
        nonlocal best
        if len(s) <= len(best):
            return
        for q in large:
            if q <= s:
                for v in q:
                    shrink(s - {v})
                return
        best = s

    for s in max_cliques(compatible):
        shrink(s)
    if any(q <= best for q in required):
        raise ValueError("invalid good set")
    return {"beta": len(best), "tau": len(verts) - len(best), "good_set": sorted(best),
            "clique_counts": {k: sum(len(q) == k for q in required) for k in sorted({len(q) for q in required})}}


def main():
    base = [set(map(int, r.split())) for r in Path(__file__).with_name("exoo46.txt").read_text().splitlines()]
    verts = set(range(41))
    edges = {(u, v) for u, v in combinations(range(41), 2) if v in base[u]}
    if (17, 34) in edges:
        raise ValueError("plant already present")
    edges.add((17, 34))
    original = optimum(verts, edges)
    if original["tau"] != 31 or 3 not in original["clique_counts"]:
        raise ValueError("not the claimed equality graph")
    mutants = {v: optimum(verts - {v}, {(a, b) for a, b in edges if v not in (a, b)})
               for v in sorted(verts)}
    print(json.dumps({"n": 41, "edges": sorted(edges), "original": original,
                      "vertex_deletions": mutants,
                      "drop": [v for v, g in mutants.items() if g["tau"] < original["tau"]]},
                     indent=1, sort_keys=True))


if __name__ == "__main__":
    main()
