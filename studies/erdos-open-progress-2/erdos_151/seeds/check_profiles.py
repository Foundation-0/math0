"""Verify profile maxima by incremental hypergraph dualization, not clause branching."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path


def must(ok):
    if not ok:
        raise ValueError("profile certificate mismatch")


def main():
    root = Path(__file__).resolve().parent
    a = [set(i for i, c in enumerate(r) if c == "1")
         for r in (root / "3-10-39-1.adj").read_text().splitlines()]
    nine = []

    def grow(prefix, candidates):
        if len(prefix) == 9:
            nine.append(frozenset(prefix))
        else:
            for j, v in enumerate(candidates):
                if len(candidates)-j < 9-len(prefix):
                    break
                grow(prefix+[v], [u for u in candidates[j+1:] if u not in a[v]])

    grow([], list(range(39)))
    rows = json.loads((root / "profile-results.json").read_text())["records"]
    todo = {d for k in range(3) for d in combinations(range(39), k)}
    exceptions = []
    for row in rows:
        d = tuple(row["deleted"])
        must(d in todo)
        todo.remove(d)
        slots = {v: 9 - len(adj.difference(d)) for v, adj in enumerate(a) if v not in d}
        eligible = {v for v in slots if slots[v] > 0}
        clauses = {s & eligible for s in nine if s.isdisjoint(d)}
        minimal = {frozenset()}
        for c in sorted(clauses, key=lambda c: (len(c), sorted(c))):
            if all(not s.isdisjoint(c) for s in minimal):
                continue
            nxt = set()
            for s in minimal:
                if not s.isdisjoint(c):
                    nxt.add(s)
                elif len(s) < 9:
                    nxt.update(s | {u} for u in c if a[u].isdisjoint(s))
            minimal = set()
            for s in sorted(nxt, key=len):
                if not any(p <= s for p in minimal):
                    minimal.add(s)
        must(len(minimal) == row["minimal_profiles"])
        t = row["max_profiles"]
        packed = list(map(frozenset, row["one_packing"]))
        must(len(packed) == t and all(s in minimal for s in packed))

        def fits(family):
            used = Counter(x for s in family for x in s)
            return all(used[x] <= slots[x] for x in used)

        must(fits(packed))
        must(not any(fits(p) for p in combinations_with_replacement(minimal, t+1)))
        if t > len(d):
            triples = [p for p in combinations(minimal, 3) if all(not (s & u) for s, u in combinations(p, 2))]
            must(not triples)
            exceptions.append({"deleted": d, "minimal_profiles": sorted(sorted(s) for s in minimal),
                               "pairwise_disjoint_triples": len(triples)})
    must(not todo)
    print(json.dumps({"checked": len(rows), "exceptions": exceptions}, indent=2))


if __name__ == "__main__":
    main()
