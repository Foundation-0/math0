"""Check the explicit independent-set degree budgets, without trusting their optimality."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def check(ok, why):
    if not ok:
        raise ValueError(why)


def main():
    root = Path(__file__).resolve().parent
    results = {}
    for seed, b in ((39, 9), (46, 10), (52, 11), (59, 12), (60, 12), (66, 13)):
        label = f"3-{b+1}-{seed}-1"
        matrix = (root / (label + ".adj")).read_text().splitlines()
        check(len(matrix) == seed and all(len(r) == seed and set(r) <= {"0", "1"} for r in matrix), "format")
        nbrs = [{j for j, a in enumerate(r) if a == "1"} for r in matrix]
        for i, nbr in enumerate(nbrs):
            check(i not in nbr and all(i in nbrs[j] and nbr.isdisjoint(nbrs[j]) for j in nbr), "not triangle-free simple")
        todo = {ds for d in range(3) for ds in combinations(range(seed), d)}
        hist = [Counter(), Counter(), Counter()]
        for r in (root / (label + ".slack.tsv")).read_text().splitlines():
            n, k, x, y, q, hi, lo = map(int, r.split())
            ds = tuple(j for j in (x, y) if j != -1)
            check(n == seed and k == b and ds in todo, "wrong order or deletion")
            todo.remove(ds)
            w = (hi << 64) | lo
            check(w >= 0 and w.bit_length() <= n and w.bit_count() == b, "invalid witness")
            ind = {i for i in range(n) if (w >> i) & 1}
            check(ind.isdisjoint(ds) and all(nbrs[i].isdisjoint(ind) for i in ind), "not independent after deletion")
            cost = sum(b - len(nbrs[i].difference(ds)) for i in ind)
            check(cost == q and cost >= 0, "slack mismatch")
            hist[len(ds)][cost] += 1
        check(not todo, "missing puncture(s)")
        results[label] = {"b": b, "slack_hist_by_deleted_count": [dict(sorted(c.items())) for c in hist],
                          "uniform_extension_order_by_deleted_count":
                              [seed - d + max(c) + 1 for d, c in enumerate(hist)]}
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
