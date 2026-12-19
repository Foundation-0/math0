"""Exact beta for every labelled 2- or 3-vertex clique planting on Exoo's first 41 vertices."""
from collections import Counter
from functools import cache
from itertools import combinations
import json
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def vertices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def main():
    rows = [list(map(int, line.split())) for line in
            Path(__file__).with_name("exoo46.txt").read_text().splitlines()]
    require(len(rows) == 46, "order")
    for v, row in enumerate(rows):
        require(len(row) == len(set(row)) and v not in row, "not simple")
        require(all(0 <= w < 46 and v in rows[w] for w in row), "bad adjacency")
        require(all(set(row).isdisjoint(rows[w]) for w in row), "not triangle-free")
    n = 41
    allv = (1 << n) - 1
    adj = [sum(1 << u for u in r if u < n) for r in rows[:n]]

    @cache
    def alpha(mask):
        if not mask:
            return 0
        v = min(vertices(mask), key=lambda x: (adj[x] & mask).bit_count())
        near = adj[v] & mask
        if near.bit_count() < 2:
            return 1 + alpha(mask & ~(near | (1 << v)))
        # A maximum independent set meets the closed neighbourhood of v.
        return 1 + max(alpha(mask & ~(adj[u] | (1 << u)))
                       for u in vertices(near | (1 << v)))

    def ind_witness(mask):
        ans = 0
        while mask:
            v = next(x for x in vertices(mask)
                     if 1 + alpha(mask & ~(adj[x] | (1 << x))) == alpha(mask))
            ans |= 1 << v
            mask &= ~(adj[v] | (1 << v))
        return ans

    require(alpha(allv) == 10, "unexpected base independence number")
    output = {"n": n, "base_alpha": 10, "plantings": {}}
    for r in (2, 3):
        hist = Counter()
        best = None
        for roots in combinations(range(n), r):
            s = sum(1 << u for u in roots)
            if r == 2 and adj[roots[0]] & (1 << roots[1]):
                continue  # No edge added.
            outside = allv ^ s
            link = {a: 0 for a in range(1 << r)}
            for x in vertices(outside):
                a = sum(1 << i for i, u in enumerate(roots) if adj[x] & (1 << u))
                link[a] |= 1 << x
            full = (1 << r) - 1
            if r == 2 and not link[full]:
                continue  # Result still triangle-free.
            beta, take, avail = -1, 0, 0
            for p in range(full + 1):
                if p == full and not link[full]:
                    continue  # The roots themselves are a maximal clique.
                m = outside
                a = p
                while a:
                    m &= ~link[a]
                    a = (a - 1) & p
                val = p.bit_count() + alpha(m)
                if val > beta:
                    beta, take, avail = val, p, m
            hist[beta] += 1
            if best is None or beta < best["beta"]:
                w = ind_witness(avail) | sum(1 << u for i, u in enumerate(roots) if take & (1 << i))
                best = {"roots": roots, "beta": beta, "tau": n-beta, "good_set": list(vertices(w))}
        output["plantings"][r] = {"beta_histogram": dict(sorted(hist.items())), "best": best}
        alpha.cache_clear()
    print(json.dumps(output, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
