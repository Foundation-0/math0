#!/usr/bin/env python3
"""Class maximum of the reset threshold at n = 7, every rank-6 singular letter.

Class: a minimal connected family of transposition and 3-cycle letters on {0, ..., n-1},
plus one singular letter. A family is minimal connected when it is connected and every
letter meets at least two components of the family with that letter removed. Families are
enumerated once per S_n orbit; singular letters are taken modulo the automorphism group
of the family. Standard library only. Not part of CERT.json (about 8 minutes on one core).

Usage: python3 -I -B exhaustive_n7.py [n]      (default n = 7; n = 5 or 6 run in seconds)
Expected for n = 7: labelled 649369, orbits 210, max reset 26, nonsync 0.
"""
from __future__ import annotations

import sys
import time
from itertools import combinations, permutations, product


def main() -> int:
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    t0 = time.time()
    letters = [(i, j) for i, j in combinations(range(n), 2)]
    for i, j, k in combinations(range(n), 3):
        letters += [(i, j, k), (i, k, j)]
    index = {c: t for t, c in enumerate(letters)}
    support = [frozenset(c) for c in letters]

    def norm(c):
        if len(c) == 2:
            return tuple(sorted(c))
        m = c.index(min(c))
        return c[m:] + c[:m]

    perms = list(permutations(range(n)))
    image = [[index[norm(tuple(s[x] for x in c))] for c in letters] for s in perms]

    def union_find(fam, skip):
        parent = list(range(n))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for t in fam:
            if t == skip:
                continue
            s = list(support[t])
            for y in s[1:]:
                a, b = find(s[0]), find(y)
                if a != b:
                    parent[a] = b
        return find

    def essential(fam, t):
        find = union_find(fam, t)
        return len({find(x) for x in support[t]}) >= 2

    def connected(fam):
        find = union_find(fam, -1)
        return len({find(x) for x in range(n)}) == 1

    seen: set = set()
    reps: list = []
    labelled = 0

    def dfs(fam, start):
        nonlocal labelled
        for e in range(start, len(letters)):
            new = fam + [e]
            if not all(essential(new, t) for t in new):
                continue
            if connected(new):
                labelled += 1
                key = sum(1 << t for t in new)
                if key not in seen:
                    orbit = {sum(1 << img[t] for t in new) for img in image}
                    seen.update(orbit)
                    reps.append((tuple(new), len(perms) // len(orbit)))
            else:
                dfs(new, e + 1)

    dfs([], 0)
    print("n", n, "labelled", labelled, "orbits", len(reps), flush=True)

    def perm_of(c):
        p = list(range(n))
        for x, y in zip(c, c[1:] + c[:1]):
            p[x] = y
        return p

    def table(f):
        size = 1 << n
        out = [0] * size
        for s in range(1, size):
            low = s & -s
            out[s] = out[s ^ low] | (1 << f[low.bit_length() - 1])
        return out

    def reset_threshold(tabs):
        full = (1 << n) - 1
        visited = bytearray(1 << n)
        visited[full] = 1
        frontier = [full]
        d = 0
        while frontier:
            d += 1
            nxt = []
            for s in frontier:
                for t in tabs:
                    u = t[s]
                    if not visited[u]:
                        if u & (u - 1) == 0:
                            return d
                        visited[u] = 1
                        nxt.append(u)
            frontier = nxt
        return None

    singular = [c for c in product(range(n), repeat=n) if len(set(c)) == n - 1]
    cache: dict = {}
    best, witnesses, hist, nonsync = -1, [], {}, 0
    for done, (fam, aut_size) in enumerate(reps, 1):
        auts = [s for s, img in zip(perms, image) if sorted(img[t] for t in fam) == sorted(fam)]
        inverses = [[s.index(y) for y in range(n)] for s in auts]
        ptabs = [table(perm_of(letters[t])) for t in fam]
        canon_seen: set = set()
        for c in singular:
            if aut_size > 1:
                key = min(tuple(s[c[i]] for i in inv) for s, inv in zip(auts, inverses))
                if key in canon_seen:
                    continue
                canon_seen.add(key)
            tc = cache.get(c)
            if tc is None:
                tc = table(c)
                if len(cache) < 300000:
                    cache[c] = tc
            r = reset_threshold(ptabs + [tc])
            if r is None:
                nonsync += 1
                continue
            hist[r] = hist.get(r, 0) + 1
            if r > best:
                best, witnesses = r, [(fam, c)]
            elif r == best:
                witnesses.append((fam, c))
        if done % 20 == 0:
            print(f"  {done}/{len(reps)} orbits, best {best}, {time.time() - t0:.0f}s", file=sys.stderr, flush=True)
    print("max reset", best, "n(n+1)/2-2", n * (n + 1) // 2 - 2, "(n-1)^2", (n - 1) ** 2, "nonsync", nonsync)
    print("top of histogram", sorted(hist.items())[-5:])
    print("extremal (family orbit, letter) pairs", len(witnesses))
    families = sorted({tuple(letters[t] for t in f) for f, _ in witnesses})
    print("extremal families", families)
    ok = best == n * (n + 1) // 2 - 2 and nonsync == 0
    print("PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
