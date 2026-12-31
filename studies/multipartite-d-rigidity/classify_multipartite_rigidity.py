#!/usr/bin/env python3
"""Producer: classification data for generic d-rigidity of K_{n1..nk}.

Exact int / modular arithmetic only (no floats, no assert).  Writes multipartite_rigidity_data.json.
Notation: N=sum n_i, m=N-d-1, D(x)=x(x+1)/2 for x>0 else 0, z_ij=n_i+n_j-m.
PHI(d,t): Maxwell  sum C(n_i,2) <= D(m);
          STAR_i   sum_{j!=i} (D(z_ij)-n_j)_+ <= n_i  for every i;
          TRI_abc  D(z_ab)+D(z_ac)+D(z_bc)-D(n_a+n_b+n_c-2m) <= n_a+n_b+n_c.
"""
import json
import os
import random
import sys
from functools import lru_cache
from itertools import combinations
from math import comb
from multiprocessing import Pool

P = (1 << 61) - 1
DMAX_SEALED = 16      # re-verified by verify_multipartite_rigidity.py
DMAX_EXT = 20         # producer-only extension
PROCS = min(6, os.cpu_count() or 1)


def D(x):
    return x * (x + 1) // 2 if x > 0 else 0


def desc(t):
    return tuple(sorted(t, reverse=True))


def parts(n, mx, mn=2):
    if n == 0:
        yield ()
        return
    for a in range(min(n, mx), mn - 1, -1):
        for r in parts(n - a, a, mn):
            yield (a,) + r


def nonedges(t):
    return sum(comb(n, 2) for n in t)


def star_excess(d, t):
    m = sum(t) - d - 1
    return max(sum(max(0, D(t[i] + t[j] - m) - t[j]) for j in range(len(t)) if j != i) - t[i]
               for i in range(len(t)))


def tri_excess(d, t):
    m = sum(t) - d - 1
    best = -sum(t)
    for a, b, c in combinations([n for n in t], 3):
        best = max(best, D(a + b - m) + D(a + c - m) + D(b + c - m) - D(a + b + c - 2 * m) - a - b - c)
    return best


@lru_cache(None)
def phi(d, t):
    n = sum(t)
    if n <= d + 1:
        return all(x == 1 for x in t)
    if d == 1:
        return len(t) >= 2
    if t[-1] == 1:
        return phi(d - 1, t[:-1])
    m = n - d - 1
    if t[0] > m or nonedges(t) > D(m):
        return False
    return star_excess(d, t) <= 0 and tri_excess(d, t) <= 0


@lru_cache(None)
def violators(d):
    """All Maxwell-passing tuples (parts>=2) violating STAR or TRI."""
    out = set()
    for p in range(D(d + 1) + 1):                 # p = m - n_i for the centre i
        g = 0
        while D(g) <= p + g:
            g += 1
        for x in range(g, d + 2):                 # largest contributor has size p+x
            for rest in parts(d + 1 - x, p + x):
                r = (p + x,) + rest
                w = sum(max(0, D(n - p) - n) for n in r)
                lo = -((D(p) - nonedges(r)) // (p + 1))
                for c in range(max(2, lo), w):
                    out.add(desc((c,) + r))
    for rho in range(d):
        rests = list(parts(rho, rho)) if rho != 1 else []
        for a in range(2, d - rho + 1):
            for b in range(2, a + 1):
                for c in range(2, b + 1):
                    m = a + b + c + rho - d - 1
                    if m < 1 or D(a + b - m) + D(a + c - m) + D(b + c - m) - D(a + b + c - 2 * m) <= a + b + c:
                        continue
                    for r in rests:
                        t = desc((a, b, c) + r)
                        if nonedges(t) <= D(m):
                            out.add(t)
    return frozenset(out)


def tight(d):
    """Parts in [2,d], 0 <= surplus < N-n1-d."""
    out = []
    for n in range(d + 3, 4 * d + 5):
        m = n - d - 1

        def rec(rem, mx, c, acc):
            if c > D(m):
                return
            if rem == 0:
                if len(acc) > 1 and D(m) - c < n - acc[0] - d:
                    out.append(tuple(acc))
                return
            for a in range(min(rem, mx), 1, -1):
                q, r = divmod(rem, a)
                if c + q * comb(a, 2) + comb(r, 2) <= D(m) - (n - d - 2):
                    break
                rec(rem - a, a, c + comb(a, 2), acc + [a])
        rec(n, d, 0, [])
    return out


def deleted(t, j):
    return desc(x - (i == j) for i, x in enumerate(t) if x - (i == j) > 0)


def bases(d):
    cand = set(tight(d))
    for f in violators(d):
        for j in range(len(f)):
            cand.add(desc(x + (i == j) for i, x in enumerate(f)))
    if d >= 3:
        for f in violators(d - 1):
            cand.add(desc(f + (2,)))
    return sorted(t for t in cand if t[0] <= d and phi(d, t)
                  and not any(phi(d, deleted(t, j)) for j in range(len(t))))


def reduce_base(d, t):
    k = len(t)
    for i, j in combinations(range(k), 2):
        r = desc([t[x] for x in range(k) if x not in (i, j)] + [t[i] + t[j]])
        if len(r) > 1 and phi(d, r):
            return ["merge", [i, j]]
    m = sum(t) - d - 1
    for g in range(2, min(k, d) + 1):
        for ids in combinations(range(k), g):
            if sum(t[i] - 1 for i in ids) <= m and phi(d + 1 - g, desc(
                    x - (i in ids) for i, x in enumerate(t) if x - (i in ids) > 0)):
                return ["contract", list(ids)]
    return ["witness", []]


def gale_nullity(d, t, seed):
    """Row dependencies mod P of the Gale matrix; first m vertices are the coordinate basis."""
    rng = random.Random("multipartite-rigidity|%d|%s|%d" % (d, t, seed))
    n = sum(t)
    m = n - d - 1
    lab = [i for i, x in enumerate(t) for _ in range(x)]
    col = {}
    for a in range(m):
        for b in range(a, m):
            if a == b or lab[a] != lab[b]:
                col[(a, b)] = len(col)
    pts = {v: [rng.randrange(1, P) for _ in range(m)] for v in range(m, n)}
    piv = []
    null = 0
    for v in range(m, n):
        x = pts[v]
        for u in range(v):
            if lab[u] != lab[v]:
                continue
            if u < m:
                row = [0] * len(col)
                for b in range(m):
                    key = (min(u, b), max(u, b))
                    if key in col:
                        row[col[key]] = x[b]
            else:
                y = pts[u]
                row = [(x[a] * y[a] if a == b else x[a] * y[b] + x[b] * y[a]) % P for a, b in col]
            for c, q in piv:
                f = row[c]
                if f:
                    row = [(s - f * r) % P for s, r in zip(row, q)]
            c = next((i for i, s in enumerate(row) if s), None)
            if c is None:
                null += 1
            else:
                inv = pow(row[c], -1, P)
                piv.append((c, [s * inv % P for s in row]))
    return null


def surplus(d, t):
    return D(sum(t) - d - 1) - nonedges(t)


def pair_ok(d, t):
    m = sum(t) - d - 1
    return all(D(a + b - m) <= a + b for a, b in combinations(t, 2) if a + b - m >= 3)


def job(a):
    kind, d, t = a
    return kind, d, t, gale_nullity(d, t, 0)


def main():
    data = {"sealed_dmax": DMAX_SEALED, "extended_dmax": DMAX_EXT, "dims": {}}
    jobs = []
    for d in range(2, DMAX_EXT + 1):
        bs = [[list(t)] + reduce_base(d, t) for t in bases(d)]
        exc = sorted(t for t in violators(d) if pair_ok(d, t))
        data["dims"][str(d)] = {"violators": len(violators(d)), "bases": bs, "exceptions": []}
        jobs += [("w", d, tuple(b[0])) for b in bs if b[1] == "witness"]
        if d <= DMAX_SEALED:
            jobs += [("e", d, t) for t in exc]
        else:
            data["dims"][str(d)]["exceptions"] = [[list(t), surplus(d, t), max(star_excess(d, t), tri_excess(d, t))] for t in exc]
    bad = 0
    with Pool(PROCS) as pool:
        for kind, d, t, null in pool.map(job, jobs, chunksize=2):
            if kind == "w":
                bad += null != 0
            else:
                bad += null != max(star_excess(d, t), tri_excess(d, t))
                data["dims"][str(d)]["exceptions"].append([list(t), surplus(d, t), null])
    for d in range(2, DMAX_EXT + 1):
        x = data["dims"][str(d)]
        print(d, "violators", x["violators"], "exceptions", len(x["exceptions"]), "bases", len(x["bases"]),
              "witnesses", sum(b[1] == "witness" for b in x["bases"]))
    print("modular mismatches", bad)
    with open("multipartite_rigidity_data.json", "w") as fh:
        json.dump(data, fh, separators=(",", ":"), sort_keys=True)
        fh.write("\n")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
