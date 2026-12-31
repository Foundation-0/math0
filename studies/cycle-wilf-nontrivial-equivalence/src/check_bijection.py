"""Independent exhaustive check of the cycle-Wilf pair, straight from the definition.

For each n up to the limit, run over all permutations p of 0..n-1 and test:
  1. phi(p) is a permutation and phi(phi(p)) = p,
  2. p contains sigma exactly when phi(p) contains tau,
  3. the two avoidance counts agree.
Containment is tested by deleting entries from cycle notation and relabelling the rest.
"""
import sys
from itertools import combinations, permutations
from math import factorial


def cycle_ids(p):
    ids = [-1] * len(p)
    for s in range(len(p)):
        x = s
        while ids[x] < 0:
            ids[x] = s
            x = p[x]
    return ids


def restrict(p, keep):
    """Keep the entries in `keep` of the cycle notation of p, then relabel by rank."""
    rank = {x: i for i, x in enumerate(keep)}
    out = []
    for x in keep:
        y = p[x]
        while y not in rank:
            y = p[y]
        out.append(rank[y])
    return tuple(out)


def delete_literally(p, keep):
    """Write p in cycle notation, delete entries, relabel, and read off the permutation."""
    cycles, seen = [], set()
    for s in range(len(p)):
        cyc = []
        while s not in seen:
            seen.add(s)
            cyc.append(s)
            s = p[s]
        cycles.append([sorted(keep).index(x) for x in cyc if x in keep])
    out = [None] * len(keep)
    for cyc in cycles:
        for a, b in zip(cyc, cyc[1:] + cyc[:1]):
            out[a] = b
    return tuple(out)


def patterns(p, k):
    return {restrict(p, s) for s in combinations(range(len(p)), k)}


def phi(p):
    """Conjugate p by the map that reverses the active entries of every cycle."""
    n, ids = len(p), cycle_ids(p)
    rho = list(range(n))
    for c in set(ids):
        act = [x for x in range(n) if ids[x] == c and any(ids[z] != c for z in range(x))]
        for a, b in zip(act, reversed(act)):
            rho[a] = b
    q = [0] * n
    for x in range(n):
        q[rho[x]] = rho[p[x]]
    return tuple(q)


def inverse(p):
    q = [0] * len(p)
    for i, x in enumerate(p):
        q[x] = i
    return tuple(q)


def rc(p):
    n = len(p)
    return tuple(n - 1 - p[n - 1 - i] for i in range(n))


def plus(c):
    return (0,) + tuple(x + 1 for x in c)


def single_cycle(p):
    return len(set(cycle_ids(p))) == 1


def family(m):
    """The cycle 0, 1, ..., m-3, m-1, m-2."""
    order = list(range(m - 2)) + [m - 1, m - 2]
    c = [0] * m
    for a, b in zip(order, order[1:] + order[:1]):
        c[a] = b
    return tuple(c)


def main():
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    for n in range(7):
        for p in permutations(range(n)):
            for k in range(n + 1):
                for s in combinations(range(n), k):
                    assert restrict(p, s) == delete_literally(p, s)
    print("first-return rule agrees with deletion in cycle notation for n <= 6")
    cs = [c for c in permutations(range(5)) if single_cycle(c)]
    pairs = {frozenset((plus(c), plus(rc(c)))) for c in cs
             if rc(c) not in (c, inverse(c))}
    pairs = sorted(tuple(sorted(s)) for s in pairs)
    print("size 6 pairs (0-based one-line):", pairs)
    for s, t in pairs:
        assert t not in (s, inverse(s), rc(s), inverse(rc(s)))
    print("5-cycles c:", len(cs), " with rc(c) not in {c, c^-1}:",
          sum(rc(c) not in (c, inverse(c)) for c in cs))
    assert not [c for m in range(1, 5) for c in permutations(range(m))
                if single_cycle(c) and rc(c) not in (c, inverse(c))]
    print("no such c of size at most 4")
    s0, t0 = plus(family(5)), plus(rc(family(5)))
    print("witness:", s0, t0)
    for m in range(5, 40):
        c = family(m)
        assert single_cycle(c) and rc(c) not in (c, inverse(c))
        s, t = plus(c), plus(rc(c))
        assert t not in (s, inverse(s), rc(s), inverse(rc(s)))
    print("family is nontrivial for sizes 6..40")
    for n in range(limit + 1):
        av = {}
        for p in permutations(range(n)):
            q = phi(p)
            assert sorted(q) == list(range(n)) and phi(q) == p
            a, b = patterns(p, 6), patterns(q, 6)
            for c in cs:
                s, t = plus(c), plus(rc(c))
                assert (s in a) == (t in b)
                av[s] = av.get(s, 0) + (s not in a)
        assert all(av[plus(c)] == av[plus(rc(c))] for c in cs)
        print("n =", n, " permutations", factorial(n), " cav(sigma) =", av[s0],
              " cav(tau) =", av[t0], flush=True)
    print("ALL CHECKS PASSED")


main()
