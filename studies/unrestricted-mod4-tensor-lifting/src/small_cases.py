#!/usr/bin/env python3
"""Exhaustive small-case checks for unrestricted mod-4 extra terms (2x2x2 over Z/4Z and F2).

(a) Tensor rank over F2 of the W tensor e1e0e0 + e0e1e0 + e0e0e1 is exactly 3.
(b) The pair x1 = (1,0)(x)(1,0)(x)(1,0), x2 = (3,2)(x)(1,2)(x)(1,2) over Z/4Z satisfies
    x1 + x2 = 2 W (mod 4): an unrestricted Delta = 2 pair realises a correction of tensor
    rank 3, which no pair of even-factor terms can do.
(c) Over all pairs of rank-1 tensors in (Z/4Z)^{2x2x2} whose sum is 0 mod 2, the set of
    halves (x1 + x2)/2 mod 2 equals  {F2-rank <= 2}  union  {tangent tensors
    alpha(x)b(x)c + a(x)beta(x)c + a(x)b(x)gamma, a,b,c != 0}, and it contains every 2x2x2
    tensor of rank <= 2 plus the W orbit.
"""
import itertools


def fail(msg):
    print("FAIL:", msg)
    raise SystemExit(1)


IDX = [(i, j, k) for i in range(2) for j in range(2) for k in range(2)]


def ten(a, b, c, mod):
    return tuple((a[i] * b[j] * c[k]) % mod for (i, j, k) in IDX)


def add(s, t, mod):
    return tuple((x + y) % mod for x, y in zip(s, t))


def main():
    v2 = [v for v in itertools.product(range(2), repeat=2)]
    r1 = {ten(a, b, c, 2) for a in v2 for b in v2 for c in v2}
    rank_le = {0: {(0,) * 8}}
    rank_le[1] = r1 | rank_le[0]
    rank_le[2] = {add(s, t, 2) for s in rank_le[1] for t in rank_le[1]}
    rank_le[3] = {add(s, t, 2) for s in rank_le[2] for t in rank_le[1]}
    W = tuple(1 if (i, j, k) in [(1, 0, 0), (0, 1, 0), (0, 0, 1)] else 0 for (i, j, k) in IDX)
    if W in rank_le[2] or W not in rank_le[3]:
        fail("W tensor rank is not 3")
    print("(a) F2 tensor rank of W = 3 (not a sum of <= 2 rank-1 tensors)")

    x1 = ten((1, 0), (1, 0), (1, 0), 4)
    x2 = ten((3, 2), (1, 2), (1, 2), 4)
    s = add(x1, x2, 4)
    if s != tuple(2 * w for w in W):
        fail("pair sum is not 2W mod 4: %r" % (s,))
    print("(b) (1,0)(x)(1,0)(x)(1,0) + (3,2)(x)(1,2)(x)(1,2) = 2W (mod 4)")

    v4 = list(itertools.product(range(4), repeat=2))
    r1_4 = sorted({ten(a, b, c, 4) for a in v4 for b in v4 for c in v4})
    halves = set()
    for p in r1_4:
        for q in r1_4:
            t = add(p, q, 4)
            if all(x % 2 == 0 for x in t):
                halves.add(tuple((x // 2) % 2 for x in t))
    nz = [v for v in v2 if any(v)]
    tangent = set()
    for a in nz:
        for b in nz:
            for c in nz:
                for al in v2:
                    for be in v2:
                        for ga in v2:
                            t = add(add(ten(al, b, c, 2), ten(a, be, c, 2), 2), ten(a, b, ga, 2), 2)
                            tangent.add(t)
    predicted = rank_le[2] | tangent
    if halves != predicted:
        fail("pair halves differ from rank<=2 union tangent: %d vs %d" % (len(halves), len(predicted)))
    print("(c) %d distinct rank-1 tensors over Z/4Z; pair halves = rank<=2 (%d) U tangent (%d): %d tensors, %d of rank 3"
          % (len(r1_4), len(rank_le[2]), len(tangent), len(halves), len(halves - rank_le[2])))
    print("    total 2x2x2 tensors over F2: 256; rank<=3: %d" % len(rank_le[3]))


if __name__ == "__main__":
    main()
