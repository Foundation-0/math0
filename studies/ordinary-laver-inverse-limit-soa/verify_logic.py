"""Finite checks for the low-rank formulas, independent of the C algorithms.
The set-quantifier evaluator uses int bit vectors of truth values over the
entire set domain. No variable is decoded from its integer label.
"""
from pathlib import Path
from random import Random
from collections import defaultdict

ROOT = Path(__file__).resolve().parent


def check(b, *data):
    if not b:
        raise ValueError(data)


def diagram(star, x, y):
    """Canonical complete atomic type by deterministic term closure."""
    seq = list(dict.fromkeys([x, y]))
    result = [seq.index(y)]
    i = 0
    while i < len(seq):
        for j in range(i+1):
            for left, right in ((i,j),(j,i)):
                z = star(seq[left],seq[right])
                if z not in seq:
                    seq.append(z)
                result.append(seq.index(z))
        i += 1
    return tuple(result)


def rank_three(domain, star, nums, top, lt):
    # The r quantifier ranges over all elements. Its decoded ordered
    # pairs below cover exactly all pairs of numbers.
    unpack = set()
    for r in domain:
        t = star(r,r)
        u = star(t,r)
        if t in nums and u in nums:
            unpack.update(((t,u),(u,t)))
        if r in nums:
            unpack.add((r,r))
    check(unpack == {(a,b) for a in nums for b in nums}, "unpacking")
    add = set()
    for k in nums:
        # Collect possible point-image sets. Existential quantifiers
        # p,q are joins of this table with itself, requiring disjointness.
        small = defaultdict(set)
        large = defaultdict(set)
        for p in domain:
            if star(k,p) != p:
                continue
            images = {i:star(k,star(p,i)) for i in nums}
            for i in nums:
                s = frozenset(images[t] for t in nums if (t,i) in lt)
                if s <= nums:
                    small[i].add(s)
                    if images[i] != top:
                        large[i].add(s | {images[i]})
        for i in nums:
            for j in nums:
                if (any(a.isdisjoint(b) for a in small[i] for b in small[j]) and
                    not any(a.isdisjoint(b) for a in large[i] for b in small[j])):
                    add.add((i,j,k))
    return add


def rank_five(domain, star, nums, lt, successor, first, plus):
    pred = {y:x for x,y in successor.items()}
    # Lane q is an assignment of S, independent of its digits and position.
    all_lanes = (1 << len(domain))-1
    mem = {x:sum(1 << q for q,s in enumerate(domain)
                 if all(star(t,s) != star(x,s) for t in successor.values() if (x,t) in lt))
           for x in nums}
    start = {t:mem[t] & ~mem[pred[t]] for t in nums if t != first}
    end = {t:mem[pred[t]] & ~mem[t] for t in nums if t != first}
    one = successor[first]
    product = set()
    for x in nums:
        for y in nums:
            if (y,x) in lt:
                continue
            for z in nums:
                if x == first or y == one:
                    valid = (x == z)
                elif (x,z) not in lt or (z,y) in lt:
                    valid = False
                else:
                    def a(t):
                        if t in (first,z):
                            return all_lanes
                        return 0 if (t,y) in lt else start[t]

                    def b(t):
                        if t in (x,z):
                            return all_lanes
                        return 0 if (t,y) in lt else end[t]

                    surviving = all_lanes
                    for s,u,t in plus:
                        if u == y and (z,t) not in lt:
                            surviving &= ~(a(t) ^ a(s))
                            if t != x:
                                surviving &= ~(b(t) ^ b(successor[s]))
                    valid = bool(surviving)
                if valid:
                    product.update(((x,y,z),(y,x,z)))
    return product


def audit(m):
    n = 1 << m
    raw = memoryview((ROOT / "cert" / f"A{m:02}.bin").read_bytes()).cast("H")
    token = [object() for _ in range(n)]
    idx = {x:i for i,x in enumerate(token)}
    domain = token.copy()
    Random(137+m).shuffle(domain)

    def star(x,y):
        return token[raw[idx[x]*n+idx[y]]]

    (top,) = [x for x in domain if star(x,x) == x]
    cuts = {x for x in domain if star(x,x) == top}
    nums = cuts - {top}
    lt = {(x,y) for x in cuts for y in cuts if x != y and star(x,y) == top}
    nxt = {}
    for x in nums:
        (nxt[x],) = (y for y in cuts if (x,y) in lt and
                     not any((x,v) in lt and (v,y) in lt for v in cuts))
    (zero,) = (x for x in nums if not any((w,x) in lt for w in nums))
    cut = [token[-(1 << i)] for i in range(m)]
    if m <= 5:
        outcomes = defaultdict(set)
        for i,x in enumerate(cut):
            for a,y in enumerate(token):
                outcomes[diagram(star,x,y)].add(((-a) % n >> i) & 1)
        mixed = sum(len(s)>1 for s in outcomes.values())
        check(mixed == int(m == 5), "membership type collision",m)
        print(f"A{m:02} marked_types={len(outcomes)} mixed={mixed}")
    for i,x in enumerate(cut):
        for a,s in enumerate(token):
            bit = all(star(t,s) != star(x,s) for t in cuts if (x,t) in lt)
            check(bit == (((-a) % n >> i) & 1), "rank-one membership")
    plus = rank_three(domain,star,nums,top,lt)
    prod = rank_five(domain,star,nums,lt,nxt,zero,plus)
    check(plus == {(cut[x],cut[y],cut[x+y]) for x in range(m) for y in range(m-x)}, "sum",m)
    check(prod == {(cut[x],cut[y],cut[x*y]) for x in range(m) for y in range(m) if x*y<m}, "product",m)
    print(f"A{m:02} sum_QR3={len(plus)} product_QR5={len(prod)} triples_each={m**3} PASS")


if __name__ == "__main__":
    for width in range(1,13):
        audit(width)
