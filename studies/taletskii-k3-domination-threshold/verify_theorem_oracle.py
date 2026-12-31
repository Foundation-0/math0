#!/usr/bin/env python3
"""Exact standalone audit of the domination threshold. No graph data or solver."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product


def require(ok, *evidence):
    if not ok:
        raise ArithmeticError(evidence)


def certificate():
    # Check the rational comparisons separately from the finite-graph audit.
    t = Fraction(11, 9)
    a, b = Fraction(153, 100), Fraction(487, 500)
    require(0 < b < 1 < b*t and a*t*t*b**5 > 2, "base comparison")
    for d in range(9):
        split = 1/(a*b**(2*d)) + 1/(a**(d+1)*b**(d*(d+1)))
        require(split > 1, "independence recurrence", d, split)
    require(a*b**18 < 1, "tail")
    for d in range(3):
        require(1 + Fraction(1, 2**d) > t**(3-d), "restoration", d)
    for size in (3, 4):
        # The exceptional component is complete under minimum-degree selection.
        require(1 + size + size*(size-1)//2 < (1+size)*t**size, "closed", size)
    # Optimize the *uncollected* induction inequality over the vertices of
    # the ratio cube. No max, price, or bonus formula from the Lean proof.
    rows = []
    bad_without_extra_deletion = set()
    for d in range(5):
        margins = []
        for heavy in range(d+1):
            light = d-heavy
            for bits in product((0, 1), repeat=light):
                q = 1/t**(d+heavy)
                available = t + (t-1)*(1+sum(bits))
                needed = q*(1+heavy+sum(bits))
                if available < needed:
                    bad_without_extra_deletion.add((d, heavy))
                if heavy == 0 and d in (2, 3):
                    needed -= q*bits[0]*(1-1/t)
                require(needed < available, "branch", d, heavy, bits)
                margins.append(available-needed)
        rows.append(min(margins))
    require(bad_without_extra_deletion == {(2, 0), (3, 0)}, "missing stress cases")
    print("Rational margins by pivot degree", *(str(x) for x in rows))


def graphs(n):
    """Cover every isomorphism class, allowing duplicate labellings.

    Fix descending target degrees. Among future vertices of equal degree
    and identical past adjacency, put this row's neighbors first. Such
    permutations preserve the earlier rows and the target degrees.
    """
    rows = [0]*n

    def visit(i):
        if i == n:
            yield tuple(rows)
            return
        need = degree[i] - rows[i].bit_count()
        if need < 0 or need >= n-i:
            return
        # Each equal-signature block must be taken in prefix order.
        options = []
        prev = {}
        parent = {}
        for j in range(i+1, n):
            remain = degree[j] - rows[j].bit_count()
            if remain < 0 or remain >= n-i:
                return
            if remain:
                options.append(j)
                key = (degree[j], rows[j])
                if key in prev:
                    parent[j] = prev[key]
                prev[key] = j
        for neighbors in combinations(options, need):
            if any(j in parent and parent[j] not in neighbors for j in neighbors):
                continue
            old = rows[i]
            for j in neighbors:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
            yield from visit(i+1)
            for j in neighbors:
                rows[j] ^= 1 << i
            rows[i] = old

    for seq in combinations_with_replacement(range(n), n):
        if sum(seq) % 2 == 0:
            degree = seq[::-1]
            yield from visit(0)


def census(adj, varying):
    """Count directly over D. A vertex inside D imposes no demand."""
    n = len(adj)
    hist = [0]*(n+1)
    box = [0]*(5**n) if varying else None
    independent = 0
    for chosen in range(1 << n):
        lo, key, free = n, 0, True
        for v, neighbors in enumerate(adj):
            hits = (chosen & neighbors).bit_count()
            if chosen & (1 << v):
                if hits:
                    free = False
                hits = n
            elif hits < lo:
                lo = hits
            if varying:
                key = 5*key + (4 if chosen & (1 << v) else min(hits, 4))
        independent += free
        hist[lo] += 1
        if varying:
            box[key] += 1
    for k in reversed(range(n)):
        hist[k] += hist[k+1]
    if varying:
        # A multidimensional suffix sum counts all dominating sets for
        # each of the 5^n assignments in lexicographic order.
        stride = 1
        for _ in adj:
            for idx in reversed(range(len(box))):
                if (idx//stride) % 5 < 4:
                    box[idx] += box[idx+stride]
            stride *= 5
    return independent, hist, box


def small_graphs():
    uniform_failures = set()
    unequal_ties = set()
    reversals = 0
    variable_first = {}
    covered = []
    for n in range(1, 9):
        tested = 0
        if n <= 5:
            demands = [(ds, max(ds), sum(ds)) for ds in product(range(5), repeat=n)]
        for adj in graphs(n):
            tested += 1
            deg = tuple(row.bit_count() for row in adj)
            total = sum(deg)
            require(all(not (adj[i] >> i & 1) for i in range(n)), "loop", adj)
            require(all((adj[i] >> j & 1) == (adj[j] >> i & 1)
                        for i, j in combinations(range(n), 2)), "asymmetry", adj)
            ind, counts, box = census(adj, n <= 5)
            for k, dom in enumerate(counts):
                if k <= 3:
                    require(dom*11**(n*k)*9**total <= ind*9**(n*k)*11**total,
                            "exponential estimate", adj, k)
                if n*k < total:
                    continue
                regular = deg[0] == deg[-1] == k
                if dom > ind:
                    reversals += 1
                    if k == 4:
                        require(adj[-1] == 1 << (n-2), "small block", adj)
                    uniform_failures.add((n, k, deg, dom, ind))
                if (dom == ind) != regular:
                    unequal_ties.add((n, k, deg, dom, ind))
            if box is None:
                continue
            for (ds, top, cost), dom in zip(demands, box, strict=True):
                if top <= 3:
                    left = dom*11**cost*9**total
                    right = ind*9**cost*11**total
                    require(left <= right, "variable estimate", adj, ds)
                    if any(x > y for x, y in zip(ds, deg)):
                        require(left < right, "strict deficit", adj, ds)
                    if cost >= total:
                        require(dom <= ind and (dom == ind) == (ds == deg),
                                "variable theorem", adj, ds)
                elif cost >= total and ds != deg and dom >= ind:
                    variable_first.setdefault("tie" if dom == ind else "reversal", n)
        covered.append(tested)
    require(covered == [1, 2, 4, 11, 40, 236, 2307, 39331], "coverage", covered)
    require(reversals == 2, "total failing representatives", reversals)
    require(not unequal_ties, "equality audit", unequal_ties)
    require(uniform_failures == {(8, 4, (5,)*6+(1, 1), 22, 21),
                                 (8, 5, (6,)*5+(5, 5, 0), 19, 18)},
            "first uniform failures", uniform_failures)
    require(variable_first == {"tie": 3, "reversal": 5}, "varying threshold", variable_first)
    print("Graphs with repetitions, orders 1..8", *covered)
    print("All uniform failure signatures through order 8", sorted(uniform_failures))
    print("First orders for demands up to 4", variable_first)


def examples():
    for k in range(4, 13):
        # Put the small component last. Generate all edges from scratch.
        n = k+4
        graph = tuple(sum(1 << j for j in range(n)
                          if i != j and (i < n-2) == (j < n-2)) for i in range(n))
        ind, counts, _ = census(graph, False)
        require(sum(g.bit_count() for g in graph) == n*k + 4-k, "degree sum", k)
        require(ind == 3*(k+3) and 2*(counts[k]-ind) == k*k-k-10 > 0, "family", k)
    for adj, ds, expected in [
        ((6, 5, 3), (1, 1, 4), (4, 4)),
        ((14, 13, 11, 7, 0), (2, 2, 2, 2, 4), (11, 10))
    ]:
        ind, _, box = census(adj, True)
        index = sum(d * 5**i for i, d in enumerate(reversed(ds)))
        require(sum(ds) == sum(row.bit_count() for row in adj), "demand sum")
        require((box[index], ind) == expected, "varying witnesses", ds)
    print("Two-clique family k=4..12 and both nonconstant witnesses passed")


if __name__ == "__main__":
    certificate()
    small_graphs()
    examples()
    print("PASS")
