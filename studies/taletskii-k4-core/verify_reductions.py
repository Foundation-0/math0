"""Integer comparisons and direct checks for REDUCTIONS.md, Python 3.10+."""

from itertools import combinations
from math import comb


def require(condition, label):
    if not condition:
        raise ValueError(label)


def verify_entropy():
    cases = [(d, c) for d in range(7) for c in (1, 2, 3) if c > 1 or d <= 1]
    cases += [(d, d - 4) for d in range(7, 11)]
    for d, c in cases:
        # Raise two to both sides after scaling the log inequality by 28(d+1).
        pattern_count = 2 ** (d + 1)
        if c == 2 and d in (5, 6):
            pattern_count = 2**d + 1 + d + comb(d, 2)
        excess = max(d - 6, 0)
        lhs = (2 ** (7 + excess) * pattern_count) ** (4 * (d + 1))
        rhs = (2 ** (7 * c) * 2 ** (4 * (d + 1))) ** (d + 1) * (d + 2) ** 28
        require(lhs < rhs, (d, c))
    # For d >= 11 the tail comparison is equivalent to 32 < 3d.
    require(32 < 3 * 11, "tail")
    print(f"{len(cases)} strict entropy comparisons and tail")


def counts(n, edges, cap=None):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        require(0 <= u < v < n and u not in adj[v], "simple graph")
        adj[u].add(v)
        adj[v].add(u)
    ind = good = 0
    for mask in range(1 << n):
        chosen = {v for v in range(n) if mask >> v & 1}
        ind += all(not adj[v] & chosen for v in chosen)
        if cap is None:
            good += all(len(adj[v] - chosen) >= 4 for v in chosen)
        else:
            good += all(len(adj[v] & chosen) <= cap for v in chosen)
    return ind, good


def verify_examples():
    edges = list(combinations(range(9), 2))
    ind, _ = counts(9, edges)
    require(ind == 10 and 9**9 > ind**8, "K9 premise")
    edges = list(combinations(range(5), 2)) + list(combinations(range(5, 10), 2))
    edges.append((0, 5))
    ind, good = counts(10, edges, cap=1)
    require((ind, good) == (35, 232) and good**4 > 2**10 * ind**4, "conditional failure")
    edges.extend((u + offset, 10 + (u - 1) // 2) for offset in (0, 5) for u in range(1, 5))
    require([sum(v in e for e in edges) for v in range(12)] == [5] * 10 + [4] * 2, "degrees")
    for edge in edges:
        seen = {0}
        for _ in range(12):
            for e in edges:
                if e != edge and seen.intersection(e):
                    seen.update(e)
        require(len(seen) == 12, "bridge")
    ind, good = counts(12, edges)
    require(2**24 * good**2 < 2**len(edges) * ind**2, "full graph")
    print(f"K9 premise fails, F1/i = 232/35, full bridgeless D4/i = {good}/{ind}")


def verify_weighted():
    ties = []
    count = 0
    for c, leaves in ((1, 1), (1, 2), (2, 1)):
        maximum = 1 if c == leaves == 1 else c + 4 - leaves
        for d in range(maximum + 1):
            count += 1
            marked = (c, d) in ((1, 3), (2, 5))
            patterns = 2 ** (d + 1)
            if marked:
                patterns = 2**d + sum(comb(d, k) for k in range(c + 1))
            # Multiply (2) by 28(d+1), exponentiate, then clear 2^(-leaves).
            left = (2**7 * patterns) ** (4 * (d + 1)) * 2 ** (28 * leaves)
            right = 2 ** ((7 * (c + leaves) + 4 * (d + 1)) * (d + 1))
            right *= (2**leaves + d + 1) ** 28
            require(left <= right, ("activity", c, leaves, d))
            if left == right:
                ties.append((c, leaves, d))
    require(ties == [(1, 1, 1)], "unexpected weighted ties")
    print(f"{count} weighted comparisons, tie types {ties}")


if __name__ == "__main__":
    verify_entropy()
    verify_examples()
    verify_weighted()
