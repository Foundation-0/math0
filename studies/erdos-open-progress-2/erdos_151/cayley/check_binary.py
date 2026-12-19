from collections import Counter
from functools import reduce
from itertools import combinations
from operator import xor
from pathlib import Path

def require(condition):
    if not condition:
        raise ValueError("invalid binary certificate")

rows = {}
for line in Path(__file__).with_name("binary.txt").read_text().splitlines():
    rank, key, witness = map(int, line.split())
    require((rank, key) not in rows)
    rows[rank, key] = witness

stats = Counter()
for r in range(1, 7):
    size = 1 << r
    basis = {1 << j for j in range(r)}
    for k in range(10-r):
        for more in combinations(sorted(set(range(1, size))-basis), k):
            A = basis.union(more)
            T = {x for x in A if any((x^y) in A for y in A)}
            if not T:
                stats["no_triangle"] += 1
                continue
            if len(A) >= 8 and any(
                sum(1-2*((u & a).bit_count() % 2) for a in A) < 2*len(A)-20
                for u in range(1, size)):
                stats["excluded_by_minimality"] += 1
                continue
            if r == 6 and len(A) == 8 and len(T) == 3 and not reduce(xor, A-T):
                stats["exception"] += 1
                continue
            W = rows.pop((r, sum(1 << a for a in A)))
            require(0 < W < (1 << size) and W.bit_count()*64 >= 21*size)
            vertices = {x for x in range(size) if W >> x & 1}
            neighbors = [{x^a for a in A} for x in range(size)]
            def verify(P, common, count):
                require(count < 2 or common)
                while P:
                    x = P.pop()
                    verify(P & neighbors[x], common & neighbors[x], count+1)
            verify(vertices, set(range(size)), 0)
            stats["witness"] += 1
require(not rows)
print(dict(stats))
