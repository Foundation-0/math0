from itertools import combinations
from math import comb
from heapq import heappop, heappush

def frob(m, h, A):
    dist, heap = {0: 0}, [(0, 0)]
    coins = [h*m+a for a in A]
    while heap:
        v, r = heappop(heap)
        if dist[r] != v:
            continue
        for c in coins:
            w = v+c
            j = w % m
            if j not in dist or w < dist[j]:
                dist[j] = w
                heappush(heap, (w, j))
    return max(dist.values())-m if len(dist) == m else None

def check(ok, case):
    if not ok:
        raise ValueError(case)

count, patterns, phases = 0, 0, set()
for t in range(1, 6):
    for D in range(t+1, t+5):
        for m in range(D+t+1, 7*D+2):
            K, s = divmod(m-2, D)
            K += 1
            q = t if K <= 3 else min(t, s//(K-3))
            W = set(range(max(1,q), D+q+1)) - {2*q-1}
            for h in (1, 3):
                F = K*h*m+2*q-1
                case = (t,D,m,h)
                check(len(W) == D and frob(m,h,W) == F, case)
                best = max(frob(m,h,A) for A in combinations(range(1,D+t+1),D))
                check(best == F, case)
                phases.add((best == K*h*m-1, best == K*h*m+2*t-1))
                count += 1
                patterns += comb(D+t,t)
    check(frob(2*t+2,1,range(2,2*t+1,2)) is None, t)
check(phases == {(True,False),(False,False),(False,True)}, phases)
print(count, "cases,", patterns, "patterns passed")
