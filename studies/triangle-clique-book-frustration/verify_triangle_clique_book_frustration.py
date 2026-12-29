from itertools import combinations, product
from functools import cache
from random import Random

def check(ok):
    if not ok:
        raise ValueError("verification failed")

tri = list(combinations(range(3), 2))

def page(k, start=3):
    return [(i, j) for j in range(start, start+k)
            for i in [*range(3), *range(start, j)]]

def cut(E, x):
    return sum((((x >> i) ^ (x >> j)) & 1) << t
               for t, (i, j) in enumerate(E))

def target(n, L):
    return (6+3*n+sum(4*((k+2)**2//4)-6 for k in L))//4

def worst(L):
    E, v = tri.copy(), 3
    for k in L:
        E.extend(page(k, v))
        v += k
    E.sort(key=lambda e: e[0] == 0)
    cuts = [cut(E, 2*x) for x in range(1 << (v-1))]
    return max(min((z ^ c).bit_count() for c in cuts)
               for z in range(1 << (len(E)-v+1)))

@cache
def rows(k):
    E = page(k)
    return [[cut(E, 2*s+8*x) for x in range(1 << k)] for s in range(4)]

def profile(k, z):
    return [min((z ^ c).bit_count() for c in row) for row in rows(k)]

@cache
def block(k, r):
    return profile(k, ((1 << len(page(k)))-1) ^ cut(page(k), 2*r))

def witness(n, L):
    q, r = divmod(len(L), 4)
    shifts = [0,1,2,3]*q + [[],[0],[1,2],[0,1,2]][r]
    z = 7 if r < 2 else cut(tri, 6)
    v = [(z ^ cut(tri, 2*s)).bit_count() for s in range(4)]
    t, u = divmod(n, 4)
    tail = [0,0] if u == 2 and r % 2 == 0 else list(range(u))
    for k, a in zip(L+[1]*n, shifts+[0,1,2,3]*t+tail, strict=True):
        v = list(map(int.__add__, v, block(k, a)))
    return min(v)

def run(seed):
    rng = Random(seed)
    for k, b in enumerate([3,10,18,30], 1):
        check(max(sum(profile(k, z)) for z in range(1 << len(page(k)))) == b)
    for n, L in product(range(7), [[],[2],[3],[4],[2,2],[2,3]]):
        if 1+2*n+sum(k*(k+3)//2 for k in L) <= 15:
            check(worst([1]*n+L) == target(n,L))
    for n, m in product(range(24), repeat=2):
        L = [rng.randrange(2,10) for _ in range(m)]
        check(witness(n,L) == target(n,L))
    for m in range(2,14):
        bad = min(a+m*b for a,b in zip([3,1,1,1],block(2,0)))
        check(bad == m+3 and bad < target(0,[2]*m))
    print(seed, "R4 PASS")

for seed in range(3):
    run(seed)
