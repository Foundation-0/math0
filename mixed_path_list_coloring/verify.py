from functools import cache
from itertools import combinations, product

V = range(4)
E = list(product(V, repeat=2))
lists = list(combinations(range(5), 2))

def mask(path):
    def fails(a, b):
        for mid in product(*path):
            walk = (a,) + mid + (b,)
            if all(x != y for x, y in zip(walk, walk[1:])):
                return False
        return True
    return sum(1 << i for i, e in enumerate(E) if fails(*e))

moves = {(r - 1, mask(t)) for r in (1, 2) for t in product(lists, repeat=r)}

@cache
def possible(m, k, q):
    if min(k, q) < 0:
        return False
    if not m:
        return True
    bit = m & -m
    return any(possible(m & ~b, k - (1 - c), q - c)
               for c, b in moves if b & bit)

yes = no = 0
for m in range(1 << len(E)):
    R = {e for i, e in enumerate(E) if m >> i & 1}
    d = sum(x == y for x, y in R)
    p = sum(x < y and (y, x) in R for x, y in R)
    s = len(R) - d - 2*p
    for k in range(8):
        q = (d+1)//2 + max(0, p+s-k) + max(0, p-k)
        if not possible(m, k, q):
            raise RuntimeError("missing witness", R, k, q)
        yes += 1
        if q:
            if possible(m, k, q-1):
                raise RuntimeError("early obstruction", R, k, q)
            no += 1
print(yes, no)
