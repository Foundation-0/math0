from functools import lru_cache
from itertools import combinations_with_replacement as multisets, product

@lru_cache(None)
def local(n, a, b):
    return {(i ^ j).bit_count() for i in range(1 << n) if i.bit_count() == a
            for j in range(1 << n) if j.bit_count() == b}

def check(q, t, u):
    actual = set()
    for x, y in product(range(t+1), range(u+1)):
        ds = {0}
        for n, a, b in q:
            ds = {v+w for v in ds for w in local(n, a+x, b+y)}
        actual.update(ds)
    def L(z):
        return sum(abs(a-b+z) for n, a, b in q)
    def H(z):
        return sum(n-abs(n-a-b-z) for n, a, b in q)
    lo = min(map(L, range(-u, t+1)))
    hi = max(map(H, range(t+u+1)))
    E, O = max(H(0), H(2)), min(L(-1), L(1))
    s = sum(n == 1 for n, a, b in q)
    hull = set(range(lo, hi+1, 2))
    if actual != {d for d in hull if d <= E or O <= d} or O-E > s:
        raise ValueError((q, t, u, actual, E, O))
    if len(hull-actual) > max(0, s//2-1):
        raise ValueError(q)
    return actual

count = neg = 0
for t, u in product(range(1, 4), repeat=2):
    types = [(n, a, b) for n in range(max(t, u), 5)
             for a in range(n-t+1) for b in range(n-u+1)]
    for k in (2, 4):
        for q in multisets(types, k):
            check(q, t, u)
            count += 1
for r, s, e in product(range(9), range(13), range(2)):
    q = [(2, a, b) for a, b in product(range(2), repeat=2)]*r
    q += [(1, 0, 0)]*(2*s+e) + [(2, 0, 0)]*e
    ds = check(q, 1, 1)
    end = 4*r+2*e
    if ds != set(range(2*r, end+1, 2)) | set(range(end+2*s, end+2*s+2*r+1, 2)):
        raise ValueError((r, s, e))
    for d in range(end+2, end+2*s, 2):
        if d in ds:
            raise ValueError((q, d))
        neg += 1
if neg < 10:
    raise ValueError(neg)
print("PASS", count, "multisets", neg, "negative controls")
