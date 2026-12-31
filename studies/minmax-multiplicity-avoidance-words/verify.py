from functools import cache

def longest(n, k):
    @cache
    def go(s):
        best = 0
        for x in range(n):
            t = {(x, 1, x, 1)}
            for a, i, b, j in s:
                t.add((min(a, x), 1 if x < a else i + (x == a),
                       max(b, x), 1 if x > b else j + (x == b)))
            if all(max(i, j) <= k for a, i, b, j in t):
                best = max(best, 1 + go(frozenset(t)))
        return best
    return go(frozenset())

def make(n, k):
    if n < 2:
        return [0] * (k*n)
    v = [x+1 for x in make(n-2, k)]
    return (v + [0, n-1])*k + v

def valid(w, k):
    for i in range(len(w)):
        a = b = w[i]
        c = {}
        for x in w[i:]:
            c[x] = c.get(x, 0) + 1
            a, b = min(a, x), max(b, x)
            if max(c[a], c[b]) > k:
                return False
    return True

for k, top in enumerate([6, 4, 3, 3, 2, 2], 1):
    for n in range(top+1):
        q = k+1
        m = q**(n//2) + q**((n+1)//2) - 2
        w = make(n, k)
        if longest(n, k) != m or len(w) != m or not valid(w, k):
            raise ValueError((n, k))
        if any(valid(w+[x], k) for x in range(n)):
            raise ValueError("extension")
    if valid([0, 1]*k+[0], k) or valid([1, 0]*k+[1], k):
        raise ValueError("missed repeated extremum")
for k in range(1, 41):
    for n in range(1, 21):
        q = k+1
        m = q**(n//2) + q**((n+1)//2) - 2
        if m <= 300:
            w = make(n, k)
            if len(w) != m or set(w) != set(range(n)) or not valid(w, k):
                raise ValueError((n, k))
print("OK")
