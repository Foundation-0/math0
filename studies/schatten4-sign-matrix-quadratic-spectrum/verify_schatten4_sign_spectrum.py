from itertools import combinations, product

def check(ok):
    if not ok:
        raise ValueError("verification failed")

def excess(rows):
    b = len(rows) // 2
    e = sum(sum(x*y for x, y in zip(u, v))**2
            for u, v in combinations(rows, 2))
    check(e % 4 == 0)
    return e // 4 - b*(b-1)

def matrix(b, k, q, t):
    m = 2*b-1
    for i in range(m+1):
        h = [(-1)**((i & j).bit_count()) for j in range(1 << k)]
        if i == m:
            h[0] = -1
        v = 1 if i == m or i < t else -1
        yield [1, 1 if i >= q else -1] + h + [v*z for z in h]

def allowed(x):
    return x >= 0 and x % 4 in (0, 1)

for b in range(2, 13):
    for k in range((2*b-1).bit_length(), 7):
        seen = set()
        for q in range(b, 2*b):
            for t in range(q+1):
                x = excess(list(matrix(b, k, q, t)))
                check(x == (q-b)**2 + 4*t)
                seen.add(x)
        for x in range(-4, b*b+4*b-3):
            check((x in seen) == allowed(x))

words = [(1,)+w for w in product((-1, 1), repeat=5)]
for triple in product(words, repeat=3):
    check(allowed(excess([(1,)*6, *triple])))
check(excess(list(matrix(2, 2, 2, 0))) == 0)
check(all(not allowed(x) for x in (-4, -1, 2, 3, 6, 7)))
print("OK")
