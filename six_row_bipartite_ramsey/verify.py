from itertools import combinations
from math import comb

B = "012 035 145 234 013 024 045 125 134 235".split()
def board(n):
    a, s = divmod(n, 10)
    tail = B[:s] if s < 5 else ("012 013 024 145 235".split() if s == 5 else B[10-s:])
    return [sum(1 << int(i) for i in z) for z in B*a + tail]

def score(W, t):
    return sum(comb(sum(x & m == b for x in W), t)
               for i, j in combinations(range(6), 2)
               for m in [(1 << i) | (1 << j)] for b in (0, m))

def formula(n, t, fix=True):
    q, r = divmod(n, 5)
    extra = 4*comb(q-1, t-2) if fix and n%10 == 5 else 0
    return 30*comb(q, t) + 6*r*comb(q, t-1) + extra

def require(ok, case):
    if not ok:
        raise RuntimeError(case)

def dual(n, t, h):
    # Pad n=0 to keep both parity classes nonempty.
    m = [min(2*comb(x, t)-h*x for x in range(i, max(1, n)+1, 2)) for i in (0, 1)]
    a = n%2
    inside = min(m[i]+m[i^a] for i in (0, 1))
    e, o = (m[i]+m[i^a^1] for i in (0, 1))
    bounds = []
    for s in range(4):
        c = s*(6-s)
        p = (n+c)%2
        base = 6*n*h + (15-c)*inside
        bounds.append(base + (2-p)*h + c*min(e, o))
        if p == 0:
            bounds.extend(base + j*o + (c-j)*e for j in range(0, c+1, 2))
    return min(bounds)

for n in range(101):
    W = board(n)
    for t in range(2, 25):
        q = n//5
        u, v = comb(max(0, q-1), t-1), comb(q, t-1)
        lb = max(dual(n, t, h) for h in (2*u, u+v, 2*v))
        require(len(W) == n and lb == 2*score(W, t) == 2*formula(n, t), (n, t))
    if n%10 == 5:
        require(score(W, 2) != formula(n, 2, False), n)
require(score([0]+board(10)[1:], 2) > formula(10, 2), "damaged block")

# Direct rectangle search over column multisets, with the first column normalized.
M = range(64)
loss = [[comb((x & y).bit_count(), 2) + comb((63 ^ (x | y)).bit_count(), 2)
         for y in M] for x in M]
def minimum(n):
    best = 15*comb(n, 2)
    def visit(k, v, fees, choices):
        nonlocal best
        if not k:
            best = min(best, v)
            return
        order = sorted(choices, key=fees.__getitem__)
        for i, x in enumerate(order):
            if v + k*fees[x] >= best:
                break
            visit(k-1, v+fees[x], [a+b for a,b in zip(fees, loss[x])], order[i:])
    for x in (0, 1, 3, 7):
        visit(n-1, 0, loss[x], M)
    return best
for n in range(5, 9):
    require(minimum(n) == formula(n, 2), n)
print("OK")
