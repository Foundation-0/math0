from functools import cache
from itertools import combinations, product

def labels(b, n, m):
    return (set(range(-2*m, 0)) | set(range(1, 2*n+1)) |
            {b-4*i-3 for i in range(n)})

def witness(b, n, m):
    pts = set()
    for i in range(-m, n):
        x, y = 2*i+1, 2*i+(2 if i >= 0 else 0)
        z = b-x-y
        pts.update(((x,y), (y,z), (z,x)))
    return pts

def covers(b, s, pts):
    triples = [(x,y,b-x-y) for x,y in pts]
    return all(s <= {v[d] for v in triples} for d in range(3))

def optimum(b, s):
    lines = list(product(range(3), sorted(s)))
    # A single-line hit can always be moved to a crossing.
    masks = set()
    for (i,x), (j,y) in combinations(lines, 2):
        if i == j:
            continue
        v = [b-x-y]*3
        v[i], v[j] = x, y
        masks.add(sum(1 << k for k,(d,a) in enumerate(lines) if v[d] == a))
    choices = [[a for a in masks if a >> k & 1] for k in range(len(lines))]
    @cache
    def solve(u):
        if not u:
            return 0
        k = (u & -u).bit_length()-1
        return 1 + min(solve(u & ~a) for a in choices[k])
    return solve((1 << len(lines))-1)

def check(ok, case):
    if not ok:
        raise ValueError(case)

count = exact = 0
for n,m in product(range(9), repeat=2):
    for gap in (0,1,7,10**30):
        b = max(1,6*n+gap)
        s, p = labels(b,n,m), witness(b,n,m)
        k = 3*(n+m)
        check(len(s)==3*n+2*m and len(p)==k and covers(b,s,p), (b,n,m))
        check(all(not covers(b,s,p-{q}) for q in p), ("deletion",b,n,m))
        count += 1
        if len(s) <= 7:
            check(optimum(b,s)==k, ("minimum",b,n,m))
            exact += 1

for b,n,m,want in [(2,1,1,5),(9,2,1,8),(8,2,1,8)]:
    got = optimum(b,labels(b,n,m))
    check(got==want and got<3*(n+m), ("outside",b,n,m,got))
print(count, exact, "passed, plus 3 negative controls")
