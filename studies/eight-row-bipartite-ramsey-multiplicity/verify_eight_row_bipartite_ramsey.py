from math import comb as C
from itertools import combinations
seeds = [b""] + list(map(bytes.fromhex, """0f 5aa5 539ce0 2f539ce0 1769aaccf0 c72b355a9ce0 273a4b5596a9cc 1b2e56659ca3c9f0
0f335c656a9699acc3 1b2e3556699ca3c5caf0 171d2e4e69728ba3b4c5d8
1b2e35535c669ca3a9c5caf0 0f353a5659636c9699a3acc5ca 1b2e35535c6669879ca9b2c5caf0
1e272d334e55596a8b8d96b8c3e4f0 1b1e2e35535c6669879ca3a9c5caf0f0
1e2b3536474b596c788e9599a3acc5d2e2 1b2e354e5359666974879c9ca3a9b2c5caf0
0f1d2d2e334b56567178999aa3a6b4c3c5cce8 1b2e35353a47535c66698d939ca6a9c5cacaf0f0
1b1d1e2e354747696a74788e99a3a3acb4c5c9d2d2""".split()))
def check(p, detail):
    if not p:
        raise ValueError(detail)
def counts(cols):
    rows = [sum(((v >> i) & 1) << j for j, v in enumerate(cols)) for i in range(8)]
    return [x for a,b in combinations(rows,2)
            for x in ((a & b).bit_count(), len(cols) - (a | b).bit_count())]
def lower(n,k):
    d = 12*n - 56*k
    return max(0, d, (d + 12*(n%2) + 1)//2)
for n in range(71):
    m = max(0,(n-8)//14)
    cols = seeds[14]*m + seeds[n-14*m]
    v = counts(cols)
    check(len(cols)==n, n)
    q,r = divmod(3*n,14)
    for t in range(2,n+3):
        cost = sum(C(x,t) for x in v)
        lb = sum(lower(n,k)*C(k-1,t-2) for k in range(1,n))
        if t==2:
            p = min(C(i,2)+C(n-i,2) for i in range(n+1))
            lb = max(lb, 8*p-2*C(n,2))
        plain = 56*C(q,t)+4*r*C(q,t-1)
        bump = 4*C(q-(n%14==5),t-2) if n%14 in (5,9) else 0
        ans = plain+bump if n>=8 else [0,0,0,2,4,12,18,30][n]*(t==2)
        check(cost==ans==lb, (n,t,cost,ans,lb))
        if n in (9,19) and t in (2,3):
            check(plain < lb, ("missing correction",n,t))
bad = bytes([seeds[14][0]^1])+seeds[14][1:]
check(sum(C(x,2) for x in counts(bad)) > 56*C(3,2), "bit flip")
print("OK")
