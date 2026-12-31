from itertools import combinations_with_replacement as multisets, product

def check(ok, tag):
    if not ok:
        raise RuntimeError(tag)

def short(n, q, v):
    return any(all(min(t*x % n, -t*x % n) < q for x in v) for t in range(1, q))

def upper(n, q, r):
    for z in multisets(range(n//2+1), r+1):
        if not z[-1]:
            continue
        if not any(0 < max(min(t*x % n, -t*x % n) for x in z) < q
                   for t in range(1, n//2+1)):
            return False
    return True

for r, m in [(2,3), (2,4), (3,3), (3,2), (4,2), (5,2)]:
    q = (m-1)*m**(r-1)
    n = m*q
    v = [(m-1)*m**i for i in range(r)]
    check(not short(n,q,v) and q**(r+2) > n**r, (r,n))
    check(short(n,q,v[:-1]+[0]) and short(n-1,q,v), "damaged witness")
    for b in ([n-1,n+1] if m == 2 else [n-1]):
        check(q <= b and upper(b,q,r), (r,b))
    check(not upper(n,q,r), "false upper")
    print(r, q, n, r+2)
check(not short(5,2,[1,2]), "dip hypothesis")
check(len({((a+2*b)%4,(c+2*d)%4) for a,b,c,d in product(range(2),repeat=4)}) == 16, "room")
