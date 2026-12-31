from itertools import combinations
from fractions import Fraction

def check(ok, data):
    if not ok:
        raise ValueError(data)

def edges(k, points):
    s = set(points)
    for w in sorted(s):
        if k*w >= 2*max(s):
            break
        for x, y in combinations(s, 2):
            z = x+y-k*w
            if z in s and len({x,y,z,w}) == 4:
                yield (x,y,z,w)

def avoids(k, n, red):
    return all(0 < len(red.intersection(e)) < 4
               for e in edges(k, range(1,n+1)))

def possible(E, red=0, blue=0):
    while True:
        old = red | blue
        free = 0
        for e in E:
            if e & red and e & blue:
                continue
            u = e & ~(red | blue)
            if not u:
                return False
            if u & (u-1):
                free |= u
            elif e & red:
                blue |= u
            else:
                red |= u
        if old == red | blue:
            break
    if not free:
        return True
    b = free & -free
    return possible(E, red|b, blue) or possible(E, red, blue|b)

def run():
    check(avoids(7,21,{1,2,3,4,7,21}), "t=2")
    for t in range(3,9):
        k = 4*t-1
        n = 4*t*t+2*t+1
        check(Fraction(k*k+4*k+7,4) == n, t)
        R = set(range(1,2*t+1)) | {k,2*k}
        check(avoids(k,n-1,R), ("lower",t))
        for S in (R, R|{n}):
            check(not avoids(k,n,S), ("extension",t,S))
        P = {a+b for a in (0,t,2*t,3*t,4*t,5*t,n-4*t,n-3*t,n-2*t,n)
             for b in range(-2,3) if 1 <= a+b <= n}
        bit = {x:1<<i for i,x in enumerate(sorted(P))}
        E = sorted({sum(bit[x] for x in e) for e in edges(k,P)})
        check(not possible(E), ("upper",t))
    print("PASS: 6 thresholds, 12 extensions, k=7 exception")

for _ in range(3):
    run()
