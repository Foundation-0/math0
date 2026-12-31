from fractions import Fraction as Q
from itertools import combinations_with_replacement as combos
from math import isqrt, lcm

def check(ok):
    if not ok:
        raise ValueError("failed check")

def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p)+1))

def unsat(cs):
    if not cs:
        return False
    c = min(cs, key=len)
    return all(unsat([d-{-x} for d in cs if x not in d]) for x in c)

def run(l):
    p = 4*l+3
    red = {1,2,3,p-3,p-2,p-1}
    blue = set(range(1,p+1))-red
    check(all(sum(t) not in red for t in combos(red,4)))
    D = lcm(*blue)
    check({y for y in blue if y*l <= p} == {4})
    check(all(D//x % p == 0 for x in blue-{p}))
    check(all((D//4-c*(D//p)) % p for c in range(1,l+1)))
    check(Q(l,max(blue-{p})) > Q(1,4))
    cs, V = [], set()
    def edge(y, *terms):
        check(sum(a for a,x in terms) == l)
        check(sum(Q(a,x) for a,x in terms) == Q(1,y))
        c = {y} | {x for a,x in terms if a}
        check(1 <= min(c) and max(c) <= p+1)
        cs.append(c)
        V.update(c)
    for y in range(1,5):
        edge(y,(l,y*l))
    for y,x,a in [(1,16,12),(1,12,9),(3,24,2),(2,8,2),
                  (2,24,6),(2,6,1),(2,12,2)]:
        w = Q(l-a)/(Q(1,y)-Q(a,x))
        check(w.denominator == 1)
        edge(y,(a,x),(l-a,int(w)))
    edge(1,(1,2),(4,16),(l-5,4*l-20))
    edge(4,(l//2,p-7),(l//2+1,p+1))
    for t in combos(V,4):
        if sum(t) in V:
            cs.append({-sum(t), *(-x for x in t)})
    check(unsat(cs))

for start in (13,113,213):
    cases = [l for l in range(start,start+100,2) if prime(4*l+3)]
    check(len(cases) >= 5)
    for l in cases:
        run(l)
    for j in range(1,11):
        l = 14*(j+start-13)+1
        p = 4*l+3
        a = 3*(p-7)//28
        check(not prime(p) and 0 < a < l and 4 <= p-7 < 4*l)
        check(Q(a,p-7)+Q(l-a,p) == Q(1,4))
    print("PASS",len(cases),10)
