"""Integer lattice and coefficient comparison for the cutoff density witnesses."""
import sys
import json
from math import prod, lcm, isqrt, gcd
from itertools import combinations


def require(ok):
    if not ok:
        raise ValueError("integral certificate")


def unique(pairs):
    require(len(pairs) == len(dict(pairs)))
    return dict(pairs)


def literal(_):
    raise ValueError("numeric syntax")


def tree(value):
    if type(value) is dict:
        for v in value.values():
            tree(v)
    elif type(value) is list:
        for v in value:
            tree(v)
    else:
        require(type(value) is int)


def row(w, d):
    require(type(w) is dict and set(w) == {'d', 'C', 'charge', 'density', 'forms', 'masks', 'data'})
    require(w['d'] == d and w['C'] == 4-d and w['density'] == 2*d)
    forms = [[1,0], [0,1], [1,-1]] if d == 2 else [[1,0], [0,1], [1,-1], [1,1]]
    require(w['forms'] == forms)
    labels = range(2-d, 2)
    observed = []
    for x in labels:
        for y in labels:
            bits = sum(2**k for k, (a,b) in enumerate(forms) if not a*x+b*y)
            require(bits > 0)
            observed.append(bits)
    require(w['masks'] == observed)
    # Coefficients in order 1,a,a^2. Compare 2(1-a) times the slack
    # to twice the combination of the two hypothesis slacks.
    u,v,r,s = w['charge']
    require(min(u,(2*d+2)*u+v,r,(2*d+2)*r+s) >= 0)
    def mul(a,b,x,y):
        return [x*a, x*b+y*a, y*b]
    for i,j,k in [(1,0,0),(0,1,0),(0,0,1)]:
        lhs = mul(u,v,(2*d+1)*j-2*(d*i+k),2*(d*i+k))
        rhs = mul(r,s,2*(j-k),2*k)
        require([x+y for x,y in zip(lhs,rhs)] == mul(2,-2,j-k,w['density']*(k-i)))
    require(len(w['data']) == 11)
    for n, claim in enumerate(w['data'],1):
        unit = lcm(*range(1,n+1))
        vals = {-unit if d == 2 else 0}
        for m in range(1,n+1):
            vals = {z+c*(unit//m) for z in vals for c in labels}
        vals.discard(0)
        positive = set(map(abs,vals))
        low = min(positive)
        g = gcd(low,unit)
        require(claim == [len(positive),low//g,unit//g])
        if n > 7:
            continue
        modulus = prod(p for p in range(n//2+1,n+1)
                       if p>1 and all(p%q for q in range(2,isqrt(p)+1)))
        for x,y in combinations(vals,2):
            if abs(x) == abs(y):
                continue
            z = abs(prod(a*x+b*y for a,b in forms))
            require(0 < z <= w['C']*max(abs(x),abs(y))**d*min(abs(x),abs(y)) and z%modulus == 0)


def main():
    items = json.loads(sys.stdin.read(), object_pairs_hook=unique, parse_float=literal, parse_constant=literal)
    tree(items)
    require(type(items) is list and len(items)==2)
    for d, entry in enumerate(items,2):
        row(entry,d)


if __name__ == '__main__':
    try:
        main()
    except (TypeError, ValueError, IndexError, KeyError, ArithmeticError):
        print("REJECT")
        sys.exit(1)
    print("PASS")
