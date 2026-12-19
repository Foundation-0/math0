"""Obstructions for two concentric circles with a single angular orbit per layer."""
from math import isqrt
from functools import lru_cache


@lru_cache(maxsize=2)
def traces(m):
    # Find a prime splitting the group of order 2m, and a generator.
    p = (100000 // (2*m) + 1) * 2*m + 1
    while any(p % j == 0 for j in range(2, isqrt(p)+1)):
        p += 2*m
    for a in range(2,p):
        g = pow(a, (p-1)//(2*m), p)
        if all(pow(g,j,p)!=1 for j in range(1,2*m)):
            return (p, [(pow(g,j,p)+pow(g,-j,p))%p for j in range(m+1)],
                    {x*x%p:x for x in range(1+p//2)})
    raise ArithmeticError("no generator")


def trial(m,e):
    if type(m) is not int or type(e) is not int or m<2 or m>88 or e not in (0,1):
        raise ValueError("invalid order or parity")
    p,t,square=traces(m)
    chords=[(2-x)%p for x in t[2::2]]
    angles=t[e::2]
    checked=0
    for u in angles:
        for v in chords:
            # Quotient F_p[R] modulo Q=R^2-uR+1-v.
            d=(u*u+4*(v-1))%p
            if d not in square:
                roots=[(0,1)]
            else:
                z=square[d]
                roots={((u+sign*z)*pow(2,-1,p)%p,0) for sign in (-1,1)}
            for x,y in roots:
                if y==0 and x in (0,1,p-1):
                    continue
                checked+=1
                def affine(a,b):
                    return ((a+b*x)%p, b*y%p)
                known={(c,0) for c in chords}|{affine(v,u-w) for w in angles}
                scaled={affine((v-1)*c,u*c) for c in chords}
                if len(known)<3*m//4 or len(known|scaled)<m:
                    raise RuntimeError((m,e,p,u,v,x,y,len(known),len(known|scaled)))
    return checked


if __name__=='__main__':
    for m in range(2,89):
        for e in (0,1):
            print(m,e,trial(m,e))
