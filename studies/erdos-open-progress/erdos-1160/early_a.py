"""Oracle A. Direct products and bounded sums. No upstream imports."""
from math import prod, comb, isqrt
from functools import cache
from fractions import Fraction as Rat
from hashlib import sha256

def need(p, *context):
    if not p:
        raise ArithmeticError(context)

def tri(d):
    return d*(d+1)//2

def pairs(d):
    return d*(d-1)//2

@cache
def gen(d):
    return prod(2**d - 2**h for h in range(d))

@cache
def planes(n, t, q=2):
    if t < 0 or t > n:
        return 0
    t = min(t, n-t)
    return prod(q**i-1 for i in range(n-t+1,n+1)) // prod(q**i-1 for i in range(1,t+1))

@cache
def ranks(n):
    return [0]+[-(-planes(tri(d),n-d)//gen(d)) for d in range(1,n+1)]

@cache
def sizes(d):
    values = [2**d-1]
    sympl = 1
    for h in range(1,d//2+1):
        sympl *= 2**(2*h-1)*(4**h-1)
        m = planes(d,2*h)*(gen(2*h)//sympl)
        values.extend(m*2**(h-1)*(2**h+sgn) for sgn in [1,-1])
        if d>2*h:
            values.append(m*(2**(d-2*h)-1)*4**h)
    need(sum(values)+1 == 2**tri(d),d)
    return sorted(values)

@cache
def tower(a,d):
    if (a,d)==(9,7):
        return 1139
    if d in (1,a):
        return 1
    w = a-d
    depth = tri(d)+min(d*(w-1),pairs(w-1))
    child = (2**depth-1)*tower(a-1,d)
    byroot = len(sizes(d))*sum(planes(tri(d)-1,t-1)*lifts(d,w,t) for t in range(1,min(w,tri(d))+1))
    return min(child,byroot,(1,1,2,5,14,51,267,2328,56092,10494213)[a] if a<10 else child)

@cache
def lifts(d,w,t):
    y = min(d,t)
    return prod((1 << (tri(d)+min(pairs(t),2*y*t//3)+k*y))-(1 << (tri(d)-t))
                for k in range(w-t))

@cache
def inherited(d,t):
    return min(tower(d+i,d)*planes(tri(d)-i,t-i) for i in range(0,min(t,max(1,9-d))+1))

def normal(a,d,num,den):
    w = a-d
    G = gen(d)
    budget = den*G*planes(w+2,2)
    loss = 0
    for t in range(int(w>0),min(w,tri(d))+1):
        payment = num*planes(tri(d)-t,2)
        index = G
        if payment:
            index = min(G, (budget*2**d-1)//payment)
            for h in range(d):
                slope = gen(h+1)*payment-(budget<<h)
                if slope>0:
                    index = min(index, ((gen(h+1)*budget<<h)-1)//slope)
        if index==0:
            continue
        signs = min([2**d]+[(1 << h)+(index << h)//gen(h+1) for h in range(d)])
        roots = 1
        if t:
            atoms = [v for v in sizes(d) if v<=index*(2**t-1)]
            M = 1+sum(atoms)
            if M<2**t:
                continue
            roots = len(atoms)*prod(M-2**i for i in range(1,t))//prod(2**t-2**i for i in range(1,t))
        loss += min(inherited(d,t),roots)*signs*lifts(d,w,t)
    return min(loss,tower(a,d)<<d)

@cache
def moving(e,reflect):
    total = 0
    for d in range(2,e+1):
        w = e-d
        for r in range(1,d//2+1):
            u = d-2*r
            fixed = tri(u)+r*r
            other = (tri(d)-fixed)//2
            factor = (1+u//2) << (e+w*max(u,r)) if reflect else 1
            for t in range(int(w>0),min(w,tri(d))+1):
                s = min(d,t)
                extra = t+min(pairs(t),2*s*t//3)
                for v in range(t//2+1):
                    x,y = fixed-t+2*v, other-v
                    if min(x,y)<0:
                        continue
                    roots = planes(fixed,t-2*v)*planes(other,v,4)
                    old,now = 0,1
                    for i in range(w-t):
                        step = x+extra+i*s
                        jump = 2*y+2*((extra+(i-1)*s)//2)
                        old,now = now,(now << step) + ((old << jump) if i else 0)
                    total += roots*factor*now
    return total

def early(a,num,den):
    E = ranks(a+2)
    signs = sum(min(den*normal(a,d,0,1),den*normal(a,d,num,den)+num*E[d]) for d in range(1,a+1))
    rest = moving(a,False)+moving(a-1,True)
    return signs+den*rest,den*sum(E)

if __name__=="__main__":
    for a in range(11,64):
        x,y=early(a,1,32 if a==15 else 12)
        need(11*x<=y and (a!=15 or 1000*x<=54*y),a)
        print(a,-(-10**9*x//y),sha256((hex(x)+hex(y)).encode()).hexdigest(),flush=True)
