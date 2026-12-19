"""Exact CRT enumeration, adaptive reserve search and threshold greedy construction."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt, lcm
import json
import sys

HEIGHTS=(20,24,28,32,36,40)


def guard(ok):
    if not ok:
        raise ValueError('invalid experiment')


def subsets(pool,D):
    # Keep one binary mask per sum. Bits are indexed by denominator.
    reached={0:0}
    for j in pool:
        reached.update({s+D//j:mask|(1<<j) for s,mask in reached.items()})
    return reached


def pack(n,D,offset,mask,k=-1):
    guard(offset!=0)
    xs=[j for j in range(2,n+1) if (mask>>j)&1]
    guard(sum(D//j for j in xs)-D==offset)
    diff=Fraction(offset,D)
    return [diff.numerator,diff.denominator,k,xs]


def greedy(n,stop,k,slack):
    D=lcm(*range(1,n+1))
    remain,mask=D,0
    for j in range(2,stop+1):
        if 16*(remain-D//j)>k*slack:
            remain-=D//j
            mask|=1<<j
    return remain,mask


def adaptive(n):
    D=lcm(*range(1,n+1))
    tail=range(n-11,n+1)
    slack=sum(D//j for j in tail)
    pool=subsets(tail,D)
    candidates=[]
    for k in range(17):
        r,m=greedy(n,n-12,k,slack)
        candidates.extend((abs(s-r),s-r,k,m|mask) for s,mask in pool.items() if s!=r)
    _,diff,k,m=min(candidates)
    return pack(n,D,diff,m,k)


def search(n,limited,previous=None):
    primes=[p for p in range(n,isqrt(n),-1) if all(p%i for i in range(2,isqrt(p)+1))]
    pool=set(range(2,n+1))
    if limited:
        pool.difference_update(p for p in primes if 2*p>n)
    D=lcm(*pool)
    buckets=[]
    for p in primes:
        if p not in pool:
            continue
        block=range(p,n+1,p)
        guard(set(block)<=pool)
        pool.difference_update(block)
        choices=defaultdict(list)
        for value,mask in subsets(block,D).items():
            choices[value%p].append((value,mask))
        buckets.append((p,choices))
    core=subsets(sorted(pool),D)
    # The restricted optimum bounds the full search when denominators are restored.
    if previous is not None:
        a,b=previous[:2]
        guard(D%b==0)
        bound=abs(a)*(D//b)
    else:
        bound=1
    while True:
        wheel,m=[0],1
        for p,classes in buckets:
            if m>2*bound or len(wheel)*len(classes)>200000:
                break
            inv=pow(m,-1,p)
            wheel=[s+m*((c-s)*inv%p) for c in classes for s in wheel]
            m*=p
        nums=(z for r in wheel for z in range(r-((r+bound)//m)*m,bound+1,m) if z)
        for z in sorted(nums,key=lambda x:(abs(x),x)):
            options=[classes.get(z%p,()) for p,classes in buckets]
            for selected in product(*options):
                target=D+z-sum(v for v,_ in selected)
                if target in core:
                    return pack(n,D,z,core[target]+sum(v for _,v in selected))
        guard(previous is None and bound<D)
        bound=min(D,bound*16)


def experiment(n):
    r,m=greedy(n,n,0,0)
    first=pack(n,lcm(*range(1,n+1)),-r,m)
    constrained=search(n,True)
    return [n,first,adaptive(n),constrained,search(n,False,constrained)]


def integer_tree(t):
    if type(t) is list:
        for v in t:
            integer_tree(v)
    else:
        guard(type(t) is int)


def bad(_):
    raise ValueError('invalid token')


if __name__=='__main__':
    try:
        if sys.argv[1:]==['--emit']:
            print(json.dumps([experiment(n) for n in HEIGHTS],indent=None))
        else:
            truth=json.load(sys.stdin,parse_float=bad,parse_constant=bad)
            integer_tree(truth)
            guard(type(truth) is list and len(truth)==len(HEIGHTS))
            for n,entry in zip(HEIGHTS,truth):
                guard(entry==experiment(n))
            print('PASS')
    except (TypeError,ValueError,IndexError,ArithmeticError):
        print('REJECT')
        sys.exit(1)
