"""Scan the prefix and recursively condition the periodic law on prime digits."""
from fractions import Fraction as F
from math import gcd
import sys
import json


def check(v):
    if not v:
        raise ValueError("failed validation")


def first(n):
    return next(i for i in range(2,n+1) if n%i == 0)


def safe(seq):
    if not seq:
        return F(1)
    if min(seq)[0] == 1:
        return F(0)
    p = first(min(seq)[0])
    indep = [(n,a) for n,a in seq if n%p]
    dep = [(n,a) for n,a in seq if n%p == 0]
    if len(dep)==1 and all(gcd(dep[0][0],n)==1 for n,a in indep):
        return (1-F(1,dep[0][0]))*safe(indep)
    ans = F(0)
    for r in range(p):
        # m=r+pt
        given = [(n, (a-r)*pow(p,-1,n)%n) for n,a in indep]
        given.extend((n//p,(a-r)//p) for n,a in dep if a%p==r)
        ans += safe(given)
    return ans*F(1,p)


def split(n,k):
    d=1
    for i in range(2,k+1):
        while not n%i:
            d*=i
            n//=i
    return d,n


def transfer(seq,c,k):
    # Freeze all prime valuations above k at the witness's depths.
    parts=[split(n,k) for n,a in seq]
    w=F(0)
    for i in range(c,len(parts)):
        u,h=parts[i]
        before=[(d,0) for d,g in parts[:i] if not h%g]
        w+=(safe(before)-safe(before+[(u,0)]))*F(1,h)
    return w


def frac(x):
    return [x.numerator,x.denominator]


def solve(case):
    check(type(case) is list and len(case)==4)
    x,k,c,seq=case
    check(type(x) is int and 1<=x<=600)
    check(type(k) is int and 1<=k<=100)
    check(type(seq) is list and len(seq)<=8)
    check(type(c) is int and 0<=c<=len(seq))
    prev=0
    for pair in seq:
        check(type(pair) is list and len(pair)==2)
        n,a=pair
        check(type(n) is int and prev<n<=30 and type(a) is int)
        prev=n
    coh=all((a-b)%gcd(n,d)==0 for n,a in seq for d,b in seq)
    full=1-safe(seq)
    start=1-safe(seq[:c])
    total=fresh=near=F(0)
    for m in range(1,x+1):
        w=[i for i,(n,a) in enumerate(seq) if m>=n and not (m-a)%n]
        if w:
            total+=F(1,m)
            if w[0]>=c:
                fresh+=F(1,m)
                if m//seq[w[-1]][0]<=k:
                    near+=F(1,m)
    weight=sum((F(1,n) for n,a in seq if n<=x),F(0))
    check(0<=start<=full<=1 and 0<=near<=fresh<=total)
    check(near<=weight*sum(F(1,t) for t in range(1,k+1)))
    z=None
    if coh:
        value=transfer(seq,c,k)
        loss=F(1)
        for p in range(k+1,31):
            if first(p)==p:
                loss*=F(p,p-1)
        check(full-start<=value<=loss*(full-start))
        z=frac(value)
    return [frac(a) for a in [full,start,total,fresh,near,weight]]+[coh,z]


def driver(batch):
    check(type(batch) is list)
    return [solve(case) for case in batch]


def selftest():
    bad=[None,{},'abc',1,[1],[[]],[[10,2,0,[],0]]]
    for i,vals in enumerate([[0,601,True,'50',{}],[0,101,False,'8',[]],
                             [-1,2,True,None,'0'],[None,(),'xy',[0]]]):
        for val in vals:
            row=[8,3,0,[[7,-10]]]
            row[i]=val
            bad.append([row])
    for cells in [[[0,1]],[[31,0]],[[-2,0]],[[True,0]],[[2,False]],
                  [[2,'0']],[[2]],[[2,0,1]],[[5,2],[4,3]],[[2,0],[2,1]],
                  [[i,0] for i in range(1,10)]]:
        bad.append([[8,3,0,cells]])
    for batch in bad:
        try:
            driver(batch)
        except ValueError:
            continue
        raise RuntimeError("accepted negative control")
    check(solve([5,1,1,[[2,0],[3,-1]]])==
          [[2,3],[1,2],[19,20],[1,5],[1,5],[5,6],True,[1,3]])
    print("A rejected",len(bad),"controls")


if __name__=='__main__':
    if sys.argv[1:]==['--selftest']:
        selftest()
    else:
        print(json.dumps(driver(json.load(sys.stdin)),separators=(',',':')))
