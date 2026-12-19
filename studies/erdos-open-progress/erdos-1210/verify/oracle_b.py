"""Independent fractional price and branch verifier for blocks.cpp."""
import sys
from fractions import Fraction as Rat
from math import gcd
from functools import cache

@cache
def factors(k):
    j=2
    while j*j<=k:
        if k%j==0: return factors(k//j)|{j}
        j+=1
    return frozenset((k,)) if k>1 else frozenset()

def compressed_cover(n):
    choices={}
    for i in range(2,n): choices[factors(i)]=i
    charges={}
    extras={}
    for c,i in choices.items():
        p=min(c)
        if len(c)==1: charges[p]=Rat(1,n-i)
        else: extras.setdefault(p,[]).append((c,i))
    for p in sorted(extras,reverse=True):
        for c,i in extras[p]:
            if charges[p]*(n-i)>=1: continue
            gain=Rat(1,n-i)-sum(charges[r] for r in c)
            if gain>0: charges[p]+=gain
    for i in range(2,n):
        if sum(charges[f] for f in factors(i))<Rat(1,n-i):
            raise ArithmeticError(n)
    return charges

def matches(n,bound,values,fee):
    if any(k not in range(1,n) for k in values): return False
    g=1
    for a in values:
        if gcd(g,a)!=1: return False
        g*=a
    if values.count(1)>1: return False
    obj=sum(Rat(1,n-k) for k in values)
    return obj==Rat(1,n-1)+sum(fee.values())==bound+sum(Rat(1,p) for p in fee)

def data(row):
    keyed={}
    for pair in row[2:].split():
        t,v=pair.partition('=')[::2]
        if int(t) in keyed: return None
        keyed[int(t)]=Rat(v)
    return keyed

def gap(rows):
    m=int(rows[0].split()[1])
    cut=int(rows[1].split()[1])
    if (m,cut)!=(1328,1326) or len(rows)!=11: return None
    values=[]
    for index in range(3):
        line,ps,ds=rows[2+index*3:5+index*3]
        title,score=line.split()
        if title!=('FREE','OUT','IN')[index] or ps[:2]!='X ' or ds[:2]!='Y ': return None
        point,pay=data(ps),data(ds)
        if not point or not pay or point.get(1)!=1: return None
        if index==1 and cut in point or index==2 and point.get(cut)!=1: return None
        objs=Rat()
        copies=2 if index==0 else 1
        for k,x in point.items():
            if k<=0 or k>=m or x*copies not in range(1,copies+1): return None
            objs+=x/(m-k)
        demand=[Rat()]+[Rat(1,m-j) for j in range(1,m)]
        for q in range(2,m):
            if q in factors(q) and sum(point.get(i,0) for i in range(q,m,q))>1: return None
        for q,v in pay.items():
            if q<2 or q>=m or factors(q)!={q} or v<=0: return None
            for t in range(q,m,q): demand[t]-=v
        for t in range(2,m):
            if index==2 and gcd(t,cut)>1 or index==1 and t==cut: continue
            if demand[t]>0: return None
        cost=sum(pay.values())+demand[1]
        if index==2: cost+=Rat(1,m-cut)
        if cost!=objs or objs!=Rat(score): return None
        values.append(cost)
    return values[0]-max(values[1:])

def run():
    with open(sys.argv[1]) as f: todo=[int(t) for t in f]
    if sorted(set(todo))!=todo or len(todo)!=281 or todo[-1]!=24140: sys.exit(1)
    print("screen survivors",len(todo))
    with open("leaders") as f:
        want={int(i):(Rat(r),list(map(int,w.split(',')))) for i,r,w in map(str.split,f)}
    if sorted(want)!=[2,3,4,6,10,84,204] or not set(want)<=set(todo): sys.exit(2)
    denied=0
    for n in todo:
        fees=compressed_cover(n)
        if n in want:
            frac,seq=want[n]
            if frac<Rat(479,500) or not matches(n,frac,seq,fees): sys.exit(3)
            print(n,frac)
            adversaries=[(frac,[a for a in seq if a!=i]) for i in seq]
            adversaries.extend([(frac,seq+[0]),(frac,seq+[1]),(frac+1,seq),(frac-Rat(1,n),seq)])
            for r,s in adversaries:
                if matches(n,r,s,fees): sys.exit(4)
                denied+=1
        else:
            K=10**20
            total=-((-K)//(n-1))
            for p,amount in fees.items():
                total-=(K//p)+(-K*amount.numerator//amount.denominator)
            if 500*total>=479*K: sys.exit(5)
    with open('../gap/gap.txt') as f: rows=f.read().splitlines()
    diff=gap(rows)
    if diff!=Rat(25376786565731,9318778155326520): sys.exit(6)
    print("gap",diff)
    for pos in range(2,len(rows)):
        attempt=rows.copy()
        words=attempt[pos].split()
        words[1]='1' if len(words)==2 else words[1].partition('=')[0]+'=3'
        attempt[pos]=' '.join(words)
        if gap(attempt) is not None: sys.exit(7)
        denied+=1
    print("rejected",denied)
    print("PASS")

if __name__=="__main__":
    run()
