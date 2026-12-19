"""Schedule-independent lower bound for the combined comparison. See README.md."""
from math import isqrt
import sys
S=10**25
def primes(n):
    data=bytearray([1])*(n+1)
    data[:2]=bytes(2)
    for j in range(2,isqrt(n)+1):
        if data[j]:
            data[j*j::j]=bytes(n//j-j+1)
    return data
Q=2**20
def run(N,H,cut,br):
    small=primes(cut)
    order=[p for p in range(2,cut+1) if small[p]]
    sieve=primes(2*H+1)
    states={1:[1]}
    for r in order:
        more={}
        for n,ds in states.items():
            b=r
            prev=ds
            while b*n<=N:
                prev=prev+[d*b for d in ds]
                more[n*b]=prev
                b*=r
        states.update(more)
    layers={}
    V={}
    def step(p,V,l,h):
        out={}
        for n,z,ends in layers[p]:
            v=V.get(n,0)
            d=sum((p-1)*max(0,V.get(m,0)-v)//(k//p) for m,k in ends)
            t=p*(z-S)+d
            c=l if t>=0 else h
            val=v+S+c*t//(Q*p)
            if c*(S-z)>S*Q:
                val=max(val,v+S*d//(p*(S-z)))
            out[n]=val
        return out
    for p in reversed(order):
        states={n:ds for n,ds in states.items() if n%p}
        weight={}
        for n in states:
            b=p
            value=0
            while n*b<=H:
                if sieve[2*n*b+1]:value+=S//b
                b*=p
            weight[n]=value
        rows=[]
        for n,ds in states.items():
            b=p
            children=[]
            while n*b<=N:
                children.append((n*b,b*p))
                b*=p
            rows.append((n,sum(weight[j] for j in ds),children))
        layers[p]=rows
        if p>br:
            V=step(p,V,Q,Q*p)
            del layers[p]
        print('layer',p,len(rows),V.get(1,0),flush=True)
    active=sorted(layers,reverse=True)
    from functools import lru_cache
    @lru_cache(512)
    def prefix(box):
        if not box:return V
        return step(active[len(box)-1],prefix(box[:-1]),*box[-1])
    def score(box):return prefix(box)[1]
    def split(box,i):
        l,h=box[i]
        mid=(l+h)//2
        return [box[:i]+((a,b),)+box[i+1:] for a,b in [(l,mid),(mid,h)]]
    lowest=10**30
    counter=[0,0]
    def search(box,lower,depth):
        nonlocal lowest
        counter[0]+=1
        if counter[0]%1000==0:print(counter,box,lower,flush=True)
        counter[1]=max(counter[1],depth)
        if lower>2*S:
            lowest=min(lowest,lower)
            return
        corner=score(tuple((a,a) for a,b in box))
        if corner<=2*S:
            print('unresolved corner',box,lower,corner)
            raise SystemExit(2)
        if depth>70 or counter[0]>100000:
            print('stop',box,lower,corner,counter)
            raise SystemExit(2)
        scores=[]
        for i,(l,h) in enumerate(box):
            if h-l<2:continue
            parts=sorted((score(b),b) for b in split(box,i))
            a,b=[min(v,2*S+1)-lower for v,t in parts]
            scores.append((a*3+b,parts))
        if not scores:raise SystemExit('precision')
        for v,b in max(scores)[1]:
            search(b,v,depth+1)
    box=tuple((Q,Q*p) for p in active)
    print('initial',score(box),flush=True)
    search(box,score(box),0)
    print('PASS',counter,lowest,2*S)
if __name__=='__main__':
    run(*map(int,sys.argv[1:]))
