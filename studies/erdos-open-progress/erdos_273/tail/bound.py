"""Bellman comparison on a full shifted-prime pool. All values in units 1/S."""
from math import isqrt, gcd
from bisect import bisect_right
from functools import lru_cache
import sys
S=10**25
def up(x,y):
    return -(-x//y)
def primes(n):
    data=bytearray([1])*(n+1)
    data[:2]=bytes(2)
    for j in range(2,isqrt(n)+1):
        if data[j]:
            data[j*j::j]=bytes(n//j-j+1)
    return data
def rate(p):
    if p<5:return 1,1
    if p<=13:return 8,7
    return 5,4

# State V(0), and sum over k>=1 of (p-1)/p^(k+1) V(k).
def op(p,z,v,w,div):
    a,b=rate(p)
    d=p*w-v
    x=div(b*p*v+a*(p*(z-S)+d),b*p)+S
    if a*z < (a-b)*S:
        x=max(x,v+div(S*d,p*(S-z)))
    return x

def remote():
    with open('large.dat') as f:
        scale,L,c,t=map(int,next(f).split())
        data=[tuple(map(int,line.split())) for line in f]
    if scale!=S or data[-1]!=(L,L*c):raise ValueError('inconsistent large table')
    def value(y):
        if y>=L:return c*y + t*y**3
        i=bisect_right(data,(y,S*L*100))-1
        l,a=data[i]
        r,b=data[i+1]
        return a + up((b-a)*(y-l),r-l) + t*y**3
    return value,c,t

def child(p,y,C,T,f):
    k=1
    pk=p
    # Compute to probability <=10^-16, cover the rest with both polynomial terms.
    acc=0
    while pk<10**16 or k<=6:
        acc+=up((p-1)*f(y*(k+1)),pk*p)
        k+=1
        pk*=p
    return acc+up(C*y*(k+2)+T*y**3*4*(k+1)**3,pk)
def tables(ps,cut,cap):
    f,C,T=remote()
    out={}
    for p in reversed(ps):
        out[p]=f,C,T
        vals=[0]
        for y in range(1,cap+1):
            w=child(p,y,C,T,f)
            vals.append(op(p,up(y*S,p-1),f(y),w,up))
        a,b=rate(p)
        C+=up(a*(C+S),b*(p-1))
        T+=up(T*a*(7*p*p-2*p+1),b*(p-1)**3)
        def f(y,arr=vals,u=C,v=T):
            return arr[y] if y<=cap else u*y+v*y**3
        if p==cut:print('after',p,*(f(x) for x in (1,2,4,8,16,32)),flush=True)
    return out

def run(N,H,cut):
    small=primes(256)
    ps=[p for p in range(2,256) if small[p]]
    if cut not in ps or cut<=7:raise ValueError('cut')
    order=[r for r in ps if r<cut]
    future=tables(ps,cut,3000)
    isp=primes(H)
    # cache divisor classes modulo the small sieve primes
    units=[z for z in range(105) if gcd(105,z)==1]
    ok=[[gcd(2*d*t+1,105)==1 for t in units] for d in range(105)]
    def wheel(ds):
        a=[ok[j%105] for j in ds]
        return max(map(sum,zip(*a)))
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
    f=future[order[-1]][0]
    capacity={n:wheel(ds) for n,ds in states.items()}
    hi={n:f(capacity[n]) for n in states}
    ends={}
    early=(2,3,5,6,8,9,11,14,15)
    records={}
    lo={n:0 for n in states}
    for p in reversed(order):
        f,C,T=future[p]
        states={n:ds for n,ds in states.items() if n%p}
        weights={}
        for n in states:
            pk=p
            v=u=0
            while 2*n*pk+1<=H:
                if isp[2*n*pk+1]:
                    v+=S//pk
                    u+=up(S,pk)
                pk*=p
            while pk<=10**12:
                if gcd(2*n*pk+1,3*5*7*11*13*17*19*23*29*31)==1:
                    u+=up(S,pk)
                pk*=p
            weights[n]=v,u+up(S*p,pk*(p-1))
        for n,ds in states.items():
            y=capacity[n] if p>7 else len(ds)
            a=sum(weights[d][0] for d in ds)
            z=sum(weights[d][1] for d in ds)
            k=1
            pk=p
            w=b=0
            kids=[]
            while pk*n<=N:
                if p<=11:kids.append((n*pk,pk*p))
                w+=up((p-1)*hi[n*pk],pk*p)
                b+=(p-1)*lo[n*pk]//(pk*p)
                k+=1
                pk*=p
            old=w
            while pk<10**16 or k<=6:
                w+=up((p-1)*f(y*(k+1)),pk*p)
                k+=1
                pk*=p
            w+=up(C*y*(k+2)+T*y**3*4*(k+1)**3,pk)
            if p<=11:
                terms=[]
                for j,q in enumerate(early):
                    t=q
                    while t%p==0:t//=p
                    if t<q and n%t==0:
                        terms.append((1<<j,S//(q//t)))
                records.setdefault(p,{})[n]=(z,kids,w-old,terms)
            hi[n]=op(p,z,hi[n],w,up)
            lo[n]=op(p,a,lo[n],b,int.__floordiv__)
        print(p,len(states),lo[1],hi[1],flush=True)
        if p==13:ends={n:hi[n] for n in states}
    print('joint comparison interval',lo[1],hi[1],'per 2*',S)
    # For each assignment of the first 9 q, propagate both a separate and
    # a summed relaxation. Bits in the mask designate colour zero.
    @lru_cache(None)
    def score(p,mask,joint):
        if p==13:return ends
        r=ps[ps.index(p)+1]
        left=score(r,mask&~stage[p],joint)
        ans={}
        for n,(z,kids,w,t) in records[p].items():
            w+=sum(up((p-1)*left[m],den) for m,den in kids)
            s=sum(value for bit,value in t if not mask&bit)
            if joint:
                s=min(s,sum(value for bit,value in t if mask&bit))
                ans[n]=op(p,z-s,left[n],w,up)+op(p,s,0,0,up)
            else:
                ans[n]=op(p,z-s,left[n],w,up)
        return ans
    stage={p:sum({bit for _,_,_,t in rs.values() for bit,v in t}) for p,rs in records.items()}
    if sum(stage.values())!=511:raise ArithmeticError('early partition')
    results=[]
    with open('parity.tsv','w') as fp:
        print('mask','A','B','joint','twice_weak',sep='\t',file=fp)
        for mask in range(1,512,2):
            A=score(2,mask,False)[1]
            B=score(2,511^mask,False)[1]
            U=score(2,mask,True)[1]
            x=min(2*A,2*B,U,hi[1])
            print(mask,A,B,U,x,sep='\t',file=fp)
            results.append((x,mask))
    print('branch range per',2*S,min(results),max(results),'strict wins',sum(v<hi[1] for v,i in results))
if __name__=='__main__':
    run(*map(int,sys.argv[1:]))
