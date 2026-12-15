"""Replay modular rows, independent small sums, twist bounds and controls."""
from collections import Counter
from functools import lru_cache
from math import comb
from pathlib import Path
from runpy import run_path

root = Path(__file__).resolve().parent
cases = run_path(str(root/'jobs.py'))['cases']

def require(ok, datum):
    if not ok:
        raise RuntimeError(datum)

def vp(x,p):
    if x == 0:
        raise RuntimeError('valuation of zero')
    v=0
    while x%p==0:
        x//=p
        v+=1
    return v

def choose(x,k):
    return comb(x,k) if x>=0 else (-1)**k*comb(k-x-1,k)

def raw(N,s,m):
    return sum(comb(N,k)*(-4)**(N-k)*comb(2*k,k)*choose(m*N+s*k,s*k) for k in range(N+1))

def reflected(N,s,m):
    M=m*N
    a=b=0
    for k in range(N+1):
        j=N-k
        v=choose(M,s*k)*comb(2*k,k)
        if s==1:
            v*=(-1)**j*comb(2*j,j)
        else:
            f=1
            for i in range(j):
                f=f*(4*(M-k-i)-2)//(i+1)
            v*=f
        a+=v
        b+=k*v
    return a,b

@lru_cache(None)
def trace(p,s):
    return p-sum((y*y-x**3+(x if s==4 else -1))%p==0 for x in range(p) for y in range(p))

def mul(f,g):
    out=[0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            out[i+j]+=x*y
    return out

counts=Counter()
drops=Counter()
hits=Counter()
witness={}
deep={}
def test(key,poly,start,bound,law=True):
    require(start>=len(poly)-1, (start,poly))
    vals=[]
    for i in range(start,R+1):
        b=bound(i)
        if b>c:
            if law:
                raise RuntimeError((key,row,i,b))
            continue
        x=sum(v*d[i-j] for j,v in enumerate(poly))%q
        z=vp(x,p) if x else c
        counts[key]+=1
        vals.append(z if x else 'cap')
        if z==b and x:
            hits[key]+=1
        if z<b:
            drops[key]+=1
            evidence=(p,s,m,n,i,z,b,x%p**(z+1))
            witness.setdefault(key,evidence)
            require(not law,(key,evidence))
    if (p,s,m,n) in [(5,3,1,1),(5,4,1,1),(5,1,-1,1),(5,2,1,1),(13,3,13,5),(13,4,13,5),(7,6,-1,1)]:
        deep[p,s,m,n,key]=vals

expected=list(cases())
lines=(root/'data.csv').read_text(encoding='ascii').splitlines()
require(len(expected)==len(lines)==len(set(expected)),'coverage')
small=moment=0
for row,line in zip(expected,lines):
    p,s,m,n,R,c=row
    q=p**c
    record=list(map(int,line.split(',')))
    v=record[6:]
    require(row==tuple(record[:6]) and len(v)==R+1 and all(0<=x<q for x in v),row)
    for j,x in enumerate(v):
        N=n*p**j
        if N<=60:
            require(raw(N,s,m)%q==x,(row,j))
            small+=1
    d=[0]+[(x-y)%q for x,y in zip(v[1:],v)]
    u=vp(n,p)
    def lin(k):
        return [1,-p**k]
    def quad(k,a):
        return [1,-a*p**k,p**(2*k+1)]
    if s<=2:
        if p<5:
            test(f'p{p} G{s} base',[1],1,lambda i:3*i,False)
            test(f'p{p} G{s} linear',lin(3),2,lambda i:4*i-1,False)
            continue
        g=f'G{s} '
        test(g+'base',[1],1,lambda i:3*(i+u))
        test(g+'linear',lin(3),2,lambda i:4*(i+u)-1)
        test(g+'wrong L2',lin(2),2,lambda i:4*i-1,False)
        op=mul(lin(3),lin(4))
        test(g+'double',op,3,lambda i:5*(i+u)-3-int(p==5))
        test(g+'naive',op,3,lambda i:5*i-3,False)
        for k in range(5,8):
            op=mul(op,lin(k))
            test(g+f'K{k} naive',op,k-1,lambda i:(k+1)*i-(k-1)*(k-2)//2,False)
        if n*p<=160 and abs(m)<=13:
            a,b=reflected(n,s,m)
            A,B=reflected(n*p,s,m)
            require(a%q==v[0] and A%q==v[1] and (B-p*b)%p**(2*(u+1))==0,(row,b,B))
            moment+=1
        continue
    if s==5:
        if p>=7 and p%5 in (2,3):
            test('quintic quartic',[1,0,0,0,p**6],4,lambda i:2*i-2)
            test('quintic sign',[1,0,0,0,-p**6],4,lambda i:2*i-2,False)
        continue
    a=trace(p,s)
    one=quad(1,a)
    two=mul(one,quad(2,a))
    three=mul(two,quad(3,a))
    if p<5:
        if (p,s)==(3,4):
            test('three inert',one,2,lambda i:5*i//2-2,False)
            test('three double',two,4,lambda i:3*i-4,False)
        continue
    if s==6 and p%4==3 and a:
        test('split naive',two,4,lambda i:3*i-4,False)
        test('split pair',mul(one,quad(1,-a)),4,lambda i:2*i-2)
        test('split double pair',mul(mul(two,quad(1,-a)),quad(2,-a)),8,lambda i:3*i-8)
        continue
    g='ordinary ' if a else 'inert '
    test(g+'Q1',one,2,lambda i:2*i-1 if a else 5*i//2-2)
    test(g+'Q21',two,4,lambda i:3*i-4)
    if u:
        test(g+'shift',two,5,lambda i:3*(i+u)-4)
    if m and m%p==0:
        test(g+'m bonus',two,4,lambda i:3*i-3,False)
    test(g+'L2Q21',mul(two,lin(2)),5,lambda i:3*i-4,False)
    test(g+'L3Q21',mul(two,lin(3)),5,lambda i:3*i-4 if a else 7*i//2-7)
    test(g+'Q321',three,6,lambda i:4*i-10,False)
    test(g+'L2Q321',mul(three,lin(2)),7,lambda i:4*i-10,False)
    test(g+'L3Q321',mul(three,lin(3)),7,lambda i:4*i-10)
    if not a:
        test('inert half jump',two,4,lambda i:7*i//2-6,False)

for k in ('G1 naive','G2 naive','inert half jump','inert Q321','ordinary Q321','split naive','three inert','quintic sign'):
    require(drops[k]>0,k)
for s in (3,4):
    require(deep[5,s,1,1,('inert ' if s==3 else 'ordinary ')+'Q21']==[3*i-4 for i in range(4,11)],s)
print('rows',len(lines),'values',sum(r[4]+1 for r in expected),'exact',small,'moment',moment)
print('test | tested | exact equality | drops | first (p,s,m,n,r,v,b,residue mod p^(v+1))')
for k in sorted(counts):
    print(k,counts[k],hits[k],drops[k],witness.get(k,'-'),sep=' | ')
for k in sorted(deep):
    print(k,deep[k])
