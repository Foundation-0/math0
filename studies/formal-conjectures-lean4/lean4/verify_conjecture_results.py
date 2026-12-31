"""Standalone certificate reader by recomputation. No project imports or inputs."""
from math import comb, gcd
from collections import Counter
from itertools import product
import json

def require(test, *case):
    if not test:
        raise ArithmeticError(case)

def least(word):
    # KMP, using divisibility by the known period of the repeated word.
    links=[0]*len(word)
    for j in range(1,len(word)):
        i=links[j-1]
        while i and word[j]!=word[i]:
            i=links[i-1]
        links[j]=i+(word[j]==word[i])
    d=len(word)-links[-1]
    return d if len(word)%d==0 else len(word)

def periods():
    counts=Counter()
    for n in range(1,513):
        for c in range(n):
            l=n//gcd(n,c)
            # Paired shear updates preserve both coordinates.
            x,y=0,1%n
            w=[]
            for i in range(l):
                w.extend((x,y))
                x=(x+c*(2*i+1)*y)%n
                y=(y+c*(2*i+2)*x)%n
            require((x,y)==(0,1%n),'closure',n,c)
            require(w[1:l]==w[:l:-1],'reflection',n,c)
            if n<=48:
                # Independent continuant expansion by number of dominoes.
                for i,z in enumerate(w[1:]):
                    b=sum(comb(i-k,k)*prod_range(k+1,i-k)*c**(i-2*k)
                          for k in range(i//2+1))
                    require(z==b%n,'continuant',n,c,i)
            a,e=least(w),least(w[::2])
            if l%2:
                short=w[l]==0 and w[(l+1)%(2*l)]==1%n
            else:
                short=l%(8 if c%2 else 4)==0
            require(a==(l if short else 2*l),'period',c,n,a)
            require(e==(l//2 if short and l%2==0 else l),'decimation',c,n,e)
            if n<=64:
                for v,d in ((w,a),(w[::2],e)):
                    for t in range(1,len(v)+1):
                        require((v[t:]+v[:t]==v)==(t%d==0),'rotation',n,c,t)
                        counts['rotations']+=1
            counts['slope_modulus']+=1
            counts['terms']+=len(w)
            counts['short_full']+=short
            counts['short_even']+=e<l
    # Exhaust periodic coefficient states for parity and reflection defect.
    for c in range(4):
        b=[0,1]
        for i in range(1,9):
            b.append((c*i*b[i]+b[i-1])%4)
        require(b[8:]==[0,1] and b[::2]==[0,c,2*c%4,c,0],'mod4',c,b)
        if c%2:
            for bit in (0,1):
                d=[0,bit]
                for j in range(1,9):
                    d.append((j*d[j]+d[j-1]+b[-j%8])%2)
                require(d[8:]==d[:2] and d[7-4*bit]==0,'defect',bit,d)
    print(json.dumps(counts,sort_keys=True),flush=True)

def prod_range(x,y):
    t=1
    for k in range(x,y+1):
        t*=k
    return t

def moment_check(q):
    n=2**q-1
    h=3*q-2
    end=q+4
    mod=1<<(h+end.bit_length()+4)
    # At step k the numerator 2^q-k and denominator k lose the same 2-part.
    # Walk only the first half. Accumulate powers, then change polynomial basis.
    sums=[0]*(end+1)
    a=1
    for k in range(1<<(q-1)):
        if k:
            odd=k//(k&-k)
            a=(a*((1<<q)-k)//(k&-k)*pow(odd,-1,mod))%mod
        require(a%2==1,'parity',q,k)
        if q<=10:
            require(a==comb(n,k)%mod,'row',q,k)
        sq=a*a%mod
        b=2*a
        for j in range(end+1):
            sums[j]+=b
            b=b*sq%mod
    require(sums[0]%mod==pow(2,n,mod),'binomial theorem',q)
    coeff=[]
    for j in range(end+1):
        coeff.append(sums[0]%mod)
        sums=[(v-u)%mod for u,v in zip(sums,sums[1:])]
    require(coeff[1]%(2<<h)==1<<h,'leading',q)
    for j in range(2,end+1):
        require(coeff[j]%(1<<(h+j.bit_length()))==0,'isometry',q,j)
        if j>=3:
            require(coeff[j]%(1<<(h+2+j.bit_length()))==0,'tie tail',q,j)
    require(3*(end+1)+1>=h+2+(end+1).bit_length(),'tail',q)
    tie=n-h+1
    require(tie>=4 and (coeff[1]-coeff[2]//2)%(8<<h)==3<<h,'tie',q)
    if q<=10:
        # Rebuild full rows via Pascal and test at the discontinuity.
        row=[1]
        for _ in range(n):
            row=[a+b for a,b in zip([0]+row,row+[0])]
        for m in (1,tie-1,tie,tie+1):
            v=n+2 if m==tie else min(n,m+h-1)
            require(sum(pow(b,(1<<m)+1,2<<v) for b in row)%(2<<v)==1<<v,'boundary',q,m)
    print(json.dumps(dict(q=q,h=h,tie=tie,through=end,
        leading_mod8=coeff[1]>>h&7,second_mod16=coeff[2]>>h&15,
        half_row=1<<(q-1)),sort_keys=True),flush=True)

def odd():
    cases=0
    for p in range(3,44,2):
        if any(p%d==0 for d in range(2,p)):
            continue
        q=1
        while p**q<=1100:
            P=p**q
            row=[comb(P-1,k) for k in range(P)]
            for r in sorted(set(range(1,26,2))|{p,p**2,p**3,p**7}):
                step=P*r
                mod=p*step
                residue=sum(pow(a,r+1,mod) for a in row)%mod
                require((residue+step)% (p**(q+1)*p_part(r,p))==0,'odd',p,q,r)
                cases+=1
            q+=1
    print('odd_prime_cases',cases)

def p_part(a,p):
    u=1
    while a%(p*u)==0:
        u*=p
    return u

# Primal test sets and dual disjoint-obstruction certificates, in that order.
CERTS={
 5:(923,
 [10,11,19,20,21,25,32,33,34,38,43,46,60,65,68,75,81,84,96,109,134,150,154,158,
  227,234,243,252,273,285,286,319,361,399,414,439,490,571,839,923],
 [(3,27),(3,42),(3,21),(3,43),(3,47),(3,53),(4,42),(4,17),(4,19),(3,46),
  (4,29),(4,30),(4,32),(5,13),(3,39),(3,49),(8,17),(9,12),(9,10),(3,38),
  (3,62),(5,18),(7,8),(6,19),(5,16),(5,15),(10,19),(7,18),(3,63),(10,15),
  (5,21),(8,11),(10,12),(9,9),(3,54),(3,58),(5,14),(3,36),(3,48),(10,11)]),
 7:(1722,
 [10,11,12,21,30,42,45,50,51,58,61,66,73,78,108,129,152,156,195,211,220,274,367,923,1722],
 [(3,63),(3,48),(3,32),(3,50),(5,5),(5,7),(3,41),(3,47),(5,12),(5,10),
  (4,29),(4,16),(3,46),(6,11),(3,28),(4,41),(4,25),(4,22),(4,15),(6,13),
  (10,14),(9,11),(7,8),(7,17),(4,18)])}

def candidates(m):
    def rows(j,*parts):
        return {(j,k) for part in parts for k in part}
    if m==5:
        return (rows(3,range(3,21),[22,24,25,28,29,30,32,37,57]) |
                rows(4,range(4,14),[15,16,18],range(20,26),[27,28,31,33,34]) |
                rows(5,range(6,13),[20]) | rows(6,range(7,11)) |
                {(7,9),(7,11),(8,10),(9,11)})
    return (rows(3,range(3,20),range(21,25),[26,27,29,30,34,35,36,37,38,40,43]) |
            rows(4,range(4,12),[13,14,17,19,20,23,26,38]) |
            {(5,6),(5,9),(6,7),(8,9)})

def screen():
    for m,(B,tests,dual) in CERTS.items():
        def P(j,x):
            return x+(j-2)*x*(x-1)//2
        G={P(m,z) for z in range(-B,B+1) if P(m,z)<=B}
        require(10 in tests and all(10-i not in G for i in range(3)),'tail',m)
        require(len(set(tests))==len(tests)==len(dual) and min(tests)>=0 and max(tests)==B,'size')
        def vals(j):
            i=0
            while P(j,i)<=B:
                yield P(j,i)
                i+=1
        count=0
        yes=set()
        for j in range(3,11):
            base={g+x for g in G for x in vals(j) if g+x<=B}
            for k in range(j,B+2):
                count+=1
                ys=tuple(vals(k))
                if all(any(t-y in base for y in ys) for t in tests):
                    require(all(any(t-y in base for y in ys) for t in range(B+1)),'false pass',m,j,k)
                    yes.add((j,k))
        require(yes==candidates(m),'list',m,yes^candidates(m))
        blocked=set()
        for j,k in dual:
            require(3<=j<=k,'ordering')
            gaps=set(range(B+1))
            gaps.difference_update(g+x+y for x in vals(j) for y in vals(k) for g in G)
            require(gaps and gaps.isdisjoint(blocked),'dual',m,j,k)
            require(len(gaps.intersection(tests))==1,'incidence')
            if (j,k)==(3,39 if m==5 else 46):
                require(gaps=={B},'endpoint')
            blocked.update(gaps)
        print('polygonal',m,'prefix',B,'checked_pairs',count,'survivors',len(yes),
              'optimum',len(dual),'disjoint_gaps',len(blocked),flush=True)

if __name__=='__main__':
    screen()
    for q in range(5,21):
        moment_check(q)
    odd()
    periods()
