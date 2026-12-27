"""Exhaust finite relational semantics, with negated coordinates after construction."""
import json
from itertools import product
from collections import Counter

def check(ok,*where):
    if not ok:
        raise ValueError(where)

def build(n):
    # In ordinary coordinates compute right arguments 1,...,n (n denotes zero).
    a=[list(range(n))]+[None]*(n-1)
    for x in reversed(range(1,n)):
        y=(x+1)%n
        row=[0,y]
        for _ in range(2,n+1):
            y=a[y][(x+1)%n]
            row.append(y)
        check(row.pop()==0,'endpoint',x)
        a[x]=row
    return [[(-a[-p][-q])%n for q in range(n)] for p in range(n)]

def word(w):
    # Read from the right. The set bits of weight-1 prescribe all block lengths.
    if not w:
        return True
    left=w.bit_count()-1
    while left:
        size=1<<(left.bit_length()-1)
        gap=(w&-w).bit_length()-1
        if gap%size or ((w>>gap)+1)%(1<<size):
            return False
        w>>=gap+size
        left-=size
    return w.bit_count()==1

def cover(i,j):
    # Most significant blocks first. Zeros denote the second color.
    blocks=[(1,1)]*bool(i)+[(1,0)]*bool(j)
    blocks+=sorted((1<<s,b) for k,b in [(i,1),(j,0)] if k
                   for s in range(k.bit_length()) if (k-1)>>s&1)
    w=0
    for length,b in blocks:
        w=(w<<length)+b*((1<<length)-1)
    return w

def run(m,tables,prev):
    n=1<<m
    h=n//2
    A=range(n)
    T=build(n)
    tables[m]=T
    # Decode composition by the generator column. Check the universal equations below.
    C=[[(row[q-1]+1)%n for q in A] for row in T]
    per=[len(set(row)) for row in T]
    hist=Counter()
    for p,row in enumerate(T):
        d=per[p]
        check(n%d==0 and row==row[:d]*(n//d) and row[:d]==sorted(set(row))
              and row[0]==0 and row[-1]==(p-1)%n,'period',m,p)
        check(all(r&~(p-1)==0 for r in row),'containment',p)
        if p.bit_count()==2:
            check(d==2*(p&-p),'two bits',p)
        if prev:
            old,oc,op=prev
            check(all((row[q]%h,C[p][q]%h)==(old[p%h][q%h],oc[p%h][q%h])
                      for q in A),'projection',m,p)
            if p<h and p:
                check(row==old[p]*2,'stable',p)
            if p>=h:
                a=p-h
                l=op[a]
                lifts=[y//h for y in row[:d]]
                check(lifts==sorted(lifts) and d in (l,2*l)
                      and (d==l or lifts==[0]*l+[1]*l),'lift',p)
                hist['double' if d>l else 'same@'+str(lifts.count(0))]+=1
    # Row-vector equality checks all n choices of the third variable, including repeats.
    for p,row in enumerate(T):
        fetch=row.__getitem__
        for q,r in enumerate(T):
            lhs=list(map(fetch,r))
            check(lhs==T[C[p][q]],'composition',m,p,q)
            check(lhs==list(map(T[row[q]].__getitem__,row)),'LD',m,p,q)
    ids=[p for p in A if T[p]==list(A)]
    E=[p for p in A if C[p][p]==p]
    check(ids==[0] and E==[0]+[1<<i for i in range(m)],'idempotents',m)
    cuts=sorted(E,key=lambda p:sum(C[q][p]==q for q in E))
    check(cuts==E[1:]+ids and all(C[p][q]==cuts[min(i,j)] for i,p in enumerate(cuts)
                                for j,q in enumerate(cuts)),'order',m)
    M=range(m+1)
    N=range(m)
    masks=[sum(1<<i for i in N if T[cuts[i]][s]!=T[cuts[i+1]][s]) for s in A]
    check(masks==list(A) and all(T[cuts[i]][s]==s%(1<<i) for s in A for i in M),'probe',m)
    full=masks.index(n-1)
    ranks={}
    for p,row in enumerate(T):
        w=masks[row[full]]
        image=set(row)
        maximal=all(t in image for t in A if not masks[t]&~w)
        rank=next(i for i in M if C[p][cuts[i]]==p)
        check(per[p]==1<<rank and maximal==word(w)==(rank==w.bit_count()),'rank',p,w)
        if maximal:
            ranks[w]=rank
    witnesses=Counter()
    for a,b in product(A,repeat=2):
        if a in ranks and b in ranks and not a&b and (a|b)+1==1<<((a|b).bit_length()):
            witnesses[ranks[a],ranks[b],(a|b).bit_length()]+=1
    for i,j,k in product(M,repeat=3):
        check(bool(witnesses[i,j,k])==(i+j==k),'cover graph',m,i,j,k)
        if i+j==k:
            a=cover(i,j)
            check(ranks.get(a)==i and ranks.get(((1<<k)-1)^a)==j,'construction',i,j)
    # Test shifts on all pairs even when a counterexample has already appeared.
    shifts=[]
    for c in range(1,m):
        B=tables[m-c]
        bad=sum(T[x<<c][y<<c] != z<<c for x,r in enumerate(B) for y,z in enumerate(r))
        check((bad==0)==(m-c<=2*(c&-c)),'shift',m,c)
        shifts.append(bad)
    H={(c,d) for c in N for d in M if c<d and ((1<<d)-(1<<c)) in ranks}
    check(H=={(c,d) for c in N for d in M if c<d and (not c or d-c<=2*(c&-c))},'intervals')
    nxt={(c,d) for c,d in H if c and d<m and (c,d+1) not in H}
    check(nxt=={(c,c+2*(c&-c)) for c in N if c and c+2*(c&-c)<m},'next')
    # Independent route via valuation orbits and carry sets.
    def closure(i,edges):
        ans=n-1
        for s in masks:
            if s>>i&1 and all(not(s>>x&1) or s>>y&1 for x,y in edges):
                ans &= s
        return {x for x in N if ans>>x&1}
    powers=sorted(set(N)-{0}-{y for x,y in nxt})
    val={u:closure(u,nxt) for u in powers}
    check(val=={u:{x for x in N if (x&-x)==u} for u in N if u.bit_count()==1},'val')
    bits={}
    for u in powers:
        div={0}.union(*(val[v] for v in powers if v>=u))
        for x in N:
            bits[u,x]=max(y for y in div if y<=x) in val[u]
            check(bits[u,x]==bool(u&x),'bit',x,u)
    add=set()
    for x,y,z in product(N,repeat=3):
        for s in masks:
            if s&2:
                continue
            for i,u in enumerate(powers):
                r=bits[u,x]+bits[u,y]+(s>>u&1)
                if (r%2!=bits[u,z] or
                    (r>=2)!=(i+1<len(powers) and bool(s>>powers[i+1]&1))):
                    break
            else:
                add.add((x,y,z))
        check(((x,y,z) in add)==bool(witnesses[x,y,z])==(x+y==z),'carry',x,y,z)
    divides={x:closure(0,[(i,j) for i,v,j in add if v==x]) for x in N}
    check(all((z in divides[x])==(z%x==0 if x else z==0) for x,z in product(N,repeat=2)),'dvd')
    lt={(x,y):min((z for z in divides[y] if z and any((w,x,z) in add
                    for w in divides[y-1])),default=None) for x in N for y in N if 0<x<y}
    for x,y,z in product(N,repeat=3):
        a,b=sorted((x,y))
        if not a:
            ok=z==0
        elif a<b:
            ok=lt[a,b]==z
        elif a==1:
            ok=z==1
        else:
            ok=(lt[a-1,a],a,z) in add
        check(ok==(x*y==z),'multiply',x,y,z)
    print(json.dumps(dict(width=m,LD=n**3,composition=n**3,projection_each=n*n if prev else 0,
          first=per[-1],lifts=hist,masks=n,maximal=len(ranks),cover_pairs=n*n,
          partitions=sum(witnesses.values()),cut_triples=(m+1)**3,arithmetic_each=m**3,
          addition_true=len(add),multiplication_true=sum(x*y<m for x,y in product(N,repeat=2)),
          shift_failures=shifts),sort_keys=True),flush=True)
    return T,C,per

if __name__=='__main__':
    prev=None
    tables={}
    for m in range(1,11):
        prev=run(m,tables,prev)
