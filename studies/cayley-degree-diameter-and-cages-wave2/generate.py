"""Build explicit interconnects and exact metric receipts. Offline."""
from collections import Counter
from math import gcd, lcm, ceil
from fractions import Fraction as F
from pathlib import Path
import json, runpy

def cayley(group,one,S,op):
    elements=[one]
    ids={one:0}
    adj=[]
    for a in elements:
        row=[]
        for x in S:
            b=op(a,x)
            if b not in ids:
                ids[b]=len(elements)
                elements.append(b)
            row.append(ids[b])
        adj.append(row)
    return dict(construction=group,S=S,adj=adj,aut=[[ids[op(x,y)] for y in elements] for x in S])

def project(q,entries,m=1):
    def op(x,y):
        a,b,c,d,i=x
        u,v,w,z,j=y
        t=[(a*u+b*w)%q,(a*v+b*z)%q,(c*u+d*w)%q,(c*v+d*z)%q]
        k=pow(next(x for x in t if x),-1,q)
        return tuple(x*k%q for x in t)+((i+j)%m,)
    S=[tuple(k//q**j%q for j in (3,2,1,0))+(i,) for k,i in entries]
    name=('PGL' if q==13 else 'PSL')+f'(2,{q})'+(f' x C{m}' if m>1 else '')
    return cayley(name,(1,0,0,1,0),S,op)

def compose(x,y):
    return tuple(y[t] for t in x)

def regular(name,idx):
    meta=runpy.run_path('search/families.py')
    _,size,h=next(z for z in meta['extra' if name=='A7xC5' else 'amalgam']() if z[0]==name)
    id0=tuple(range(len(h[0])))
    L=[id0]
    visited=set(L)
    for x in L:
        for a in h:
            y=compose(a,x)
            if y not in visited:
                L.append(y)
                visited.add(y)
    if len(L)!=size:raise ValueError(name)
    return cayley({'Transvection2_3':'AGL(2,3)','S6xC2':'S6 x C2','A7xC5':'A7 x C5'}[name],id0,[L[j] for j in idx],compose)
def rajiv():
    g=[(7,102),(8,29),(4,14),(1,33),(8,35),(5,95),(2,73)]
    S=g+[((-i)%9,-j*pow(16,-i,117)%117) for i,j in g]
    def op(x,y):return ((x[0]+y[0])%9,(x[1]*16**y[0]+y[1])%117)
    return cayley('Rajiv, C117 : C9, right action 16',(0,0),S,op)

def published():
    pcgs=[tuple(json.loads(line)) for line in Path('search/conder.txt').read_text().splitlines()]
    yield cayley('Conder, SmallGroup(648,279)',tuple(range(len(pcgs[0]))),pcgs,compose)
    for author,m,b,r,half in [
          ('Comellas',41,40,22,[(23,14),(25,18),(27,35),(2,23),(20,3)]),
          ('Yugeswardeenoo',71,35,2,[(18,57),(12,66),(29,12),(33,22),(14,27)])]:
        S=list(dict.fromkeys(half+[((-u)%b,-v*pow(r,-u,m)%m) for u,v in half]))
        def op(x,y):return ((x[0]+y[0])%b,(x[1]*pow(r,y[0],m)+y[1])%m)
        yield cayley(f'{author}, C{m} : C{b}, right action {r}',(0,0),S,op)

def records():
    for graph in published():
        yield True,graph
    for k in [30,350,1518]:
        yield k==1518,json.loads(Path('cosets',('und' if k==1518 else 'line')+str(k)+'.json').read_text())
    for q,k in [(7,[71,86,560]),(11,[145,1672]),(13,[183,331,2269]),(23,[645,12192,13770])]:
        yield False,project(q,[(x,0) for x in k])
    yield False,regular('Transvection2_3',[2,140,10])
    yield False,regular('S6xC2',[87,336,647,325])
    yield False,regular('A7xC5',[4392,8336,568])
    yield False,project(31,[(49636,0),(37352,1),(31297,0),(29854,2)],3)
    yield True,rajiv()
    lift=runpy.run_path('lifts/construct.py')['lift']
    for d in [10,11,12,13]:
        yield True,lift(cayley,d)
    a5=[tuple(json.loads(line)) for line in Path('search/sg300.txt').read_text().splitlines()[1:]]
    yield True,cayley('A5 x C5',tuple(range(10)),a5,compose)

def recurrence(seq,p):
    # Berlekamp-Massey on closed walk counts, descending monic coefficients.
    c,b=[1],[1]
    k,delay,last=0,1,1
    for i,v in enumerate(seq):
        diff=(v+sum(c[j]*seq[i-j] for j in range(1,k+1)))%p
        if diff:
            old=c.copy()
            if len(c)<len(b)+delay:c.extend([0]*(len(b)+delay-len(c)))
            alpha=diff*pow(last,-1,p)%p
            for j,a in enumerate(b):c[j+delay]=(c[j+delay]-alpha*a)%p
            if 2*k<=i:
                k,b,last,delay=i+1-k,old,diff,0
        delay+=1
    return [v if v<=p//2 else v-p for v in c]

def sturm(adj):
    n=len(adj)
    v=[1]+[0]*(n-1)
    def apply(z):return [sum(z[i] for i in row) for row in adj]
    moments=[]
    for j in range(2*min(n,450)+1):
        moments.append(v[0])
        v=apply(v)
    for power in [521,1279,2203]:
        poly=recurrence(moments,2**power-1)
        v=[0]*n
        for a in poly:
            v=apply(v)
            v[0]+=a
        if not any(v):break
    else:raise ValueError('annihilator')
    # Strictly real, simple roots. Successive derivatives form a Sturm chain.
    def count(k):
        r=[1]
        for a in poly[1:]:
            r=[k*r[0]+(a << (10*len(r)))]+[r[j-1]+k*r[j] for j in range(1,len(r))]+[1]
        signs=[v>0 for v in r if v]
        return sum(x!=y for x,y in zip(signs,signs[1:]))
    def bracket(j):
        a,b=-len(adj[0])*1024-1,len(adj[0])*1024+1
        while b-a>1:
            m=(a+b)//2
            if count(m)>=j:a=m
            else:b=m
        return [a,b]
    return dict(polynomial=poly,second=bracket(2),bottom=bracket(len(poly)-1))

def routing(A,P,tree,loads,regular):
    n=len(A)
    d=len(A[0])
    if regular:
        return [n*x for x in loads],min(loads),max(loads)
    totals=[Counter() for _ in A]
    images={0:list(range(n))}
    seq=[0]
    for i in seq:
        p=images[i]
        for y,(x,t) in tree.items():
            totals[p[x]][p[y]]+=t
        for gen in P:
            j=gen[i]
            if j not in images:
                images[j]=[gen[k] for k in p]
                seq.append(j)
        images[i]=None
    M=[[h[j] for j in a] for h,a in zip(totals,A)]
    return list(map(sum,zip(*M))),min(map(min,M)),max(map(max,M))
def metrics(und,G):
    A=G['adj']
    n,d=len(A),len(A[0])
    order=[0]
    depth={0:0}
    par={}
    girth=n+1
    for u in order:
        for i,v in enumerate(A[u]):
            if v not in depth:
                order.append(v)
                par[v]=(u,i)
                depth[v]=depth[u]+1
            elif und:
                if u!=0 and par[u][0]!=v:
                    girth=min(girth,1+depth[u]+depth[v])
            elif v==0:girth=min(girth,1+depth[u])
    if len(order)!=n:raise ValueError('disconnected')
    sizes=[1]*n
    tree={}
    counts=[0]*d
    for u in order[:0:-1]:
        p,i=par[u]
        sizes[p]+=sizes[u]
        counts[i]+=sizes[u]
        tree[u]=(p,sizes[u])
    ports,minimum,maximum=routing(A,G['aut'],tree,counts,'S' in G)
    exp=F(n-n//2,maximum)
    cut=ceil(F((n//2)*(n-n//2),maximum))
    if und:
        st=G['sturm']=sturm(A)
        gap=d-F(st['second'][1],1024)
        exp=max(exp,gap*F(n-n//2,n))
        cut=max(cut,ceil(gap*F((n//2)*(n-n//2),n)))
    if n in (30,350):cut=max(cut,11 if n==30 else 280)
    D=max(depth.values())
    hist=Counter(depth.values())
    G.update(n=n,d=d,D=D,g=girth,undirected=und,layers=[hist[j] for j in range(D+1)],
             mean=str(F(sum(depth.values()),n-1)),port_totals=ports,arc_min=minimum,arc_max=maximum,
             expansion_lower=str(exp),bisection_lower=cut)
    return ('u' if und else 'd')+f'_{d}_{D}'

if __name__=='__main__':
    dest=Path('results/interconnects')
    dest.mkdir(exist_ok=True)
    for und,g in records():
        key=metrics(und,g)
        print(key,g['n'],g['mean'],g['g'],g['port_totals'],g['bisection_lower'],flush=True)
        (dest/(key+'.json')).write_text(json.dumps(g,separators=(',',':'))+'\n')
