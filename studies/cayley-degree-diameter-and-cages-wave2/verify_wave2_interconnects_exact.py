"""Standalone exact checker. No imports from any producer or search program."""
import json
import sys
import subprocess
from fractions import Fraction
from math import ceil
from pathlib import Path
from collections import deque
ROOT=Path(__file__).resolve().parent
FILES=ROOT/'results/interconnects'
WIKI=json.loads((ROOT/'sources/tables.json').read_bytes())
CELLS={'d_2_10':660,'d_3_3':30,'d_3_5':168,'d_3_6':432,'d_3_8':2184,
       'd_3_9':6072,'d_3_10':12600,'d_4_6':1440,'d_4_9':44640,'d_7_3':350,
       'u_5_5':648,'u_9_4':1640,'u_10_4':2485,'u_6_5':1518,'u_12_3':657,'u_9_3':300,'u_13_3':756,'u_10_3':420,'u_11_3':506,'u_14_3':1053}

class Rejected(ValueError):pass

def need(ok,message):
    if not ok:raise Rejected(message)

def same(x,y,reason):
    need(type(x)==type(y) and x==y,reason)

def comparator(kind,d,D):
    t=WIKI[kind]
    same(t['code'],'200','HTTP status')
    grid=t['tables'][0]
    row=next(r for r in grid[1:] if int(r[0])==d)
    return int(row[grid[0].index(str(D))].replace(' ',''))

def structure(A,n,d,und):
    same(len(A),n,'order')
    indegree=[0]*n
    for i,a in enumerate(A):
        same(len(a),d,'degree')
        need(all(type(z)==int and 0<=z<n for z in a),'vertex label')
        need(i not in a,'loop')
        same(len(set(a)),d,'parallel arc')
        for j in a:
            indegree[j]+=1
            if und:need(i in A[j],'asymmetry')
    need(all(v==d for v in indegree),'indegree')

def action(A,P,regular):
    n=len(A)
    ids=list(range(n))
    for p in P:
        need(all(type(x)==int for x in p) and sorted(p)==ids,'bijection')
        for i,edges in enumerate(A):
            z=[p[j] for j in edges]
            need(set(z)==set(A[p[i]]),'nonautomorphism')
            if regular:need(z==A[p[i]],'changed generator labels')
    orbit=[0]
    parent={0:None}
    for x in orbit:
        for k,p in enumerate(P):
            y=p[x]
            if y not in parent:
                parent[y]=(x,k)
                orbit.append(y)
    same(len(orbit),n,'intransitive')
    if regular:need([p[0] for p in P]==A[0],'translations')
    return parent

def generators(g):
    n=g['n']
    A=g['adj']
    if n in (30,350,1518):
        source=ROOT/'cosets'/('und1518.json' if n==1518 else 'line'+str(n)+'.json')
        for field,val in json.loads(source.read_bytes()).items():same(g[field],val,'coset certificate')
        need('S' not in g,'Cayley flag')
        return
    S=list(map(tuple,g['S']))
    same(len(S),g['d'],'generator count')
    need(all(type(k)==int for t in S for k in t),'generator entry')
    if n in (300,432,648,1440,12600):
        length={300:10,432:9,648:31,1440:8,12600:12}[n]
        identity=tuple(range(length))
        for s in S:
            need(sorted(s)==list(identity),'permutation')
            if n==648:continue
            if n==432:
                def add(x,y):return (x+y)%3+3*((x//3+y//3)%3)
                for i in identity:
                    for j in identity:need(add(s[i],s[j])==add(s[add(i,j)],s[0]),'affine')
            else:
                k={1440:6,300:5,12600:7}[n]
                need(set(s[:k])==set(range(k)),'blocks')
                need(all((s[i]-i)%(length-k)==(s[k]-k)%(length-k) for i in range(k,length)),'cyclic')
                if k!=6:need(sum(s[i]>s[j] for j in range(k) for i in range(j))%2==0,'parity')
        def times(x,y):return tuple(y[z] for z in x)
    elif n in (420,506,657,756,1053,1640,2485):
        identity=(0,0)
        if n in (1053,1640,2485):
            b,m,r={1053:(9,117,16),1640:(40,41,22),2485:(35,71,2)}[n]
            same(pow(r,b,m),1,'right action')
            def times(x,y):return ((x[0]+y[0])%b,(y[1]+pow(r,y[0],m)*x[1])%m)
        else:
            b,m,r={420:(6,70,9),506:(22,23,5),657:(9,73,8),756:(6,126,65)}[n]
            same(pow(r,b,m),1,'action')
            def times(x,y):return ((x[0]+y[0])%b,(x[1]+pow(r,x[0],m)*y[1])%m)
    else:
        q,m={168:(7,1),660:(11,1),2184:(13,1),6072:(23,1),44640:(31,3)}[n]
        identity=(1,0,0,1,0)
        for a,b,c,d,z in S:
            det=(a*d-b*c)%q
            need(det and (q==13 or pow(det,(q-1)//2,q)==1),'determinant class')
        def times(x,y):
            w=[(x[i]*y[j]+x[i+1]*y[2+j])%q for i in (0,2) for j in (0,1)]
            scale=pow(next(v for v in w if v),q-2,q)
            return tuple((scale*a)%q for a in w)+((x[4]+y[4])%m,)
    # Propagate coordinates along the supplied arcs, checking every word relation.
    label=[None]*n
    label[0]=identity
    q0=deque([0])
    while q0:
        u=q0.popleft()
        for j,v in enumerate(A[u]):
            z=times(label[u],S[j])
            if label[v] is None:
                label[v]=z
                q0.append(v)
            else:need(label[v]==z,'generator relation')
    need(None not in label and len(set(label))==n,'faithful coordinates')
    need([label[i] for i in A[0]]==S,'generator form')
    for s,p in zip(S,g['aut']):
        need(all(times(s,x)==label[p[i]] for i,x in enumerate(label)),'translation coordinates')

def distances(g):
    A=g['adj']
    n=len(A)
    words=[None]*n
    words[0]=()
    q=deque([0])
    while q:
        x=q.popleft()
        for port,y in enumerate(A[x]):
            if words[y] is None:
                words[y]=words[x]+(port,)
                q.append(y)
    need(None not in words,'unreachable')
    depth=list(map(len,words))
    same(max(depth),g['D'],'diameter')
    same([depth.count(i) for i in range(g['D']+1)],g['layers'],'layers')
    same(str(Fraction(sum(depth),n-1)),g['mean'],'mean')
    if not g['undirected']:
        girth=1+min(depth[i] for i,row in enumerate(A) if 0 in row)
    else:
        # Shortest cycle through zero by deleting zero and joining its neighbors.
        girth=n+1
        for u in A[0]:
            queue=deque([u])
            dist={u:0}
            while queue:
                v=queue.popleft()
                if v!=u and v in A[0]:
                    girth=min(girth,dist[v]+2)
                    break
                for w in A[v]:
                    if w and w not in dist:
                        dist[w]=dist[v]+1
                        queue.append(w)
        need(girth<=n,'acyclic')
    same(girth,g['g'],'girth')
    return words

def all_pairs(g):
    # In row v, bit u means that u is in the forward ball about v.
    A=g['adj']
    n=len(A)
    balls=[1<<u for u in range(n)]
    total=1
    for size in g['layers'][1:]:
        total+=size
        new=[]
        for v,row in enumerate(A):
            B=balls[v]
            for t in row:B|=balls[t]
            same(B.bit_count(),total,'all-pairs BFS')
            new.append(B)
        balls=new
    same(total,n,'coverage')

def routes(g,words,parents):
    A,P=g['adj'],g['aut']
    n,d=len(A),len(A[0])
    root={}
    counts=[0]*d
    for target,w in enumerate(words):
        x=0
        for i in w:
            y=A[x][i]
            root[x,y]=root.get((x,y),0)+1
            counts[i]+=1
            x=y
        same(x,target,'route endpoint')
    if 'S' in g:
        # Each generator is preserved by the checked transitive action.
        # Each position in one rooted word visits every tail exactly once.
        totals=[n*z for z in counts]
        low,high=min(counts),max(counts)
    else:
        load={(u,v):0 for u,row in enumerate(A) for v in row}
        for x in range(n):
            z=x
            chain=[]
            while z:
                z,k=parents[z]
                chain.append(P[k])
            image=list(range(n))
            for h in reversed(chain):image=list(map(h.__getitem__,image))
            same(image[0],x,'source transport')
            for (a,b),w in root.items():load[image[a],image[b]]+=w
        totals=[sum(load[j,row[i]] for j,row in enumerate(A)) for i in range(d)]
        low,high=min(load.values()),max(load.values())
    need(all(type(x)==int for x in g['port_totals']),'integral load')
    same(g['port_totals'],totals,'port load')
    same(g['arc_min'],low,'min load')
    same(g['arc_max'],high,'max load')
    same(sum(totals),n*sum(map(len,words)),'route sum')

def spectrum(g):
    # Verify an annihilating polynomial and minimality using a modular gcd.
    A=g['adj']
    cert=g['sturm']
    poly=cert['polynomial']
    need(poly[0]==1 and all(type(v)==int for v in poly),'monic')
    col=[0]*len(A)
    numerator=[]
    for coeff in poly:
        col=[sum(map(col.__getitem__,row)) for row in A]
        col[0]+=coeff
        numerator.append(col[0])
    need(not any(col),'annihilation')
    def coprime(p):
        f=[v%p for v in poly]
        h=[v%p for v in numerator[:-1]]
        while len(h)>1:
            while len(f)>=len(h):
                k=f[0]*pow(h[0],-1,p)%p
                f[:len(h)]=[(a-k*b)%p for a,b in zip(f,h)]
                while f and f[0]==0:f.pop(0)
            f,h=h,f
        return len(h)==1
    need(any(coprime(p) for p in (1000000007,1000000009,998244353)),'minimality')
    # For real symmetric adjacency the minimal polynomial has distinct real roots.
    # Derivatives form a Sturm sequence by strict interlacing. Evaluate by Horner.
    def variations(t):
        a=poly
        old=0
        changes=0
        while a:
            val=0
            for j,c in enumerate(a):val=t*val+(c<<(10*j))
            if val:
                changes+=int(val*old<0)
                old=val
            a=[(len(a)-1-j)*c for j,c in enumerate(a[:-1])]
        return changes
    for field,k in [('second',2),('bottom',len(poly)-1)]:
        a,b=cert[field]
        need(type(a)==int and type(b)==int and b-a==1,'isolation')
        same(variations(a),k,'Sturm left')
        same(variations(b),k-1,'Sturm right')
    return g['d']-Fraction(cert['second'][1],1024)

def bounds(g,gap):
    n=g['n']
    a=n//2
    b=n-a
    expansion=Fraction(b,g['arc_max'])
    if gap is not None:expansion=max(expansion,b*gap/n)
    bound=ceil(a*expansion)
    # Independent incidence calculation in cosets/linecuts.py is required by the runner.
    bound=max(bound,{30:11,350:280}.get(n,0))
    same(g['expansion_lower'],str(expansion),'expansion')
    same(g['bisection_lower'],bound,'cut')

def mutations(g,parent,words,gap):
    def reject(check,reason,*args):
        try:check(*args)
        except Rejected as exc:
            same(str(exc),reason,'wrong rejection')
            return 1
        raise RuntimeError('accepted '+reason)
    A,P=g['adj'],g['aut']
    n,d,u=g['n'],g['d'],g['undirected']
    count=0
    for first,msg in [(A[0][:-1],'degree'),([0]+A[0][1:],'loop'),
                      ([A[0][1]]+A[0][1:],'parallel arc')]:
        count+=reject(structure,msg,[first]+A[1:],n,d,u)
    p=list(range(n))
    count+=reject(action,'bijection',A,[[0]+p[:-1]],False)
    count+=reject(action,'intransitive',A,[p],False)
    i=A[0][0]
    j=next(t for t in range(1,n) if t not in A[0])
    p[i],p[j]=p[j],p[i]
    count+=reject(action,'nonautomorphism',A,[p]+P,False)
    for key,reason,val in [('D','diameter',g['D']+1),('g','girth',g['g']+1),('mean','mean','1/3')]:
        count+=reject(distances,reason,{**g,key:val})
    count+=reject(routes,'port load',{**g,'port_totals':[0]*d},words,parent)
    count+=reject(bounds,'cut',{**g,'bisection_lower':g['bisection_lower']+1},gap)
    if u:
        cert=g['sturm']
        p=cert['polynomial'].copy()
        p[-1]+=1
        count+=reject(spectrum,'annihilation',{**g,'sturm':{**cert,'polynomial':p}})
    return count

def verify(key,g,red=False):
    tag,ds,Ds=key.split('_')
    n=CELLS[key]
    d,D=int(ds),int(Ds)
    u=tag=='u'
    for k,v in dict(n=n,d=d,D=D,undirected=u).items():same(g[k],v,k)
    schema={'construction','adj','aut','n','d','D','g','undirected','layers','mean','port_totals',
            'arc_min','arc_max','expansion_lower','bisection_lower'}
    if u:schema.add('sturm')
    if n not in (30,350,1518):schema.add('S')
    same(set(g),schema,'schema')
    need(all(type(a)==int for a in g['layers']),'layer count type')
    if u:same(set(g['sturm']),{'polynomial','second','bottom'},'Sturm schema')
    A=g['adj']
    structure(A,n,d,u)
    parent=action(A,g['aut'],'S' in g)
    words=distances(g)
    generators(g)
    all_pairs(g)
    routes(g,words,parent)
    gap=spectrum(g) if u else None
    bounds(g,gap)
    cats=['General_Graphs']+(['Cayley_Graphs'] if 'S' in g else []) if u else ['Vertex_Symmetric_Digraphs']
    wins=[(k,comparator(k,d,D)) for k in cats if n>comparator(k,d,D)]
    need(wins and n>{(3,4):72,(4,3):72,(3,6):360}.get((d,D),0),'no improvement')
    count=mutations(g,parent,words,gap) if red else 0
    print(key,n,'girth',g['g'],'mean',g['mean'],'cut',g['bisection_lower'],
          'baseline',','.join(f'{k}={v}' for k,v in wins),'rejections',count,flush=True)
    return count

def read_exact(path):
    def unique(items):
        d=dict(items)
        need(len(d)==len(items),'duplicate key')
        return d
    def invalid(x):raise Rejected('noninteger '+x)
    return json.loads(path.read_bytes(),object_pairs_hook=unique,parse_constant=invalid,parse_float=invalid)

def main():
    same(sorted(p.stem for p in FILES.glob('*.json')),sorted(CELLS),'inventory')
    count=0
    for name in sorted(CELLS):
        count+=verify(name,read_exact(FILES/(name+'.json')),True)
    same(count,230,'interconnect mutation inventory')
    print('Interconnects',len(CELLS),'mutations rejected',count,flush=True)
    flags=['-I','-B']
    if sys.flags.optimize:flags+=['-'+'O'*sys.flags.optimize]
    for w in sys.warnoptions:flags+=['-W',w]
    for part in ['cosets/noncayley.py','cosets/linecuts.py','cages/verify.py','cages/check_rows.py']:
        out=subprocess.check_output([sys.executable,*flags,part],cwd=ROOT).decode()
        if part.endswith('linecuts.py'):
            need(out.startswith('30 (11, [') and '350 (280, None)' in out,'line bounds')
        if part=='cages/verify.py':
            need('14/14 mutations' in out,'cage mutation inventory')
        print(out.strip(),flush=True)
    print('Total distinct mutation checks rejected 244/244')

if __name__=='__main__':main()
