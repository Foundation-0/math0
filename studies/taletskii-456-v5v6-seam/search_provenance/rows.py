# new local rows for fives adjacent to sixes. rows: dict (name,power)->int
import sys,importlib.util,itertools
from collections import defaultdict
from itertools import combinations,product
from math import comb
sys.dont_write_bytecode=True
P='../prior_45_seal/verify_mixed_456_exact.py'
_s=importlib.util.spec_from_file_location('prior',P);m=importlib.util.module_from_spec(_s);_s.loader.exec_module(m)
graphs,parts,adjacency,put,edge=m.graphs,m.parts,m.adjacency,m.put,m.edge

def groups(idx,ext):
    """partitions of type-1 vertices into shared matchable witnesses with capacity 1 or 2 (2 only matters for size>=3)"""
    ones=[i for i in idx if ext[i]==1]
    for p in parts(ones):
        big=[k for k,x in enumerate(p) if x.bit_count()>=3]
        for c in product((1,2),repeat=len(big)):
            cap=[1]*len(p)
            for k,v in zip(big,c): cap[k]=v
            g=[0]*len(ext);cp=[1]*len(ext)
            for x,v in zip(p,cap):
                for i in idx:
                    if x>>i&1: g[i]=x;cp[i]=v
            yield g,cp
def samples(a,ext,g,cp,banned):
    n=len(a)
    for mask in range(1<<n):
        if mask&banned: continue
        used=[i for i in range(n) if mask>>i&1]
        if any((mask&g[i]).bit_count()>cp[i] for i in used): continue
        deg=[(b&mask).bit_count()+x for b,x in zip(a,ext)]
        if any(deg[i]>1 for i in used): continue
        power=sum(deg[i]+ext[i] for i in used)//2
        st=[]
        for i,b in enumerate(a):
            if mask>>i&1: s=deg[i]
            elif deg[i]==0: s=2
            elif deg[i]>1: s=4
            elif b&mask: s=3+deg[(b&mask).bit_length()-1]
            else: s=3+int((g[i]&mask).bit_count()>=cp[i]) if g[i] else 4
            st.append(s)
        yield power,st,mask
def freeze(r): return tuple(sorted((n,d,v) for (n,d),v in r.items() if v))
def lab(h):
    out=[]
    for b in h:
        t=b.bit_count();links=sum((v&b).bit_count() for i,v in enumerate(h) if b>>i&1)//2
        out.append("%d%d"%(t,links))
    return out
def ordinary(newonly=True):
    """yield (cat,row). s sixes among 5-n outer neighbours of the root"""
    for n in range(6):
        for h in graphs(n):
            if any(all(h[i]>>j&1 for i,j in combinations(c,2)) for c in combinations(range(n),4)): continue
            a=tuple(b|1<<n for b in h)+((1<<n)-1,)
            ne=sum(x.bit_count() for x in h)//2
            L=lab(h)
            for s in range(6-n):
                low=5-n-s
                cat="Vo%d_%d_%d"%(n,ne,s) if s else ("Uo%d_%d"%(n,ne))
                yst=[(0,) if a[i].bit_count()==5 else (0,1,2) for i in range(n)]
                for ye in product(*yst):
                    # root exterior status
                    rs=[("free",0,0)]
                    if s: rs+=[("six",1,1)]
                    if s: rs+=[("sixblock",2,s)]
                    if low: rs+=[("low",2,s)]
                    for kind,re,o in rs:
                        ext=list(ye)+[re]
                        for g,cp in groups(range(n+1),ext):
                            if not s and max(cp,default=1)==1: continue
                            row=defaultdict(int)
                            for d,st,mask in samples(a,ext,g,cp,0):
                                put(row,cat,d,2)
                                if s:
                                    put(row,"K",d,2*s); put(row,"B",d,-2*o)
                                if st[n]==1:
                                    put(row,"target",d-1,-1)
                                    if kind=="six" : put(row,"G",d-1,2)
                                for i,l in enumerate(L):
                                    if l[0]!="4": edge(row,l,d,st[n],st[i])
                            if low:
                                q=list(ye).count(0)
                                for j in range(n+1):
                                    put(row,"P"+cat+"_%d"%j,0,(low if kind!="low" else -8)*2**min(j,q))
                                    if s and o==0 or (s and kind=="low"):
                                        pass
                            yield cat,freeze(row)
                            for tri in combinations(range(n if n>3 else 0),3):
                                bits=sum(1<<i for i in tri)
                                if not all(h[i]==bits^(1<<i) for i in tri): continue
                                if len({ext[i] for i in tri})>1 or (ext[tri[0]]==1 and any((g[i]&bits)!=bits or cp[i]!=1 for i in tri)): continue
                                mk=row.copy()
                                for (name,d),v in row.items():
                                    if name.startswith("E21"): put(mk,"EM"+name[-1],d,v)
                                    if name==cat: put(mk,"M",d,3*v)
                                yield cat,freeze(mk)
def diamonds():
    core=list(combinations(range(6),2))[1:]
    for count in range(2):           # high exits
        for s in range(1,3-count):
            cat="Vd%d_%d"%(count,s)
            m_=6+count
            edges=core+[(i,6+i) for i in range(count)]
            a=adjacency(m_,edges);cuts=[(i,6+i) for i in range(count)]
            tips=list(range(count,2))
            for hx in product((0,1,2),repeat=count):
                # each remaining tip: six exit states (0 vac,1 matchable,2 blocked occ) or low (0,2)
                for six in combinations(tips,s):
                    for te in product((0,1,2),repeat=len(tips)):
                        if any(te[k]==1 and t not in six for k,t in enumerate(tips)): continue
                        ext=[0]*m_
                        for i in range(count): ext[6+i]=hx[i]
                        for k,t in enumerate(tips): ext[t]=te[k]
                        o=sum(ext[t]>0 for t in six)
                        for g,cp in groups(range(m_),ext):
                            row=defaultdict(int)
                            for d,st,mask in samples(a,ext,g,cp,0):
                                put(row,cat,d,12);put(row,"K",d,2*s);put(row,"B",d,-2*o)
                                c=sum(st[i]==1 for i in range(6))
                                if c: put(row,"target",d-1,-c)
                                k=sum(1 for t in six if mask>>t&1 and ext[t]==1)
                                if k: put(row,"G",d-1,2*k)
                                for u,v in cuts: edge(row,"00",d,st[u],st[v])
                            yield cat,freeze(row)
def fans():
    a=adjacency(6,list(combinations(range(5),2))+[(i,5) for i in range(3)])
    # outer slots: vertex3:1, vertex4:1, x(5):2 ; choose sixes among 4 slots
    slots=[3,4,5,5]
    seen=set()
    for sub in product((0,1),repeat=4):
        s=sum(sub)
        if not s: continue
        cat="Vx_%d"%s
        for st4 in product((0,1,2),repeat=4):   # slot state: 0 vacant,1 matchable occupied six,2 blocked
            if any(q==1 and not z for q,z in zip(st4,sub)): continue
            ext=[0]*6;o=0
            for sl,q,z in zip(slots,st4,sub):
                ext[sl]+=q;o+=(q>0 and z)
            # two matchable sixes at x -> blocked (2). type value capped
            ext=[min(2,e) for e in ext]
            for g,cp in groups(range(6),ext):
                row=defaultdict(int)
                for d,st,mask in samples(a,ext,g,cp,0):
                    put(row,cat,d,12);put(row,"K",d,2*s);put(row,"B",d,-2*o)
                    c=sum(st[i]==1 for i in range(6))
                    if c: put(row,"target",d-1,-c)
                    k=sum(1 for t in (3,4,5) if mask>>t&1 and ext[t]==1)
                    if k: put(row,"G",d-1,2*k)
                f=freeze(row)
                if (cat,f) not in seen:
                    seen.add((cat,f));yield cat,f
def share(h,s,l,f,b,g,b6,state): return "S%d%d_%d%d%d%d%d%s"%(h,s,l,f,b,g,b6,state)
def cliques():
    for h in range(5):
        for s in range(1,6-h):
            k=5-h-s;cat="Vc%d_%d"%(h,s)
            for l in range(k+1):
                for f in range(h+1):
                    for b in range(h+1-f):
                        for g in range(s+1):
                            for b6 in range(s+1-g):
                                a=l+f+g;c=comb(a,2);row=defaultdict(int)
                                put(row,cat,0,10*(1+a));put(row,cat,1,10*(c+b+b6))
                                put(row,"target",0,-2*c-b-b6)
                                put(row,"K",0,2*s*(1+a));put(row,"K",1,2*s*(c+b+b6))
                                put(row,"B",0,-2*(s-g)*(1+a));put(row,"B",1,-2*(s-g)*(c+b+b6))
                                put(row,"G",0,2*b6)
                                for state,mult in zip("fbu",(f,b,h-f-b)):
                                    if mult: put(row,share(h,s,l,f,b,g,b6,state),0,-mult)
                                if k:
                                    put(row,"loss%d"%h,0,2*(654*l+1000*l*(a-1)-852*(k*a-l)))
                                    put(row,"base%d"%h,0,-2*k)
                                    for j in range(h+1):
                                        for j2 in range(s+1):
                                            put(row,"Pl%d%d_%d%d"%(h,s,j,j2),0,(9*l-8*k)*comb(f,j)*comb(g,j2))
                                yield cat,freeze(row)
def ports():
    """oriented high port v-x, x covers t+1 slots, s six ports"""
    for h in range(1,5):
        for s in range(1,6-h):
            for t in range(min(h,3)):
                for l in range(6-h-s):
                    for g in range(s+1):
                        for b6 in range(s+1-g):
                            for f in range(h-t):
                                for b in range(h-t-f):
                                    # exterior singleton of x (e=1) may be a five leading to j high ports, or a six
                                    # with residual 1 leading to j6 six ports
                                    opts=[(0,0,0),(2,0,0)]+[(1,j,0) for j in range(b+1)]+[(1,0,j) for j in range(1,b6+1)]
                                    for e,j,j6 in opts:
                                        row=defaultdict(int)
                                        for d,sv,sx in m.port_values(t,l+g,f,b+b6,e,j+j6):
                                            edge(row,("00","10","21")[t],d,sv,sx)
                                            if h==3 and t==2:
                                                edge(row,"M",d,sv,sx);put(row,"M",d,-2)
                                        put(row,share(h,s,l,f+t+1,b,g,b6,"f"),0,1)
                                        if e!=2:
                                            put(row,share(h,s,l,f,b-j+(1-e)*(t+1),g,b6-j6,"bu"[e]),e,1)
                                        for i in range(6-h-s):
                                            for i2 in range(s+1):
                                                for mm in range(h-t):
                                                    w=comb(l,i)*comb(f,mm)*comb(g,i2)
                                                    if w:
                                                        nm="Pa%d%d%d_%d%d%d"%(h,s,t,i,i2,mm)
                                                        put(row,nm,0,w)
                                                        if e!=2: put(row,nm,e,-w*(1<<(4-t)))
                                        yield "port%d_%d"%(h,s),freeze(row)
def sixes():
    """x-rows: (r total fives upper bound handled later). returns set of (rprime,k,z,num,X,Y)"""
    out=set()
    for k in range(0,7):
        for a in graphs(k):
            pats=[]
            for mask in range(1<<k):
                deg=[(a[j]&mask).bit_count() if mask>>j&1 else 0 for j in range(k)]
                if max(deg,default=0)>2: continue
                pats.append((mask,mask.bit_count(),sum(deg)//2,sum(1<<j for j,d in enumerate(deg) if d),sum(1<<j for j,d in enumerate(deg) if d==2)))
            for col in product(range(3),repeat=k):
                ext=sum(1<<j for j,c in enumerate(col) if c==1);five=sum(1<<j for j,c in enumerate(col) if c==2);lim=ext|five
                z=[0]*7;num=[0]*7;X=[0]*7;Y=[0]*7;pairs=0
                for mask,size,edges,one,two in pats:
                    if two&lim: continue
                    hits=(mask&ext).bit_count()
                    if hits>=2: pairs+=int(size==2 and not edges);continue
                    d=edges+hits;z[d]+=1
                    if size<=2 and not two and not(one&lim):
                        z[d+size]+=1;X[d+size]+=1
                        if size: num[d+size-1]+=size
                        c=(mask&five).bit_count()
                        if c: Y[d+size-1]+=c
                r=col.count(2)
                for p in {0,pairs}:
                    zz=z[:];nn=num[:];xx=X[:]
                    zz[2]+=p;zz[4]+=p;nn[3]+=2*p;xx[4]+=p
                    out.add((r,k,tuple(zz),tuple(nn),tuple(xx),tuple(Y)))
    return out
