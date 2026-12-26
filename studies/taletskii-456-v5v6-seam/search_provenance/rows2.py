# state-dependent 5-6 edge functionals. class suffix by category of the five.
from rows import *
FN=("K","B","A0","A2","B1","B2","C0","C1")
def groups2(idx,ext,rooted):
    """parts with capacity; parts of size>=3 or containing a vertex in rooted get cap 1/2"""
    ones=[i for i in idx if ext[i]==1]
    for p in parts(ones):
        big=[k for k,x in enumerate(p) if x.bit_count()>=3 or any(x>>r&1 for r in rooted)]
        for c in product((1,2),repeat=len(big)):
            cap=[1]*len(p)
            for k,v in zip(big,c): cap[k]=v
            g=[0]*len(ext);cp=[1]*len(ext)
            for x,v in zip(p,cap):
                for i in idx:
                    if x>>i&1: g[i]=x;cp[i]=v
            yield g,cp
def fun(row,cl,d,st,mask,v,nsix,six1,occ,g,cp):
    """v receives; nsix six neighbours, six1: v's unique occupied outer nbr is a matchable six; occ occupied sixes"""
    put(row,"K"+cl,d,2*nsix)
    if occ: put(row,"B"+cl,d,-2*occ)
    if occ==0:
        if st[v]==0: put(row,"A0"+cl,d,2*nsix)
        if st[v]==2: put(row,"A2"+cl,d,2*nsix)
    if six1:
        dx=2-cp[v]+(g[v]&mask).bit_count()
        if mask>>v&1: put(row,"B%d"%dx+cl,d-1,2)
        elif st[v]==3: put(row,"C%d"%dx+cl,d,2)
        # sixes that are vacant while another six is occupied contribute nothing (state of v is 1/3/4)
def cls_o(n,ne): return "o"
def ordinary2(clsf=cls_o):
    for n in range(6):
        for gi,h in enumerate(graphs(n)):
            if any(all(h[i]>>j&1 for i,j in combinations(c,2)) for c in combinations(range(n),4)): continue
            a=tuple(b|1<<n for b in h)+((1<<n)-1,);ne=sum(x.bit_count() for x in h)//2;L=lab(h)
            for s in range(1,6-n):
                low=5-n-s;cat="Vo%d_%d_%d"%(n,gi,s);cl=clsf(n,ne)
                for ye in product(*[(0,) if a[i].bit_count()==5 else (0,1,2) for i in range(n)]):
                    rs=[("free",0,0),("six",1,1),("sixb",2,1),("sixb",2,s)]
                    if low: rs+=[("low",2,0),("low",2,1),("low",2,s)]
                    for kind,re,o in rs:
                        ext=list(ye)+[re]
                        for g,cp in groups2(range(n+1),ext,[n] if re==1 else []):
                            row=defaultdict(int)
                            for d,st,mask in samples(a,ext,g,cp,0):
                                put(row,cat,d,2)
                                fun(row,cl,d,st,mask,n,s,kind=="six",o,g,cp)
                                if st[n]==1: put(row,"target",d-1,-1)
                                for i,l in enumerate(L):
                                    if l[0]!="4": edge(row,l,d,st[n],st[i])
                            if low:
                                q=list(ye).count(0)
                                for j in range(n+1):
                                    for z in (0,1): # weight 2^min(j,q), optionally only when no six is occupied
                                        if z and o: continue
                                        put(row,"P"+cat+"_%d%d"%(j,z),0,(low if kind!="low" else -8)*2**min(j,q))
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
def diamonds2(cl="c"):
    core=list(combinations(range(6),2))[1:]
    for count in range(2):
        for s in range(1,3-count):
            cat="Vd%d_%d"%(count,s);m_=6+count
            a=adjacency(m_,core+[(i,6+i) for i in range(count)]);cuts=[(i,6+i) for i in range(count)]
            tips=list(range(count,2))
            for hx in product((0,1,2),repeat=count):
                for six in combinations(tips,s):
                    for te in product((0,1,2),repeat=len(tips)):
                        if any(te[k]==1 and t not in six for k,t in enumerate(tips)): continue
                        ext=[0]*m_
                        for i in range(count): ext[6+i]=hx[i]
                        for k,t in enumerate(tips): ext[t]=te[k]
                        for g,cp in groups2(range(m_),ext,six):
                            row=defaultdict(int)
                            for d,st,mask in samples(a,ext,g,cp,0):
                                put(row,cat,d,12)
                                for t in six: fun(row,cl,d,st,mask,t,1,ext[t]==1,int(ext[t]>0),g,cp)
                                c=sum(st[i]==1 for i in range(6))
                                if c: put(row,"target",d-1,-c)
                                for u,v in cuts: edge(row,"00",d,st[u],st[v])
                            yield cat,freeze(row)
def fans2(cl="c"):
    a=adjacency(6,list(combinations(range(5),2))+[(i,5) for i in range(3)])
    # outer slots: vertices 3,4 one each; x=5 two. slot: L0 L2 (low vacant/occ), S0 S1 S2 (six vacant/matchable/unmatchable)
    kinds=("L0","L2","S0","S1","S2")
    for sl in product(kinds,repeat=4):
        s=sum(k[0]=="S" for k in sl)
        if not s or sl[2]>sl[3]: continue
        cat="Vx_%d"%s;ext=[0]*6;ns=[0]*6;oc=[0]*6
        for v,k in zip((3,4,5,5),sl):
            ext[v]+=int(k[1]);ns[v]+=k[0]=="S";oc[v]+=(k[0]=="S" and k[1]!="0")
        ext=[min(2,e) for e in ext]
        for g,cp in groups2(range(6),ext,[v for v in (3,4,5) if ext[v]==1]):
            row=defaultdict(int)
            for d,st,mask in samples(a,ext,g,cp,0):
                put(row,cat,d,12)
                for v in (3,4,5):
                    if ns[v]: fun(row,cl,d,st,mask,v,ns[v],ext[v]==1,oc[v],g,cp)
                c=sum(st[i]==1 for i in range(6))
                if c: put(row,"target",d-1,-c)
            yield cat,freeze(row)
def cliques2(cl="c"):
    for h in range(5):
        for s in range(1,6-h):
            k=5-h-s;cat="Vc%d_%d"%(h,s)
            for l in range(k+1):
                for f in range(h+1):
                    for b in range(h+1-f):
                        for g in range(s+1):
                            for u1 in range(s+1-g):      # ports to sixes with residual 1 (exterior degree 1)
                                for u2 in range(s+1-g-u1): # residual 2
                                    b6=u1+u2;a=l+f+g;c=comb(a,2);row=defaultdict(int)
                                    put(row,cat,0,10*(1+a));put(row,cat,1,10*(c+b+b6))
                                    put(row,"target",0,-2*c-b-b6)
                                    put(row,"K"+cl,0,2*s*(1+a));put(row,"K"+cl,1,2*s*(c+b+b6))
                                    put(row,"B"+cl,0,-2*(s-g)*(1+a));put(row,"B"+cl,1,-2*(s-g)*(c+b+b6))
                                    put(row,"A0"+cl,0,2*g);put(row,"A2"+cl,0,2*g)
                                    put(row,"B1"+cl,0,2*u2);put(row,"B2"+cl,0,2*u1)
                                    put(row,"C0"+cl,0,2*u2);put(row,"C1"+cl,0,2*u1)
                                    for state,mult in zip("fbu",(f,b,h-f-b)):
                                        if mult: put(row,share(h,s,l,f,b,g,b6,state),0,-mult)
                                    if k:
                                        put(row,"loss%d"%h,0,2*(654*l+1000*l*(a-1)-852*(k*a-l)));put(row,"base%d"%h,0,-2*k)
                                        for j in range(h+1):
                                            for j2 in range(s+1):
                                                put(row,"Pl%d%d_%d%d"%(h,s,j,j2),0,(9*l-8*k)*comb(f,j)*comb(g,j2))
                                    yield cat,freeze(row)
