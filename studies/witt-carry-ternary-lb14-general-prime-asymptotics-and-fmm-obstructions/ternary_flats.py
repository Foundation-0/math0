from itertools import product, permutations, combinations
from functools import lru_cache
cache=lru_cache(None)
def check(x):
    if not x: raise RuntimeError('verification failed')
@cache
def coords(x):
    return tuple(x//p**i%p for i in range(n))
def num(t):
    return sum(j%p*p**i for i,j in enumerate(t))

# One field and one ambient vector size per process.
def init(q,d):
    global p,n,pts,add,neg,norm,wt,outer,pack,op
    p,n=q,d

    N=p**n
    add=[[num(x+y for x,y in zip(coords(i),coords(j))) for j in range(N)] for i in range(N)]
    neg=[num(-x for x in coords(i)) for i in range(N)]
    norm=[min(i,neg[i]) for i in range(N)]
    pts=[[x for x in range(1,p**k) if x==norm[x]] for k in range(n+1)]
    wt=[sum(bool(i) for i in coords(x)) for x in range(N)]
    def pack(t):
        return sum(1<<(i+(v%p-1)*n*n) for i,v in enumerate(t) if v%p)
    outer=[[pack(x*y for x in coords(i) for y in coords(j)) for j in range(N)] for i in range(N)]
    if p==2:
        def op(x,y): return x^y
    else:
        m=(1<<(n*n))-1
        def op(x,y):
            a,b,c,d=x&m,x>>(n*n),y&m,y>>(n*n)
            return ((a&~(c|d))|(c&~(a|b))|(b&d))|(((b&~(c|d))|(d&~(a|b))|(a&c))<<(n*n))
def minus(z):
    if p==2:return z
    return z>>(n*n)|((z&((1<<(n*n))-1))<<(n*n))
def reducev(D,z):
    for i,w in D:
        if z>>i&1:z=op(z,minus(w))
        elif p==3 and z>>(i+n*n)&1:z=op(z,w)
    return z
def basis(R):
    D=[]
    for x,y in R:
        z=reducev(D,outer[x][y])
        if z:
            i=(z&-z).bit_length()-1
            D.append((i%(n*n),z if i<n*n else minus(z)))
    return D
def cosets(a,b,R):
    D=basis(R)
    C={}
    for x in pts[a]:
        for y in pts[b]:
            z=reducev(D,outer[x][y])
            C.setdefault(min(z,minus(z)),[]).append((x,y))
    return C
def full(a,b,R):
    D=basis(R)
    # Compute inverse images of zero using the b unit images
    S=[]
    for x in pts[a]:
        L=[reducev(D,outer[x][p**j]) for j in range(b)]
        V=[0]
        for z in L:
            h=len(V)
            g=[op(i,z) for i in V]
            S.extend((x,h+t) for t,v in enumerate(g) if not v)
            V+=g+([op(i,minus(z)) for i in V] if p==3 else [])
    return tuple(sorted((x,norm[y]) for x,y in S))
def tr(R):return tuple(sorted((y,x) for x,y in R))
def linear(images):
    f=[0]
    for x in images:
        g=[add[i][x] for i in f]
        f+=g+([add[i][x] for i in g] if p==3 else [])
    return f
def extend(f,x,y):
    return {add[i][u]:add[j][v] for i,j in f.items() for u,v in ([(0,0),(x,y)] if p==2 else [(0,0),(x,y),(neg[x],neg[y])])}

# Circuit normal forms.
def reps(a,b):
    # monomial orbits of unordered nonbasis sets
    G=[]
    for perm in permutations(range(a)):
        for signs in product((1,-1) if p==3 else (1,),repeat=a-1):
            G.append([norm[x] for x in linear([s*p**i if s==1 else neg[p**i] for i,s in zip(perm,(1,)+signs)])])
    allowed=[x for x in pts[a] if wt[x]>=2]
    seen=set()
    for U in combinations(allowed,b):
        if U in seen:continue
        if min(sum(coords(x)[i]!=0 for x in U) for i in range(a))<2:continue
        seen.update(tuple(sorted(g[x] for x in U)) for g in G)
        for x in U:
            if any(sum(wt[add[y][x] if coords(y)[i]!=u else add[y][neg[x]]]-wt[y]+1 for y in U if y!=x and coords(y)[i])<0 for i,u in enumerate(coords(x)[:a]) if u):break
        else:yield U
@cache
def atoms(a,b):
    if a>b:return [tr(R) for R in atoms(b,a)]
    if a==1:return [tuple((1,y) for y in pts[2])] if b==2 else []
    out=[]
    for U in reps(a,b):
        R=tuple([(x,p**i) for i,x in enumerate(U)]+[(p**i,norm[num(coords(x)[i] for x in U)]) for i in range(a)])
        if len(basis(R))!=a+b-1:continue
        S=full(a,b,R)
        if len(S)==a+b:insert(out,S)
    return out
@cache
def profile(X):
    D={}
    for x in X:D[x]=D.get(x,0)+1
    return {x:(D[x],tuple(sorted(D[y] for y in D if x!=y and norm[add[x][y]] in D))) if p==2 else (D[x],tuple(sorted(D[y] for y in D if x!=y and (norm[add[x][y]] in D or norm[add[x][neg[y]]] in D)))) for x in D}
def info(R):
    A,B=(profile(tuple(sorted(X))) for X in zip(*R))
    return (tuple(sorted((A[x],B[y]) for x,y in R)),A,B,set(R))
def iso(R,I,J):
    _,A,B,E=I
    _,C,F,H=J
    def rec(f,g):
        for x,y in R:
            if x in f and y in g and (norm[f[x]],norm[g[y]]) not in H:return False
        opts=[(sum(v==w for w in K.values()),i,x) for i,(D,K,h) in enumerate(((A,C,f),(B,F,g))) for x,v in D.items() if x not in h]
        if not opts:return True
        _,i,x=min(opts)
        D,K,h=(B,F,g) if i else (A,C,f)
        for y in K:
            if K[y]!=D[x] or y in h.values():continue
            for u in ([y,neg[y]] if p==3 and len(h)>1 else [y]):
                hh=extend(h,x,u)
                if all(D.get(t)==K.get(norm[z]) for t,z in hh.items() if norm[t]==t):
                    if rec(f,hh) if i else rec(hh,g):return True
        return False
    return rec({0:0},{0:0})
def insert(out,R):
    I=meta(R)
    for S in out:
        J=meta(S)
        if I[0]==J[0] and iso(R,I,J):return
    out.append(R)
meta=cache(info)
@cache
def glue(a,x,b,y):
    i=next(i for i,z in enumerate(coords(y)) if z)
    L=[p**j for j in range(a,a+b-1)]
    L.insert(i,0)
    u=add[x][neg[linear(L)[y]]]
    L[i]=u if coords(y)[i]==1 else neg[u]
    return [norm[z] for z in linear(L)]
@cache
def spaces(a,b):
    if a>b:return [tr(R) for R in spaces(b,a)]
    if a==1:return [tuple((1,y) for y in pts[b])]
    out=atoms(a,b).copy()
    for i in range(1,a+1):
        for j in range(1,b+1):
            if (i,j) in ((1,1),(a,b)):continue
            for S in atoms(a-i+1,b-j+1):
                for R in spaces(i,j):
                    for x,y in (R[:1] if min(i,j)==1 else R):
                        for u,v in (S[:1] if min(a-i,b-j)==0 else S):
                            f,g=glue(i,x,a-i+1,u),glue(j,y,b-j+1,v)
                            T=set(R)|{(f[s],g[t]) for s,t in S}
                            if i==a or j==b:
                                U={v for u,v in T if u==x} if i==a else {u for u,v in T if v==y}
                                for c in U:
                                    for d in U:
                                        for e in (norm[add[c][d]],norm[add[c][neg[d]]]):
                                            if e:T.add((x,e) if i==a else (e,y))
                            insert(out,tuple(sorted(T)))
    return out

# Fundamental relations, then the simultaneous tangent equations.
def relations(R,end=None):
    D=[]
    H=[]
    for j,(x,y) in enumerate(R):
        z=end if end is not None and j==len(R)-1 else outer[x][y]
        c=[0]*len(D)
        for t,(i,w,v) in enumerate(D):
            k=((z>>i)&1)-((z>>(i+n*n))&1)
            if k:
                z=op(z,minus(w) if k==1 else w)
                for h,m in enumerate(v):c[h]=(c[h]-k*m)%p
        if z:
            i=(z&-z).bit_length()-1
            D.append((i%(n*n),z if i<n*n else minus(z),c+[1] if i<n*n else [(-k)%p for k in c]+[p-1]))
            H.append(j)
        else:yield [(j,1)]+[(i,t) for i,t in zip(H,c) if t]
def solve(a,b,R,extra=None):
    # An optional matrix constraint uses fresh summands.
    D=basis(R)
    cols={}
    target=0
    rel=list(relations(R))
    if extra:
        S=R+extra
        z=0
        for x,y in extra:z=op(z,outer[x][y])
        h=list(relations(R+((0,0),),z))[-1]
        check(h[0]==(len(R),1))
        rel.append(h+[(j,1) for j in range(len(R)+1,len(S))])
    else:S=R
    for l,L in enumerate(rel):
        err=pack(sum(k*coords(S[i][0])[u]*coords(S[i][1])[v] for i,k in L)//p for u in range(n) for v in range(n))
        target|=reducev(D,err)<<(l*n*n*2)
    if not target:return True
    used=[{p**i for i in range(a)},{p**i for i in range(b)}]
    red={}
    for l,L in enumerate(rel):
        tmp={}
        for i,k in L:
            x,y=S[i]
            for t,(z,d) in enumerate(((x,a),(y,b))):
                if i<len(R) and z in used[t]:continue
                for h in range(d):
                    w=outer[p**h][y] if not t else outer[x][p**h]
                    if w not in red:red[w]=reducev(D,w)
                    w=red[w]
                    if not w:continue
                    w=w if k==1 else minus(w)
                    key=t,z if i<len(R) else -i,h
                    tmp[key]=op(tmp[key],w) if key in tmp else w
        for key,w in tmp.items():cols[key]=cols.get(key,0)|(w<<(l*n*n*2))
    if p==2:
        B={}
        for v in cols.values():
            while v:
                i=v.bit_length()
                if i not in B:
                    B[i]=v
                    break
                v^=B[i]
        while target:
            i=target.bit_length()
            if i not in B:return False
            target^=B[i]
        return True
    m=sum(((1<<(n*n))-1)<<(2*n*n*l) for l in range(len(rel)))
    def negv(x):return ((x&m)<<(n*n))|((x>>(n*n))&m)
    def plus(x,y):
        a,b,c,d=x&m,(x>>(n*n))&m,y&m,(y>>(n*n))&m
        return ((a&~(c|d))|(c&~(a|b))|(b&d))|(((b&~(c|d))|(d&~(a|b))|(a&c))<<(n*n))
    B={}
    for v in list(cols.values())+[target]:
        while v:
            u=(v|(v>>(n*n)))&m
            i=(u&-u).bit_length()-1
            if not (v>>i)&1:i+=n*n
            if i not in B:
                s=n*n if (i//(n*n))%2==0 else -n*n
                B[i],B[i+s]=negv(v),v
                break
            v=plus(v,B[i])
    return not v
@cache
def span(X):
    if not X:return frozenset([0])
    x=X[-1];U=span(X[:-1])
    if x in U:return U
    return U.union((add[i][x] for i in U), (add[i][neg[x]] for i in U) if p==3 else ())
def leaves(a,b,R):
    for i,d in enumerate((a,b)):
        F={}
        for t in R:F.setdefault(t[1-i],[]).append(t[i])
        for y,X in F.items():
            if len(X)<2:continue
            U=span(tuple(sorted({t[i] for t in R if t[1-i]!=y})))
            if len(U)<p**d:yield i,y,U
def skip(Q,L):
    return any(all(t[1-i]==y or t[i] in U for t in Q) for i,y,U in L)
@cache
def autos(d,X):
    # only test maps fixing each fiber as a set
    for_gen=[]
    for T in X:
        U=span(tuple(sorted(set().union(*[set(V) for V in X if V!=T]))))
        if len(U)==p**d:continue
        x=next(t for t in T if t not in U)
        for y in T:
            if y in U:continue
            for z in ([y,neg[y]] if p==3 else [y]):
                if z==x:continue
                G=extend({t:t for t in U},x,z)
                if len(G)==p**d:
                    for_gen.append([norm[G[i]] for i in range(p**d)])
    return for_gen
def unique(a,b,R,C):
    ids={}
    for z,Q in C.items():
        if z and len(Q)>1:
            for t in Q:ids[t]=z
    par={z:z for z in ids.values()}
    def find(z):
        while par[z]!=z:
            par[z]=par[par[z]]
            z=par[z]
        return z
    def union(t,u):
        i,j=find(ids[t]),find(ids[u])
        if i!=j:par[i]=j
    for i,(d,S) in enumerate(((a,R),(b,tr(R)))):
        D={}
        for x,y in S:D.setdefault(y,[]).append(x)
        X=tuple(sorted({tuple(sorted(T)) for T in D.values()}))
        gens=autos(d,X)
        for g in gens:
            check(all({g[x] for x in T}==set(T) for T in X))
            for z in par:
                x,y=C[z][0]
                union((x,y),(x,g[y]) if i else (g[x],y))
    return [C[z] for z in par if find(z)==z]
def extra3(a,b,R,all3,strict=False):
    # one new first dimension. P1=(e,u), P2=(e+w,v)
    Y={y for x,y in R}
    D=basis(R)
    y0=[y for y in pts[b] if y not in Y]
    e=p**a
    F={y:{reducev(D,outer[t][y]) for t in pts[a]} for y in y0}
    G={y:{min(z,minus(z)) for z in F[y]} for y in y0}
    for u,v in combinations(y0,2):
        h,j=norm[add[u][v]],norm[add[u][neg[v]]]
        if all3 and (min(h,j)<v or h in Y or j in Y):continue
        Z=G[v] & ((G[h] & G[j]) if all3 else (G.get(h,set())|G.get(j,set())))
        if not Z:continue
        for w in pts[a]:
            z=reducev(D,outer[w][v])
            if min(z,minus(z)) not in Z:continue
            Q=((e,u),(e+w,v))
            if strict and not any(hh>v and hh in G and min(z,minus(z)) in G[hh] for hh in (h,j)):continue
            S=full(a+1,b,R+Q)
            if strict:
                outside=set(S)-set(R)
                if len(outside) not in (3,4):continue
                if sorted(y for x,y in outside)[:2]!=[u,v]:continue
                if len({x for x,y in S})<len({x for x,y in R})+len(outside):continue
            if len(S)==len(R)+3+int(all3) or not all3:yield S
def spanning(a,b,raw=False):
    for U in reps(a,b+1):
        for j in range(b+1):
            for T in product(range(3),repeat=j):
                Z=[3**i for i in range(b)]
                Z.insert(j,num(T))
                R=tuple([(x,norm[y]) for x,y in zip(U,Z)]+[(3**i,norm[num(sum(coords(x)[i]*coords(y)[k] for x,y in zip(U,Z)) for k in range(b))]) for i in range(a)])
                if len({y for x,y in R if y})==a+b+1 and len(basis(R))==a+b:yield R if raw else full(a,b,R)
def pool(a,b,stream):
    D={}
    for S in stream:
        I=info(S)
        T=D.setdefault(I[0],[])
        if not any(iso(S,I,J) for R,J in T):T.append((S,I))
    return [S for T in D.values() for S,I in T]
def plus1(a,b):
    for R in spaces(a,b):
        C=cosets(a,b,R)
        check(tuple(C[0])==R)
        for Q in unique(a,b,R,C):
            yield tuple(sorted(R+tuple(Q)))
def add3(a,b):
    for R in spaces(a-1,b):yield from extra3(a-1,b,R,False)
@cache
def catalog(a,b):
    def generate():
        for R in plus7(a,b):
            yield R
            if a==b:yield tr(R)
    result=pool(a,b,generate())
    check(all(len(basis(R))==a+b for R in result))
    return result
def plus7(a,b):
    if a==2 and b==2:
        yield tuple(product(pts[2],repeat=2))
        return
    if a==2 and b==3:
        for t in (1,2):
            yield tuple((x,y) for x in pts[2] for y in pts[3] if sum(coords(x)[i]*coords(y)[i] for i in range(t))%3==0)
        return
    for i,j in [(a-1,b),(a,b-1)]:
        if min(i,j)<2 or i>j:continue
        for R in catalog(i,j):
            for x,y in R:
                yield full(a,b,R+(((p**i,y) if i<a else (x,p**j)),))
    yield from plus1(a,b)
    yield from add3(a,b)
    if a!=b:
        for S in add3(b,a):yield tr(S)
    if a==3:
        for R in plus7(a-1,b-1):
            for x,y in R:
                s0,u0=atoms(2,2)[0][0]
                f,g=glue(a-1,x,2,s0),glue(b-1,y,2,u0)
                yield full(a,b,R+tuple((f[s],g[u]) for s,u in atoms(2,2)[0]))
    yield from spanning(a,b)
def trim(R):
    A,B={},{}
    for x,y in R:
        A.setdefault(x,[]).append(y)
        B.setdefault(y,[]).append(x)
    T=set()
    for i,(D,F) in enumerate(((A,B),(B,A))):
        for x,Y in D.items():
            if len(Y)==1:
                if not i and len(F[Y[0]])==1:T.add((x,Y[0]))
                continue
            U=tuple(y for y in Y if len(F[y])>1)
            for y in Y:
                if len(F[y])==1 and y not in span(U):U+=(y,)
            T.update((y,x) if i else (x,y) for y in U)
    return tuple(sorted(T))

# Additional rank-two and four-point conditions.
def ranktwo(a,b,R):
    D=cosets(a,b,R)
    seen=set()
    m=0
    for (x,y),(u,v) in combinations(D[0],2):
        if x==u or y==v:continue
        for w in ([v,neg[v]] if p==3 else [v]):
            z=op(outer[x][y],outer[u][w])
            seen.add(min(z,minus(z)))
    E=basis(R)
    T=trim(R)
    for z,Q in D.items():
        if not z or len(Q)<2:continue
        for (x,y),(u,v) in combinations(Q,2):
            if x==u or y==v:continue
            w=neg[v] if reducev(E,outer[x][y])==reducev(E,outer[u][v]) else v
            z=op(outer[x][y],outer[u][w])
            z=min(z,minus(z))
            if z in seen:continue
            seen.add(z)
            m+=1
            check(solve(a,b,T,((x,y),(u,w))))
    return m
def lower(a,b,S):
    m=k=0
    for R in S:
        m+=ranktwo(a,b,R)
        if p==3:
            for i,j,U in [(a,b,R)]+([(b,a,tr(R))] if a!=b and b<n and a>=2 else []):
                if i==n:continue
                for T in extra3(i,j,U,True):
                    check(solve(i+1,j,trim(T)))
                    k+=1
    return m,k

def four(a,b,subset=None):
    m=0
    for R in (spaces(a,b) if subset is None else subset):
        A,B=map(set,zip(*R))
        D={z:Q[0] for z,Q in cosets(a,b,R).items() if z and len(Q)==1
           and Q[0][0] not in A and Q[0][1] not in B}
        for u,v in combinations(sorted(D),2):
            x=op(u,v)
            y=op(u,minus(v))
            x,y=min(x,minus(x)),min(y,minus(y))
            if min(x,y)<v or x not in D or y not in D:continue
            Q=tuple(D[z] for z in (u,v,x,y))
            if min(map(len,map(set,zip(*Q))))<4:continue
            check(solve(a,b,trim(R+Q)))
            m+=1
    return m

def hyper(a,b,S,skip_leaf):
    count=0
    for R in S:
        C=cosets(a,b,R)
        check(tuple(C[0])==R)
        L=list(leaves(a,b,R)) if skip_leaf else []
        for Q in unique(a,b,R,C):
            if skip(Q,L):continue
            check(solve(a,b,trim(R+tuple(Q))))
            count+=1
    return count

def work(q,A,B):
    init(q,B)
    if A==0:
        for t in (1,2):
            R=tuple((x,y) for x in pts[2] for y in pts[4]
                    if sum(coords(x)[i]*coords(y)[i] for i in range(t))%3==0)
            check(solve(2,4,trim(R)))
        for a,b in ((2,2),(2,3),(2,4),(3,3),(3,4)):
            S=catalog(a,b)
            if a==3:
                print('E2',a,b,len(S),hyper(a,b,S,False),four(a,b))
            if (a,b)!=(3,4):
                print('aux',a,b,len(S),*lower(a,b,S))
        return
    for a in range(2,A+1):
        for b in range(a,B+1):
            if (A,B)==(5,5) and a<5:continue
            if (A,B)==(4,4) and q==3 and a<4:continue
            S=spaces(a,b)
            H=hyper(a,b,S,True)
            m,k=lower(a,b,S) if (a,b)!=(A,B) else (0,0)
            print('E1',q,a,b,len(atoms(a,b)),len(S),H,m,k)

def secants(S):
    return {min(z,minus(z)) for (x,y),(u,v) in combinations(S,2)
            if x!=u and y!=v for w in (v,neg[v])
            for z in [op(outer[x][y],outer[u][w])]}
def double_exclusion():
    count=0
    for R in spaces(3,3):
        M=secants(R)
        for K in combinations(R,5):
            if len(basis(K))!=5:continue
            count+=1
            M.intersection_update(secants(K))
            if not M:break
        check(not M)
    return count

def pieces44(tag):
    if tag=='hyper':yield from plus1(4,4)
    elif tag=='three':
        for R in spaces(3,4):yield from extra3(3,4,R,False,True)
    elif tag=='span':
        for R in pool(4,4,spanning(4,4,True)):yield full(4,4,R)
    elif tag=='grow':
        for R in catalog(3,4):
            for x,y in R:yield full(4,4,R+((27,y),))
        for R in catalog(3,3):
            for x,y in R:
                s0,u0=atoms(2,2)[0][0]
                f,g=glue(3,x,2,s0),glue(3,y,2,u0)
                yield full(4,4,R+tuple((f[s],g[u]) for s,u in atoms(2,2)[0]))
    else:raise ValueError(tag)
def generate(tag):
    return pool(4,4,pieces44(tag))
def final_hyper(R):
    check(len(basis(R))==8)
    C=cosets(4,4,R)
    check(tuple(C[0])==R)
    L=list(leaves(4,4,R))
    m=0
    for Q in unique(4,4,R,C):
        if len(R)+len(Q)<13 or skip(Q,L):continue
        S=trim(R+tuple(Q))
        if not solve(4,4,S):raise RuntimeError(('failed',R,Q))
        m+=1
    return m
def run44():
    import multiprocessing as mp
    init(3,4)
    import sys
    tags=sys.argv[1:] or ['hyper','three','span','grow']
    with mp.get_context('fork').Pool(12) as pool44:
        futures=[pool44.apply_async(generate,(tag,)) for tag in tags]
        jobs=[]
        for tag,r in zip(tags,futures):
            L=r.get()
            jobs.append((tag,len(L),pool44.map_async(final_hyper,L,chunksize=4)))
        for tag,n,U in jobs:
            print('rank nine',tag,n,sum(U.get()),flush=True)
if __name__=='__main__':run44()
