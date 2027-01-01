"""Exact checks for the odd-girth study. Run from this directory: python3 -I -B verify_odd_girth_exact.py"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import runpy
import os
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent


def check(ok, tag):
    if not ok:
        raise RuntimeError(tag)


def reject(test, tag):
    try:
        test()
    except RuntimeError:
        return
    raise RuntimeError("accepted " + tag)


def root_lp(k):
    # h = high degree mass fraction, z = total shell budget
    # z >= 2Lh, (17/4)z >= T/2 - M0 h
    M0 = Q(k*k+k-1, 2)
    r = (k-2)//4
    L = Q((r+1)**2, 2) if r else 0
    T = sum((Q(2*i+1,2) for i in range(1,k) if 4*i+2 >= 3*k), Q())
    h = T/(2*M0+17*L)
    z = 2*L*h
    check(0 <= h <= 1 and 17*z + 4*M0*h == 2*T, "primal")
    check(2*L*T == (2*M0+17*L)*z, "dual")
    return k*k/(M0+z/4)


def roots():
    for k in range(3,21):
        check(root_lp(k) < Q(1152,577), "small k")
    for i in range(1,41):
        a,b = 2*((i+1)//2),2*((i+2)//2)
        check(a*b == 2*sum(2*((j+1)//2) for j in range(1,i+1)), "one root")
    check(Q(4,3)+Q(3,4) > Q(33,16), "outer quadratic")
    check(Q(4,9)+Q(4,3)+Q(1,16) < 2, "outer threshold")
    check(Q(11,20)*50+Q(17,2) == 36, "uniform")
    reject(lambda: check(2*2 > 2*2, "strict product"), "strict product")
    print("A", " ".join(str(root_lp(k)) for k in range(3,21)), "uniform",Q(1152,577))


def cycle(n):
    return [(i,(i+1)%n) for i in range(n)]


def colour(n,c,i,j):
    d = min((i-j)%n,(j-i)%n) or 2
    return d if d <= c else 0


def ball_rows(n,c,F,reverse=False):
    # Root at zero by rotation, independent auxiliary point j.
    # Row entries are affine pairs A,B with value A-BF.
    rows={}
    for j in range(n):
        t=colour(n,c,0,j)
        for i in range(1,c+1):
            inside=[0 < colour(n,c,0,x) <= i for x in range(n)]
            boundary=sum(inside[a]!=inside[b] for a,b in cycle(n))
            A,B=rows.get((i,t),(0,0))
            rows[i,t]=A+boundary,B+2*n*sum(inside)
    if reverse:
        rows[1,1]=tuple(-v for v in rows[1,1])
    for A,B in rows.values():
        check(A-F*B>=0,"ball sign")
    return min(Q(A,B) for A,B in rows.values()),len(rows)


def cut_floor(edges,flags):
    # Minimise sum (1+u_i u_j), u in {-1,0,1}; a nonloop
    # coordinate can always be moved to an endpoint.
    C=Counter(tuple(sorted((f[a],f[b]))) for f in flags for a,b in edges)
    V=sorted(set(x for e in C for x in e))
    choices=[(-1,0,1) if (x,x) in C else (-1,1) for x in V]
    best=2*sum(C.values())
    for s in product(*choices):
        u=dict(zip(V,s))
        best=min(best,sum(m*(1+u[a]*u[b]) for (a,b),m in C.items()))
    return Q(best,2*sum(C.values()))


def four():
    # Reused control from #311, commit 456ee7ba9ab3411edb572b4bbbc64ac3e8d3fdec.
    checker=HERE/"data"/"five_colour_certificate_check.py"
    raw=(HERE/"data"/"five_colour_odd_girth_11_certificate.json").read_bytes()
    check(sha256(raw).hexdigest()=="9486070a64a341defddc8e3dd96d457e83449d86e7f29a1ad37bd7678309179a",
          "pinned #311 certificate")
    original=checker.read_bytes().replace(b"five_colour_odd_girth_11_certificate.json",b"ERDOS23_K5_CERT.json").replace(
        b"The soundness lemma is stated in the docstring above.",b"The soundness lemma is in README.md.")
    check(sha256(original).hexdigest()=="1be1d97e41640d656e652af84871602dadfe98955ea162bbad1db07b16c5a075",
          "pinned #311 checker")
    old=runpy.run_path(str(checker))
    tb,count,tight,cyc,F=old['verify'](json.loads(raw))
    check((count,tight,cyc,tb['pivots'],F)==(1359,190,190,234,Q(1,121)), "input")
    old['rules'].__globals__['NCOL']=4
    reps=old['patterns'](old['rules']())
    # Generate the full four-point orbit columns for ball rows.
    keys=list(product(range(1,4),range(4)))
    tab={}
    for l,a in reps:
        row=Counter()
        for u,v,x,y in old['PERMS']:
            for i in range(1,4):
                t=a[u][v]
                X=0<a[u][x]<=i
                Y=0<a[u][y]<=i
                row[i,t,0]+=int(X!=Y and a[x][y]==1)
                row[i,t,1]+=4*X
        tab[old['canon'](l,a)]=tuple((row[i,t,0],row[i,t,1]) for i,t in keys)
    for n in [11,14]:
        total=[[0,0] for _ in keys]
        for b,c,d in product(range(n),repeat=3):
            p=(0,b,c,d)
            a=[[colour(n,3,x,y) for y in p] for x in p]
            l=[x%2 if n==11 else (x%7)%2 for x in p]
            for acc,(A,B) in zip(total,tab[old['canon'](l,a)]):
                acc[0]+=A
                acc[1]+=B
        for (i,t),(A,B) in zip(keys,total):
            check(Q(A,B)==Q(1,n*(2*i+1 if i>1 else 1)), "orbit row vs direct")
    for c in (3,4):
        check(ball_rows(11,c,F)==(Q(1,11*(2*c+1)),c*(c+1)), "balanced")
        reject(lambda: ball_rows(11,c,F,True),"reversed ball")
    n=14
    V=range(n)
    # rotate a cut of period seven
    mono=lambda a,b: (a%7)%2==(b%7)%2
    check(sum(mono(a,b) for a,b in cycle(n))==2,"price")
    for x in V:
        check(sum(mono((x+j)%n,(x+j+s)%n) for j in V for s in (-1,1))==4,"stationarity")
    def price(t,c):
        flags=[[ (colour(n,c,0,x),colour(n,c,j,x)) for x in V]
               for j in V if colour(n,3,0,j)==t]
        return cut_floor(cycle(n),flags)/n
    prices=[price(t,3 if t else 2) for t in range(4)]
    cap=ball_rows(n,3,Q(1,98))[0]
    check(min(prices)>=cap==Q(1,98)>Q(1,102),"four witness")
    check(price(0,3)<Q(1,102),"full distant cut separates")
    print("B4",len(tab),"orbits",len(keys),"rows",*prices,"ball",cap,"extra",price(0,3))
    print("B5",count,tight,tb['pivots'],F,sha256(raw).hexdigest())


def orbits6():
    pairs=list(combinations(range(6),2))
    ids={p:i for i,p in enumerate(pairs)}
    triangles=[sum(1<<ids[p] for p in combinations(t,2)) for t in combinations(range(6),3)]
    graphs=[m for m in range(32768) if all(m&t!=t for t in triangles)]
    counts=[]
    for r in range(7):
        seen=set()
        P=[[1<<ids[tuple(sorted((p[i],p[j])))] for i,j in pairs]
           for p in permutations(range(6)) if all((x<r)==(i<r) for i,x in enumerate(p))]
        count=0
        for m in graphs:
            if m in seen:
                continue
            count+=1
            ones=[i for i in range(15) if m>>i&1]
            seen.update(sum(p[i] for i in ones) for p in P)
        check(len(seen)==len(graphs),"permutation closure")
        counts.append(count)
    check(sum(counts)==1031,"six orbits")
    print("B6",len(graphs),counts)


def six_model(control):
    n=5 if control else 16
    V=range(n)
    edges=cycle(5) if control else [(i,j) for i,j in combinations(V,2) if i^j in (1,2,4,8,15)]
    N=[{a^b^x for a,b in edges if x in (a,b)} for x in V]
    d=len(N[0])
    check(all(len(s)==d for s in N) and all(not (N[i]&N[j]) for i,j in edges),"triangle free")
    if control:
        labels=[([((i+j)%5)%2 for i in V],1) for j in V]
    else:
        labels=[([(i&mask).bit_count()%2 for i in V],w) for mask,w in ((7,3),(1,1))]
    W=sum(w for _,w in labels)
    sums=[sum(w*(l[i]==l[j]) for l,w in labels for j in N[i]) for i in V]
    F=Q(sums[0],2*n*W)
    check(len(set(sums))==1 and Q(d*d,2*n*n)>=F*Q(d,n),"stationarity and ball")
    prices=[]
    for t in (0,1):
        flags=[[int(x in N[0])+2*int(x in N[j]) for x in V] for j in V if (j in N[0])==t]
        prices.append(cut_floor(edges,flags)*Q(d,2*n))
    # Six iid points. Four independent roots, two endpoints of an ordered edge.
    # Exclude the diagonal (00,00) from the cut gain.
    pairs=[(i,j,d**(i|j).bit_count()*(n-2*d)**(4-(i|j).bit_count()))
           for i in range(16) for j in range(i) if not i&j]
    gain=max(sum(w for i,j,w in pairs if (s>>i^s>>j)&1) for s in range(1<<15))
    prices.append(Q(d*(n**4-2*gain),2*n**5))
    check(min(prices)>=F,"six-point rows")
    def bound(z):
        check(F<=z,"violated target")
    def window():
        check(Q(2486,10000)<Q(d,n)<Q(3197,10000),"window")
    if control:
        reject(lambda:bound(Q(2,51)),"unrestricted 25.5")
        reject(window,"pentagon density")
    else:
        window()
        reject(lambda:bound(Q(1,22)),"22")
        reject(lambda:bound(Q(2,47)),"23.5")
        check(F==Q(3,64),"clebsch")
    print("B6 model",n,Q(d,n),F,*prices)


def half(n,E,w):
    # weights in units of 1/(2 sum w), using doubled capacities
    N=[0]*n
    for i,j in E:
        N[i]|=1<<j
        N[j]|=1<<i
    for i in range(n):
        reach=1<<i
        for l in range(1,6):
            z=0
            for j in range(n):
                if reach>>j&1:
                    z|=N[j]
            reach=z
            check(l%2==0 or not z>>i&1,"odd girth")
    target=sum(w)
    cap=[2*a for a in w]
    cost=[0]*(1<<n)
    mass=[0]*(1<<n)
    best=target*target
    for m in range(1,1<<n):
        bit=m&-m
        j=bit.bit_length()-1
        p=m-bit
        mass[m]=mass[p]+cap[j]
        cost[m]=cost[p]+cap[j]*mass[N[j]&p]
        if mass[m]>=target:
            # any element can be the last partial coordinate
            if mass[m]==target:
                best=min(best,cost[m])
            else:
                q=m
                while q:
                    b=q&-q
                    i=b.bit_length()-1
                    q-=b
                    if cap[i]>=mass[m]-target:
                        best=min(best,cost[m]-(mass[m]-target)*mass[N[i]&m])
    return Q(best,4*target**2)


def asymmetric(N):
    colours=[len(s) for s in N]
    for _ in N:
        key=[(colours[i],tuple(sorted(colours[j] for j in s))) for i,s in enumerate(N)]
        idx={k:i for i,k in enumerate(sorted(set(key)))}
        if len(idx)==len(N):
            return True
        if len(idx)==len(set(colours)):
            return False
        colours=[idx[k] for k in key]
    return False


def sample():
    state=8753
    def pick(n):
        nonlocal state
        state=state*48271%2147483647
        return state%n
    best=Q()
    asym=irr=count=0
    for n in range(7,15):
        for trial in range(24):
            E=cycle(7)
            N=[set() for i in range(n)]
            def add(i,j):
                N[i].add(j)
                N[j].add(i)
            for i,j in E:
                add(i,j)
            for i in range(7,n):
                j=pick(i)
                E.append((i,j))
                add(i,j)
            for i,j in sorted(combinations(range(n),2),key=lambda _:pick(999983)):
                if j in N[i] or trial%3==1 and pick(4):
                    continue
                A=set().union(*(N[u] for u in N[i]))
                B=set().union(*(N[u] for u in N[j]))
                if not A&B:
                    add(i,j)
                    E.append((i,j))
            asym+=asymmetric(N)
            irr+=len(set(map(len,N)))>1
            for w in ([1]*n,[1+pick(19) for _ in N]):
                h=half(n,E,w)
                best=max(best,h)
                count+=1
                check(h<=Q(1,98),"violation")
    check(asym and irr and best==Q(1,98),"sample")
    reject(lambda:check(best<=Q(1,99),"C7"),"99")
    reject(lambda:half(7,cycle(7)+[(0,2)],[1]*7),"triangle")
    print("C sample",count,irr,asym,best)


def padded():
    # fixed maximum degree d, p=(1/2-d)/(1-d)
    # N(r); N(r) union N(s) on r-t-s. Sum over endpoint pairs.
    def row(n,E,A,p):
        u=[1 if i in A else p for i in range(n)]
        return Q(sum(u[i]*u[j] for i,j in E),4*sum(u)**2)
    for n in [6,7]:
        E=cycle(n)
        d=Q(2,n)
        p=(Q(1,2)-d)/(1-d)
        N=[{(i+1)%n,(i-1)%n} for i in range(n)]
        vals=[]
        for r in range(n):
            for t in N[r]:
                for s in N[t]:
                    for A in (N[r],N[r]|N[s]):
                        for b in (p,Q(1,2),Q(1)):
                            check(len(A)+(n-len(A))*b>=Q(n,2),"pad")
                            vals.append(row(n,E,A,b))
        check(min(vals)>=Q(1,98),"C7 feasibility")
        if n==6:
            check(min(vals)==Q(2,75)>Q(1,60),"padded obstruction")
            check(row(n,E,N[0],p)==Q(1,32),"degree row")
            reject(lambda:check(row(n,E,N[0],0)>=Q(1,98),"invalid row"),"underweight")
        print("C padded",n,len(vals),min(vals))
    # 1/32 - d(1-2d)/(8(1-d)^2) = (1-3d)^2 / (32(1-d)^2)
    for d in [Q(),Q(1,3),Q(1,2)]:
        check((1-d)**2-4*d*(1-2*d)==(1-3*d)**2,"quadratic")
    check(half(8,cycle(7),[1]*8)==0,"irregular bridge")
    print("C upper",Q(1,32))


if __name__=="__main__":
    roots()
    four()
    six_model(True)
    orbits6()
    six_model(False)
    sample()
    padded()
    with TemporaryDirectory(dir=str(HERE)) as tmp:
        exe=str(Path(tmp).resolve()/"sym")
        subprocess.run(["gcc","-pipe","-O3",str(HERE/"check_sym.c"),"-o",exe],
                       env=dict(os.environ,TMPDIR=str(Path(tmp).resolve())),check=True)
        out=subprocess.check_output([exe],text=True)
        check(out=="symmetric 246 tight 75\n","symmetric")
        print(out.strip())
    F=Q(64,2025)
    check(Q(2486,10000)<10*F<Q(3197,10000) and F>Q(5,178),"window example")
    print("PASS")
