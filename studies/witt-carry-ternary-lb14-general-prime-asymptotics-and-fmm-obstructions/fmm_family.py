"""Exact fixed-target multiplication examples and all two-term basis changes."""
from itertools import combinations, product, groupby

SEEDS = {2: ((9, 9, 9),
     {(0, 3, 4): 1,
      (0, 5, 2): 1,
      (0, 7, 1): 1,
      (0, 8, 5): 1,
      (1, 0, 7): 1,
      (1, 6, 8): 1,
      (1, 7, 1): 1,
      (1, 8, 5): 1,
      (3, 4, 0): 1,
      (3, 5, 2): 1,
      (3, 6, 8): 1,
      (3, 8, 5): 1},
     ((1, 4, 72), (4, 64, 5), (15, 128, 8), (4, 256, 320), (16, 16, 16), (16, 32, 465),
      (43, 64, 2), (32, 128, 16), (32, 256, 128), (64, 3, 288), (65, 7, 256), (384, 16, 32),
      (144, 32, 256), (271, 64, 4), (256, 144, 32), (260, 256, 256), (1, 81, 385),
      (1, 16, 384), (1, 64, 129), (2, 56, 21), (3, 400, 35), (3, 128, 33), (3, 16, 34),
      (3, 256, 3), (8, 137, 146), (9, 289, 164), (73, 1, 36), (9, 32, 160), (9, 256, 132),
      (10, 328, 304), (10, 8, 288), (10, 64, 48), (10, 256, 272), (11, 224, 262),
      (11, 128, 268), (11, 32, 258), (1, 6, 264), (2, 16, 28), (18, 32, 81), (8, 131, 16),
      (8, 140, 128), (24, 8, 2), (130, 8, 4))),
 3: ((9, 12, 12),
     {(0, 5, 2): 1,
      (0, 6, 1): 2,
      (0, 8, 5): 2,
      (0, 10, 11): 1,
      (0, 11, 7): 2,
      (1, 0, 4): 1,
      (1, 8, 5): 1,
      (1, 9, 8): 2,
      (1, 10, 11): 2,
      (1, 11, 7): 2,
      (3, 4, 3): 1,
      (3, 5, 2): 2,
      (3, 8, 5): 2,
      (3, 9, 8): 1,
      (3, 10, 11): 2},
     ((1, 9, 729), (1, 27, 19683), (3, 2187, 19683), (9, 6561, 1), (495, 19683, 27),
      (9, 59049, 729), (9, 177147, 19683), (27, 355755, 81), (27, 748, 4374),
      (27, 27, 59049), (81, 81, 3), (81, 243, 81), (81, 729, 2187), (81, 2187, 59049),
      (243, 6561, 3), (487, 19683, 216), (243, 59049, 2187), (243, 177147, 59049),
      (729, 55, 354294), (729, 3, 243), (729, 9, 6561), (2187, 81, 9), (2187, 1701, 243),
      (4404, 729, 13608), (2187, 2187, 177147), (6561, 6561, 9), (6561, 19683, 243),
      (6561, 413343, 6561), (1, 19849, 6669), (1, 165, 13284), (3, 1053, 78),
      (4, 131301, 177417), (4, 6561, 177174), (4, 81, 354780), (4, 59049, 270),
      (27, 177877, 2274), (28, 59536, 354474), (757, 1, 177156), (28, 243, 354456),
      (28, 59049, 90), (61, 255879, 371790), (61, 19683, 179334), (61, 59049, 8748),
      (6622, 177147, 183708), (30, 53217, 6807), (30, 6561, 6564), (30, 19683, 246),
      (34, 367659, 4878), (34, 6561, 4392), (34, 243, 2430), (34, 177147, 504),
      (1, 1, 13177), (3, 81, 13), (3, 243, 57), (3, 729, 765), (27, 354295, 6)))}

def check(ok):
    if not ok:
        raise ValueError("fixed-target certificate failed")


def unit(n, i):
    return tuple(int(k == i) for k in range(n))


def normalize(term,q):
    out,scale = [],1
    for x in term[:2]:
        t = next((z%q for z in x if z%q),0)
        scale = scale*t%q
        out.append(tuple(t*z%q for z in x))
    return tuple(out+[tuple(scale*z%q for z in term[2])])


def killed(t,phi,q):
    out = {}
    for r,v in phi.items():
        for l in range(3):
            i,j = (l+1)%3, (l+2)%3
            key = (l,r[l])
            out[key] = out.get(key,0)+v*t[i][r[i]]*t[j][r[j]]
    return all(x%q==0 for x in out.values())


def verify(terms,q,dims,phi,target):
    check(all(killed(t,phi,q) for t in terms))
    pairing = 0
    for r in product(*(range(n) for n in dims)):
        d = sum(x[r[0]]*y[r[1]]*z[r[2]] for x,y,z in terms) - int(r in target)
        check(d%q==0)
        pairing += phi.get(r,0)*(d//q)
    check(pairing%q!=0)
    return pairing%q


def tensor(t,dims,q):
    nz = [[(j,c) for j,c in enumerate(v) if c] for v in t]
    a=b=0
    for (i,u),(j,v),(k,w) in product(*nz):
        bit = 1 << ((i*dims[1]+j)*dims[2]+k)
        s = u*v*w%q
        if s==1:
            a |= bit
        elif s==2:
            b |= bit
    return a,b


def insert(pivots,q,a,b):
    while a|b:
        i = (a|b).bit_length()-1
        if b>>i:
            a,b=b,a
        if i not in pivots:
            pivots[i]=(a,b)
            return True
        d,c = pivots[i]
        if q==2:
            a ^= d
        else:
            a,b = (a&~(c|d))|(c&~(a|b))|(b&d), (b&~(c|d))|(d&~(a|b))|(a&c)
    return False


def tangent(pivots,q,T,D,modes=(0,1,2)):
    for t in T:
        for i in modes:
            for k in range(D[i]):
                v=t[:i]+(unit(D[i],k),)+t[i+1:]
                insert(pivots,q,*tensor(v,D,q))


def carry(T,D,q,M):
    a=b=0
    for i,r in enumerate(product(*(range(n) for n in D))):
        d=sum(x[r[0]]*y[r[1]]*z[r[2]] for x,y,z in T)-int(r in M)
        check(d%q==0)
        v=(d//q)%q
        if v==1:
            a |= 1<<i
        if v==2:
            b |= 1<<i
    return a,b


def multiples(x,c,q):
    return tuple(z*c%q for z in x)


def changes(T,q):
    directions=[(1,h) for h in range(q)]+[(0,1)]
    for i,j in combinations(range(len(T)),2):
        for k in range(3):
            x,y=T[i],T[j]
            c=next((t for t in range(1,q) if multiples(x[k],t,q)==y[k]),0)
            if not c:
                continue
            m,n=(k+1)%3,(k+2)%3
            U,V=x[m],y[m]
            W,Z=x[n],multiples(y[n],c,q)
            check(all(multiples(U,t,q)!=V and multiples(W,t,q)!=Z for t in range(1,q)))
            def lin(u,v,a,b):
                return tuple((a*s+b*t)%q for s,t in zip(u,v))
            for (a,b),(d,e) in combinations(directions,2):
                if a==e==1 and b==d==0:
                    continue
                inv=pow(a*e-b*d,-1,q)
                r,s=list(x),list(x)
                r[m],s[m]=lin(U,V,a,b),lin(U,V,d,e)
                r[n],s[n]=lin(W,Z,e*inv,-d*inv),lin(W,Z,-b*inv,a*inv)
                yield i,j,k,(normalize(r,q),normalize(s,q))


def one(q):
    D,P,code=SEEDS[q]
    h=q+1
    M={(3*i+j,h*j+k,3*k+i) for i,j,k in product(range(3),range(3),range(h))}
    T=[tuple(tuple(x//(q**k)%q for k in range(n)) for x,n in zip(t,D)) for t in code]
    check(all(t==normalize(t,q) and all(any(v) for v in t) for t in T))
    v=verify(T,q,D,P,M)
    L={}
    for t in T:
        check(insert(L,q,*tensor(t,D,q)))
    J={}
    tangent(J,q,T,D)
    K=carry(T,D,q,M)
    check(insert(J.copy(),q,*K))
    count=same=other=lift=0
    seen=set()
    for (i,j,k),group in groupby(changes(T,q),key=lambda row: row[:3]):
        base={}
        tangent(base,q,[t for l,t in enumerate(T) if l not in (i,j)],D)
        for _,_,_,R in group:
            U=T.copy()
            U[i],U[j]=R
            key=tuple(sorted(U))
            check(key not in seen and key!=tuple(sorted(T)))
            seen.add(key)
            count+=1
            B=base.copy()
            tangent(B,q,R,D)
            E=updated_carry(K,T[i],T[j],R,D,q)
            failed=insert(B,q,*E)
            if all(killed(t,P,q) for t in R):
                check(failed)
                same+=1
            elif failed:
                other+=1
            else:
                lift+=1
    return q,len(T),len(P),v,len(L),len(J),count,same,other,lift


def updated_carry(K,s,t,R,D,q):
    """Add the divided integer difference of the two pairs to K."""
    delta={}
    for sign,term in ((-1,s),(-1,t),(1,R[0]),(1,R[1])):
        nz=[[(i,x) for i,x in enumerate(v) if x] for v in term]
        for (i,u),(j,v),(k,w) in product(*nz):
            loc=(i*D[1]+j)*D[2]+k
            delta[loc]=delta.get(loc,0)+sign*u*v*w
    a,b=K
    for r,d in delta.items():
        check(d%q==0)
        z=(((a>>r)&1)+2*((b>>r)&1)+d//q)%q
        a=(a&~(1<<r))|(int(z==1)<<r)
        b=(b&~(1<<r))|(int(z==2)<<r)
    return a,b


def run():
    results=tuple(one(q) for q in (2,3))
    check(results==((2,43,12,1,43,640,200,78,3,119),
                    (3,56,15,1,56,1057,770,423,20,327)))
    return results


if __name__ == '__main__':
    print(run())
