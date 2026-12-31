"""Independent integer verification of the degree-20 cage upper bound."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

FOLDER = Path(__file__).resolve().parent.parent / 'results' / 'cages'
N, K = 14204, 20

def load(name):
    def unique(items):
        values=dict(items)
        if len(items)!=len(values):
            raise ValueError('duplicate field')
        return values
    def reject(value):
        raise ValueError('noninteger '+str(value))
    return json.loads((FOLDER/name).read_bytes(), object_pairs_hook=unique,
                      parse_float=reject,parse_constant=reject)

def check(ok,reason):
    if not ok:
        raise ValueError(reason)

def exact(a,b,reason):
    def encode(x):
        return json.dumps(x,sort_keys=True,separators=(',',':'))
    check(encode(a)==encode(b),reason)

def structure(obj,claims):
    check(set(obj)=={'rows','cols','colors','degree','order','baseline','girth','search','adjacency'},'witness fields')
    check(set(claims)=={'n','d','g','D','mean','layers','routing','ports','arc_min','arc_max','loads_sha256','spectral'},'claim fields')
    exact([obj['degree'],obj['girth'],obj['order'],obj['baseline']], [20,7,N,14232],'parameters')
    exact([claims['n'],claims['d'],claims['D'],claims['g']],[N,20,6,7],'metric claims')
    tab=load('table.json')
    exact(tab['rows']['20'][2]['order'],obj['baseline'],'comparator')
    check(N<obj['baseline'],'strict upper bound')
    A=obj['adjacency']
    check(len(A)==N,'vertex count')
    for x,row in enumerate(A):
        check(len(row)==20 and all(type(y) is int and 0<=y<N for y in row),'degree')
        check(sorted(set(row))==row and x not in row,'simple graph')
    for x,row in enumerate(A):
        check(all(x in A[y] for y in row),'symmetric edges')
    return A

def extension(obj,A):
    # Recover all incidence blocks and check the projection identity exactly.
    q=19
    rows,cols,labels=obj['rows'],obj['cols'],obj['colors']
    check(all(len(r)==len(set(r))==16 and all(type(x) is int and 0<=x<=q for x in r)
              for r in (rows,cols)),'subgrid')
    check(len(labels)==256 and all(type(x) is int and -1<=x<9 for x in labels),'colors')
    exact(obj['search'],[sum(x>=0 for x in labels),44,10533],'search profile')
    R=sorted(set(range(20))-set(rows))
    S=sorted(set(range(20))-set(cols))
    sub={(r,s):labels[16*i+j] for i,r in enumerate(rows) for j,s in enumerate(cols)}
    coords=[(1,j) for j in range(19)]+[(0,1)]
    def det(i,j):
        (a,b),(c,d)=coords[i],coords[j]
        return (a*d-b*c)%19
    log={pow(2,t,19):t for t in range(18)}
    point_id={}
    for r,(a,b) in enumerate(coords):
        for s,(c,d) in enumerate(coords):
            for x in range(18):
                l=pow(2,x,19)
                point_id[a,b,c*l%19,d*l%19]=360*r+18*s+x
    check(len(point_id)==7200,'distinct points')
    # Enumerate antisymplectic matrices by their nonzero first row and
    # solve the determinant equation for one entry of the second row.
    blocks=[]
    for a in range(19):
        for b in range(19):
            if a!=0:
                pairs=[(c,(b*c-1)*pow(a,-1,19)%19) for c in range(19)]
            elif b!=0:
                pairs=[(pow(b,-1,19),d) for d in range(19)]
            else:
                continue
            for c,d in pairs:
                blocks.append([point_id[u,v,(a*u+b*v)%19,(c*u+d*v)%19] for u,v in coords])
    check(len(blocks)==6840,'matrix count')
    for i,B in enumerate(blocks):
        check(B==A[7200+i],'matrix incidence')
    # Check C C^t on cell indicators. Each outside point projects once
    # to every cell outside its own row and column.
    expected=[{20*b+t for b in range(20) for t in range(20) if r!=b and s!=t}
              for r in range(20) for s in range(20)]
    for x in range(7200):
        seen=set()
        for j in A[x]:
            if 7200<=j<14040:
                for y in blocks[j-7200]:
                    if y!=x:
                        seen.add(y//18)
        check(seen==expected[x//18],'projection on cells')
    retained=[]
    cycles=[]
    current=14040
    for r in range(20):
        walk=[]
        columns=[]
        for s in range(20):
            start=r*360+s*18
            outside=list(range(start,start+18))
            blocks.append(outside+[7200+r,7220+s])
            if (r,s) in sub and sub[r,s]==-1:
                columns.append(s)
                walk.append(current)
                check(A[current][:18]==outside,'retained grid line')
                current+=1
                continue
            for x,p in enumerate(outside):
                if (r,s) in sub:
                    y=next(t for t in range(x%2,18,2) if (t+x)%9==sub[r,s])
                    if y==x:
                        y=(x+9)%18
                else:
                    if r in R:
                        index=R.index(r)
                        z=x+log.get(det(s,S[index]),0)
                    else:
                        index=S.index(s)
                        z=log[det(r,R[index])]-x
                    step=1+2*index
                    period=6 if step==3 else 2
                    y=(x+(step if z%period<period//2 else -step))%18
                check(start+y in A[p],'matching')
        if walk:
            check(len(walk)>=7,'cycle length')
            for i,v in enumerate(walk):
                check(walk[i-1] in A[v],'row cycle')
            cycles.append(len(walk))
            retained.append(columns)
    check(sum(len(t)==16 for t in retained)>=2 and max(cycles)==16,'extremal cycle rows')
    check(current==N and min(cycles)==7,'seven-cycle')
    stars=[0]*7240
    degrees=[0]*7240
    for B in blocks:
        check(len(set(B))==20,'incidence block')
        mask=sum(1<<x for x in B)
        for x in B:
            stars[x]|=mask
            degrees[x]+=1
    check(all(x==20 for x in degrees),'incidence regularity')
    check(all(s.bit_count()==381 for s in stars),'point intersections')
    for B in blocks:
        total=0
        for x in B:
            total|=stars[x]
        check(total.bit_count()==7240,'incidence coverage')
    return cycles

def sturm(poly,points):
    # Coefficients are in increasing powers, exact Euclidean remainders.
    p=list(map(Fraction,poly))
    seq=[p,[i*p[i] for i in range(1,len(p))]]
    while len(seq[-1])>1:
        v,w=seq[-2][:],seq[-1]
        while len(v)>=len(w):
            c=v[-1]/w[-1]
            for j in range(1,len(w)+1):
                v[-j]-=c*w[-j]
            while v and v[-1]==0:
                v.pop()
        check(v,'squarefree polynomial')
        seq.append([-x for x in v])
    def variations(t):
        signs=[]
        for p in seq:
            val=0
            for c in reversed(p):
                val=t*val+c
            if val:
                signs.append(val>0)
            elif p==seq[0]:
                raise ValueError('isolation endpoint')
        return sum(x!=y for x,y in zip(signs,signs[1:]))
    return list(map(variations,points))

def spectral(info):
    # Positive singular values on the full incidence geometry.
    changes=sturm([0,15200,0,-438,0,1],[-21,-19,-7,-6,-1,1,6,7,19,21])
    check(all(x-y==(i%2==0) for i,(x,y) in enumerate(zip(changes,changes[1:]))),'incidence Sturm counts')
    # Eliminate theta from theta^4 - 4 theta^2 + 2 = 0 and
    # theta = (z^3 - 38z)/(z^2 - 20). This factor occurs on the graph.
    def mul(P,Q):
        result=[0]*(len(P)+len(Q)-1)
        for i,x in enumerate(P):
            for j,y in enumerate(Q):
                result[i+j]+=x*y
        return result
    A,B=[0,-38,0,1],[-20,0,1]
    C,D=mul(A,A),mul(B,B)
    polynomial=[x-4*y+2*z for x,y,z in zip(mul(C,C),mul(C,D)+[0]*2,mul(D,D)+[0]*4)]
    exact(info['certificate'],polynomial,'spectral factor')
    a,b,c=info['root']
    exact([a,b,c],[669760281,669760282,100000000],'isolation endpoints')
    L,U=Fraction(a,c),Fraction(b,c)
    r,s,t=sturm(polynomial,[L,U,21])
    check(r-s==1 and s==t,'largest root in spectrum')
    theta=lambda z:(z**3-38*z)/(z**2-20)
    check(Fraction(9,5)<theta(L)<theta(U)<2,'cycle eigenvalue')
    check(L-1-38/L>0,'off the constant subspace')
    alpha=L-20/L
    beta,gamma=alpha-18/(L-2),alpha-1
    check(gamma>0,'deleted-cell variance')
    for h in range(7,17):
        diag=beta+h/L
        other=gamma+(20-h)/L
        check(diag>0 and diag*other>h*(20-h)/L**2,'row means')
    exact(info['negated_min_polynomial'],[40,-38,-2,1],'negative endpoint polynomial')
    a,b,c=info['negated_min_root']
    exact([a,b,c],[675108949,675108950,100000000],'negative isolation endpoints')
    T,W=Fraction(a,c),Fraction(b,c)
    r,s,t=sturm(info['negated_min_polynomial'],[T,W,21])
    check(r-s==1 and s==t and U<T and W**2<76,'negative endpoint and spectral bound')
    exact(info['lambda2_upper'],str(U),'lambda2')
    h=(20-U)/2
    exact(info['expansion_lower'],str(h),'expansion')
    cut=h*(N//2)
    exact(info['bisection_lower'],-(-cut.numerator//cut.denominator),'bisection')

def distances(A,claims):
    layers=[[1<<v for v in range(N)]]
    hist=[N]
    while sum(hist)<N*N:
        prev=layers[-1]
        current=[]
        for x,row in enumerate(A):
            reachable=prev[x]
            for y in row:
                reachable |=prev[y]
            current.append(reachable)
        new=sum(map(int.bit_count,current))-sum(hist)
        check(new>0 and len(layers)<=6,'diameter and connectivity')
        hist.append(new)
        layers.append(current)
    check(all(x.bit_count()==7621 for x in layers[3]),'girth lower bound')
    check(layers[4][0].bit_count()!=layers[4][200].bit_count(),'unequal shells')
    exact(len(hist)-1,claims['D'],'diameter')
    exact(hist,claims['layers'],'histogram')
    exact(str(Fraction(sum(i*v for i,v in enumerate(hist)),N*(N-1))),claims['mean'],'mean')
    return layers

def routes(A,claims,layers):
    # Each bit position is a destination. Weight is one plus the incoming
    # route multiplicity, held in binary planes. Work toward the destination.
    loads=[[0]*20 for _ in range(N)]
    incoming=[[] for _ in range(N)]
    for d in range(len(layers)-1,0,-1):
        low,high=layers[d-1:d+1]
        next_in=[[] for _ in range(N)]
        for x,row in enumerate(A):
            pending=high[x]^low[x]
            if not pending:
                continue
            planes=incoming[x]
            for j,y in enumerate(row):
                subset=pending & low[y]
                if not subset:
                    continue
                pending ^=subset
                extra=next_in[y]
                total=subset.bit_count()
                carry=subset
                for i,plane in enumerate(planes):
                    a=plane & subset
                    total+=a.bit_count()<<i
                    if d>1 and (carry or a):
                        if len(extra)<=i:
                            extra.extend([0]*(i+1-len(extra)))
                        b=extra[i]
                        extra[i]=a^b^carry
                        carry=(a&b)|((a^b)&carry)
                if d>1:
                    i=len(planes)
                    while carry:
                        if len(extra)<=i:
                            extra.extend([0]*(i+1-len(extra)))
                        b=extra[i]
                        extra[i]=b^carry
                        carry &=b
                        i+=1
                loads[x][j]+=total
                if not pending:
                    break
            check(not pending,'missing port')
        incoming=next_in
    return loads

def verify_loads(claims,loads):
    exact(claims['routing'],'least adjacent vertex closer to destination','routing rule')
    exact(list(map(sum,zip(*loads))),claims['ports'],'port loads')
    exact([min(map(min,loads)),max(map(max,loads))],[claims['arc_min'],claims['arc_max']],'arc extrema')
    digest=sha256(json.dumps(loads,separators=(',',':')).encode()).hexdigest()
    exact(digest,claims['loads_sha256'],'all arc loads')

def obstruction():
    # One bit per choice of the second vertex removed. Bit n means no
    # second deletion. Prove that one deficit cannot be filled at all.
    cases=0
    for item in load('bases.json'):
        n=item['order']
        d,g=item['k'],item['g']
        if (d,g) not in {(4,9),(4,10),(8,5),(9,5),(12,5)}:
            continue
        code=list(map(lambda t:ord(t)-63,item['first']))
        check(code[0]==63 and 4096*code[1]+64*code[2]+code[3]==n,'graph6')
        A=[[] for _ in range(n)]
        bit=0
        for y in range(n):
            for x in range(y):
                if code[4+bit//6]&(32>>(bit%6)):
                    A[y].append(x)
                    A[x].append(y)
                bit+=1
        check(all(len(B)==d for B in A),'base degree')
        near=[sum(1<<u for u in B) for B in A]
        for y,neigh in enumerate(A):
            pending=(1<<y)-1
            if d%2==0:
                pending|=1<<n
            need=near[:]
            for b in neigh:
                need[b]=pending&~(1<<b)
            need[y]=0
            for root in reversed(neigh):
                if not pending:
                    break
                possible=pending&~(1<<root)
                reached=[0]*n
                reached[root]=possible
                for _ in range(g-2):
                    after=reached[:]
                    for b,nb in enumerate(A):
                        if b==y:
                            continue
                        order=reached[b]
                        for z in nb:
                            order|=reached[z]
                        after[b]=order&~(1<<b)
                    reached=after
                for b,mask in enumerate(need):
                    possible&=(~mask|reached[b])
                pending^=possible
            check(not pending,'missing obstruction')
        cases+=n*(n+1)//2
    check(cases==116547,'excision count')
    return cases

def mutations(obj,claims,computed):
    A=obj['adjacency']
    bad=0
    def reject(test,*args):
        nonlocal bad
        try:
            test(*args)
        except ValueError:
            bad+=1
        else:
            raise ValueError('mutation accepted')
    row=A[0]
    for changed in (row[1:],[0]+row[1:],[row[1]]+row[1:]):
        reject(structure,dict(obj,adjacency=[changed]+A[1:]),claims)
    reject(structure,obj,dict(claims,D=7))
    reject(structure,obj,dict(claims,g=6))
    reject(structure,dict(obj,order=N-1),claims)
    reject(structure,dict(obj,baseline=N),claims)
    reject(structure,dict(obj,automorphisms=[]),claims)
    for field,value in (('root',[669760282,669760283,100000000]),('bisection_lower',47238),
                        ('expansion_lower','6'),('lambda2_upper','8')):
        reject(spectral,{**claims['spectral'],field:value})
    reject(verify_loads,dict(claims,ports=claims['ports'][::-1]),computed)
    reject(verify_loads,dict(claims,loads_sha256='f'*64),computed)
    check(bad==14,'mutation count')
    return bad

def main():
    obj=load('regular_20_7.json')
    claims=load('quality_20_7.json')
    A=structure(obj,claims)
    extension(obj,A)
    spectral(claims['spectral'])
    layers=distances(A,claims)
    loads=routes(A,claims,layers)
    verify_loads(claims,loads)
    count=mutations(obj,claims,loads)
    print(f'Cage checks rejected {count}/{count} mutations and ruled out {obstruction()} excisions')
    print('Cage upper bound (20,7) 14204, diameter 6, girth 7, mean '+claims['mean']+', cut at least 47237')

if __name__=='__main__':
    main()
