"""Exact audit A. Integer edge vectors, rooted invariants, and orbit counts."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations
from math import factorial, comb
from pathlib import Path
import json
import sys

ROOT=Path(__file__).resolve().parent

class Rejected(Exception):
    pass

def require(cond, reason):
    if not cond:
        raise Rejected(reason)

def invalid(*args):
    raise Rejected('nonintegral data')

def load(name):
    def unique(pairs):
        d=dict(pairs)
        require(len(d)==len(pairs),'repeated key')
        return d
    return json.loads(Path(name).read_text(),parse_float=invalid,parse_constant=invalid,
                      object_pairs_hook=unique)

def plain(x):
    if type(x)==list:
        for y in x:plain(y)
    elif type(x)==dict:
        for v in x.values():plain(v)
    else:require(type(x) in (str,int),'bad type')

def graph(s):
    require(type(s)==str and len(s)%2==0 and s and set(s)<=set('01234567'),'graph code')
    g=tuple(zip(map(int,s[::2]),map(int,s[1::2])))
    require(g==tuple(sorted(set(g))) and all(x<y for x,y in g),'edge syntax')
    require(set(map(int,s))==set(range(int(max(s))+1)),'isolate')
    return g

def rows(g):
    a=[0]*(1+max(y for x,y in g))
    for x,y in g:
        a[x]|=1<<y
        a[y]|=1<<x
    return a

def connected(g):
    a=rows(g)
    r=1
    while True:
        t=r
        for i,line in enumerate(a):
            if r>>i&1:t|=line
        if t==r:return r==(1<<len(a))-1
        r=t

def automorphisms(g):
    return auto(tuple(sorted(g)))

@lru_cache(None)
def auto(g):
    a=rows(g)
    n=len(a)
    deg=[r.bit_count() for r in a]
    order=[]
    while len(order)<n:
        order.append(max((i for i in range(n) if i not in order),
                         key=lambda i:(sum(a[i]>>j&1 for j in order),deg[i])))
    options=[sum(1<<j for j in range(n) if deg[i]==deg[j]) for i in range(n)]
    p=[-1]*n
    orbit=set()
    def go(k,unused):
        if not unused:
            orbit.add(p[0])
            return 1
        u=order[k]
        pool=unused&options[u]
        for j in order[:k]:
            pool&=a[p[j]] if a[u]>>j&1 else ~a[p[j]]
            if not pool:return 0
        count=0
        while pool:
            b=pool&-pool
            pool^=b
            p[u]=b.bit_length()-1
            count+=go(k+1,unused^b)
        return count
    return [go(0,(1<<n)-1),int(len(orbit)==n)]

@lru_cache(None)
def invariant(g):
    a=rows(g)
    return tuple(sorted(bytes([x.bit_count()]+sorted(((x>>i&1)<<6)+8*y.bit_count()+(x&y).bit_count()
                      for i,y in enumerate(a) if y)) for x in a if x))

def isomorphic(g,h):
    a,b=rows(g),rows(h)
    n=len(a)
    if n!=len(b) or len(g)!=len(h):return False
    if sorted(x.bit_count() for x in a)!=sorted(x.bit_count() for x in b):return False
    order=sorted(range(n),key=lambda i:(-a[i].bit_count(),i))
    p=[-1]*n
    def go(k,used):
        if k==n:return True
        u=order[k]
        for v in range(n):
            if used>>v&1 or b[v].bit_count()!=a[u].bit_count():continue
            if all((a[u]>>order[j]&1)==(b[v]>>p[order[j]]&1) for j in range(k)):
                p[u]=v
                if go(k+1,used|(1<<v)):return True
                p[u]=-1
        return False
    return go(0,0)

def panel_template(name):
    if name[0].isdigit():
        t,k=int(name[0]),int(name[-1])
        return tuple((u,v) for u,v in combinations(range(t*k),2) if u//k==v//k)
    if name[0]=='C':
        m=int(name[1:])
        return tuple(sorted(tuple(sorted((i,(i+1)%m))) for i in range(m)))
    if name=='K23':
        return tuple((u,v) for u in (0,1) for v in (2,3,4))
    if name=='K33':
        return tuple((u,v) for u in (0,1,2) for v in (3,4,5))
    if name=='K3+K2':
        return ((0,1),(0,2),(1,2),(3,4))
    if name=='Petersen':
        V=list(combinations(range(5),2))
        return tuple((i,j) for i,j in combinations(range(10),2) if set(V[i]).isdisjoint(V[j]))
    if name=='Q3':
        return tuple((i,j) for i,j in combinations(range(8),2) if bin(i^j).count('1')==1)
    if name=='diamond':
        return ((0,1),(0,2),(0,3),(1,2),(1,3))
    if name=='prism':
        return ((0,1),(0,2),(1,2),(3,4),(3,5),(4,5),(0,3),(1,4),(2,5))
    if name=='rigid':
        return ((0,1),(0,2),(1,2),(1,5),(2,3),(3,4))
    raise Rejected('panel template')

LONG_TEMPLATES={
    'A':((0,1),(1,2)),
    'B':((0,1),(1,2),(2,3)),
    'C':((0,1),(0,2),(0,3)),
    'D':((0,1),(1,2),(2,3),(3,4)),
    'E':((0,1),),
    'F':((0,1),(0,2),(0,3),(0,4)),
    'G':((0,1),(0,2),(0,3),(3,4)),
    'T':((0,1),(0,2),(1,2)),
}

def long_template(label):
    edges=[]
    offset=0
    for ch in sorted(label):
        part=LONG_TEMPLATES[ch]
        edges.extend((u+offset,v+offset) for u,v in part)
        offset+=1+max(max(e) for e in part)
    return tuple(sorted(edges))

def witness(h,host,D):
    require(type(D)==list, "deletions")
    return check_pair_list(h,host,tuple(D))

@lru_cache(None)
def check_pair_list(h,host,vec):
    D=list(vec)
    target=graph(h)
    g=graph(host)
    r=len(g)
    require(type(D)==list and D==sorted(set(D)) and all(type(i)==int and 0<=i<1<<r for i in D),'mask')
    require(Fraction(len(D),1<<r)>Fraction(1,1<<len(target)),'density')
    legal=set()
    for perm in permutations(range(len(rows(g))),len(rows(target))):
        sub={tuple(sorted((perm[x],perm[y]))) for x,y in target}
        if sub.issubset(g):
            legal.add(sum(1<<j for j,edge in enumerate(g) if edge in sub))
    for a in D:
        for b in D:
            require(any(not (x&(a|b)) for x in legal),'intersection')
    return len(D)**2

def matching_checks(w):
    I=[1,1]
    for i in range(2,34):
        I.append(I[-1]+(i-1)*I[-2])
    n=14
    m=7
    full=set(combinations(range(n),2))
    L={(i,i+m) for i in range(m)}
    for i in range(n):
        j=(i//m)*m+(i+1)%m
        L.add(tuple(sorted((i,j))))
    H=full-L
    require(connected(H) and automorphisms(H)==[28,1],'prism symmetry')
    require(w['base']==dict(m=m,vertices=n,edges=len(H),group=28,matchings=I[n],
            barrier=1<<len(L),pairs=I[n]**2),'prism data')
    require(all(I[2*i]<=8**i for i in range(1,7)) and I[14]>8**7,'cubic cutoff')
    require(Fraction(I[14],1<<91)>Fraction(1,1<<70),'strict')
    # All pairs by unordered component type. A doubled edge is a single P2.
    kinds=[(0,k) for k in range(4,n+1,2)]+[(1,k) for k in range(1,n+1)]
    def partition(t,lo):
        if not t:yield ()
        for i in range(lo,len(kinds)):
            if kinds[i][1]<=t:
                for tail in partition(t-kinds[i][1],i):
                    yield (kinds[i],)+tail
    count=pairs=0
    for shape in partition(n,0):
        use=0
        denom=1
        colors=factorial(n)
        edges=set()
        used=[]
        for desc,num in Counter(shape).items():denom*=factorial(num)
        for path,size in shape:
            if not path:
                j=use+size//2
                line=list(range(use,j))+list(range(m+j-1,m+use-1,-1))
                use=j
                denom*=2*size
                colors*=2
                edges.add(tuple(sorted((line[-1],line[0]))))
                used.extend(line)
                edges.update(tuple(sorted(e)) for e in zip(line,line[1:]))
        line=list(range(use,m))+list(range(n-1,m+use-1,-1))
        for path,size in shape:
            if path:
                seg=line[:size]
                line=line[size:]
                used.extend(seg)
                edges.update(tuple(sorted(e)) for e in zip(seg,seg[1:]))
                if size>=2:
                    denom*=2
                    colors*=3 if size==2 else 2
        require(edges<=L and sorted(used)==list(range(n)) and colors%denom==0,'packing')
        count+=1
        pairs+=colors//denom
    require(pairs==I[n]**2,'ordered pairs')
    s=32
    sq={(u,v) for u,v in combinations(range(s),2) if min(v-u,s+u-v)<=2}
    h=set(combinations(range(s),2))-sq
    require(connected(h) and automorphisms(sq)==[64,1],'square group')
    require(w['square']==dict(vertices=s,edges=len(h),group=64,matchings=I[s]),'square data')
    for k in range(1,s+1):
        line=list(range(0,k,2))+list(reversed(range(1,k,2)))
        require(sorted(line)==list(range(k)) and (k<3 or
            all(tuple(sorted(e)) in sq for e in zip(line,line[1:]+line[:1]))),'segment')
    require(all(I[k]<=4**k for k in range(1,s)) and I[s]>4**s and I[s+1]>4**(s+1),'quartic cutoff')
    return count

@lru_cache(None)
def block_pairs(t):
    for j in range(1,4):
        family=[bits for bits in range(1<<(t+2*j)) if bits.bit_count()>=t+j]
        require(all((x&y).bit_count()>=t for x in family for y in family),'copy threshold')


def panels(w):
    data=w['panels']
    require(set(data)==set('C4 C5 C6 C7 C8 K23 K33 K3+K2 prism Q3 Petersen diamond rigid'.split())|
            {f'{i}K{k}' for k in (2,3,4) for i in range(1,7 if k==2 else 4)},'panel list')
    for name,r in data.items():
        g=tuple(map(tuple,r['h']))
        require(g==tuple(sorted(set(g))) and all(0<=u<v<13 for u,v in g),'panel graph')
        require(automorphisms(g)==r['group'],'panel automorphisms')
        require(isomorphic(g,panel_template(name)),'panel template')
        t=r['copies']
        require(t==(int(name[0]) if name[0].isdigit() else 1),'copies')
        if name[0].isdigit():
            k=int(name[-1])
            require(g==tuple((u,v) for u,v in combinations(range(t*k),2) if u//k==v//k),'cliques')
        block_pairs(t)
        ratios=[]
        for i in (1,2,3):
            q=Fraction(i,4)**(len(g)//t)
            ratios.append([str(sum(comb(t+2*j,k)*q**k*(1-q)**(t+2*j-k)
                                    for k in range(t+j,t+2*j+1))/q**t) for j in (1,2,3)])
        require(ratios==r['ratios'],'bias')
    E=list(combinations(range(4),2))
    MM=[(1<<i)|(1<<j) for i,j in combinations(range(6),2) if not set(E[i])&set(E[j])]
    controls=[]
    for t in (3,4,5,6):
        f=[x for x in range(64) if x.bit_count()>=t]
        ok=all(any(x&y&m==m for m in MM) for x in f for y in f)
        require(ok==(t>=5),'K4 control')
        controls.append(len(f))
    require(controls==w['controls'],'threshold count')
    require(w['extras'].keys()=={'seven'},'extra')
    name,host,masks=w['extras']['seven']
    target=graph(name)
    g=graph(host)
    require(isomorphic(target,((0,1),(2,3))),'seven target')
    require(len(rows(g))==7 and isomorphic(g,((0,1),(1,2),(2,3),(3,4),(0,4),(5,6))),'seven host')
    require(type(masks) is list and len(masks)==17 and len(g)==6,'seven rule')
    return witness(name,host,masks)

def forest_code(edges):
    # Unrooted trees by minimizing the rooted parenthesis word. Also allow triangles.
    links=defaultdict(set)
    for u,v in edges:
        links[u].add(v)
        links[v].add(u)
    def tree(x,y):
        return '('+''.join(sorted(tree(z,x) for z in links[x] if z!=y))+')'
    V=set(links)
    code=[]
    while V:
        comp={min(V)}
        while True:
            old=len(comp)
            comp|=set.union(*(links[i] for i in comp))
            if len(comp)==old:break
        V-=comp
        e=sum(len(links[i]) for i in comp)//2
        if e==len(comp)-1:code.append(min(tree(i,None) for i in comp))
        else:
            require(e==len(comp)==3,'component')
            code.append('T')
    return tuple(sorted(code))

@lru_cache(None)
def extension(h,g,info):
    require(len(g)==len(h)+2 and len(h) in (5,6) and len(rows(h))>=9,'extension size')
    require(automorphisms(h)==list(info),'component group')
    tag=forest_code(h)
    for x in (0,1,2,4,8):
        for y in (0,1,2,4,8):
            pool=[e for i,e in enumerate(g[::-1]) if not (x|y)>>i&1]
            require(any(forest_code(z)==tag for z in combinations(pool,len(h))),'long intersection')
    require(Fraction(5,2**len(g))>Fraction(1,2**len(h)),'long density')
    return tag

def long_cases(w):
    seen=set()
    for label,(h,g,meta) in w['long'].items():
        for z in (h,g):
            require(z==sorted(z) and len(set(map(tuple,z)))==len(z) and
                    all(0<=x<y<17 for x,y in z),'long graph')
        require(isomorphic(tuple(map(tuple,h)),long_template(label)),'long label')
        seen.add(extension(tuple(map(tuple,h)),tuple(map(tuple,g)),tuple(meta)))
    require(len(seen)==len(w['long'])==14,'large orders')
    return 25*len(seen)

@lru_cache(None)
def character_audit():
    # A tight local K4-minus-edge face. Direct unnormalized Walsh transform.
    fs=[(32*int(s in (0,63))-1)*(-1)**s.bit_count() for s in range(64)]
    spectrum=[]
    for t in range(64):
        spectrum.append(sum(z*(-1)**(s&t).bit_count() for s,z in enumerate(fs)))
    require(spectrum==[64*int(t.bit_count()%2==0 and t!=63) for t in range(64)],'local transform')
    # Character cancellation on each free five-coordinate face.
    for j in range(6):
        gap=1<<j
        for base in (0,gap):
            for t in range(64):
                total=sum((-1)**((s&t).bit_count()+s.bit_count()) for s in range(64) if s&gap==base)
                expect=32*(-1)**((base&t).bit_count()+base.bit_count()) if t|gap==63 else 0
                require(total==expect,'character sum')
    edges=list(combinations(range(6),2))
    position=0
    for x in (2,3):
        for y in (4,5):
            block=sum(1<<i for i,(a,b) in enumerate(edges) if {a,b}<={0,1,x,y})
            holes=[block^(1<<i) for i in range(15) if block>>i&1]
            forced=set()
            for m in holes:
                v=m
                while v:
                    forced.add(position^v)
                    v=(v-1)&m
            require(len(forced)==62 and position^block not in forced,'propagation')
            position^=block
    cycle=sum(1<<i for i,(x,y) in enumerate(edges) if x in (2,3) and y in (4,5))
    require(position==cycle and cycle.bit_count()==4,'diamond obstruction')
    return [len(forced),position.bit_count(),sum(bool(a) for a in spectrum)]

def check(w,q):
    plain(w)
    plain(q)
    require(character_audit()==w.get('diamond_test'),'diamond test')
    require(set(w)=={'base','square','controls','groups','panels','extras','degree_cases','long','diamond_test'},'fields')
    require(set(q)=={'targets','hosts','catalogue','hits','searches'},'survey fields')
    require(w['groups'].keys()==q['targets'].keys() and len(w['groups'])==99,'targets')
    for k,a in w['groups'].items():
        require(automorphisms(graph(k))==a,'target automorphisms')
    require(len(q['hits'])==31 and q['hits'].keys()<=w['groups'].keys(),'hit list')
    require(w['degree_cases']==degree_cases(),'degree table')
    total=sum(witness(k,*v) for k,v in q['hits'].items())
    result=total+panels(w)+long_cases(w)
    require(result==3542,'pair total')
    return result,matching_checks(w)

def burnside():
    prev=[0]*11
    out={}
    for n in range(1,9):
        edges=list(combinations(range(n),2))
        totals=[0]*11
        hist=Counter()
        for p in permutations(range(n)):
            left=set(edges)
            lens=[]
            while left:
                a,b=left.pop()
                i,j=p[a],p[b]
                length=1
                while (min(i,j),max(i,j))!=(a,b):
                    left.remove((min(i,j),max(i,j)))
                    i,j=p[i],p[j]
                    length+=1
                lens.append(length)
            hist[tuple(sorted(lens))]+=1
        for lengths,mult in hist.items():
            poly=[mult]+[0]*10
            for d in lengths:
                for j in range(10,d-1,-1):poly[j]+=poly[j-d]
            for j,y in enumerate(poly):totals[j]+=y
        require(all(x%factorial(n)==0 for x in totals),'Burnside')
        now=[x//factorial(n) for x in totals]
        if n>=2:out[str(n)]=[a-b for a,b in zip(now[1:],prev[1:])]
        prev=now
    return out

@lru_cache(None)
def test(facets,swap):
    d=facets[0].bit_count()
    goal=1<<d
    # maximal omissions have d bits. A strict improvement cannot use one.
    allm=set(facets)
    for m in facets:
        y=m
        while y:
            y=(y-1)&m
            allm.add(y)
    if len(allm)-len(facets)<=goal:return False
    cells=[]
    for a in sorted(allm-set(facets),key=int.bit_count):
        b=sum(s for j,s in enumerate(swap) if a>>j&1) if swap else a
        if b>=a and a|b in allm:cells.append((a,b))
    adj=[0]*len(cells)
    weights=[1+(a!=b) for a,b in cells]
    for i,(a,b) in enumerate(cells):
        for j in range(i):
            u,v=cells[j]
            if (a|u) in allm and (b|u) in allm:
                adj[i]|=1<<j
                adj[j]|=1<<i
    # pivoted Bron-Kerbosch. Every maximal clique meets P minus N(pivot).
    def visit(pool,need):
        if need<=0:return True
        if pool.bit_count()*(2 if swap else 1)<need:return False
        pivot=(pool&-pool).bit_length()-1
        branch=pool&~adj[pivot]
        while branch:
            b=branch&-branch
            i=b.bit_length()-1
            if visit(pool&adj[i],need-weights[i]):return True
            pool^=b
            branch^=b
        return False
    return visit((1<<len(cells))-1,goal+1)

def survey(q):
    sizes=burnside()
    require(q['hosts']==sizes,'host totals')
    seen=set()
    bysize=Counter()
    T={invariant(graph(h)):h for h in q['targets']}
    require(len(T)==99,'signatures')
    targets={k:[0,0,0] for k in T.values()}
    results={str(i):dict(tested=0,hits=0,orbits=0,orbitHits=0) for i in range(3,9)}
    wins=set()
    for s in q['catalogue']:
        g=graph(s)
        n=len(rows(g))
        e=len(g)
        require(e<=10 and invariant(g) not in seen,'duplicate host')
        seen.add(invariant(g))
        bysize[n,e]+=1
        r=results.get(str(n))
        swap=()
        for x,y in combinations(range(n),2):
            p={x:y,y:x}
            trans=[tuple(sorted((p.get(u,u),p.get(v,v)))) for u,v in g]
            if trans!=list(g) and set(trans)==set(g):
                swap=tuple(1<<g.index(z) for z in trans)
                break
        for d in (2,3,4):
            if not 1<=e-d<=6:continue
            table=defaultdict(list)
            for erased in combinations(range(e),d):
                f=tuple(v for j,v in enumerate(g) if j not in erased)
                table[T[invariant(f)]].append(sum(1<<j for j in erased))
            for h,ms in table.items():
                targets[h][d-2]+=1
                r['tested']+=1
                if len(ms)<2:continue
                ms=tuple(ms)
                ok=test(ms,())
                if ok:
                    wins.add(h)
                    r['hits']+=1
                if swap:
                    r['orbits']+=1
                    if ok and test(ms,swap):r['orbitHits']+=1
    require(all(nums==[bysize[int(n),e] for e in range(1,11)] for n,nums in sizes.items()),'host counts')
    require(targets==q['targets'] and results==q['searches'] and wins==q['hits'].keys(),'clique census')

@lru_cache(None)
def degree_cases():
    from itertools import combinations_with_replacement
    answer={}
    for d in (2,3,4):
        for p in range(d+1):
            for r in ([0] if not p else range(2,d+1)):
                if p*r>2*d or (p>=2 and r>=3):continue
                stats=[]
                for h in range(2*d-p*r+1):
                    V=range(h+p)
                    edges=list(combinations(V,2))
                    if len(edges)<d:continue
                    allowed=defaultdict(list)
                    for idx in combinations(range(len(edges)),d):
                        degrees=Counter(x for i in idx for x in edges[i])
                        seq=tuple(degrees[v] for v in V)
                        allowed[seq].append(sum(1<<i for i in idx))
                    for parts in combinations_with_replacement(range(1,d+1),h):
                        if sum(parts)!=2*d-p*r:continue
                        b=parts+(0,)*p
                        masks=set()
                        for U in combinations(V,p):
                            seq=tuple(b[i]+r*(i in U) for i in V)
                            masks.update(allowed.get(seq,()))
                        if masks:
                            require(not test(tuple(sorted(masks)),()),'degree relaxation')
                            stats.append(len(masks))
                answer[str(d)+str(r)+str(p)]=sorted(stats)
    return answer

def main(args):
    q=load(ROOT/'survey.json')
    w=load(ROOT/'witnesses.json')
    if args==['--batch']:
        for line in sys.stdin:
            try:
                x,y=json.loads(line,parse_float=invalid,parse_constant=invalid)
                check(x,y)
                print('ACCEPT')
            except Rejected:
                print('REJECT')
        return
    require(not args,'arguments')
    small,classes=check(w,q)
    survey(q)
    print('A PASS |',small,'explicit pairs |',classes,'union types | 5714394630400 prism pairs | 41 degree cases | Fourier test | 1500 hosts | 47132 decisions')
if __name__=='__main__':
    main(sys.argv[1:])
