"""Second audit. Unordered edge sets, explicit injection search, integer recurrences."""
import json
import sys
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, factorial, gcd
from pathlib import Path
from fractions import Fraction

HERE=Path(__file__).parent

class Defect(Exception):
    pass

def must(ok):
    if not ok:raise Defect('certificate mismatch')

def refuse(number):
    raise Defect('number')

def parse(line):
    def build(kv):
        obj={}
        for name,item in kv:
            must(name not in obj)
            obj[name]=item
        return obj
    obj=json.loads(line,parse_float=refuse,parse_constant=refuse,object_pairs_hook=build)
    todo=[obj]
    while todo:
        obj1=todo.pop()
        if isinstance(obj1,list):todo.extend(obj1)
        elif isinstance(obj1,dict):todo.extend(obj1.values())
        else:must(type(obj1) is int or isinstance(obj1,str))
    return obj

def readcode(word):
    must(isinstance(word,str) and word.isascii() and word.isdecimal() and len(word)%2==0)
    E=tuple((int(word[i]),int(word[i+1])) for i in range(0,len(word),2))
    must(list(E)==sorted(set(E)) and all(a<b<8 for a,b in E))
    must(set(word)==set('01234567'[:1+int(max(word))]))
    return E

def neighbors(E):
    table={}
    for a,b in E:
        table.setdefault(a,set()).add(b)
        table.setdefault(b,set()).add(a)
    return table

def pieces(E):
    graph=neighbors(E)
    spare=set(graph)
    while spare:
        island=set()
        queue={min(spare)}
        while queue:
            x=queue.pop()
            island.add(x)
            queue.update(graph[x]-island)
        spare-=island
        yield tuple(edge for edge in E if edge[0] in island)

def injections(E,F):
    s=neighbors(E)
    t=neighbors(F)
    if len(t)<len(s):return
    mapped={}
    def build(left,idle):
        if not left:
            yield dict(mapped)
            return
        u=max(left,key=lambda x:(len(s[x]&mapped.keys()),len(s[x]),-x))
        choices=idle
        for z in s[u]:
            if z in mapped:choices=choices&t[mapped[z]]
        for v in choices:
            if len(t[v])>=len(s[u]):
                mapped[u]=v
                yield from build(left-{u},idle-{v})
                del mapped[u]
    yield from build(set(s),set(t))

def isomorphic(E,F):
    return (len(neighbors(E))==len(neighbors(F)) and len(E)==len(F)
            and next(injections(E,F),None) is not None)

def panel_template(name):
    if name[0].isnumeric():
        t,k=int(name[0]),int(name[2])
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
    raise Defect('panel template')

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

@cache
def group(E):
    types=[]
    for piece in pieces(E):
        for slot in types:
            if len(piece)==len(slot[0]) and len(neighbors(piece))==len(neighbors(slot[0])) and next(injections(piece,slot[0]),None):
                slot[1]+=1
                break
        else:types.append([piece,1])
    count=1
    for part,c in types:
        root=part[0][0]
        points=set()
        aut=0
        for bij in injections(part,part):
            points.add(bij[root])
            aut+=1
        count*=aut**c*factorial(c)
    return [count,int(len(types)==1 and points==set(neighbors(part)))]

@cache
def certify(word,core,holes):
    H=readcode(word)
    F=readcode(core)
    must(len(set(holes))==len(holes) and tuple(sorted(holes))==holes)
    must(len(holes)*2**len(H)>2**len(F))
    family=[]
    for missing in holes:
        must(type(missing)==int and 0<=missing<2**len(F))
        digits=bin(missing)[2:].zfill(len(F))[::-1]
        family.append(frozenset(edge for bit,edge in zip(digits,F) if bit=='0'))
    memo={}
    for A in family:
        for B in family:
            common=A&B
            if common not in memo:memo[common]=next(injections(H,common),None)
            must(memo[common] is not None)
    return len(family)*len(family)

def telephone(v):
    return sum(factorial(v)//(factorial(v-2*r)*factorial(r)*2**r) for r in range(v//2+1))

@cache
def distribution(n):
    # Distinguish the component containing the least unused label.
    if n==0:return {():1}
    answer=Counter()
    for k in range(1,n+1):
        possibilities={k:1 if k==1 else 3 if k==2 else factorial(k)}
        if k>=4 and k%2==0:possibilities[-k]=factorial(k-1)
        for signed,mult in possibilities.items():
            for parent,freq in distribution(n-k).items():
                answer[tuple(sorted(parent+(signed,)))]+=comb(n-1,k-1)*freq*mult
    return dict(answer)

@cache
def finite_base():
    # Rails use odd and even labels. Find embeddings without a prescribed packing.
    pr=tuple((i,j) for i,j in combinations(range(14),2)
             if j-i in (2,12) or i//2==j//2)
    dual=tuple(e for e in combinations(range(14),2) if e not in pr)
    must(len(list(pieces(dual)))==1 and group(pr)==[28,1])
    a=neighbors(pr)
    @cache
    def pack(parts,free):
        if not parts:return not free
        k=parts[0]
        if k==1:return all(x==1 for x in parts) and len(free)==len(parts)
        def walk(first,last,unused,r):
            if r==0:
                return (k>0 or first in a[last]) and pack(parts[1:],unused)
            return any(walk(first,w,unused-{w},r-1) for w in a[last]&unused)
        return any(walk(x,x,free-{x},abs(k)-1) for x in free)
    cases=distribution(14)
    for parts in cases:
        must(pack(tuple(sorted(parts,key=lambda x:(x>0,-abs(x)))),frozenset(range(14))))
    total=sum(cases.values())
    must(total==telephone(14)**2 and telephone(14)>2**len(pr))
    must(all(telephone(e)<=2**(3*e//2) for e in range(2,14,2)))
    return dict(m=7,vertices=len(a),edges=len(dual),group=group(pr)[0],matchings=telephone(14),
                barrier=2**len(pr),pairs=total),len(cases)

@cache
def wide_base():
    d=tuple((x,y) for x,y in combinations(range(32),2) if (x-y)%32 in {1,2,30,31})
    missing=tuple(z for z in combinations(range(32),2) if z not in d)
    must(group(d)==[64,1] and len(list(pieces(missing)))==1)
    a=neighbors(d)
    # Dynamic count, inserting each possible first connected component.
    cover=[1]
    for k in range(1,33):
        count=0
        for b in range(1,k+1):
            factor=1 if b==1 else 3 if b==2 else factorial(b)
            if b>=4 and b%2==0:
                # alternating outside-in order in a consecutive segment
                seq=[0,1]
                while len(seq)<b:seq=[seq[0]]+[x+2 for x in seq]+[1]
                must(sorted(seq)==list(range(b)) and all(y in a[x] for x,y in zip(seq,seq[1:]+seq[:1])))
                factor+=factorial(b-1)
            must(all(u+1 in a[u] for u in range(b-1)))
            count+=comb(k-1,b-1)*factor*cover[k-b]
        cover.append(count)
        must(count==telephone(k)**2)
    must(all((telephone(i)>2**(2*i))==(i>=32) for i in range(1,34)))
    return dict(vertices=32,edges=len(missing),matchings=telephone(32),group=group(d)[0])

@cache
def block_status(t):
    for j in (1,2,3):
        selected=[frozenset(c) for k in range(j+1) for c in combinations(range(t+2*j),k)]
        for x in selected:
            for y in selected:must(len(x|y)<=2*j)


def bias_test(label,entry):
    E=tuple(tuple(e) for e in entry['h'])
    must(all(0<=x<y<=11 for x,y in E) and sorted(set(E))==list(E))
    must(group(E)==entry['group'])
    must(isomorphic(E,panel_template(label)))
    t=entry['copies']
    if label[0].isnumeric():
        k=int(label[2])
        must(t==int(label[0]) and len(list(pieces(E)))==t)
        must(all(len(neighbors(U))==k and len(U)==comb(k,2) for U in pieces(E)))
    else:must(t==1)
    block_status(t)
    size=len(E)//t
    values=[]
    for u in (1,2,3):
        ways=[1]
        wins=u**size
        loss=4**size-wins
        row=[]
        for b in range(1,t+7):
            ways=[loss*x+wins*y for x,y in zip(ways+[0],[0]+ways)]
            if b>t and (b-t)%2==0:
                top=sum(ways[(b+t)//2:])
                row.append(str(Fraction(top,4**(size*(b-t))*wins**t)))
        values.append(row)
    must(values==entry['ratios'])

@cache
def component_test(E,F,profile):
    must(len(E)+2==len(F) and 9<=len(neighbors(E))<=12 and len(E)<=6)
    must(group(E)==list(profile) and len(set(F))==len(F) and len(set(E))==len(E))
    possible=[set(F)]+[set(F)-{edge} for edge in F[-4:]]
    for G in possible:
        for J in possible:must(next(injections(E,G&J),None) is not None)
    must(len(possible)>2**(len(F)-len(E)))
    return len(possible)**2

def beyond(cases):
    samples=[]
    count=0
    for label,(edges,host,profile) in cases.items():
        E=tuple(map(tuple,edges))
        F=tuple(map(tuple,host))
        must(isomorphic(E,long_template(label)))
        count+=component_test(E,F,tuple(profile))
        for S in samples:
            if len(E)==len(S) and len(neighbors(E))==len(neighbors(S)):
                must(next(injections(E,S),None) is None)
        samples.append(E)
    must(sum(catalogue_size(12)[:6])-sum(catalogue_size(8)[:6])==len(samples))
    return count

@cache
def local_spectrum():
    # Inverse Walsh transform by the butterfly recursion.
    start=[int(bin(i).count('1')%2==0 and i!=63) for i in range(64)]
    def inv(arr):
        if len(arr)==1:return arr
        a,b=inv(arr[::2]),inv(arr[1::2])
        return [v for x,y in zip(a,b) for v in (x+y,x-y)]
    raw=inv(start)
    adj=[1+x*(-1)**bin(i).count('1') for i,x in enumerate(raw)]
    must(adj==[32]+[0]*62+[32])
    clique=tuple(combinations(range(4),2))
    subsets=[frozenset(z) for i in range(7) for z in combinations(clique,i)]
    for omit in clique:
        variable=set(clique)-{omit}
        for fixed in [set(),{omit}]:
            for frequency in subsets:
                phase=[(-1)**len(X-frequency) for X in subsets if X-variable==fixed]
                must(sum(phase)==(32*(-1)**len(fixed-frequency) if frequency>=variable else 0))
    all_edges=set(combinations(range(6),2))
    cur=set()
    for v in (4,5):
        for u in (3,2):
            copy={edge for edge in all_edges if set(edge)<={0,1,u,v}}
            covered=set()
            for x in copy:
                for j in range(1,6):
                    covered.update(frozenset(cur.symmetric_difference(c)) for c in combinations(copy-{x},j))
            other=[cur.symmetric_difference(c) for j in range(7) for c in combinations(copy,j)
                   if j and frozenset(cur.symmetric_difference(c)) not in covered]
            must(len(other)==1 and other[0]==cur^copy)
            cur=other[0]
    target=set(combinations(range(2,6),2))-{(2,3)}
    must(len(cur)==4 and cur<target and all(len(z)==2 for z in neighbors(cur).values()))
    return [len(covered),len(cur),sum(start)]

def finite(w,q):
    must(set(w)==set('groups panels controls base square extras degree_cases long diamond_test'.split()))
    must(set(q)==set('targets hosts searches catalogue hits'.split()))
    must(w.get('diamond_test')==local_spectrum())
    must(degree_lemma()==w['degree_cases'])
    prism,size=finite_base()
    must(prism==w['base'] and wide_base()==w['square'])
    must(len(w['groups'])==99 and w['groups'].keys()==q['targets'].keys())
    for word,record in w['groups'].items():must(group(readcode(word))==record)
    must(set(w['panels'])==set('1K2 2K2 3K2 4K2 5K2 6K2 1K3 2K3 3K3 1K4 2K4 3K4 C4 C5 C6 C7 C8 K23 K33 K3+K2 prism Q3 Petersen diamond rigid'.split()))
    for title,record in w['panels'].items():bias_test(title,record)
    K=tuple(combinations(range(4),2))
    vector=[]
    for lim in range(3,7):
        fam=[set(F) for n in range(lim,7) for F in combinations(K,n)]
        vector.append(len(fam))
        must(all(any(len(set(x+y))==4 for x,y in combinations(G&H,2))
                 for G in fam for H in fam)==(lim in (5,6)))
    must(vector==w['controls'])
    must(len(q['hits'])==31 and set(q['hits'])<=set(q['targets']))
    must(set(w['extras'])=={'seven'})
    name,host,masks=w['extras']['seven']
    H=readcode(name)
    F=readcode(host)
    must(isomorphic(H,((0,1),(2,3))))
    must(len(neighbors(F))==7 and len(F)==6
         and isomorphic(F,((0,1),(1,2),(2,3),(3,4),(0,4),(5,6))))
    must(type(masks) is list and len(masks)==17)
    cases=[(h,g,masks) for h,(g,masks) in q['hits'].items()]+[(name,host,masks)]
    pairs=0
    for h,g,masks in cases:
        must(type(masks)==list)
        pairs+=certify(h,g,tuple(masks))
    result=pairs+beyond(w["long"])
    must(result==3542)
    return result,size

# Compute the unlabeled counts by partitions of a vertex permutation into cycles.
def part(n,first=1):
    if not n:yield []
    for i in range(first,n+1):
        for tail in part(n-i,i):yield [i]+tail

@cache
def catalogue_size(n):
    total=Counter()
    for cycles in part(n):
        denom=1
        for k,m in Counter(cycles).items():denom*=factorial(m)*k**m
        orbits=[]
        for x in cycles:
            orbits.extend([x]*((x-1)//2))
            if x%2==0:orbits.append(x//2)
        for x,y in combinations(cycles,2):
            r=gcd(x,y)
            orbits.extend([x*y//r]*r)
        poly=Counter({0:factorial(n)//denom})
        for k in orbits:poly.update({j+k:v for j,v in poly.items() if j+k<=10})
        total.update(poly)
    must(all(x%factorial(n)==0 for x in total.values()))
    return [total[j]//factorial(n) for j in range(1,11)]

@cache
def stamp(E):
    g=neighbors(E)
    base={u:(len(nb),tuple(sorted((len(g[v]),len(nb&g[v])) for v in nb))) for u,nb in g.items()}
    return tuple(sorted((base[u],tuple(sorted(base[v] for v in nb))) for u,nb in g.items()))

def rich(E):
    g=neighbors(E)
    return stamp(E),sum(len(X&Y)**2 for X in g.values() for Y in g.values())

@cache
def beat(copies,action):
    # Coordinates indexed by the host edges that remain. A feasible pair
    # must share some target copy. Store the copy indices for each graph.
    d=len(copies[0])
    R=2**d
    if len(copies)==1:return False
    idx={}
    for j,gap in enumerate(copies):
        for i in range(d):
            for sub in combinations(gap,i):
                idx[sub]=idx.get(sub,0)|(1<<j)
    if len(idx)<=R:return False
    pools=[]
    for key,x in idx.items():
        if action:
            mate=tuple(sorted(action[k] for k in key))
            if mate<key or not idx[mate]&x:continue
            pools.append((x,idx[mate],1+int(key!=mate)))
        else:pools.append((x,x,1))
    def find(candidates,r):
        if r<=0:return True
        if sum(t[-1] for t in candidates)<r:return False
        # Within a color class even the chosen representatives are incompatible.
        classes=[]
        for a,b,weight in candidates:
            for i,(u,limit,bucket) in enumerate(classes):
                if a&u==0:
                    classes[i]=(a|u,max(weight,limit),bucket+[(a,b,weight)])
                    break
            else:classes.append((a,weight,[(a,b,weight)]))
        ceiling=sum(c[1] for c in classes)
        if ceiling<r:return False
        while ceiling>=r:
            _,cost,bucket=classes.pop()
            for a,b,wt in bucket:
                tail=[triple for _,_,row in classes for triple in row
                      if triple[0]&a and triple[0]&b and triple[1]&a and triple[1]&b]
                if find(tail,r-wt):return True
            ceiling-=cost
        return False
    return find(sorted(pools,key=lambda t:-t[0].bit_count()),R+1)

def transposition(E):
    index={frozenset(z):i for i,z in enumerate(E)}
    for u,v in combinations(sorted(neighbors(E)),2):
        exch={u:v,v:u}
        f=tuple(index.get(frozenset(exch.get(x,x) for x in e)) for e in E)
        if None not in f and f!=tuple(range(len(E))):return f
    return ()

def census(s):
    graphs=[readcode(word) for word in s['catalogue']]
    must(len(graphs)==len({rich(g) for g in graphs})==1500)
    counts=Counter((len(neighbors(E)),len(E)) for E in graphs)
    totals={n:catalogue_size(n) for n in range(1,9)}
    keys={stamp(readcode(word)):word for word in s['targets']}
    must(len(keys)==99)
    stat=Counter()
    wins=set()
    freq={h:[0]*3 for h in keys.values()}
    for v in range(2,9):
        must(s['hosts'][str(v)]==[x-y for x,y in zip(totals[v],totals[v-1])]==[counts[v,e] for e in range(1,11)])
    for E in graphs:
        m=len(neighbors(E))
        edges=range(len(E))
        sym=transposition(E)
        for t in range(1,7):
            d=len(E)-t
            if d<2 or d>4:continue
            fam={}
            for keep in combinations(edges,t):
                target=keys[stamp(tuple(E[i] for i in keep))]
                fam.setdefault(target,[]).append(tuple(i for i in edges if i not in keep))
            for h,rows in fam.items():
                freq[h][d-2]+=1
                stat[m,'tested']+=1
                holes=tuple(rows)
                if beat(holes,()):
                    stat[m,'hits']+=1
                    wins.add(h)
                if sym and len(rows)>1:
                    stat[m,'orbits']+=1
                    if beat(holes,sym):stat[m,'orbitHits']+=1
    must(s['targets']==freq and wins==set(s['hits']))
    must(s['searches']=={str(m):{k:stat[m,k] for k in ('tested','hits','orbits','orbitHits')} for m in range(3,9)})

@cache
def degree_lemma():
    def factors(seq,pos):
        if not seq:
            yield ()
        else:
            for row in combinations([j for j in range(1,len(seq)) if seq[j]],seq[0]):
                rest=[seq[i]-(i in row) for i in range(1,len(seq))]
                for back in factors(rest,pos+1):
                    yield tuple((pos,pos+j) for j in row)+back
    records={}
    for d in range(2,5):
        parameters=[(2,p) for p in range(1,d+1)]+[(r,1) for r in range(3,d+1)]+[(0,0)]
        for r,p in parameters:
            sizes=[]
            for positive in part(2*d-r*p):
                if positive and positive[-1]>d:continue
                v=len(positive)+p
                deg=[0]*p+positive
                allgaps=set()
                for extra in combinations(range(v),p):
                    vals=[x+(r if j in extra else 0) for j,x in enumerate(deg)]
                    allgaps.update(factors(vals,0))
                if allgaps:
                    sizes.append(len(allgaps))
                    must(not beat(tuple(sorted(allgaps)),()))
            records[f'{d}{r}{p}']=sorted(sizes)
    return records

if __name__=='__main__':
    if sys.argv[1:]==['--batch']:
        for line in sys.stdin:
            try:
                u,v=parse(line)
                finite(u,v)
            except Defect:
                print('REJECT')
            else:print('ACCEPT')
    else:
        must(len(sys.argv)==1)
        data=parse((HERE/'survey.json').read_text())
        n,k=finite(parse((HERE/'witnesses.json').read_text()),data)
        census(data)
        print('B PASS |',k,'embeddable shapes |',n,'small pairs | 41 degree cases, Fourier test and census checked | matching multiplicities exact')
