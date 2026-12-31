"""Independent integer replay. No generation code, solver binaries or third-party modules."""
import sys
import json
import runpy
import itertools
import hashlib
from pathlib import Path
from collections import Counter
from copy import deepcopy

ROOT=Path(__file__).resolve().parent
PLANAR=runpy.run_path(str(ROOT/'check_planar.py'))
NAMES='63-13-8 78-2-10 79-17-7 90-2-11 113-10-9 118-10-11 120-2-13 122-6-9 128-32-8 132-2-14 136-14-11 140-20-9 144-12-12 144-18-10 150-30-11 160-32-10'.split()
def need(test,why):
    if not test:raise ValueError(why)

def read(kind,name):
    return json.loads((ROOT/'results'/kind/(name+'.json')).read_bytes())

def ids(word):
    while word:
        j=word.bit_length()-1
        yield j
        word^=1<<j

def vec(row):
    return sum(1<<j for j in row)

def reduce_mod(word,space):
    for pivot in sorted(space):
        if word & pivot: word ^= space[pivot]
    return word

def span(rows):
    table={}
    for r in rows:
        v=reduce_mod(vec(r),table)
        if v:table[v&-v]=v
    return table

def syndrome(word,rows):
    return sum(((word&v).bit_count()%2)<<j for j,v in enumerate(rows))

def css(n,k,X,Z):
    for h in X+Z:
        need(h and sorted(set(h))==h and all(type(j)==int and 0<=j<n for j in h),'support')
    need(not any(syndrome(vec(h),list(map(vec,Z))) for h in X),'orthogonality')
    need(n-len(span(X))-len(span(Z))==k>0,'dimension')
    w=max(map(len,X+Z));q=max(Counter(itertools.chain.from_iterable(X+Z)).values())
    return w,q

def control(X,Z,ticks):
    for j in range(72):
        a,b=divmod(j,6)
        def site(x,y):return 6*(x%12)+y%6
        x=[None,site(a,b+1),72+site(a+1,b),72+site(a,b+3),72+site(a+2,b),site(a+3,b),site(a,b+2)]
        z=[72+site(a-3,b),72+site(a,b-2),site(a,b-3),site(a-1,b),site(a-2,b),72+site(a,b-1),None]
        need(X[j]==sorted(x[1:]) and Z[j]==sorted(z[:-1]),'Gross polynomials')
        for i in range(7):
            need((i==0 or [144+j,x[i]] in ticks[i]) and (i==6 or [z[i],216+j] in ticks[i]),'published layers')

def circuit(n,X,Z,ticks,delta):
    N=n+len(X)+len(Z)
    seen={}
    for r,layer in enumerate(ticks):
        active=set()
        for a,b in layer:
            need(type(a)==type(b)==int and 0<=a<N and 0<=b<N and a!=b,'wire')
            need(a not in active and b not in active,'collision')
            active.update((a,b))
            need((a,b) not in seen,'repeated interaction')
            seen[a,b]=r
    edges={(n+i,q) for i,h in enumerate(X) for q in h}
    edges.update((q,n+len(X)+i) for i,h in enumerate(Z) for q in h)
    need(edges==set(seen) and len(ticks)==delta and all(ticks),'depth or incidence')
    for i,h in enumerate(X,n):
        for j,g in enumerate(Z,n+len(X)):
            need(sum(seen[i,q]<seen[q,j] for q in set(h)&set(g))%2==0,'kickback')
    # Rows of each transfer matrix simultaneously propagate all 2N inputs.
    x=[1<<i for i in range(N)];z=x.copy()
    for layer in ticks:
        for a,b in layer:
            x[b]^=x[a];z[a]^=z[b]
    for j in range(N):
        need(x[j]==(1<<j)^vec(a for a,b in edges if b==j),'X tableau')
        need(z[j]==(1<<j)^vec(b for a,b in edges if a==j),'Z tableau')

def permutations(n,X,Z,ticks,p):
    N=n+len(X)+len(Z)
    need(type(p)==int and p>=1 and all(v%p==0 for v in [n,len(X),len(Z)]),'group size')
    def move(i,j):
        if p==72:return 72*(i//72)+6*((i//6+j//6)%12)+(i+j)%6
        if n==160 and p==16:return 16*(i//16)+2*((i//2+j//2)%8)+((i+j)%2)
        return p*(i//p)+(i+j)%p
    for j in range(p):
        perm=[move(i,j) for i in range(N)]
        need(len(set(perm))==N and max(perm)<N,'permutation')
        for layer in ticks:
            need({(perm[a],perm[b]) for a,b in layer}==set(map(tuple,layer)),'schedule symmetry')
    return [[move(i,g) for i in range(max(len(X),len(Z)))] for g in range(p)]

def simulate(n,X,Z,ticks):
    """Enumerate every legal location and explicitly propagate faults forward."""
    A=n+len(X);N=A+len(Z);D=len(ticks)
    H=[list(map(vec,Z)),list(map(vec,X))]
    B=[span(X),span(Z)]
    actions={};classes=[{},{}];opts=[{},{}];cols=[set(),set()]
    summaries=[];sizes=[0,0,0]
    lookup=[]
    for layer in ticks:
        lookup.append(({a:b for a,b in layer},{b:a for a,b in layer}))
    def propagate(word,when,ch):
        for maps in lookup[when:]:
            dest=maps[ch]
            for q in ids(word):
                if q in dest:word^=1<<dest[q]
        return word
    cache=[{},{}]
    for t in range(D+2):
        digest=hashlib.sha256();count=0
        pairs=[] if t in (0,D+1) else ticks[t-1]
        active=set(itertools.chain.from_iterable(pairs))
        locations=[(a,b) for a,b in pairs]
        sizes[2]+=len(pairs)
        if t in (0,D+1):
            locations=[(i,) for i in range(n,N)]
            active=set(range(n,N));sizes[0]+=len(active)
        sizes[1]+=N-len(active)
        locations.extend((i,) for i in range(N) if i not in active)
        for loc in locations:
            if t in (0,D+1) and loc[0]>=n: errors=['X' if loc[0]>=A else 'Z']
            elif len(loc)==1:errors='XYZ'
            else:errors=[a+b for a in 'IXYZ' for b in 'IXYZ' if a+b!='II']
            for err in errors:
                components=[];readouts=[]
                for ch,include in enumerate(('XY','ZY')):
                    w=vec(q for q,letter in zip(loc,err) if letter in include)
                    key=(w,t)
                    if key not in cache[ch]:
                        w=propagate(w,t,ch)
                        data=w%(1<<n)
                        noisy=w>>A if ch==0 else (w>>n)%(1<<len(X))
                        final=syndrome(data,H[ch])
                        residue=reduce_mod(data,B[ch])
                        need(classes[ch].setdefault(final,residue)==residue,'ambiguous projection')
                        opts[ch].setdefault(final,set()).add(noisy)
                        if final or noisy:cols[ch].add((final,noisy))
                        cache[ch][key]=(data,noisy,noisy^final)
                    data,u,v=cache[ch][key]
                    components.append(data);readouts.extend((u,v))
                result=components+readouts
                key=(t,loc,err)
                actions[key]=result
                digest.update((json.dumps([t,loc,err]+result,separators=(',',':'))+'\n').encode())
                count+=1
        summaries.append(dict(tick=t,events=count,sha256=digest.hexdigest()))
    for m,o in zip(classes,opts):
        need(m.pop(0)==0 and all(u.bit_count()<=1 for u in o[0]),'zero projection')
    summary=dict(sites=sizes,columns=list(map(len,cols)),projected=list(map(len,classes)),ticks=summaries)
    return actions,classes,opts,summary

def witness(faults,actions,H,S,ch):
    out=[0]*6;used=set()
    for t,loc,p in faults:
        key=(t,tuple(loc),p)
        need(key in actions and key[:2] not in used,'bad fault location')
        used.add(key[:2])
        out=[a^b for a,b in zip(out,actions[key])]
    need(not any(out[2:]) and not syndrome(out[ch],H),'nonzero detectors')
    need(reduce_mod(out[ch],S)!=0,'trivial action')

def timing(support,choices,spare):
    need(0<=spare<=1,'uncovered gap')
    left={0};right={0}
    for col in sorted(support,key=lambda j:len(choices[j]),reverse=True):
        if len(left)>len(right):left,right=right,left
        left={a^b for a in left for b in choices[col]}
    need(left.isdisjoint(right),'undetectable set')
    if spare:
        need(not any((a^b).bit_count()<=1 for a in left for b in right),'assisted by measurement')

def partition(keys,perms):
    unseen=set(keys);groups=[]
    for a in sorted(unseen,key=lambda x:(x.bit_count(),x)):
        if a not in unseen:continue
        group=sorted({vec(t[j] for j in ids(a)) for t in perms})
        need(unseen.issuperset(group),'incomplete orbit')
        groups.append(group);unseen.difference_update(group)
    return groups

def exclusion(classes,perms,cap,expected,choices=None):
    """Enumerate every inclusion-minimal projected logical through cap up to symmetry."""
    groups=partition(classes,perms)
    C=list(itertools.chain.from_iterable(groups))
    L=[classes[c] for c in C]
    M=len(C)
    # A linear 27-bit map gives a necessary condition for a three-column tail.
    # Every positive hit is resolved on the original integers.
    usefilter=(M>=220 and cap>=8) or (M>=300 and cap>=7) or cap>=11
    rows=max(C).bit_length()
    F=[0]*M
    if usefilter:
        rand=[int.from_bytes(hashlib.sha256(str(i).encode()).digest()[:4],'little')%2**27 for i in range(rows)]
        for i,s in enumerate(C):
            for j in ids(s):F[i]^=rand[j]
        lookup=bytearray(1<<24)
        singles=[1<<(i%8) for i in range(8)]
        for i,a in enumerate(F):
            lookup[a>>3]|=singles[a&7]
            for j in range(i+1,M):
                h=a^F[j]
                lookup[h>>3]|=singles[h&7]
                for b in F[j+1:]:
                    v=b^h
                    lookup[v>>3]|=singles[v&7]
    tails={}
    checks=[0]*rows
    for i,s in enumerate(C):
        for j in ids(s):checks[j]|=1<<i
        tails.setdefault(s,[]).append((1<<i,L[i]))
        for j in range(i):
            tails.setdefault(s^C[j],[]).append(((1<<i)|(1<<j),L[i]^L[j]))
    best=cap+1
    def finish(selected):
        nonlocal best
        cnt=selected.bit_count()
        need(choices is not None and cnt>=expected,'shorter logical')
        best=min(best,cnt)
        timing([C[j] for j in ids(selected)],choices,cap-cnt)
    def visit(s,l,available,selected,b,h):
        if not s:
            if l:finish(selected)
            return
        if b<=3:
            for mask,label in tails.get(s,()):
                if mask & available == mask and label!=l and mask.bit_count()<=b:
                    finish(selected|mask)
            if b<=2:return
        # Choose a smallest residual odd row. Greedily pack disjoint rows.
        pending=s;used=0;bound=0;size=M+1
        while pending:
            j=pending.bit_length()-1
            pending^=1<<j
            options=checks[j]&available
            r=options.bit_count()
            if not r:return
            if r<size:
                size=r;which=options
            if not options&used:
                used|=options;bound+=1
                if bound>b:return
        if b==4 and usefilter:
            while which:
                k=which.bit_length()-1
                bit=1<<k;which^=bit;available^=bit
                v=h^F[k]
                if lookup[v>>3]&singles[v&7]:
                    visit(s^C[k],l^L[k],available,selected|bit,3,v)
            return
        while which:
            k=which.bit_length()-1
            bit=1<<k;which^=bit;available^=bit
            visit(s^C[k],l^L[k],available,selected|bit,b-1,h^F[k])
    start=0
    for group in groups:
        visit(C[start],L[start],((1<<M)-(2<<start)),1<<start,cap-1,F[start])
        start+=len(group)
    need(best==expected,'projected minimum')

def both(c,ticks,p,a,b,o,dist,channels):
    n=c['n'];x=c['hx'];z=c['hz']
    for j,s in enumerate('XZ'):
        if s not in channels:continue
        H=list(map(vec,[z,x][j]));S=span([x,z][j])
        e=dist[s];d=c['d']
        u=e['logical']
        need(len(u)==len(set(u))==d and all(0<=q<n for q in u) and not syndrome(vec(u),H) and reduce_mod(vec(u),S),'logical')
        need(c.get('l'+s.lower(),u)==u,'input upper')
        original={}
        for q in range(n):
            v=syndrome(1<<q,H);r=reduce_mod(1<<q,S)
            need(original.setdefault(v,r)==r and (v or not r),'weight one or two')
        original.pop(0,None)
        exclusion(original,p,d-1,d)
        witness(e['faults'],a,H,S,j)
        w=len(e['faults']);r=e['projected_min']
        need(e['interval']==[w,w] and 0<=w-r<=2,'distance certificate')
        exclusion(b[j],p,w-1,r,o[j])

def reject(why,fun,*args):
    try:fun(*args)
    except ValueError as e:
        need(str(e)==why,'unexpected mutation failure '+str(e))
        return 1
    raise ValueError('missed '+why)

def compare_dem(calculated,stored):
    need(calculated==stored,'DEM')

def mutations(n,k,x,z,t,a,planar,dem):
    # Move a real gate into an occupied tick without changing the edge set.
    m=deepcopy(t)
    i,j,g=next((i,j,g) for i,r in enumerate(t) for j,u in enumerate(t)
               if i!=j and len(r)>1 for g in r if any(set(g)&set(v) for v in u))
    m[i].remove(g);m[j].append(g)
    count=reject('collision',circuit,n,x,z,m,len(t))
    # Every transposition here preserves the matching and incidence tests.
    for i,j in itertools.combinations(range(len(t)),2):
        m=t.copy();m[i],m[j]=m[j],m[i]
        try:circuit(n,x,z,m,len(t))
        except ValueError as e:
            need(str(e)=='kickback','bad swap test')
            count+=1
            break
    else:raise ValueError('no kickback mutation found')
    u=deepcopy(x)
    q=next(j for h in z for j in h if j not in u[0])
    u[0]=sorted(u[0]+[q])
    count+=reject('orthogonality',css,n,k,u,z)
    count+=reject('positive genus',PLANAR['verify_planar'],n,x,z,PLANAR['corrupt_planar'](planar))
    for j,s in enumerate('XZ'):
        H=list(map(vec,[z,x][j]));S=span([x,z][j])
        fake=[[len(t)+1,[q],s] for q in [x,z][j][0]]
        count+=reject('trivial action',witness,fake,a,H,S,j)
        count+=reject('nonzero detectors',witness,fake[:1],a,H,S,j)
    corrupt=deepcopy(dem)
    corrupt['ticks'][1]['sha256']='0'*64
    count+=reject('DEM',compare_dem,dem,corrupt)
    return count

def verify(name,channels="XZ"):
    n,k,d=map(int,name.split('-'))
    c=read('codes',name);x,z=c['hx'],c['hz']
    need((n,k,d)==(c['n'],c['k'],c['d']),'tuple')
    w,q=css(n,k,x,z)
    prof=json.loads((ROOT/'results/profiles.json').read_bytes())[name]
    need(prof['sha256']==hashlib.sha256((ROOT/'results/codes'/(name+'.json')).read_bytes()).hexdigest(),'matrix binding')
    for key,rows in [('X',x),('Z',z),('',x+z)]:
        if key:need(prof['rows_'+key]==[len(set(h)) for h in rows],'row profile')
        hist=Counter(itertools.chain.from_iterable(rows))
        need(prof['columns'+('_'+key if key else '')]==[hist[i] for i in range(n)],'column profile')
    data=read('schedules',name);t=data['ticks']
    if name=='144-12-12':control(x,z,t)
    circuit(n,x,z,t,max(w,q)+int(name in ('144-12-12','113-10-9')))
    p=permutations(n,x,z,t,data.get('lift',72))
    planar=read('planar',name)
    theta=PLANAR['verify_planar'](n,x,z,planar)
    a,b,o,dem=simulate(n,x,z,t)
    compare_dem(dem,read('dem',name))
    if name in ('144-12-12','144-18-10','132-2-14','150-30-11','160-32-10'):
        for u in (1,2,3,5):
            bench=read('benchmarks',f'{name}_{u}')
            need(all(bench[f]==dem[f] for f in ('sites','columns')),'benchmark transfer')
    dist=read('distances',name)
    count=mutations(n,k,x,z,t,a,planar,dem)
    both(c,t,p,a,b,o,dist,channels)
    params=[name,w,q,len(t),*[dist[s]['projected_min'] for s in 'XZ'],
            *[len(dist[s]['faults']) for s in 'XZ'],theta,sum(e['events'] for e in dem['ticks']),count]
    return ' '.join(map(str,params))

def verify_all():
    import multiprocessing
    print('tuple w q D projectedX projectedZ circuitX circuitZ thickness events rejected')
    large=['150-30-11','132-2-14']
    jobs=[(name,s) for s in 'XZ' for name in large]
    jobs.extend((name,'XZ') for name in reversed(NAMES) if name not in large)
    reports={}
    with multiprocessing.get_context('fork').Pool(5) as pool:
        for (name,_),out in zip(jobs,pool.starmap(verify,jobs,chunksize=1)):
            need(reports.setdefault(name,out)==out,'sector disagreement')
    for name in NAMES:print(reports[name])
    need(len(reports)==16 and all(v.endswith(' 9') for v in reports.values()),'mutation inventory')
    print('PASS 16 codes, 32 sector minima, 144/144 distinct mutations rejected')
    print('Benchmark cells and shots',runpy.run_path(str(ROOT/'check_bench.py'))['verify_bench']())
    print('Six-layer distance obstruction, clauses and lemmas',
          runpy.run_path(str(ROOT/'check_obstruction.py'))['verify_obstruction']())
    print('Five-layer distance obstruction, clauses and lemmas',
          runpy.run_path(str(ROOT/'check_132_obstruction.py'))['verify_132_obstruction']())
    print('Six-layer depth obstruction, inputs, derivations and resolutions',
          runpy.run_path(str(ROOT/'verify_depth.py'))['verify_depth'](read('codes','113-10-9')))

if __name__=='__main__':verify_all()
