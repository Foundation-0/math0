#!/usr/bin/env python3
"""Exact finite checks for the three studies. Run from any directory."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from math import comb, factorial, prod
from pathlib import Path


def require(test, message):
    if not test:
        raise ValueError(message)


def radial(h, s, shortcut=False):
    # Quotient by permutations fixing the root set. Count outward transitions.
    t = 2*h+s
    rows = {}
    for d in range(h+1):
        exchange = Counter({d: h*(t-h)})
        for v, c in ((d-1, d*d), (d+1, (h-d)*(t-h-d))):
            if c:
                exchange[v] = c
                exchange[d] -= c
        flip = Counter({h-i: comb(d, i)*comb(t-h-d, h-i)
                        for i in range(d+1) if h-i <= t-h-d})
        if shortcut:
            require(s == 0, "complement domain")
            flip.update({h-v: c for v,c in exchange.items()})
        for p in (0,1):
            rows[d,p] = [((v,p^j),c) for j,table in enumerate((exchange,flip))
                         for v,c in table.items() if c]
    horizon = {(0,1): 1}
    hits = {}
    while horizon:
        level = len(set(z[0] for z in hits.values()))
        hits.update({key: (level, w) for key,w in horizon.items()})
        horizon = {key: sum(c*horizon.get(v,0) for v,c in row)
                   for key,row in rows.items() if key not in hits}
        horizon = {key: w for key,w in horizon.items() if w}
    require(hits.keys() == rows.keys(), "unreachable orbit")
    for (d,p),(cost,count) in hits.items():
        if not shortcut:
            need = d if p else h-d
            require(cost == 1-p+min(2*j+max(0, need-j*s) for j in range(h+1)), "paired flips")
            if s <= 1:
                require(cost == (d if p else h+1-d), "middle layer")
        if cost:
            require(cost == 1+min(hits[v][0] for v,c in rows[d,p]), "unit drop")
            require(count == sum(c*hits[v][1] for v,c in rows[d,p] if hits[v][0]+1 == cost),
                    "minimiser sum")
    g, ways = hits[0,0]
    if s <= 1:
        expected = 2**(h-1) if shortcut else (h+1)*comb(h+s,h)
        require(g == h+1-shortcut and ways == expected*factorial(h)**2, "multiplicity")
    return g, ways


def sign(a):
    return (-1)**sum(i>j for i,j in combinations(a,2))


def check_layer(t):
    h = t//2
    supports = list(combinations(range(t),h))
    origin = supports[0]
    base = 8*len(supports)+6*t+8
    port = 13+8*comb(t-1,h-1)
    state = 11+6*h+4*(h*(t-h)+comb(t-h,h))
    degrees = list(range(port,port+t-2))+[base-1,base+1]
    back = [base-1]*7+[base+1]+[state]*(state-6*h-8)+[port]*(5*h)
    tests = 0
    for target in supports:
        f = lambda x: prod(x-y for i,y in enumerate(degrees) if i not in target)
        norm = prod(f(degrees[i]) for i in target)
        bg = [sum(f(a)**j for a in back) for j in range(1,h+1)]
        for source in supports:
            added = [degrees[i] for i in source]
            # Use the complete degree histogram. Coincident entries are aggregated.
            hist = Counter(back+added)
            vals = [(f(a),m) for a,m in hist.items()]
            power = [sum(m*w**j for w,m in vals)-bg[j-1] for j in range(1,h+1)]
            e = [Q(1)]
            for j in range(1,h+1):
                e.append(sum((-1)**i*e[j-i-1]*power[i] for i in range(j))/j)
            require(norm and e[h] == norm*(source == target), "tree evaluation")
            tests += 1

    # Enumerate the actual stabilising transpositions and both signed adjacency powers.
    allowed = []
    for d in range(h+1):
        v = tuple(range(d,d+h))
        choices = set()
        for i,j in combinations(range(t),2):
            pi = list(range(t))
            pi[i], pi[j] = j,i
            a,b = [tuple(pi[x] for x in u) for u in (origin,v)]
            if set(a) == set(origin) and set(b) == set(v):
                choices.add(sign(a)*sign(b))
        wish = {1} if d <= 1 else {-1} if d == h or (t==2*h and d==h-1) else {-1,1}
        require(choices == wish, "stabiliser")
        allowed.append(sum(choices))
    columns = []
    for host in (1,-1):
        adj = []
        for i,a in enumerate(supports):
            row = {i:3}
            for j,b in enumerate(supports):
                left, right = set(a)-set(b), set(b)-set(a)
                if len(left) == 1:
                    x,y = next(iter(left)), next(iter(right))
                    row[j] = 4*sign(tuple(y if z == x else z for z in a))
                elif len(left) == h:
                    row[j] = 4*host*sign(a+b+tuple(sorted(set(range(t))-set(a+b))))
            adj.append(row)
        col = [int(i==0) for i in range(len(supports))]
        powers = []
        for step in range(2*h+5):
            col = [sum(c*col[j] for j,c in row.items()) for row in adj]
            powers.append(col)
        columns.append(powers)
    for left,right in zip(*columns):
        for a,x,y in zip(supports,left,right):
            d = len(set(a)-set(origin))
            require(x == (-y if d==h else y) and (d in (0,1,h) or x==0), "power support")
    staircase = [tuple(range(i,i+h)) for i in range(h+1)]
    require(all(len(set(a)-set(b)) == 1 for a,b in zip(staircase,staircase[1:]))
            and set(staircase[-1]).isdisjoint(origin), "negative cycle")
    return dict(filters=tests, signs=allowed, powers=len(columns[0]), order_bound=(h+1)*(1+h*(t-h+1)))


def selectors():
    table = []
    for h in (4,6,8,10,14,16,18,30,32,34,62,64,66):
        for s in (0,1,2,3,h):
            g,w = radial(h,s)
            if s > 1:
                require(g <= h+1 and (s!=h or g==3), "larger ground set")
                continue
            G,aug = (g,w) if s else radial(h,0,True)
            r = (G-1).bit_length()
            require(2*2**(r-2) < G <= 2*2**(r-1), "histogram boundary")
            for k in range(2,G+1):
                extra = ((G-1)//k).bit_length()
                require(k*2**extra >= G and (extra==0 or k*2**(extra-1)<G), "cut points")
                if k == 4:
                    require(2+extra == r, "four coordinates")
            table.append([2*h+s,g,w,G,aug,1+r])
    require(radial(4,2)[1] > 5*comb(6,4)*factorial(4)**2, "ties at slack two")
    require(5*5+4*4-(5*4+4*5)==1, "unbalanced pair")
    return dict(layers=[check_layer(t) for t in (8,9)], radial=table,
                wider=[radial(4,s) for s in (2,3,4)])


def moments():
    # Enumerate vertices of the truncated simplex, including nonadjacent supports.
    cases = 0
    for m in range(2,15):
        knots = [comb(i,3) for i in range(2,m+1)]
        for T in sorted({Q(c)+u for c in knots for u in (0,Q(1,3),Q(1,2),1)}
                        | {Q(c+d,2) for c,d in zip(knots,knots[1:])}):
            opt = max(i for i in range(2,m+1) if comb(i,3)<=T)
            for i,j in combinations(range(2,m+1),2):
                if comb(i,3) <= T <= comb(j,3):
                    opt = max(opt, i+(j-i)*(T-comb(i,3))/(comb(j,3)-comb(i,3)))
            dual = min([Q(m)]+[i+(T-comb(i,3))/comb(i,2) for i in range(2,m)])
            require(opt == dual and (m!=5 or T!=2 or opt==Q(10,3)), "moment optimum")
            cases += 1
    return cases


def simple(w):
    return len(set(w)) == len(w) and all(abs(x-u)+abs(y-v)==1 for (x,y),(u,v) in zip(w,w[1:]))


def switching():
    words = [tuple(tuple(map(int,a)) for a in text.split()) for text in
             ("41 31 30 20 10 00 01 11 12 02 03 13 23 33 32 42",
              "41 31 30 20 21 11 10 00 01 02 03 13 12 22 23 33 32 42")]
    trials = 0
    for a,b in product(words,repeat=2):
        require(simple(a) and simple(b), "word")
        for i,(x,y) in enumerate(a):
            if not i and a==b:
                continue
            seq = [(x+u-4,y+v-1) for u,v in b]
            merged = dict(enumerate(a))
            merged.update(enumerate(seq,i))
            path = tuple(merged.values())
            require(path[:len(a)] != a or not simple(path), "overlap")
            trials += 1
    # Exhaust the short-slot choices inside the long footprint.
    paths = []
    def visit(w):
        if w[-1]==words[0][-1] or len(w)==16:
            if len(w)==16 and w[-1]==words[0][-1]:
                paths.append(w)
            return
        x,y = w[-1]
        for i,j in words[1]:
            if (i,j) not in w and abs(i-x)+abs(j-y)==1:
                visit(w+[(i,j)])
    holes = set(words[1])-set(words[0])
    require(holes=={(2,1),(2,2)} and all((x+i,y+j) in holes.union(words[0][1:-1])
            for x,y in holes for i,j in ((1,0),(0,1),(-1,0),(0,-1))), "guarded interiors")
    long_paths = []
    def full(w):
        if w[-1]==words[1][-1]:
            if len(w)==18:
                long_paths.append(w)
            return
        x,y = w[-1]
        for i,j in words[1]:
            if (i,j) not in w and abs(i-x)+abs(j-y)==1:
                full(w+[(i,j)])
    full([words[1][0]])
    require(len(long_paths)==4, "long footprint")
    visit([words[0][0]])
    masks = {tuple(range(a,16,n)) for n in range(2,18) for a in range(n)}
    choices = [sum(all(w[i]==words[0][i] for i in mask) for w in paths) for mask in masks]
    require(min(choices)==2 and len(words[1])==len(set(words[1])), "slot choices")
    require(trials==66 and (19+17)//16*10>19, "endpoint")
    C = Q(81,4000)
    for q in range(20,36):
        require(10*((q+17)//16)<=q, "packing")
    for q in range(20,100):
        ratio = Q((q+17)//16,q)
        factor = Q(q-2,q)
        require(C>ratio**2 and (4*(C-ratio**2))**2 >= 2*ratio**3*factor**2, "switch")
    require((4*(C-Q(1,11)**2))**2 >= 2*Q(1,11)**3 and C < Q(17,800), "large q")
    require(Q(1,100)+Q(9,800)==Q(17,800) and Q(9,200)**2>=Q(1,500), "old bound")
    return dict(overlaps=trials, phase_masks=len(masks), short_paths=len(paths), long_paths=len(long_paths), cap=str(C))


def steps(w,m):
    if m==0:
        yield w
        return
    x,y = w[-1]
    for a,b in ((x+1,y),(x,y+1),(x-1,y),(x,y-1)):
        if (a,b) not in w:
            yield from steps(w+[(a,b)],m-1)


def perfect():
    out = []
    for n in (1,2,3):
        counts = Counter()
        for w in steps([(0,0)],2*n):
            x,y = w[n]
            dx,dy = w[-1][0]-x,w[-1][1]-y
            def extend(path,k):
                counts[k, int(dx*dy!=0)] += 1
                if k<5:
                    for v in steps(path,n):
                        if (v[-1][0]-x)*dy == (v[-1][1]-y)*dx:
                            extend(v,k+1)
            extend(w,2)
        a,b = 114,270
        for k in range(2,6):
            target = [(12,0),(36,16*2**k),(2*a,552*3**(k-2))][n-1]
            require((counts[k,0],counts[k,1])==target, "perfect counts")
            out.append([n,k,*target])
            a,b = b,a+2*b
    require(3*3-2*3-1>0, "axial root")
    return out


def splices():
    # Two different bridges with the same length, height and horizontal offset.
    menu = [w for w in steps([(0,0)],5)
            if w[-1]==(0,3) and all(0<y<3 for x,y in w[1:-1])]
    require(len(menu)==2, "ascent choices")
    tested = phases = 0
    def build(n, kind, bridge, count, selected):
        E = next(i for i in range(n+1,2*n+1) if (i+2)%n == 0)
        H = 6*count+1
        walk = [(0,1),(-1,1)]
        walk.extend((-i,1) for i in range(2,E+1))
        for j in range(2*count):
            walk.extend((x-E,y+1+3*j) for x,y in bridge[1:])
        walk.extend((x,H+1) for x in range(-E,1))
        top = H+1+int(kind==1)
        if kind==1:
            walk.append((0,top))
        walk.append((1,top))
        bottom = (0,1,2)[kind]
        for level in range(top,bottom,-1):
            if level in selected:
                walk.extend((1-i,level) for i in range(1,n+1))
                walk.extend((1-i,level-1) for i in range(n,0,-1))
            walk.append((1,level-1))
        if kind==2:
            return [(2,1),(2,2)], [(2,1),(1,1)]+walk+[(2,2)], E
        return [(0,0),(1,0)]+[(1,1)]*kind, [(0,0)]+walk, E
    batches = {}
    for n in (1,2,3,4,5):
        count = n
        H = 6*count+1
        # Enumerate all masks for small heights, boundary masks at larger heights.
        pool = list(range(4,H+1))
        if n>=3:
            pool = pool[:4]+pool[-4:]
        masks = [c for size in range(len(pool)//2+2) for c in combinations(pool,size)
                 if all(y-x>=2 for x,y in zip(c,c[1:]))]
        for kind,bridge,selected in product(range(3),menu,masks):
            old,w,E = build(n,kind,bridge,count,selected)
            require(simple(w) and w[0]==old[0] and w[-1]==old[-1], "splice")
            require(all(-2*E<=x<=1 and y>int(kind==1 and x==1) for x,y in w[1:-1]), "clearance")
            tax = len(w)-len(old)
            require(tax==10*count+1+H+2*E+2+2*n*len(selected) and tax%n==0, "phase")
            top = max(y for x,y in w if x==1)
            require(top-H-1-int(kind==1)==0, "base recovery")
            decoded = tuple(sorted(y for (x,y),(u,v) in zip(w,w[1:]) if x==1 and u==0 and 4<=y<=H))
            require(decoded==selected, "mask recovery")
            for path in (w,w[::-1]):
                for phase in range(n):
                    require(sum(x==1 and 2<=y<=H+1 and (i+phase)%n==0 and i+phase>0
                                for i,(x,y) in enumerate(path))>=6, "column test")
                    phases += 1
            tested += 1
            if n==2 and selected in [(),(4,),(5,)]:
                batches.setdefault(kind,[]).append((old,w))
        old,bad,E = build(n,0,menu[0],count,(4,5))
        require(not simple(bad), "touching excursions")
    # Three slots on a rising path. Decode from the marked columns of the output alone,
    # with the slot type, origin column and orientation fixed by the test.
    base = [(0,0)]
    for x in range(1,80):
        y = base[-1][1]
        base.append((x,y))
        dy = {17:1,37:1,38:1,57:1,58:2}.get(x,0)
        base.extend((x,y+i) for i in range(1,dy+1))
    def translated(w,c,y):
        return [(a+c,b+y) for a,b in w]
    def exchange(w,a,b):
        l,r = w.index(a[0]),w.index(a[-1])+1
        require(w[l:r]==a, "boundary")
        return w[:l]+b+w[r:]
    def detect(w):
        return {x//20 for x,v in Counter(x for x,y in w[2::2]).items() if v>5}
    origins = [(15,0),(37,2),(56,4)]
    outputs = set()
    for labels in product(range(7),repeat=3):
        w = base
        for j,label in enumerate(labels):
            if label:
                old,new = batches[j][label-1]
                c,y = origins[j]
                w = exchange(w,translated(old,c,y),translated(new,c,y))
        require(simple(w) and detect(w)=={i for i,a in enumerate(labels) if a}, "edited block test")
        outputs.add(tuple(w))
        for j in sorted(detect(w),reverse=True):
            c = origins[j][0]
            y = max(b for a,b in w if a==c+1)-14-int(j==1)
            old = translated(batches[j][0][0],c,y)
            segment = w[w.index(old[0]):w.index(old[-1])+1]
            match = [i+1 for i,(_,p) in enumerate(batches[j]) if translated(p,c,y)==segment]
            require(match==[labels[j]], "batch inverse")
            w = exchange(w,segment,old)
        require(w==base, "restored walk")
    require(len(outputs)==343, "batch images")
    # Independent sets by cardinality. Weight x = 3^(-2N) is a rational control.
    for n in range(1,9):
        x = Q(1,3**(2*n))
        u,v = Q(1),1+x
        for m in range(2,65):
            u,v = v,v+x*u
            terms = [comb(m+1-j,j)*x**j for j in range((m+1)//2+1)]
            require(sum(terms)==v and max(terms)*(m+1)>=v>1, "modal slice")
            require(v >= (1+x)**((m+1)//2), "alternate levels")
    return dict(simple_edits=tested, phases=phases, batch_inverses=len(outputs), partition_checks=8*63)


def scores():
    # Four types of free sites including the two exclusive successor classes.
    costs = set()
    table = {}
    for a,b in product(range(2),repeat=2):
        for c in range(6-max(a,b)):
            sizes = (c,5-a-c,5-b-c,4+a+b+c)
            G = mass = 0
            for u,v in product(range(2),repeat=2):
                for i,j,k in product(*(range(z+1) for z in sizes[:3])):
                    l = 6-u-v-i-j-k
                    if not 0<=l<=sizes[3]:
                        continue
                    ways = prod(comb(n,z) for n,z in zip(sizes,(i,j,k,l)))
                    x,y = i+j+a*v,i+k+b*u
                    score = 3*(u*v*(x>=3)*(y>=3)-(1-u)*(1-v)*(x==0)*(y==0))
                    score -= u*(1-v)*(x==2)*(y==5)+v*(1-u)*(y==2)*(x==5)
                    G += ways*score
                    mass += ways
            require(mass==8008 and table.setdefault((a+b,c),G)==G, "pair classes")
            j = a+b+c-1
            costs.add((j,4*G-33*j))
    require(min(d for j,d in costs)==0 and (4,0) in costs, "best line")
    # Enumerate all multisets of 15 overlaps below the new cut.
    cheap = set()
    opts = sorted((j,d) for j,d in costs if d<165)
    for counts in product(*(range(16 if not d else min(16,165//d+1)) for _,d in opts)):
        if sum(counts)!=15:
            continue
        slack = sum(m*d for m,(_,d) in zip(counts,opts))
        if slack<165 and sum(m*j for m,(j,d) in zip(counts,opts))==15:
            cheap.add((slack,tuple(j+1 for m,(j,d) in zip(counts,opts) for _ in range(m))))
    require(sorted(cheap)==[(33,(0,)+(1,)*10+(5,)*4),
                            (121,(0,0)+(1,)*8+(2,)+(5,)*4),
                            (129,(1,)*11+(4,)+(5,)*3)], "cheap types")
    bounds = []
    for good in range(11):
        if good>=6:
            for slack,row in cheap:
                high = sorted(row)[-4:]
                fifth = sorted(row)[-5]
                upper = 10-good+fifth-1+sum(min(6,fifth+6-x)-1 for x in high)
                require(upper<15, "outside block obstruction")
        total = 33*good+121*(16-good)+6*(165-121)*(good>=6)
        bounds.append(total)
    require(min(bounds)==1320 and 3*4<15, "row aggregate")
    X = 16*sum(comb(5,i)*comb(10,5-i) for i in range(3,6))
    def bound(total):
        score = 9*(X-comb(16,6))-Q(33*120,4)-Q(total,8)
        return [int(score),int(-(score//9))]
    require(X==8016 and bound(1056)==[-1050,117] and bound(1320)==[-1083,121], "six-sets")
    return dict(pair_table=[[v for (a,c),v in sorted(table.items()) if a==i] for i in range(3)],
                cheap=sorted(cheap), row_budgets=bounds, old=bound(1056), new=bound(min(bounds)))


def lists():
    bij = list(permutations(range(3)))
    for f,a,b in product(bij,repeat=3):
        if {f[a[1]],f[a[2]]}==set(b[1:]):
            require(f[a[0]]==b[0], "omitted label")
    for f,g in product(bij,repeat=2):
        require(all((f[i]==j)==(g[j]==i) for i,j in product(range(3),repeat=2))
                == all(g[f[i]]==i for i in range(3)), "digons")
    tight = []
    for h in range(6):
        for r,s in product(range(6-h),repeat=2):
            if h+s>=1+2*r:
                require(10-h-r-s<=3*(3-r), "primary")
            if h+s==1+2*r:
                require(h<=3 and (h<3 or s//2<r), "tie")
                tight.append([h,r,s])
    return dict(tight=tight, omitted=len(bij)**3, reciprocal_pairs=len(bij))


def triples(n):
    for i in range(n+1):
        for j in range(n-i+1):
            yield (i,j,n-i-j)


def paired():
    raw = Path(__file__).with_name("regular-paired.txt").read_bytes()
    digest = sha256(raw).hexdigest()
    require(digest=="92f735f3f154d3d1722d771a9d3662359893b011bc6874408ac3de31e2feeda7", "dual data")
    scale = 10**18 * 3**76 * 2**38
    coeff = defaultdict(int)
    def add(p,mass):
        i,j,k = p
        coeff[min(i,j),max(i,j),k] += mass
    def difference(p,axes,scale_factor):
        for r in range(len(axes)+1):
            for subset in combinations(axes,r):
                add(tuple(x+int(i in subset) for i,x in enumerate(p)), (-1)**r*scale_factor)
    def polynomial(d,mode,weight):
        # Binomial split by the number of stars on marked positions.
        total = 0
        for stars in range(d+1):
            free = 76-d
            if mode=="both0":
                for i,j,k in triples(free):
                    ways = comb(d,stars)*2**stars*comb(free,i)*comb(free-i,j)
                    add((i+d-stars,j,k),ways*weight*2**38)
                    total += ways
            else:
                for hidden in range(free+1):
                    rem = 76-stars-hidden
                    for j in range(rem+1):
                        ways = comb(d,stars)*comb(free,hidden)*comb(rem,j)
                        p = (hidden,j,rem-j) if mode=="one0" else (rem-j,j,hidden)
                        add(p,ways*weight*2**38)
                        total += ways
        require(total==3**76, "profile mass")
    base = 0
    marks = {}
    counts = Counter()
    for line in raw.decode("ascii").splitlines():
        kind,*row,value = line.split()
        counts[kind] += 1
        m = int(value)
        require(m>0, "multiplier")
        if kind=="base":
            base += m*10**6
        elif kind=="mark":
            mode,d = row
            d = int(d)
            require(mode in ("one0","one2","both0"), "mark")
            cost = 50000 if mode=="both0" else 26800
            base += m*cost
            if mode!="both0":
                marks[mode,d] = Q(m,10**12)
            polynomial(d+1,mode,m*10**6)
            polynomial(d,mode,-m*(10**6+cost))
        else:
            x,y,z,*axes = map(int,row)
            require(len(axes)==len(set(axes))=={"first":1,"second":2}[kind]
                    and x+y+z+len(axes)==76 and set(axes)<=set(range(3)), "difference")
            difference((x,y,z),axes,-m*(scale//10**12))
    require(counts==dict(first=820,second=1831,mark=7,base=1), "dual rows")
    polynomial(0,"one0",base)
    for j in range(39):
        add((38,j,38-j),-comb(38,j)*(scale//2**38))
    require(min(map(sum,coeff))==62 and max(map(sum,coeff))==76, "active layers")
    deficits = []
    for n in range(62,77):
        loss = 0
        for p in triples(n):
            if p[0]>p[1]:
                continue
            v = coeff[p]
            if n<74:
                require(v>=0, "negative interior")
                difference(p,(0,1,2),-v)
                require(coeff[p]==0, "elimination")
            else:
                loss += max(-v,0)
        deficits.append(loss)
    eps = Q(sum(deficits),scale)
    alpha = Q(base,10**18)
    require(0<eps<Q(1120,10**9) and alpha==Q("2.303470247368676"), "residual")
    graph = [Q(76*(comb(76,3)-comb(76-t,3)),t*comb(76,3)) for t in range(1,42)]
    h = graph[39]
    require(all(a>b for a,b in zip(graph,graph[1:])) and h==Q(1579,925), "rescue")
    require(sum(bool(set(t)&set(range(40))) for t in combinations(range(76),3))*76
            == 40*comb(76,3)*h, "hit extremiser")
    prices = {}
    for z,limit in ((10263,2294283941812),(10264,2296174966058),(10268,2303743113843)):
        R = Q(z,10000)
        delta = Q(10268-z,10000)
        a,b,c = [marks["one2",d] for d in (0,3,4)]
        f = marks["one0",11]
        B = b+R*c
        require(b>=delta*c and a>=delta*h*B, "substitution signs")
        price = alpha-delta*(a+f+B*(1+h*(R-1)))+eps*Q(43,40)**76
        require(limit-1<price*10**12<=limit, "outward rounding")
        prices[str(R)] = limit
    return dict(input_sha256=digest, rows=dict(counts), profiles_before_symmetry=sum(comb(i+2,2)
                for i in range(62,77)), epsilon=str(eps), rescue_39_40_41=list(map(str,graph[-3:])),
                upper_trillionths=prices)


def controls():
    counts = [sum(1 for w in steps([(0,0)],n)) for n in range(1,11)]
    require(counts[-1]==44100, "ten steps")
    X = Q(10**8-20,48*counts[-1])
    s = X.numerator//X.denominator
    require(s==47 and s<X<s+1 and factorial(s)*10**18<X**s, "factorial")
    rays = []
    from math import gcd
    for n in range(1,9):
        end = Counter()
        for w in steps([(0,0)],n):
            x,y = w[-1]
            if all(0<b<=y for a,b in w[1:]):
                end[x//gcd(x,y),y//gcd(x,y)] += 1
        require(len(end)<=n*(n+1)//2, "ray bound")
        for k in range(2,7):
            require(sum(end.values())**(k-1)<=len(end)**(k-2)*sum(v**(k-1) for v in end.values()),
                    "ray aggregation")
        rays.append([n,sum(end.values()),len(end)])
    require(7<Q(8,3)**2 and Q(65,24)**4>81*Q(5,8) and 63<=4*16, "uniform cost")
    return dict(c=counts, optimum=s, bridge_rays=rays)


def further_checks():
    # Unquotiented two-sheet walks, through the first two ground-set changes.
    wide = []
    for t in (8,9,10,11,12):
        h = 4
        sets = [sum(1<<i for i in v) for v in combinations(range(t),h)]
        root = sets[0]
        adj = {x: [(y,int(not (x&y))) for y in sets if (x&y).bit_count() in (0,h-1)]
               for x in sets}
        layer = {(root,1):1}
        hits = {}
        for step in range(h+2):
            nxt = Counter()
            for (x,p),ways in layer.items():
                hits[x,p] = step,ways
                for y,bit in adj[x]:
                    nxt[y,p^bit] += ways
            layer = {k:v for k,v in nxt.items() if k not in hits}
        require(len(hits)==2*len(sets) and hits[root,0]==radial(h,t-8), "full graph")
        for (x,p),(cost,ways) in hits.items():
            j = (x&root).bit_count()
            need = h-j if p else j
            require(cost==1-p+min(2*r+max(0,need-r*(t-8)) for r in range(5)), "full distance")
        wide.append([t,*hits[root,0]])

    # Variable widths. Build every word including forbidden adjacent choices.
    trials = accepted = 0
    for n in (1,2,3):
        for width in (1,2,3):
            for m in range(1,7):
                hist = Counter()
                for word in product(range(width+1),repeat=m):
                    trials += 1
                    w = [(1,m+3)]
                    for i,a in enumerate(word):
                        h = m+3-i
                        w.extend((1-x,h) for x in range(1,a*n+1))
                        w.extend((1-x,h-1) for x in range(a*n,0,-1))
                        w.append((1,h-1))
                    legal = all(not (a and b) for a,b in zip(word,word[1:]))
                    require(simple(w)==legal, "independent levels")
                    if legal:
                        accepted += 1
                        hist[sum(word)] += 1
                        require(len(w)==m+1+2*n*sum(word) and
                                all((j-m-3+y)%n==0 for j,(x,y) in enumerate(w) if x==1), "level times")
                for mu in (2,3):
                    x = Q(1,mu**(2*n))
                    activity = sum(x**i for i in range(1,width+1))
                    require(activity*(1-x)==x-x**(width+1) and x/(1-x)<=Q(1,3), "width sum")
                    a,b = 1,1+activity
                    for _ in range(1,m):
                        a,b = b,b+activity*a
                    masses = [v*x**s for s,v in hist.items()]
                    require(sum(masses)==b and (1+m*width)*max(masses)>=b, "common length")

    checks = 0
    for i,j in product(range(7),repeat=2):
        # Two six-sets meeting a third in i,j. Optimise inside and outside independently.
        maximum = min(i,j)+min(6-i,6-j)
        require(maximum==6-abs(i-j), "intersection bound")
        checks += 1
    require(6-abs(5-1)==2 and 6-abs(5-2)==3 and 6-abs(4-1)==3, "outside neighbour")
    return dict(full_graph=wide, rectangular_words=trials, legal=accepted, intersection_pairs=checks)


def main():
    results = dict(research="46e23f648c7490c3a3cc8195a608437a1a4421e0",
                   majority="6bd2d3e4b0725217198f046975dbc5c631ce8cfb",
                   verifier_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                   scope="finite checks only", selectors=selectors(), splices=splices(),
                   switch=switching(), perfect=perfect(), moment_cases=moments(),
                   scores=scores(), lists=lists(), paired=paired(), controls=controls(), further=further_checks())
    print(json.dumps(results,sort_keys=True,indent=2,allow_nan=False))


if __name__=="__main__":
    main()
