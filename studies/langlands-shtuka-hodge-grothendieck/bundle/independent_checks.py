"""Second construction. Only serialized values cross the process boundary."""
from fractions import Fraction as R
from itertools import combinations, combinations_with_replacement, product, permutations
from math import gcd
import json
import sys


def check(condition):
    if not condition:
        raise ValueError("independent invariant")


def prod(terms):
    value = 1
    for term in terms:
        value *= term
    return value


def comb(n,k):
    return prod(range(n-k+1,n+1))//prod(range(1,k+1))


def minors(m):
    # Exterior multiplication, one whole row at a time.
    d = {0:1}
    for row in m:
        h = {}
        for mask,z in d.items():
            for i,c in enumerate(row):
                if c and not mask>>i&1:
                    k = mask+(1<<i)
                    h[k] = h.get(k,0)+c*z*(-1)**((mask>>i).bit_count())
        d = h
    return d.get(2**len(m)-1,0)


def types(m):
    prev = 1
    result = []
    for k in range(1,len(m)+1):
        a = list(combinations(range(len(m)),k))
        g = gcd(*(minors([[m[i][j] for j in y] for i in x]) for x,y in product(a,repeat=2)))
        check(g and g%prev==0)
        u = g//prev
        prev = g
        w = 0
        while u%3==0:
            w += 1
            u //= 3
        result.append(w)
    return result


def local():
    p = 3
    A = [[1,p,0],[0,p,0],[0,0,p*p]]
    B = [[p*p,0,0],[0,p,p],[0,0,1]]
    fused = [[[sum(M[i][k]*A[k][j] for k in range(3)) for j in range(3)]
              for i in range(3)] for M in (B,A)]
    nu = [[1]*p,[1,0,-1],[0,1,-1]]
    coeff = [sum(sum(seq)==k for seq in product(range(2),repeat=p)) for k in range(p+1)]
    e = [types(m) for m in [A,B]+fused]+[sorted(t for x in coeff for t in types(
        [[v*x for v in row] for row in nu]))]
    # Enumerate the image size in each cyclic component by residue sets.
    loss = []
    for row in e[2:]:
        vals = []
        for r in range(1,5):
            line = []
            for v in range(r+1):
                size = prod(len({(3**v*i)%gcd(3**k,3**r) for i in range(3**r)}) for k in row)
                length = 0
                while size>1:
                    check(size%3==0)
                    length += 1
                    size //= 3
                line.append(length)
            vals.append(line)
        loss.append(vals)
    trace = []
    for q in (3,9,27):
        fibers = {}
        for a,b in product(range(q),repeat=2):
            fibers.setdefault((a+a)%q,set()).add((a,b))
        check(all(len(s)==q for s in fibers.values()))
        trace.append([q,len(fibers[0]),len(fibers)])
    return dict(types=e,losses=loss,comparison=coeff,evaluation=nu,trace=trace,
                corners=[types([[p*p,p,z],[0,p*p,p],[0,0,p*p]]) for z in [1,2]],
                link=[str(R(i,p*p)) for i in [1,2]],
                small=[types([[p,z],[0,p]]) for z in range(2)])


def conj(a):
    return [a[0]]+[-t for t in a[1:]]


def add(a,b):
    return [s+t for s,t in zip(a,b)]


def neg(a):
    return [-x for x in a]


def cd(x,y):
    if len(x)==1:
        return [x[0]*y[0]]
    m = len(x)//2
    a,b,c,d = x[:m],x[m:],y[:m],y[m:]
    return add(cd(a,c),neg(cd(conj(d),b)))+add(cd(d,a),cd(b,conj(c)))


def unit(i,n=8):
    return [int(i==j) for j in range(n)]


U = [unit(i) for i in range(8)]
TABLE = [[cd(a,b) for b in U] for a in U]


def times(x,y):
    v = [0]*8
    for i,a in enumerate(x):
        if a:
            for j,b in enumerate(y):
                if b:
                    for k,c in enumerate(TABLE[i][j]):
                        if c:
                            v[k] += a*b*c
    return v


def dot(x,y):
    return sum(u*v for u,v in zip(x,y))


def adj(x):
    u = [x[k:k+8] for k in (3,11,19)]
    out = []
    tail = []
    for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]:
        out.append(x[j]*x[k]-dot(u[i],u[i]))
        tail += add(conj(times(u[j],u[k])),[-x[i]*a for a in u[i]])
    return out+tail


def polar(x,y):
    return add(adj(add(x,y)),neg(add(adj(x),adj(y))))


def inverse(x,y):
    w = polar(x,y)
    s = R(sum(w[:3]),2)
    return [s-c for c in w[:3]]+neg(w[3:])


def dimension(vectors):
    # Reduce sparse vectors against a normalised basis over the rationals.
    basis = {}
    for vector in vectors:
        x = {i:R(a) for i,a in enumerate(vector) if a}
        while x:
            k = min(x)
            if k not in basis:
                basis[k] = {j:R(a,x[k]) for j,a in x.items()}
                break
            coeff = x[k]
            for j,b in basis[k].items():
                x[j] = x.get(j,0)-coeff*b
                if not x[j]:
                    del x[j]
    return len(basis)


def differential(a,b,keys):
    # Differentiate the polarised cubic and the three products separately.
    c = [int(i in (5,15,25,26)) for i in range(27)]
    terms = [[1]*3+[0]*24,a,b,c]
    edges = [(1,2),(2,3),(3,1)]
    terms.extend(inverse(terms[i],terms[j]) for i,j in edges)
    coords = [(1,i) for i in range(3)]+[(2,i) for i in (0,1,2,3,11,19,20)]
    coords.extend((3,i) for i in range(27))
    gradients = {}
    for j,k in combinations_with_replacement(range(7),2):
        p = polar(terms[j],terms[k])
        gradients[j,k] = p[:3]+[2*t for t in p[3:]]
    matrix = [[] for key in keys]
    for label,i in coords:
        delta = {label:unit(i,27)}
        for pos,(left,right) in enumerate(edges,4):
            if label in (left,right):
                delta[pos] = inverse(delta[label],terms[right if label==left else left])
        for key,row in zip(keys,matrix):
            x,y,z = map(int,key)
            row.append(sum(dot(delta[u],gradients[v,w])
                           for u,v,w in ((x,y,z),(y,x,z),(z,x,y)) if u in delta))
    full = dimension(matrix)
    fixed = dimension([v[10:] for v in matrix])
    removed = [dimension([v for j,v in enumerate(matrix) if j!=i]) for i in range(len(keys))]
    check((full,fixed)==(29,19) and len(removed)==29 and set(removed)=={28})
    return full,fixed,removed


def chart():
    tags = ['003 006 016 005 025 015 045 145 046'.split(),
            '033 055 035 056 155 036 156 456 066'.split()]
    a = [1,0,-1]+[0]*24
    b = [2,3,4]+U[0]+U[0]+U[1]
    def read(idxs,selectors):
        x = [idxs.get(i,0) if isinstance(idxs,dict) else int(i in idxs) for i in range(27)]
        seq = [[1,1,1]+[0]*24,a,b,x,inverse(a,b),inverse(b,x),inverse(x,a)]
        ans = []
        memo = {}
        for i,j,k in selectors:
            if (i,j) not in memo:
                memo[i,j] = polar(seq[i],seq[j])
            w = memo[i,j]
            ans.append(dot(w,seq[k])+dot(w[3:],seq[k][3:]))
        return ans
    def cols(items,q):
        keys = [tuple(map(int,k)) for k in tags[q]]
        columns = []
        for elem in items:
            v = read(elem,keys)
            if len(elem)>1:
                # Isolate the mixed term by removing the two known norms.
                v = add(v,neg(add(read(elem[:1],keys),read(elem[1:],keys))))
            check(all(t.denominator==1 for t in v))
            columns.append([t.numerator for t in v])
        return list(map(list,zip(*columns)))
    l = cols([(i,) for i in [0,1,2,3,4,11,12,19,20]],0)
    g = cols([(5,),(5,13),(5,14),(5,21),(5,22),(13,),(13,21),(13,22),(21,)],1)
    ds = [minors(l),minors(g)]
    h = prod(a[i]-a[j] for i,j in combinations(range(3),2))
    sample = read((0,5,15,25),combinations_with_replacement(range(7),3))
    keep = '001 011 111 002 012 112 022 122 044 222'.split()+sum(tags,[])+['333']
    def collision(sign):
        return read({5:1,15:1,25:1,26:sign},combinations_with_replacement(range(7),3))
    differing = sum(x!=y for x,y in zip(collision(1),collision(-1)))
    # Compare the full multilinear polynomial by expanding complex products.
    expansion = {}
    for t in product(range(2),repeat=3):
        def insert(labels,sign,conjugate=-1):
            ids = tuple(2*j+i for j,i in zip(labels,t))
            scale = sign*(-1)**(ids.count(7)+int(conjugate>=0 and t[conjugate]))
            expansion[ids] = scale*cd(cd(unit(t[0],2),unit(t[1],2)),unit(t[2],2))[0]
        insert([0,0,0],1)
        for i in range(3):
            for r in (1,2,3):
                insert([r if j!=i else 0 for j in range(3)],-1,(i+2)%3)
        for perm in permutations((1,2,3)):
            insert(perm,-minors([unit(j-1,3) for j in perm]))
    total = 0
    for i,j,k in product(range(8),repeat=3):
        check(expansion.get((i,j,k),0)==dot(TABLE[i][j],conj(U[k])))
        total += 1
    def reconstruct(data):
        def eliminate(m,y):
            rows = [row+[z] for row,z in zip(m,y)]
            for j in range(len(m)):
                i = next(i for i in range(j,len(m)) if rows[i][j])
                rows[i],rows[j] = rows[j],rows[i]
                rows[j] = [R(v,rows[j][j]) for v in rows[j]]
                for i in range(len(m)):
                    if i!=j:
                        rows[i] = [u-rows[i][j]*v for u,v in zip(rows[i],rows[j])]
            check(all(row[-1].denominator==1 for row in rows))
            return [row[-1].numerator for row in rows]
        check(data[:10]==read({},[tuple(map(int,k)) for k in keep[:10]]))
        real = eliminate(l,data[10:19])
        c = dict(zip((0,1,2,3,4,11,12,19,20),real))
        pred = read(c,[tuple(map(int,k)) for k in tags[1]])
        gram = eliminate(g,add(data[19:28],neg(pred)))
        check(gram==unit(0,9)[:5]+[1,0,0,1])
        # With orthonormal rows, at a real extremum the determinant is a sign.
        possible = []
        for orientation in (-1,1):
            lift = c|{5:1,15:orientation,25:1}
            if read(lift,[(3,3,3)])==data[-1:]:
                possible.append((lift,orientation))
        check(len(possible)==1)
        lift,orientation = possible[0]
        return read(lift,combinations_with_replacement(range(7),3)),real+gram+[orientation]
    values = dict(zip(combinations_with_replacement(range(7),3),sample))
    reconstructed,witness = reconstruct([values[tuple(map(int,key))] for key in keep])
    check(reconstructed==sample)
    rank,known,removed = differential(a,b,keep)
    return dict(replay=witness,keep=keep,minimum=rank,fixed_rank=known,deletion_ranks=removed,
                basis=total,collision=differing,linear=tags[0],quad=tags[1],L=l,H=g,h=h,det=ds,
                factors=[int(R(t,h*h*h)) for t in ds],size=len(sample),sample=list(map(str,sample)))


def sections(axes):
    # Work directly with vertices in the trace-one hyperplane.
    points = [unit(k,27) for k in range(3)]
    for j,k in combinations(range(3),2):
        for axis in axes:
            point = [R(int(t in (j,k)),2) for t in range(3)]
            for t in range(3):
                point.extend([0]*8 if t in (j,k) else [R(v,4) for v in axis])
            points.append(point)
    def affine(face):
        return dimension([add(p,neg(face[-1])) for p in face[:-1]])
    check(affine(points)==26)
    tests = []
    for family in range(3):
        normal = unit(family,3)
        for block in range(3):
            normal.extend([0]*8 if block==family else [(-1)**(i+block) for i in range(8)])
        values = [dot(normal,p) for p in points]
        check(all(t>=0 for t in values) and any(values))
        face = [p for p in points if not dot(normal,p)]
        tests.append([dimension(face),affine(face)])
    check(all(pair==[26,25] for pair in tests))
    return tests


def geometry():
    points = range(1,8)
    triples = list(combinations(points,3))
    blades = [t for t in triples if t[0]^t[1]==t[2]]
    asks = ['123','124','125','127','134','135','137','145','147','237','247','267','347','367','467']
    reps = {}
    for p in permutations(points):
        t = (0,)+p
        block = tuple(tuple(sorted(t[i] for i in b)) for b in blades)
        reps.setdefault(tuple(sorted(block)),t)
    signatures = set()
    forms = set()
    incidence = []
    for supp,p in reps.items():
        parity = sum(p[i]>p[j] for i,j in combinations(points,2))%2
        spots = [asks.index(''.join(map(str,q))) if ''.join(map(str,q)) in asks else -1 for q in supp]
        incidence.append(sum(i>=0 for i in spots))
        signs = []
        for q in supp:
            i,j,k = [p.index(x) for x in q]
            signs.append(TABLE[i][j][k])
        for flips in product((-1,1),repeat=6):
            s = (1,)+flips+(prod(flips)*(-1)**parity,)
            val = tuple(v*s[i]*s[j]*s[k] for v,(i,j,k) in zip(signs,supp))
            forms.add((supp,val))
            signatures.add(tuple((i,c) for i,c in sorted(zip(spots,val)) if i>=0))
    frame = dict(asks=asks,supports=len(reps),orbit=len(forms),codes=len(signatures),
                 incidence=sorted({sum(t in supp for supp in reps) for t in triples}),
                 hits=sorted(set(incidence)))
    masks = []
    sets = []
    for i in points:
        swap = list(range(8))
        swap[i],swap[0] = 0,i
        # Affine functions on the binary cube.
        code = {tuple(((swap[k]&u).bit_count()+v)%2 for k in range(8))
                for u in range(8) for v in range(2)}
        masks.append(sorted(sum(x<<j for j,x in enumerate(w)) for w in code))
        sets.append({tuple(j for j in points if w[j]) for w in code if w[0] and sum(w)==4})
        for x,y in product(code,repeat=2):
            xy = times(x,y)
            check(all(z%2==0 for z in xy) and tuple(z%4//2 for z in xy) in code)
        for x,y in product(code,U):
            for z in (times(x,y),times(y,x)):
                check(tuple(a%2 for a in z) in code)
    tests = [(1,2,3),(1,2,4),(1,4,5),(2,4,6)]
    selectors = [sum(1<<i for i,c in enumerate(sets) if t in c) for t in triples]
    def ok(batch):
        blocks = [255]
        for mask in batch:
            blocks = [v for b in blocks for v in (b&mask,b&~mask) if v]
        return len(blocks)==8
    amounts = [sum(ok(batch) for batch in combinations(selectors,k)) for k in (3,4)]
    check(amounts[0]==0 and amounts[1]==140)
    least = min(size for size,count in zip((3,4),amounts) if count>0)
    base = set(tuple(z*s*2 for z in x) for x in U for s in (-1,1))
    full = base.copy()
    for w in code:
        if sum(w)==4:
            for signs in product((-1,1),repeat=4):
                it = iter(signs)
                full.add(tuple(next(it) if a else 0 for a in w))
    ray = [sum(1 for i in range(3) for v in V if dot(v,v)==4)+3 for V in (base,full)]
    orders = dict(tests=[''.join(map(str,t)) for t in tests],min_subset_size=least,
                  facet_ranks=sections(base),
                  answers=[[int(t in c) for t in tests] for c in sets+[set()]],
                  counts=amounts,units=[len(base),len(full)],rays=ray,
                  facets=sum(3 for _ in product((0,1),repeat=16)),masks=masks,
                  incidence=sorted({w.bit_count() for w in selectors}),index=len(code),
                  hull_gap=max(sum(map(abs,x)) for x in full)-2)
    return frame,orders


def mixed():
    # Enumerate the selection of a variable in each of twelve factors.
    pairs = [(0,1),(1,0),(1,1),(3,2),(3,1),(2,1)]*2
    c = [0]*13
    for mask in range(1<<12):
        c[mask.bit_count()] += prod(pair[1-(mask>>j&1)] for j,pair in enumerate(pairs))
    return dict(coeff=c,mixed=gcd(*(v*prod(range(1,k+1))*prod(range(1,13-k)) for k,v in enumerate(c))))


def turns():
    v = [unit(i,4) for i in range(4)]
    tr = [[cd(x,y)[0] for y in v] for x in v]
    def trans(rows):
        return [list(row) for row in zip(*rows)]
    j = trans([cd(v[1],y) for y in v])
    k = trans([cd(v[2],y) for y in v])
    f = trans([cd(y,v[1]) for y in v])
    forms = []
    for a,b in product([1,-1],repeat=2):
        diag = [s*dot(row,row) for s in (a,b) for row in j]
        forms.append([sum(t>0 for t in diag),sum(t<0 for t in diag)])
    return dict(J=j,K=k,F=f,trace=tr,disc=minors(tr),anchors=minors(
        [v[0],cd(v[0],v[1]),v[2],cd(v[2],v[1])]),signs=forms)


def law():
    spec = {-7:45,9:9,11:20,14:1}
    n = sum(spec.values())
    d = n-spec[-7]
    a = -min(spec)
    tr = [sum(m*t**k for t,m in spec.items()) for k in range(5)]
    t = R(tr[3],6*comb(n,3))
    v = R(tr[4]-2*comb(n,2)-12*comb(n,3),24*comb(n,4))
    # Three orbit masses from triangle and cycle equations.
    weights = [R(1+3*v+4*t,8),R(3*(1-v),4),R(1+3*v-4*t,8)]
    counts = [x*comb(n,4) for x in weights]
    check(all(x>0 and x.denominator==1 for x in counts))
    kernels = [0]*3
    grams = []
    for w,edges in zip(weights,[(1,1,1),(-1,1,1),(-1,-1,-1)]):
        g = [[a if i==j else 1 for j in range(4)] for i in range(4)]
        for (i,j),u in zip(combinations(range(1,4),2),edges):
            g[i][j] = g[j][i] = u
        grams.append(minors(g))
        pairs = list(combinations(range(4),2))
        for (i,j),(k,l) in product(pairs,repeat=2):
            idx = 2-len({i,j}&{k,l})
            # Sum over orthogonal sum/difference bases of each plane.
            trace = sum(R((g[i][k]+s*g[j][k]+r*g[i][l]+s*r*g[j][l])**2,
                          4*(a+s*g[i][j])*(a+r*g[k][l])) for s,r in product((1,-1),repeat=2))
            raw = R(grams[-1],a**4) if idx==2 else 0
            correction = R((a*a-1)**2*(d-3),a**4*(d-2))*(R(d,d-1)-trace)
            kernels[idx] += R(w*(raw-correction),[6,24,6][idx])
    # Apply one row to vectors in the three summands.
    eig = [0,0,0]
    for i,j in combinations(range(n),2):
        val = kernels[2-int(i<2)-int(j<2)]
        eig[0] += val
        eig[1] += val*(int(i==0)-int(i==2 or j==2))
        eig[2] += val*({(0,1):1,(0,3):-1,(1,2):-1,(2,3):1}.get((i,j),0))
    qt = tr[3]-13*tr[2]-41*tr[1]+693*tr[0]
    l = next(i for i in range(n+1) if i+9*(n-i)<=qt)
    gap = n*l+2*l*l-R(4*l*l,5)-115*l
    return dict(parameters=[a,d,n],traces=tr,moments=[str(t),str(v)],
                counts=list(map(int,counts)),gram=sorted(grams),kernel=list(map(str,kernels)),
                eigen=list(map(str,eig)),qtrace=qt,subset=l,margin=int(gap))


def solve(width,stage):
    pts = list(product(range(width+1),repeat=2))
    equations = {}
    for i,j in pts:
        labels = [i,j,j-i,i+j,2*j-i]
        for k in range(3+int(stage>=1)+int(stage==3)):
            equations.setdefault((k,labels[k]),set()).add((i,j))
    a = [[int(pt in s) for pt in pts] for s in equations.values()]
    if stage>=2:
        a.extend([int(pt==(i,j))-int(pt==(j,i)) for pt in pts]
                 for i,j in combinations(range(width+1),2))
    pivots = {}
    for row in a:
        while any(row):
            pos = next(i for i,c in enumerate(row) if c)
            if pos not in pivots:
                pivots[pos] = row
                break
            u = pivots[pos]
            row = [x*u[pos]-y*row[pos] for x,y in zip(row,u)]
            g = gcd(*row)
            if g:
                row = [x//g for x in row]
    free = sorted(set(range(len(pts)))-pivots.keys())
    if not free:
        return []
    check(len(free)==1)
    x = [int(i==free[0]) for i in range(len(pts))]
    for i in sorted(pivots,reverse=True):
        x[i] = R(-dot(x,pivots[i]),pivots[i][i])
    check(all(y.denominator==1 for y in x))
    sign = next(y for y in x if y)
    return [sign.numerator*y.numerator for y in x]


def projections(weights):
    grids, mass, score = [],[],[]
    for stage,d in enumerate((2,3,4,7)):
        check(not solve(d-1,stage))
        x = solve(d,stage)
        grids.append([x[i:i+d+1] for i in range(0,len(x),d+1)])
        mass.append(sum(abs(z) for z in x)//2)
        vs = []
        for c in range(6):
            bags = [[],[]]
            for (i,j),v in zip(product(range(d+1),repeat=2),x):
                bags[int(v<0)] += [[i,j,j-i,i+j,2*j-i,3*j-i][c]]*abs(v)
            vs.append(sum(abs(bags[0].count(i)-bags[1].count(i)) for i in set(sum(bags,[]))))
        score.append(vs)
    profiles = []
    for g in grids[-2:]:
        for slope in range(1,4):
            d = len(g)-1
            a = [[0]*((slope+1)*d+4) for _ in range(2)]
            for i,row in enumerate(g):
                for j,count in enumerate(row):
                    for k in weights:
                        a[int(count<0)][d-i+slope*j+k] += abs(count)
            pair = []
            for hist in a:
                seq = [0]
                for i in range(1,len(hist)):
                    seq.append(seq[-1]+sum(hist[i:]))
                pair.append(seq)
            profiles.append(pair)
    return dict(calibrated=profiles,grids=grids,mass=mass,width=[len(x)-1 for x in grids],variation=score)


def build():
    f,o = geometry()
    calc = local()
    blocks = dict(extension=calc,chart=chart(),frames=f,orders=o,cartan=mixed(),
                  period=turns(),average=law(),flags=projections(calc['types'][4]))
    constants = dict(chart='h keep linear quad',frames='asks',orders='facets tests',
                     extension='evaluation link',period='signs',average='parameters')
    named = sorted(f'{group}.{item}' for group,s in constants.items() for item in s.split())
    computed = sum(len(section.keys()-constants.get(k,'').split()) for k,section in blocks.items())
    blocks['classification'] = dict(computed_count=computed,specification_count=len(named),
                                    inputs_or_proof_constants=named)
    return blocks


def subset_sentence(order):
    word = {3:'Three',4:'Four'}[order['min_subset_size']]
    three,four = order['counts']
    return (f'{word} suffice and are necessary to identify the order. '
            f'Among the 35 tests, {three} three-subsets and {four} four-subsets separate all eight orders.')


BASE = {'MANUSCRIPT.md': '4fbab85e26afcbdcc5a1722cbebf4669607b86a2d0f9bb2dd51b564fdf4d67f9', 'STUDY_REPORT.md': 'd55a73d576431741d1125430099f2fb58e9a1660750fcdfc7f161b53fba3c53b'}


def main():
    import hashlib
    from pathlib import Path
    if sys.argv[1:]==['--write']:
        import subprocess
        return subprocess.call([sys.executable,'-I','-B','run_r4.py','--write','--jobs','2'])
    if sys.argv[1:] not in ([],['--check'],['--emit']):
        raise ValueError("usage")
    documents = {name:Path(name).read_bytes() for name in BASE}
    for name,digest in BASE.items():
        if hashlib.sha256(documents[name]).hexdigest()!=digest:
            raise ValueError("document "+name)
    results = build()
    claim = subset_sentence(results['orders']).encode('ascii')
    for name,raw in documents.items():
        if raw.count(claim)!=1:
            raise ValueError("document "+name)
    blob = json.dumps(results,indent=2,sort_keys=True)+'\n'
    if '--emit' in sys.argv:
        sys.stdout.write(blob)
    else:
        if Path('langlands_hg_certificates.json').read_bytes()!=blob.encode():
            raise ValueError("certificate")
        print("PASS independent")
    return 0


if __name__=='__main__':
    try:
        sys.exit(main())
    except (OSError,ValueError,ArithmeticError,LookupError,TypeError) as exc:
        print("FAIL",str(exc),file=sys.stderr)
        sys.exit(1)
