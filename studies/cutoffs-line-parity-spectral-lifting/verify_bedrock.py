"""Deterministic finite checks. Run from any directory in isolated mode."""
import ast
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from math import gcd, isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
CENSUS = ROOT.joinpath("census")
CHECKS = 0


class Rejected(ValueError):
    pass


def require(ok, message):
    global CHECKS
    CHECKS += 1
    if not ok:
        raise Rejected(message)


def bits(x):
    while x:
        y = x & -x
        yield y.bit_length() - 1
        x -= y


def lines(name):
    return [tuple(map(int, s.split())) for s in CENSUS.joinpath(name).read_text().splitlines()]


def solve(rows, size):
    """Pivot at the high bit, constant at bit zero. Return affine basis."""
    pivots = {}
    for r in rows:
        while r:
            k = r.bit_length() - 1
            if k == 0:
                return None
            if k not in pivots:
                pivots[k] = r
                break
            r ^= pivots[k]
    out = []
    for i in range(size + 1):
        if i in pivots:
            continue
        v = 1 << i
        for k in sorted(pivots):
            if (v & pivots[k]).bit_count() % 2:
                v |= 1 << k
        out.append(v >> 1)
    return out


def space(basis):
    a = [basis[0]]
    for b in basis[1:]:
        a += [v ^ b for v in a]
    return a


def binary_rank(rows):
    p = {}
    for r in rows:
        while r:
            k = r.bit_length()
            if k not in p:
                p[k] = r
                break
            r ^= p[k]
    return len(p)


def minimal_rows(rows):
    out = []
    for x in sorted(set(rows), key=lambda v: (v.bit_count(), v)):
        if not any((x & y) == y for y in out):
            out.append(x)
    return tuple(out)


def hitting(rows):
    """Minimum coordinate transversal, by branching on a shortest constraint."""
    base = minimal_rows(rows)
    require(0 not in base, "unseparated survivor")
    @lru_cache(None)
    def go(todo):
        if not todo:
            return 0
        candidates = [1 << j for j in bits(todo[0])]
        covers = {a: tuple(r for r in todo if not r & a) for a in candidates}
        # A column covered everywhere by another can always be replaced.
        keep = []
        for a in sorted(candidates, key=lambda x: len(covers[x])):
            if not any(all(r & b for r in todo if r & a) for b in keep):
                keep.append(a)
        return min((a | go(covers[a]) for a in keep), key=lambda x: (x.bit_count(), x))
    mask = go(base)
    require(all(r & mask for r in rows), "transversal")
    return mask, len(base)


def primitive(v):
    g = gcd(*v)
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(x // g for x in v)


def delta(a, b):
    return tuple(x - y for x, y in zip(a, b))


def planar(sites):
    dirs = sorted({primitive(delta(p, q)) for p, q in combinations(sites, 2)})
    code = {d: 1 << j for j, d in enumerate(dirs)}
    labels = [[code[primitive(delta(p, q))] if i != j else 0
               for j, q in enumerate(sites)] for i, p in enumerate(sites)]
    @lru_cache(60000)
    def losses(mask):
        if not mask:
            return 0
        one = mask & -mask
        row = labels[one.bit_length()-1]
        rest = mask ^ one
        hit = 0
        for j in bits(rest):
            hit |= row[j]
        return hit ^ losses(rest)
    return dirs, losses


def box_system(a, c, sites):
    # At slope t the two outer images are A+t and C-t.
    # The new loss is a single bit at each middle site in their union.
    shifts = defaultdict(int)
    for j, (x, y) in enumerate(sites):
        for u, v in a:
            shifts[x-u, y-v] |= 2 << j
        for u, v in c:
            shifts[u-x, v-y] |= 2 << j
    for x, y in a:
        for u, v in c:
            shifts[(u-x)//2, (v-y)//2] ^= 1
    return solve([*shifts.values(), ((1 << len(sites))-1)*2 + (len(a)+len(c))%2],
                 len(sites))


def profile(hist, dirs):
    cover, irredundant = hitting(hist)
    return dict(distinct=len(hist), rank=binary_rank(hist), minimal_supports=irredundant,
                minimum_tests=cover.bit_count(), directions=[dirs[i] for i in bits(cover)],
                singleton_constraints=[dirs[i] for i in range(len(dirs)) if 1 << i in hist])


def fixed_box():
    caps = [(2*(i%4), 2*(i//4)) for i in range(12)]
    sites = [(i%9-1, i//9-1) for i in range(63)]
    dirs, hor = planar(sites)
    def cap(mask):
        return [caps[i] for i in bits(mask)]
    def expand(x):
        return sum(1 << sites.index(p) for p in x)
    hist, totals, nullity = Counter(), Counter(), Counter()
    good = []
    pairs = lines('pairs.txt')
    require(len({(i,j) for i,j,_ in pairs}) == len(pairs) == 460, "pair file")
    for i,j,n in pairs:
        a,c = cap(i),cap(j)
        basis = box_system(a,c,sites)
        require(basis and 1 << (len(basis)-1) == n, "affine rank")
        key = 'equal' if i == j else 'different'
        totals[key] += n
        nullity[key, len(basis)-1] += 1
        base = hor(expand(a)) ^ hor(expand(c))
        for b in space(basis):
            fail = base ^ hor(b)
            if fail:
                hist[fail] += 1
            else:
                pts = [(*p,0) for p in a] + [(*sites[r],1) for r in bits(b)] + [(*p,2) for p in c]
                good.append((i,j,len(basis)-1,sorted(pts)))
    require(totals == {'equal':9992,'different':100832}, "box totals")
    s = lines('control34.txt')
    require(sorted(t for _,_,_,t in good) == sorted([sorted(s),sorted((x,4-y,z) for x,y,z in s)]),
            "box solutions")
    log = CENSUS.joinpath('fixed.txt').read_text()
    for key, label, n in [('equal','equal',4095),('different','unequal',4095*4094)]:
        require(f'{label} masks systems={n} ' in log, "raw caps")
        dims = ' '.join(f'{d}x{count}' for (k,d),count in sorted(nullity.items()) if k==key)
        require('free: '+dims+'\n' in log, "nullity spectrum")
    return dict(totals=totals, surviving_caps=[list(t[:3]) for t in good],
                nullities=sorted([k,d,n] for (k,d),n in nullity.items()),
                horizontal=profile(hist,dirs))


def shifted(x,y):
    keep = sum(1 << j for j in range(25) if 0 <= j%5+x < 5 and 0 <= j//5+y < 5)
    n = x+5*y
    return (lambda a: (a & keep) << n) if n >= 0 else (lambda a: (a & keep) >> -n)


def cube():
    hdirs,hor = planar([(i%5,i//5) for i in range(25)])
    rows = lines('last4.txt')
    require(len(rows)==8 and len({(a,b,d,e) for a,b,c,d,e in rows})==6,"span four list")
    hist = Counter()
    for a,b,c,d,e in rows:
        hist[hor(a)^hor(b)^hor(c)^hor(d)^hor(e)] += 1
    last = profile(hist,hdirs)
    rows = lines('last3.txt')
    require(len(rows)==18756, "span three list")
    dirs = list(product(range(-4,5), repeat=2))
    ops = [(shifted(x,y),shifted(2*x,2*y),shifted(3*x,3*y)) for x,y in dirs]
    hist = Counter()
    for a,b,c,d in rows:
        require(hor(a)^hor(b)^hor(c)^hor(d)==0, "span three horizontal")
        bad = 0
        for i,(u,v,w) in enumerate(ops):
            # Count each later
            # endpoint once, even when the line has more than two points.
            hits = (u(a)&b)^((u(b)|v(a))&c)^((u(c)|v(b)|w(a))&d)
            if hits.bit_count()%2:
                bad |= 1 << i
        hist[bad] += 1
    for i, (shells, num, after) in enumerate([(4262073,0,0),(9053671116,8550983,18756),
                                             (881581528,8,0)], 2):
        s = CENSUS.joinpath(f'span{i}.txt').read_text()
        require(f'shells={shells} ' in s and f'candidates={num} horizontal={after} all=0 spanning=0' in s,
                "span totals")
    return dict(span3=profile(hist,dirs), span4=last)


def odd_losses(points):
    """Insert points once. A new point contributes once per occupied direction."""
    fail = set()
    for i, p in enumerate(points):
        fail.symmetric_difference_update({primitive(delta(p,q)) for q in points[:i]})
    return sorted(fail)


def det(a,b,c):
    return sum(a[i]*(b[i-2]*c[i-1]-b[i-1]*c[i-2]) for i in range(3))


def control_group(s):
    # Every affine automorphism fixes the mean. A finite permutation has
    # absolute determinant one, preserving the sums used to prune images.
    n = len(s)
    mean = tuple(map(sum,zip(*s)))
    v = [tuple(n*x-y for x,y in zip(p,mean)) for p in s]
    labels = {a:sum(abs(det(a,b,c)) for b,c in combinations(v,2)) for a in v}
    a,b,c = min((t for t in combinations(v,3) if det(*t)),
                key=lambda t: sum(list(labels.values()).count(labels[u]) for u in t))
    den = det(a,b,c)
    images = [[x for x in v if labels[x]==labels[u]] for u in (a,b,c)]
    def coordinates(x):
        return det(x,b,c),det(a,x,c),det(a,b,x)
    def apply(t,x):
        return tuple(sum(Q(i*j,den) for i,j in zip(coordinates(x),col)) for col in zip(*t))
    found = []
    for t in product(*images):
        if abs(det(*t))==abs(den) and {apply(t,x) for x in v}==set(v):
            mat = [apply(t,e) for e in [(1,0,0),(0,1,0),(0,0,1)]]
            require(all(not row[j] for i,row in enumerate(mat) for j in range(3) if j!=i), "axes")
            found.append(tuple(int(row[i]) for i,row in enumerate(mat)))
    require(sorted(found)==list(product((-1,1),(1,),(-1,1))), "control group")
    return sorted(found)


def geom():
    s = lines('control34.txt')
    require(len(s)==len(set(s))==34 and not odd_losses(s), "control LAE")
    group = control_group(s)
    a = [(x-3,y) for x,y,z in s if z==0]
    b = [(x-3,y) for x,y,z in s if z==1]
    require(sorted(a)==sorted((x-3,y) for x,y,z in s if z==2) and not odd_losses(b), "middle")
    # Central inversion and the two eigenline parity formulas.
    for signs in group:
        pts = [(x-3,y,z-1) for x,y,z in s]
        j = lambda p: tuple(i*x for i,x in zip(signs,p))
        for u in {primitive(delta(p,q)) for p,q in combinations(pts,2)}:
            if primitive(j(u))!=u:
                continue
            i = next(bits(sum(1<<r for r,x in enumerate(u) if x)))
            def intercept(p):
                return tuple(x*u[i]-p[i]*y for x,y in zip(p,u))
            occ = {intercept(p) for p in pts}
            fixed = {p for p in occ if j(p)==p}
            if u==j(u):
                expected = {intercept(p) for p in pts if p==j(p)}
            else:
                expected = {intercept(p) for p in pts if intercept(delta(p,j(p)))==(0,0,0)}
            require(fixed==expected and len(fixed)%2==len(occ)%2==0,"fixed cosets")
    # Non-affine projectivity p -> p/(10+x). Use common integral scaling.
    scale = 1
    for x,_,_ in s:
        scale *= 10+x
    bad = odd_losses([tuple(x*(scale//(10+p[0])) for x in p) for p in s])
    require(len(bad)==380 and bad[0]==(1,-4,-1), "projective counterexample")
    def lift(d):
        return [(*p, *([0]*len(d[0]))) for p in b]+[(*p,*v) for v in d for p in a]
    tests = {}
    for r in range(1,7):
        d = [tuple(sign*int(i==j) for i in range(r)) for j in range(r) for sign in (-1,1)]
        pts = lift(d)
        require(len(pts)==18+16*r and not odd_losses(pts),"axis construction")
        tests[str(r)] = len(pts)
    for name,d in [('oblique',[(x,y) for x in range(-5,6) for y in range(-5,6) if x*x+y*y==25]),
                   ('cube',list(product((-1,1),repeat=3)))]:
        pts = lift(d)
        require(not odd_losses(pts), "sphere construction")
        tests[name] = len(pts)
    # Chord keys for a regular 5n-gon are sums of indices mod 5n.
    for n in range(3,80,4):
        counts = Counter((x+y)%(5*n) for x,y in combinations([j for j in range(5*n) if j%5],2))
        require(set(counts.values())=={2*n,(3*n-1)//2} and all(not v%2 for v in counts.values()),
                "odd dihedral")
    # Proper signed permutations. Check the two exceptional direction
    # counts for a generic octahedral orbit and its body-diagonal union.
    def orbit(v,tetra):
        out = set()
        for p in permutations(range(3)):
            sign = (-1)**sum(i>j for i,j in combinations(p,2))
            if tetra and sign<0:
                continue
            for a0,b0,c0 in product((-1,1),repeat=3):
                if a0*b0*c0==sign:
                    out.add(tuple(v[i]*t for i,t in zip(p,(a0,b0,c0))))
        return sorted(out)
    require([len(orbit(v,t)) for v in [(1,1,1),(1,2,3)] for t in (True,False)]==[4,8,12,24],
            "rotation orbits")
    for x,y,z in combinations(range(1,9),3):
        t = orbit((x,y,z),False)
        for extra in [[],orbit((1,1,1),False)]:
            require(len({a for a,b0,c0 in t+extra if b0*z==c0*x})==1,"octahedral shadow")
    for t in [(1,), (1,2), (-3,1,2), (1,2,3,4,5)]:
        pts = [tuple(h*x for x in v) for v in orbit((1,1,1),True) for h in t]
        require(odd_losses(pts),"tetrahedral rays")
    return dict(group=group,projective_odd=len(bad),first_bad=bad[0],sphere_sizes=tests)


def golden():
    # Pairs (a,b) denote a+b*phi.
    def mul(p,q):
        a,b=p
        c,d=q
        return a*c+b*d,a*d+b*c+b*d
    def add(p,q):
        return p[0]+q[0],p[1]+q[1]
    require(add((0,1),mul((-1,1),(-1,1)))==(2,0),"gold trade")
    pts = []
    for i in range(3):
        for u,v in product((-1,1),repeat=2):
            p = [(0,0),(u,0),(0,v)]
            pts.append(p[i:]+p[:i])
    dots = Counter(tuple(map(sum,zip(*(mul(x,y) for x,y in zip(p,q))))) for p,q in combinations(pts,2))
    require(dots=={(0,1):30,(0,-1):30,(-2,-1):6}, "sphere chords")
    require(mul((2,1),(2,1))==mul((5,0),mul((0,1),(0,1))), "normalized dot")
    grids = []
    for m in (1,2):
        a,b = 0,1
        for _ in range(24):
            a,b = b,m*b+a
        grids.append(gcd(a,b-m*a-1))
    require(grids==[144,27720], "metallic grids")
    return dict(grids=grids,dots=sorted((x,y,n) for (x,y),n in dots.items()))


def score(graph,n):
    full = (1<<n)-1
    rows = [x & full for x in graph[:n]]
    closed = {full}
    for r in set(rows):
        closed |= {a & r for a in closed}
    peak = 0
    for a in closed:
        if a.bit_count() >= 2:
            h = sum(x & a == a for x in rows)
            if h >= 2:
                peak = max(peak,h*a.bit_count())
    return len(closed),peak


def binary_graph(words):
    legal = set(words)
    return [sum(1<<j for j,y in enumerate(words) if not x & y and x|y in legal) for x in words]


def numeral(caps,limit,ost=True):
    # Least significant digit first. Each extension prepends a more
    # significant block in numeric order. No floating point evaluation.
    words = [()]
    for cap in caps:
        words = [w+(i,) for i in range(cap+1) for w in words
                 if not (ost and i==cap and w and w[-1])][:limit]
        if len(words)==limit:
            break
    active = caps[:len(words[0])]
    def edge(x,y):
        last = 0
        for i,j,d in zip(x,y,active):
            if i+j>d or (ost and i+j==d and last):
                return False
            last = i+j
        return True
    return [sum(1<<j for j,y in enumerate(words) if edge(x,y)) for x in words]


def bwords(limit,legal):
    w = [0]
    i = 0
    while len(w)<limit:
        w += [x+(1<<i) for x in w if legal(x+(1<<i))]
        i += 1
    return w


def separated(x,d):
    return all(not x & (x>>i) for i in range(1,d))


def path_peak(n):
    a,b = 0,1
    for _ in range(n):
        a,b = b,a+b
    return 2*a


def binary_tests():
    hits = {}
    cases = 0
    for kind in ('free','path'):
        for n in range(3,6 if kind=='free' else 8):
            w = [x for x in range(1<<n) if kind=='free' or separated(x,2)]
            block = w.index(1<<(n-1))
            outer = [x for x in w[block:] if x&1]
            for ban in range(1,1<<len(outer)):
                bad = {outer[i] for i in bits(ban)}
                words = [x for x in w if x not in bad]
                g = binary_graph(words)
                c,p = score(g,len(words))
                if kind=='free':
                    if ban==(1<<len(outer))-1:
                        require((c,p)==(1<<(n-1),3<<(n-2)), "isolated edge")
                    else:
                        require(c>=1<<n>p, "missing word")
                else:
                    c0,p0 = score(g,block+1)
                    require(c!=p and c0!=p0 and p<path_peak(n), "path departure")
                    if n>3:
                        require(min(c,c0)>=path_peak(n), "cycle bound")
                cases += 1
            hits[f'{kind}{n}'] = (1<<len(outer))-1
    for n in range(3,14):
        # Check the cyclic blank formula by counting independent even blank sets.
        pairs = [(1<<j)|(1<<((j+1)%n)) for j in range(n)]
        count = 0
        for empty in range(1<<n):
            if empty.bit_count()%2==0 and all(empty & p != p for p in pairs):
                count += 2
        correction = [2,1,-1,-2,-1,1][n%6]
        require(count==path_peak(n)+path_peak(n-3)//2+correction,"cycle count")
        require(n==3 or count>=path_peak(n),"cycle comparison")
    out = {}
    for k in range(3,11):
        m = 1 << (k-1)
        g = binary_graph(list(range(2*m-1)))
        require(score(g,m)==(m,m), "pre-k")
        out[k] = score(g,m+1)
        require(out[k]==(2*m,2*m-2),"k gap")
    return dict(departures=hits,cases=cases,first_k=out)


def charts():
    k3 = lambda x: not x & (x>>1) & (x>>2)
    lucas = lambda x: separated(x,2) and (x&7).bit_count()<=1
    charts = {}
    for name,ok in [('gold',lambda x: separated(x,2)),('lucas',lucas),('binary',lambda x: True),
                    ('tribonacci',k3),('plastic',lambda x: separated(x,5))]:
        charts[name] = binary_graph(bwords(128,ok))
    charts['pell'] = numeral([1]+[2]*10,128)
    charts['ternary'] = numeral([2]*8,128,False)
    charts['decimal'] = numeral([9]*8,128,False)
    out = {}
    for name,g in charts.items():
        scores = {n:score(g,n) for n in range(4,129)}
        hits = [n for n,(m,p) in scores.items() if m==p]
        out[name] = dict(equal=len(hits),at32=scores[32],at4=scores[4],exceptions=hits if len(hits)<125 else [])
        if name in ('gold','binary'):
            for n,mp in scores.items():
                d = (n-1).bit_length() if name=='binary' else bwords(n,lambda x: separated(x,2))[n-1].bit_length()
                p = (1<<d) if name=='binary' else path_peak(d)
                require(mp==(p,p),"all-cutoff control")
    names = ['gold','lucas','binary','ternary','decimal','pell','tribonacci','plastic']
    require([out[n]['equal'] for n in names]==[125,0,125,0,0,0,1,5],"eight controls")
    require([out[n]['at32'][1] for n in names]==[26,36,32,144,340,77,40,20],"chart peaks")
    require(out['tribonacci']['exceptions']==[4] and out['plastic']['exceptions']==list(range(7,12)),
            "sporadic hits")
    for a,b in product(range(2,45),repeat=2):
        f = lambda i: path_peak(i)//2
        require(2*f(a+b-1)-f(a+1)*f(b+1)==f(a-2)*f(b-2),"corner formula")
    return out


def ostrowski():
    buckets = Counter()
    # Every effective list of length six over 1..3. Compare the first
    # failure with the point where a digit > 1 is first available.
    for ds in product(range(1,4),repeat=6):
        index = next((i for i,d in enumerate(ds) if d>1),None)
        pred = None if index is None else max(4,1+path_peak(index+2)//2)
        g = numeral(ds, pred or 21)
        observed = next((n for n in range(4,len(g)+1) if len(set(score(g,n)))>1),None)
        require(observed==pred,"continued fraction")
        buckets[str(pred)] += 1
    controls = {}
    for m in range(1,21):
        expansions = {'metallic':[m]*6,'constant_cf':([m-1] if m>1 else [])+[m]*6,
                      'integer_radix':[m]*6}
        for name,digits in expansions.items():
            v = score(numeral(digits,4,name!='integer_radix'),4)
            require((v[0]==v[1])==(m==1), "radix witness")
            if m<=7:
                controls[f'{name}_{m}'] = v
    for j in range(2,14):
        n = path_peak(j+2)//2+1
        g = numeral([1]*j+[2],n)
        require(score(g,n)[0]==path_peak(j) and score(g,n)[1]>=2*n, "late digit")
    return dict(first=buckets,at4=controls)


def laver():
    prev = [[0]]
    result = []
    for m in range(1,9):
        n = 1<<m
        table = [list(range(n))]
        for i in range(1,n):
            row = [0]*n
            for j in range(n-1,0,-1):
                row[j] = table[row[(j+1)%n]][i-1]
            require(max(row)<i and row[-1]==i-1,"descent")
            table.append(row)
        for p,row in enumerate(table):
            require(all(v%(n//2)==prev[p%(n//2)][j%(n//2)] for j,v in enumerate(row)),"tower")
        prev = table
        passed = []
        for w in range(n):
            yes = all(table[x&w][y&w]==v&w for x,row in enumerate(table) for y,v in enumerate(row))
            if yes:
                passed.append(w)
            else:
                i = next(j for j in range(m) if not w>>j&1)
                require(table[0][w]!=w&table[1<<i][w],"hole witness")
        require(passed==[(1<<k)-1 for k in range(m+1)],"prefix masks")
        result.append(len(passed))
        if m==3:
            ranks = [next(d for d in range(1,n+1) if r[d:]+r[:d]==r).bit_length()-1
                     for r in [table[x+1] for x in (1,3,4)]]
            require(ranks==[1,2,1], "period witness")
            h = [next(d for d in range(1,n+1) if r[d:]+r[:d]==r) for r in
                 [table[i] for i in (2,6,7)]]
            require(h==[2,4,4], "separating periods")
    floor = lambda x:(x+isqrt(5*x*x))//2
    require([floor(x) for x in (1,3,4)]==[1,4,6],"floor witness")
    require([floor(x) for x in (1,5,6)]==[1,8,9],"separating floors")
    z = bwords(8,lambda x: separated(x,2))
    require(z[1]|z[5]==z[6] and not z[1]&z[5],"second legal pair")
    require([(x,y) for x in range(1,5) for y in range(x,5-x)
             if not z[x]&z[y] and separated(z[x]|z[y],2)]==[(1,3)],"first pair")
    return result


def extra_charts():
    full = [2,5]
    while len(full)<7:
        full.append(2*full[-1]+full[-2])
    pell = numeral([1]+[2]*6,full[-1])
    counts = [2,4,12]
    for _ in range(4):
        counts.append(2*counts[-1]+2*counts[-2]-counts[-3])
    for i,n in enumerate(full,1):
        c,p = score(pell,n)
        require(c==counts[i-1] and (i<2 or c<(path_peak(i+1)*path_peak(i+2))//4<=p),"Pell full")
    m0,m1,m2 = 2,4,12
    for i in range(4,101):
        m0,m1,m2 = m1,m2,2*m2+2*m1-m0
        require(m2<path_peak(i+1)*path_peak(i+2)//4, "Pell inequality")
    for d in range(3,9):
        t = [1]*d
        for r in range(d,90):
            t.append(t[-1]+t[-d])
        for r in range(d+1,90):
            require((t[r] > 2*t[r-d+1]) == (d!=3 or r not in (5,6)), "spacing inequality")
        g0 = bwords(160,lambda x: separated(x,d))
        graph = binary_graph(g0)
        for n in range(4,161):
            w = g0[n-1].bit_length()
            c,p = score(graph,n)
            require(c==2*t[w-1] and ((c==p)==(w in (d+1,d+2) or (d==3 and w in (7,8)))),
                    "spacing classification")
    for b in range(3,11):
        g = numeral([b-1]*8,140,False)
        for n in range(4,141):
            c,p = score(g,n)
            require(c<p,"radix strict")
    return counts


def transform(a):
    y = list(a)
    n = len(y)
    require(n and n & (n-1)==0,"dyadic length")
    h = 1
    while h<n:
        for i in range(0,n,2*h):
            for j in range(i,i+h):
                y[j],y[j+h] = y[j]+y[j+h],y[j]-y[j+h]
        h *= 2
    return y


def signs(k,word):
    n = 1<<k
    return [1-2*((word>>i)&1) for i in range(n)]


def sign_integral(y):
    n = len(y)
    require(all(x in (1,-1) for x in y) and all(x%n==0 for x in transform(y)), "sign lift")


def sign_audit():
    result = {}
    for k in range(5):
        n = 1<<k
        rows = [(1<<0)^(1<<x)^(1<<(1<<j))^(1<<(x^(1<<j))) for j in range(k) for x in range(1,1<<j)]
        require(binary_rank(rows)==len(rows)==n-1-k,"independent faces")
        hist = Counter()
        nearest = Counter()
        for word in range(1<<n):
            y = signs(k,word)
            z = transform(y)
            require(transform(z)==[n*x for x in y],"inversion")
            u = sum(x**4 for x in z)
            if k<=3:
                raw = sum(y[x]*y[x^a]*y[x^b]*y[x^a^b] for x,a,b in product(range(n),repeat=3))
                require(raw*n==u,"U2 fourth moment")
                for x,b in product(range(n),repeat=2):
                    edges = (y[x],y[b],y[0]*y[x^b])
                    require(edges[0]*edges[1]*edges[2]==(-1)**sum((word>>i)&1 for i in (0,x,b,x^b)),
                            "square trace")
            syndrome = sum(((word&r).bit_count()%2)<<j for j,r in enumerate(rows))
            hist[syndrome] += 1
            rho = max(map(abs,z))
            lift = all(x%n==0 for x in z)
            require(lift==(syndrome==0) and lift==(u==n**4) and lift==(rho==n), "RM equivalences")
            require(rho**4<=u<=rho*rho*n*n,"stability")
            # Unscaled squared error multiplied by N.
            err = sum(min(abs(x),n-abs(x))**2 for x in z)
            ties = sum(2*abs(x)==n for x in z)
            require(err==n*min(n,2*(n-rho)) and ties<=4 and
                    sum(2*abs(x)>n for x in z)<=1, "nearest integral vector")
            nearest[1<<ties] += 1
        require(len(hist)==1<<(n-k-1) and set(hist.values())=={2*n},"syndrome fibers")
        result[k]=dict(rank=len(rows),lifts=hist[0],nearest_multiplicities=sorted(nearest.items()))
    for k in range(1,5):
        n = 1<<k
        for mask in range(n):
            cols = [0]+[sum(((x&mask)>>i&1)<<x for x in range(n)) for i in range(k)]
            for x,y in product(range(n),repeat=2):
                require(((x^y)&mask)==((x&mask)^(y&mask)), "linear mask")
            for z in cols:
                sign_integral(signs(k,z))
    return result


def glue():
    pairs = Counter()
    for a,b,c,d in product(range(4), repeat=4):
        p = ((a+c)%4,(b+d)%4,(a-c)%4,(b-d)%4)
        if p[0]%2:
            pairs[p] += 1
    require(len(pairs)==32 and set(pairs.values())=={4},"mod four fibers")
    for a,b,c,d in product(range(4),repeat=4):
        if a%2 and c%2:
            require(((a,b,c,d) in pairs)==(b%2==d%2), "unit compatibility")
    for d in range(1,33):
        diff = 1<<d
        require(diff%(1<<d)==0 and diff%(2<<d)!=0,"jet obstruction")
    for y in product(range(-1,2),repeat=8):
        ds = [sum((-1)**(x.bit_count()-z.bit_count())*y[z] for z in range(8) if z&x==z)
              for x in range(8)]
        require(all(v%8==0 for v in transform(y))==all(v%(1<<i.bit_count())==0
                    for i,v in enumerate(ds)),"Walsh divisibility")
    require(any(x%8 for x in transform([1]*7+[5])), "top face")
    return [len(pairs),64,4]


# Exact real matrices, including rectangular maps.
def mm(a,b):
    require(len(a[0])==len(b),"matrix shape")
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*b)) for row in a)


def adj(a):
    return tuple(zip(*a))


def tr(a):
    return sum(row[i] for i,row in enumerate(a))


def triangle(a,b,c):
    return tr(mm(adj(c),mm(b,adj(a))))


def norm2(a):
    return sum(x*x for row in a for x in row)


def gauge(u,a,v):
    return mm(u,mm(a,adj(v)))


def spectral():
    rot = ((Q(3,5),Q(-4,5)),(Q(4,5),Q(3,5)))
    ref = ((0,1),(1,0))
    uni = [rot,adj(rot),ref,((1,0),(0,1))]
    for u in uni:
        require(mm(adj(u),u)==uni[-1],"orthogonal")
    mats = [(p[:2],p[2:]) for p in product((-1,0,1),repeat=4)]
    order = 0
    for a,b in product(mats,repeat=2):
        c = ((1,2),(-1,1))
        t = triangle(a,b,c)
        require(t*t<=norm2(a)*norm2(b)*norm2(c),"paired packet bound")
        order += int(t!=tr(mm(adj(c),mm(adj(a),b))))
    require(order==5168,"matrix order")
    rect = (((1,2),(3,4),(2,-1)), ((-1,2),), ((2,1,-3),))
    a,b,c = rect
    q = ((1,0,0),(0,0,1),(0,1,0))
    w = ((-1,),)
    require(triangle(gauge(q,a,rot),gauge(w,b,rot),gauge(w,c,q))==triangle(a,b,c),
            "rectangular gauge")
    a,b,c = ((1,2),(3,4)), ((1,3),(4,1)),((1,0),(2,-1))
    for u,v,w in product(uni,repeat=3):
        require(triangle(gauge(v,a,u),gauge(w,b,u),gauge(w,c,v))==triangle(a,b,c),"gauge")
    # Complex scalar phases as rational pairs. The second packet is
    # the conjugate. A missing edge leaves a tree with no phase modulus.
    def times(a,b):
        x,y=a
        u,v=b
        return x*u-y*v,x*v+y*u
    def bar(p):
        return p[0],-p[1]
    phases = [(1,0),(0,1),(-1,0),(Q(3,5),Q(4,5))]
    loop = lambda a,b,c:times(bar(c),times(b,bar(a)))
    for a,b,c,u,v,w in product(phases,repeat=6):
        act = lambda p,e,q:times(p,times(e,bar(q)))
        h = loop(a,b,c)
        require(loop(act(v,a,u),act(w,b,u),act(w,c,v))==h and times(h,bar(h))==(1,0),"phase")
    require(loop(phases[0],phases[0],phases[0])!=loop(phases[0],phases[2],phases[0]),"edge rephase")
    for size in (2,3,4):
        for x,y,z in product(product((-1,0,1),repeat=size),repeat=3):
            t = 2*sum(a*b*c for a,b,c in zip(x,y,z))
            roots2 = [sum(j*j for j in u) for u in (x,y,z)]
            bound = 4*roots2[0]*roots2[1]*roots2[2]
            require(t*t<=bound and (t*t!=bound or not bound or all(n==1 for n in roots2)),
                    "paired scalar inequality")
    return dict(order_differences=order,phase_gauges=4**6,
                normalized_gaps=[-2-2*p[0] if isinstance(p[0],int) else str(-2-2*p[0]) for p in phases])


def screen_all_caps():
    """Reconstruct the list of consistent systems without reading the C++ trace."""
    cap = [(i%4, i//4) for i in range(12)]
    directions = {primitive(delta(x,y)) for x,y in combinations(cap,2)}
    sites = [(i%9-1,i//9-1) for i in range(63)]
    shifts = sorted(product(range(-7,8),range(-5,6)),key=lambda x:-sum(t*t for t in x))
    idx = {v:i for i,v in enumerate(shifts)}
    # Pack one 64-bit block per shift in a Python integer, omitting
    # duplicate hits by OR. The constant is separate for each shift.
    left,right,outer = [],[],[]
    for u,v in cap:
        left.append(sum(1<<(64*idx[x-2*u,y-2*v]+j+1) for j,(x,y) in enumerate(sites)))
        right.append(sum(1<<(64*idx[2*u-x,2*v-y]+j+1) for j,(x,y) in enumerate(sites)))
        outer.append([1<<(64*idx[x-u,y-v]) for x,y in cap])
    groups = defaultdict(list)
    la,rc = [0],[0]
    for mask in range(1,4096):
        j = (mask & -mask).bit_length()-1
        la.append(la[mask^(1<<j)]|left[j])
        rc.append(rc[mask^(1<<j)]|right[j])
        width = []
        for x,y in directions:
            t = [x*cap[i][1]-y*cap[i][0] for i in bits(mask)]
            width.append(max(t)-min(t))
        groups[tuple(width)].append(mask)
    def consistent(r,total):
        piv = {63:total}
        while r:
            a = r & ((1<<64)-1)
            r >>= 64
            while a:
                k = a.bit_length()-1
                if not k:
                    return False
                if k not in piv:
                    piv[k] = a
                    break
                a ^= piv[k]
        return True
    ok = set()
    for group in groups.values():
        for l,i in enumerate(group):
            shifts_i = [0]*12
            for u in bits(i):
                for j,v in enumerate(outer[u]):
                    shifts_i[j] ^= v
            for j in group[l:]:
                r = la[i] | rc[j]
                for v in bits(j):
                    r ^= shifts_i[v]
                if consistent(r,(1<<64)-2+((i^j).bit_count()%2)):
                    ok.update([(i,j),(j,i)])
    require(ok=={(i,j) for i,j,_ in lines('pairs.txt')},"independent cap sweep")
    return [len(groups),sum(len(group)**2 for group in groups.values()),len(ok)]


def polynomial_bridge():
    # Coefficient extraction on coordinate squares. The same pair of
    # variables has different roles in a mask and in an incidence fiber.
    for m in range(1,7):
        for w in range(1<<m):
            holes = [(i,j) for i,j in combinations(range(m),2) if (w>>j)&1 and not (w>>i)&1]
            def f(x):
                return sum(((x>>i)&(x>>j)&1) for i,j in holes)%2
            require(all((f(0)^f(1<<i)^f(1<<j)^f((1<<i)|(1<<j)))==int((i,j) in holes)
                        for i,j in combinations(range(m),2)), "mask curvature")
            require((not holes)==(w & (w+1)==0),"prefix hole embedding")
    for fibers in [(1,2,4,8),(3,12),(7,8),(15,)]:
        occ = lambda x: sum(bool(x&v) for v in fibers)%2
        for i,j in combinations(range(4),2):
            a,b = 1<<i,1<<j
            require((occ(0)^occ(a)^occ(b)^occ(a|b))==any(v&a and v&b for v in fibers),
                    "fiber curvature")
        word = [1-2*occ(x) for x in range(16)]
        require((max(map(abs,transform(word)))==16)==(len(fibers)==4),"affine occupancy")
    for k in range(2,8):
        illegal = lambda x: int(bool(x & (x>>1)))
        edges = lambda x: (x & (x>>1)).bit_count()%2
        for i,j in combinations(range(k),2):
            a,b = 1<<i,1<<j
            require(illegal(a|b)==edges(a|b)==int(j==i+1),"gold square")
        require(all(illegal(x)==edges(x) for x in range(1<<k))==(k==2),"triple obstruction")
        y = [1-2*illegal(x) for x in range(1<<k)]
        require(max(map(abs,transform(y)))<1<<k, "gold syndrome")
    # The 3-vertex path cannot be the pair relation of equivalence classes.
    require((1|2,2|4,1|4)==(3,6,5) and [illegal(x) for x in (3,6,5)]==[1,1,0],
            "nontransitive pairs")
    return True


def validate_line(s):
    require(len(s)==len(set(s)) and len(s)%2==0 and not odd_losses(s),"invalid configuration")


def validate_minimal(data):
    for entry,n,r in [(data['cube']['span3'],22,57),(data['cube']['span4'],3,4),
                      (data['box']['horizontal'],5,18)]:
        require((entry['minimum_tests'],entry['rank'])==(n,r),"slope certificate")


def controls(data):
    tested = []
    def reject(name,fn):
        try:
            fn()
        except Rejected:
            tested.append(name)
        else:
            raise Rejected('mutation survived '+name)
    for k in range(2,6):
        reject(f'flipped sign {k}',lambda:sign_integral(signs(k,1)))
    reject('non-dyadic input', lambda:transform([1,1,1]))
    reject('integer word disguised as signs',lambda:sign_integral([3,3,3,3]))
    s = lines('control34.txt')
    reject('delete two',lambda:validate_line(s[2:]))
    reject('duplicate point',lambda:validate_line(s[:-1]+[s[0]]))
    reject('move one',lambda:validate_line([(3,3,3)]+s[1:]))
    reject('central orbit',lambda:validate_line([(1,0),(0,1),(-1,0),(0,-1)]))
    for key,sub in [('cube','span3'),('cube','span4'),('box','horizontal')]:
        row = data[key][sub]
        wrong = {**data,key:{**data[key],sub:{**row,'minimum_tests':row['minimum_tests']-1}}}
        reject('remove test '+sub,lambda:validate_minimal(wrong))
    for i in (3,4,5,6):
        w = list(range((1<<i)-1))
        g = binary_graph(w)
        n = (1<<(i-1))+1
        g[n-1] |= 1<<(n-2)
        g[n-2] |= 1<<(n-1)
        reject(f'restore banned {i}',lambda:require(score(g,n)==(1<<i,(1<<i)-2),"missing exclusion"))
    reject('false closure count',lambda:require(score(binary_graph([0,1,2,4]),4)==(4,4),"clique"))
    t = (tuple(range(4)),(0,0,0,0),(0,1,0,1),(0,2,0,2))
    reject('mask 10',lambda:require(t[1&2][2&2]==(t[1][2]&2),"discarded bit"))
    reject('phase minus one',lambda:require(triangle(((1,),),((-1,),),((1,),))==1,"phase"))
    reject('lost multiplicity',lambda:require(2**3<=4,"unpaired packet"))
    reject('false gluing',lambda:require(any((a+b)%4==0 and (a-b)%4==1
                                         for a,b in product(range(4),repeat=2)), "inconsistent U term"))
    require(len(tested)>=10,"negative controls")
    return tested


def main():
    tree = ast.parse(Path(__file__).read_text())
    require(not any(isinstance(n,(ast.Assert,ast.Div)) or
                    isinstance(n,ast.Constant) and isinstance(n.value,(float,complex))
                    for n in ast.walk(tree)), "arithmetic audit")
    src = ROOT.joinpath('NewMathBedrock.lean').read_text()
    names = [r.split()[1] for r in src.splitlines() if r.startswith('theorem ')]
    log = ROOT.joinpath('lean_replay.txt').read_text()
    require(len(names)==len(set(names))==42 and log.endswith("lean and leanchecker --fresh exited 0\n")
            and all(f"'NewMathBedrock.{name}' " in log for name in names),"formal audit")
    for name,digest in [('last3','6e51ade9fc5433f5df8ee26c5baaee9bb4bdba772bc9046ba283190875301289'),
                        ('last4','63aa1939515af1170bde7eaf11129fccda482b5436ed7f071559749441bca36c')]:
        require(sha256(CENSUS.joinpath((name+'.txt')).read_bytes()).hexdigest()==digest,"cube trace")
    data = dict(lean=len(names),charts=charts(),binary=binary_tests(),ostrowski=ostrowski(),
                pell_counts=extra_charts(),laver=laver(),gold=golden(),geometry=geom(),
                signs=sign_audit(),gluing=glue(),triangle=spectral(),bridge=polynomial_bridge(),
                cap_screen=screen_all_caps(),box=fixed_box(),cube=cube())
    validate_minimal(data)
    data['rejections'] = controls(data)
    data['checks'] = CHECKS
    sys.stdout.write(json.dumps(data,indent=2,sort_keys=True)+'\n')


if __name__=='__main__':
    main()
