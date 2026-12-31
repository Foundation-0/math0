"""Exact calculations and binding of the two mathematical texts."""
import itertools as it
import json
import math
import sys
from fractions import Fraction as F
from pathlib import Path


def need(ok, why):
    if not ok:
        raise ValueError(why)


def det(a):
    b = [list(row) for row in a]
    prev = 1
    for k in range(len(b) - 1):
        if not b[k][k]:
            r = next((i for i in range(k+1, len(b)) if b[i][k]), None)
            if r is None:
                return 0
            b[k], b[r] = b[r], [-x for x in b[k]]
        q = b[k][k]
        for i in range(k+1, len(b)):
            for j in range(k+1, len(b)):
                z, rem = divmod(q*b[i][j]-b[i][k]*b[k][j], prev)
                need(rem == 0, "minor")
                b[i][j] = z
        prev = q
    return b[-1][-1]


def mul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def span(rows):
    # Pivot on columns and eliminate below without introducing denominators.
    work = [list(row) for row in rows]
    rank = 0
    for j in range(len(work[0])):
        pivot = next((r for r in range(rank,len(work)) if work[r][j]),None)
        if pivot is None:
            continue
        work[pivot],work[rank] = work[rank],work[pivot]
        lead = work[rank]
        for r in range(rank+1,len(work)):
            scale = work[r][j]
            if scale:
                work[r] = [lead[j]*x-scale*y for x,y in zip(work[r],lead)]
        rank += 1
    return rank


def valuation(x,p):
    need(x != 0, "zero valuation")
    n = 0
    while x % p == 0:
        x //= p
        n += 1
    return n


def smith(a,p=3):
    # Local elimination by minimum valuation, over the localization.
    m = [list(map(F,row)) for row in a]
    out = []
    while m:
        e,i,j = min((valuation(x.numerator,p)-valuation(x.denominator,p),i,j)
                    for i,row in enumerate(m) for j,x in enumerate(row) if x)
        out.append(e)
        row = m.pop(i)
        inv = F(1,row[j])
        m = [[x-line[j]*inv*row[l] for l,x in enumerate(line) if l != j] for line in m]
    return out


def block(a,n,t):
    d = len(a)
    return [row+[t*int(i==j) for j in range(d)] for i,row in enumerate(a)] + [
        [0]*d+[3**n*int(i==j) for j in range(d)] for i in range(d)]


def extension():
    a = [[1,3,0],[0,3,0],[0,0,9]]
    b = [[9,0,0],[0,3,3],[0,0,1]]
    nu = [[1,1,1],[1,0,-1],[0,1,-1]]
    coeff = [1]
    for _ in range(3):
        coeff = [x+y for x,y in zip([0]+coeff,coeff+[0])]
    m = [[coeff[i//3]*nu[i%3][j%3]*int(i//3==j//3)
          for j in range(12)] for i in range(12)]
    legs = [a,b,mul(b,a),mul(a,a),m]
    types = [smith(l) for l in legs]
    gaps = []
    for l,e in zip(legs[2:],types[2:]):
        table = []
        for n in range(1,5):
            row = []
            for v in range(n+1):
                loss = sum(min(n,x) for x in e)+n*len(e)-sum(
                    min(n,y) for y in smith(block(l,n,3**v)))
                need(loss == sum(max(0,min(n,x)-v) for x in e), "boundary")
                row.append(loss)
            table.append(row)
        gaps.append(table)
    corners = [smith([[9,3,u],[0,9,3],[0,0,9]]) for u in (1,2)]
    orbit = []
    for n in (1,2,3):
        q = 3**n
        image = {(2*x)%q for x in range(q)}
        kernel = [(x,y) for x in range(q) for y in range(q) if 2*x%q==0]
        need(set(kernel)=={(0,-2*b%q) for b in range(q)}, "splitting")
        orbit.append([q,len(kernel),len(image)])
    return dict(types=types, losses=gaps, corners=corners, trace=orbit,
                small=[smith(block([[3]],1,t)) for t in (0,1)],
                comparison=coeff, evaluation=nu,
                link=[str(F(u,9)) for u in (1,2)])


LINES = [(1,2,3),(1,4,5),(1,7,6),(2,4,6),(2,5,7),(3,4,7),(3,6,5)]


def unit_product(i,j):
    if not i or not j:
        return i+j,1
    if i==j:
        return 0,-1
    for t in LINES:
        if i in t and j in t:
            return sum(t)-i-j, 1 if (t.index(i)+1)%3==t.index(j) else -1
    raise ValueError("line")


def compact():
    def exact(x):
        need(x.denominator==1,"chart")
        return x.numerator
    # Sparse coefficients of the third derivative.
    tensor = {}
    def put(i,j,k,c):
        for x,y,z in set(it.permutations((i,j,k))):
            tensor.setdefault((x,y),[]).append((z,c))
    put(0,1,2,1)
    for x in range(24):
        put(x//8,3+x,3+x,-2)
    for i,j in it.product(range(8),repeat=2):
        k,s = unit_product(i,j)
        put(3+i,11+j,19+k,2*s*(-1 if k else 1))

    def dual(a,b):
        r = [0]*27
        for i,x in a.items():
            for j,y in b.items():
                for k,c in tensor.get((i,j),()):
                    r[k] += x*y*c
        return r

    def star(a,b):
        r = dual(a,b)
        v = [sum(r[:3])-2*x for x in r[:3]]+[-x for x in r[3:]]
        return {i:F(x,2) for i,x in enumerate(v) if x}

    first = {0:1,2:-1}
    second = {0:2,1:3,2:4,3:1,11:1,20:1}
    def readings(c,a=first,b=second):
        w = [{0:1,1:1,2:1},a,b,c,star(a,b),star(b,c),star(c,a)]
        f = {(i,j):dual(w[i],w[j]) for i,j in it.combinations_with_replacement(range(7),2)}
        return {str(i)+str(j)+str(k):sum(f[i,j][u]*t for u,t in w[k].items())
                for i,j,k in it.combinations_with_replacement(range(7),3)}

    linear = '003 006 016 005 025 015 045 145 046'.split()
    quad = '033 055 035 056 155 036 156 456 066'.split()
    col = [readings({i:1}) for i in (0,1,2,3,4,11,12,19,20)]
    L = [[exact(c[k]) for c in col] for k in linear]
    z = [5,13,21]
    hcols = []
    for i,j in it.combinations_with_replacement(z,2):
        if i==j:
            hcols.append(readings({i:1}))
        else:
            for l in (j,j+1):
                v,r,s = readings({i:1,l:1}),readings({i:1}),readings({l:1})
                hcols.append({k:v[k]-r[k]-s[k] for k in quad})
    H = [[exact(c[k]) for c in hcols] for k in quad]
    h = (1-0)*(0+1)*(1+1)
    ds = [det(L),det(H)]
    prefix = '001 011 111 002 012 112 022 122 044 222'.split()
    keep = prefix+linear+quad+['333']
    plus = readings({5:1,15:1,25:1,26:1})
    minus = readings({5:1,15:1,25:1,26:-1})
    # Split formula on basis triples. e7 represents -i in the last coordinate.
    def phase(n):
        return (1,0,-1,0)[n%4]
    matched = 0
    for t in it.product(range(8),repeat=3):
        rows = [i//2 for i in t]
        powers = [3 if i==7 else i%2 for i in t]
        actual = tensor.get((3+t[0],11+t[1]),[])
        real = sum(c for k,c in actual if k==19+t[2])
        predicted = 0
        if not any(rows):
            predicted = phase(sum(powers))
        if sorted(rows)==[1,2,3]:
            predicted = -phase(sum(powers))*(-1)**sum(rows[i]>rows[j] for i,j in it.combinations(range(3),2))
        for i in range(3):
            if rows[i]==0 and rows[i-2]==rows[i-1]!=0:
                predicted = -phase(powers[i]+powers[i-2]-powers[i-1])
        need(real==2*predicted,"split norm")
        matched += 1
    def recover(obs):
        # The ten pair values certify the regular calibration pair by the pencil proof.
        need(all(obs[k]==col[0][k] for k in prefix),"normal pair")
        def solve(matrix,rhs):
            return [exact(F(det([row[:j]+[exact(x)]+row[j+1:] for row,x in zip(matrix,rhs)]),
                            det(matrix))) for j in range(len(matrix))]
        herm = solve(L,[obs[k] for k in linear])
        coords = dict(zip((0,1,2,3,4,11,12,19,20),herm))
        base = readings(coords)
        gram = solve(H,[obs[k]-base[k] for k in quad])
        need(gram==[1,0,0,0,0,1,0,0,1],"unit Gram")
        real = exact(F(base['333']-obs['333']-6*sum(herm[:3]),12))
        need(abs(real)==1,"real phase")
        return readings(dict(coords)|{5:1,15:1,25:real}),herm+gram+[real]
    original = readings({0:1,5:1,15:1,25:1})
    decoded,witness = recover({k:original[k] for k in keep})
    need(decoded==original,"table replay")
    # Each slot in the pencil is affine in any one coordinate. Extract the
    # linear coefficient of each cubic by cancelling its odd cubic term.
    inputs = [first,second,{5:1,15:1,25:1,26:1}]
    variables = [(0,1,2),(0,1,2,3,11,19,20),
                 (0,1,2,3,4,11,12,19,20,5,13,14,21,22,15,23,24,25,26)]
    columns = []
    for part,indices in enumerate(variables):
        for index in indices:
            samples = []
            for shift in (1,-1,2,-2):
                a,b,c = moved = [dict(x) for x in inputs]
                moved[part][index] = moved[part].get(index,0)+shift
                samples.append(readings(c,a,b))
            u,v,r,s = samples
            columns.append([exact(F(8*(u[k]-v[k])-r[k]+s[k],12)) for k in keep])
    jac = list(zip(*columns))
    minimum = span(jac)
    drops = [span(jac[:j]+jac[j+1:]) for j in range(len(jac))]
    fixed = span([row[10:] for row in jac])
    need(minimum==29 and drops==[28]*29 and fixed==19,"reading ranks")
    return dict(replay=witness,keep=keep,minimum=minimum,deletion_ranks=drops,fixed_rank=fixed,basis=matched,
                collision=sum(plus[k]!=minus[k] for k in plus),linear=linear,quad=quad,L=L,H=H,det=ds,h=h,
                factors=[d//h**3 for d in ds],size=len(col[0]),
                sample=list(map(str,decoded.values())))


def frames():
    triples = list(it.combinations(range(1,8),3))
    asks = '123 124 125 127 134 135 137 145 147 237 247 267 347 367 467'.split()
    idx = [triples.index(tuple(map(int,s))) for s in asks]
    # Orbit by adjacent signed quarter turns.
    def phi(i,j,k):
        t,s = unit_product(i,j)
        return s*int(t==k)
    start = tuple(phi(*t) for t in triples)
    turns = []
    for i in range(1,7):
        swap = {i:i+1,i+1:i}
        turns.append([(triples.index(tuple(sorted(swap.get(x,x) for x in t))),
                       -1 if (i+1 in t and i not in t) else 1) for t in triples])
    stack = [start]
    seen = {start}
    while stack:
        u = stack.pop()
        for turn in turns:
            w = tuple(u[i]*s for i,s in turn)
            if w not in seen:
                seen.add(w)
                stack.append(w)
    supports = set(tuple(map(abs,u)) for u in seen)
    signs = {tuple(u[i] for i in idx) for u in seen}
    return dict(asks=asks,orbit=len(seen),supports=len(supports),codes=len(signs),
                incidence=sorted(set(map(sum,zip(*supports)))),
                hits=sorted({sum(bool(u[i]) for i in idx) for u in seen}))


def walls():
    rays = [[int(j==i) for j in range(27)] for i in range(3)]
    for slot,k,sign in it.product(range(3),range(8),(-1,1)):
        row = [int(i!=slot) for i in range(3)]+[0]*24
        row[3+8*slot+k] = sign
        rays.append(row)
    need(span(rays)==27,"cone span")
    ranks = []
    for i in range(3):
        # All positive signs, one supporting wall per diagonal coordinate.
        slack = [r[i]-sum(r[3+8*j+k] for j in range(3) if i!=j for k in range(8))
                 for r in rays]
        need(min(slack)==0 and max(slack)>0,"facet support")
        incident = [r for r,v in zip(rays,slack) if not v]
        # Trace-one section. Clear denominators in differences from an axis.
        base = incident[0]
        diffs = [[x-sum(r[:3])*y for x,y in zip(r,base)] for r in incident[1:]]
        ranks.append([span(incident),span(diffs)])
    need(ranks==[[26,25]]*3,"facet ranks")
    return len(rays),ranks


def orders():
    codes = []
    tests = '123 124 145 246'.split()
    bits = [1+sum(1<<int(i) for i in t) for t in tests]
    def vec(m):
        return [(m>>i)&1 for i in range(8)]
    for a in range(1,8):
        def transpose(i):
            return {0:a,a:0}.get(i,i)
        planes = {sum(1<<transpose(i) for i in (0,)+t) for t in LINES}
        code = planes | {255-x for x in planes} | {0,255}
        need(all(x^y in code for x in code for y in code),"code")
        basis = [vec(x) for x in planes]+[[2*int(i==j) for j in range(8)] for i in range(8)]
        for x,y in it.product(basis,repeat=2):
            v = [0]*8
            for i,j in it.product(range(8),repeat=2):
                if x[i]*y[j]:
                    k,s = unit_product(i,j)
                    v[k] += s*x[i]*y[j]
            need(all(z%2==0 for z in v) and sum(((z//2)%2)<<i for i,z in enumerate(v)) in code,"order")
        codes.append(code)
    weights = [x for x in sorted(codes[0]) if x.bit_count()==4]
    units = [2*8,2*8+16*len(weights)]
    lines = [1+sum(1<<i for i in t) for t in it.combinations(range(1,8),3)]
    def distinct(q):
        return len({tuple(int(x in c) for x in q) for c in codes+[set()]})==8
    # Incidence classes suffice for designs.
    classes = [tuple(int(x in c) for c in codes) for x in lines]
    reps = sorted(set(classes))
    def separates(indices):
        return len(set(zip(*(reps[i] for i in indices)))|{(0,)*len(indices)})==8
    import collections
    mult = collections.Counter(classes)
    def multiplicity(indices):
        ways = 1
        for i in indices:
            ways *= mult[reps[i]]
        return ways
    counts = [sum(multiplicity(q) for q in it.combinations(range(len(reps)),k)
                  if separates(q)) for k in (3,4)]
    need(distinct(bits),"four probes")
    need(counts==[0,140],"separating subsets")
    smallest = next(k for k,n in enumerate(counts,3) if n)
    coordinate,ranks = walls()
    need(coordinate==3+3*units[0],"coordinate rays")
    return dict(tests=tests,min_subset_size=smallest,facet_ranks=ranks,
                answers=[[int(x in c) for x in bits] for c in codes+[set()]],
                counts=counts,units=units,rays=[3+3*u for u in units],
                facets=3*2**16, masks=[sorted(c) for c in codes],
                incidence=sorted(set(map(sum,classes))),index=len(codes[0]),
                hull_gap=sum(vec(weights[0]))-2)


def cartan():
    poly = [1]
    for a,b in [(1,0),(0,1),(1,1),(2,1),(3,1),(3,2)]*2:
        poly = [a*x+b*y for x,y in zip([0]+poly,poly+[0])]
    factorials = [1]
    for r in range(1,13):
        factorials.append(r*factorials[-1])
    scalars = [c*factorials[i]*factorials[12-i] for i,c in enumerate(poly)]
    return dict(coeff=poly,mixed=math.gcd(*scalars))


def period():
    def action(i,left):
        cols = [unit_product(i,j) if left else unit_product(j,i) for j in range(4)]
        return [[s*int(k==r) for k,s in cols] for r in range(4)]
    j,k,f = action(1,True),action(2,True),action(1,False)
    tau = [[(s if x==0 else 0) for x,s in [unit_product(i,t) for t in range(4)]]
           for i in range(4)]
    need(mul(j,k)==[[-x for x in r] for r in mul(k,j)] and mul(f,k)==mul(k,f),"turns")
    return dict(J=j,K=k,F=f,trace=tau,disc=det(tau),anchors=det([[1,0,0,0],f[0],[0,0,1,0],f[2]]),
                signs=[[4*s.count(1),4*s.count(-1)] for s in it.product((1,-1),repeat=2)])


def average():
    n,d,a = 75,30,7
    spec = [-7]*45+[9]*9+[11]*20+[14]
    traces = [sum(x**i for x in spec) for i in range(5)]
    t = F(traces[3],n*(n-1)*(n-2))
    v = F(traces[4]-n*(n-1)*(2*n-3),n*(n-1)*(n-2)*(n-3))
    vals = [F(0)]*3
    counts = [F(0)]*3
    grams = set()
    for x,y,z in it.product((1,-1),repeat=3):
        prob = F(1+t*(x+y+z+x*y*z)+v*(x*y+x*z+y*z),8)
        g = [[a,1,1,1],[1,a,x,y],[1,x,a,z],[1,y,z,a]]
        grams.add(det(g))
        counts[0 if x==y==z==1 else 2 if x==y==z==-1 else 1] += prob*(n*(n-1)*(n-2)*(n-3)//24)
        for u,(i,j) in enumerate(((0,1),(0,2),(2,3))):
            cross = [[g[h][i],g[h][j]] for h in (0,1)]
            r = g[i][j]
            m = mul(mul(mul([[a,-1],[-1,a]],cross),[[a,-r],[-r,a]]),list(zip(*cross)))
            pr = F(m[0][0]+m[1][1],(a*a-1)**2)
            vals[u] += prob*(F(det(g) if u==2 else 0,a**4)
                             -F(d-3,d-2)*F(a*a-1,a*a)**2*(F(d,d-1)-pr))
    e,b,c = vals
    eig = [e+2*(n-2)*b+((n-2)*(n-3)//2)*c,e+(n-4)*b-(n-3)*c,e-2*b+c]
    q = [(s+7)*(s-9)*(s-11) for s in spec]
    m = [77+4*s-s*s for s in spec]
    need(all(y>=0 and 5*x>=-2*y and x*x<=32*x+19*y for x,y in zip(m,q)),"spectrum")
    l = n-(sum(q)-n)//8
    gap = min(F(6*i*i,5)-40*i for i in range(l,n+1))
    need(all(x.denominator==1 for x in counts+[gap]),"counts")
    return dict(parameters=[a,d,n],traces=traces,moments=list(map(str,(t,v))),
                counts=list(map(int,counts)),gram=sorted(grams),kernel=list(map(str,vals)),
                eigen=list(map(str,eig)),qtrace=sum(q),subset=l,margin=int(gap))


def flags(calibration):
    poly = {(0,0):1}
    grids = []
    for k,steps in enumerate(([(1,0),(0,1),(1,1)],[(1,-1)],[(1,-1)],[(2,1),(1,2)])):
        for u,v in steps:
            new = {}
            for (x,y),c in poly.items():
                new[x,y] = new.get((x,y),0)+c
                new[x+u,y+v] = new.get((x+u,y+v),0)-c
            poly = {key:c for key,c in new.items() if c}
        low = min(y for x,y in poly)
        w = max(x for x,y in poly)
        grid = [[poly.get((x,y+low),0) for y in range(w+1)] for x in range(w+1)]
        if k>=2:
            need(list(zip(*grid))==list(map(tuple,grid)),"symmetry")
        grids.append(grid)
    slopes = []
    for g in grids:
        r = range(len(g))
        slopes.append([])
        for u,v in ((1,0),(0,1),(-1,1),(1,1),(-1,2),(-1,3)):
            coeff = {}
            for i,j in it.product(r,repeat=2):
                t = u*i+v*j
                coeff[t] = coeff.get(t,0)+g[i][j]
            slopes[-1].append(sum(abs(x) for x in coeff.values()))
    joint = []
    for g in grids[2:]:
        d = len(g)-1
        for s in (1,2,3):
            readings = []
            for sign in (1,-1):
                exps = [d+s*j-i+k for i,row in enumerate(g) for j,x in enumerate(row)
                        for k in calibration for _ in range(sign*x)]
                readings.append([sum(min(n,e) for e in exps) for n in range((1+s)*d+4)])
            need((readings[0]==readings[1])==(s==1 or d==7 and s==2),"tensor reading")
            joint.append(readings)
    return dict(calibrated=joint,grids=grids,width=[len(g)-1 for g in grids],
                mass=[sum(max(x,0) for row in g for x in row) for g in grids],variation=slopes)


def calculate():
    local = extension()
    data = dict(extension=local,chart=compact(),frames=frames(),orders=orders(),
                cartan=cartan(),period=period(),average=average(),flags=flags(local['types'][-1]))
    given = ['extension.evaluation','extension.link','chart.keep','chart.linear','chart.quad',
             'chart.h','frames.asks','orders.tests','orders.facets','period.signs','average.parameters']
    paths = {k+'.'+f for k,group in data.items() for f in group}
    need(set(given)<=paths,"classification")
    data['classification'] = dict(inputs_or_proof_constants=sorted(given),
                                  specification_count=len(given),computed_count=len(paths-set(given)))
    return data


def render(d):
    import re
    a,c,b,o,p,q,f = (d[k] for k in ('extension','chart','frames','orders','period','average','flags'))
    def fmt(x):
        if isinstance(x,list):
            return '('+', '.join(map(fmt,x))+')'
        return str(x)
    profiles = [[row[0] for row in table] for table in a['losses']]
    fields = dict(small=a['small'],corners=a['corners'],link=a['link'],legs=a['types'][:4],
                  fusion=profiles[:2],binomial=a['comparison'],nu=a['evaluation'],
                  tensor=a['types'][-1],profile=profiles[-1],orbit=b['orbit'],supports=b['supports'],
                  asksn=len(b['asks']),asks=' '.join(b['asks']),minimum=c['minimum'],size=c['size'],
                  linear=' '.join(c['linear']),quad=' '.join(c['quad']),known=c['fixed_rank'],
                  dropped=min(c['deletion_ranks']),walls=o['facet_ranks'],
                  computed=d['classification']['computed_count'],
                  specified=d['classification']['specification_count'],
                  least=('Zero','One','Two','Three','Four')[o['min_subset_size']],
                  triples=o['counts'][0],fours=o['counts'][1],
                  basis=c['basis'],detL=c['factors'][0],detH=c['factors'][1],dets=c['det'],h=c['h'],
                  index=o['index'],units=o['units'],rays=o['rays'],facets=o['facets'],
                  tests=' '.join(o['tests']),words=' '.join(''.join(map(str,x)) for x in o['answers']),
                  mixed=d['cartan']['mixed'],rank=sum(p['signs'][1]),disc=p['disc'],
                  inertia=p['signs'][:2],parameters=q['parameters'],traces=q['traces'],
                  t=q['moments'][0],v=q['moments'][1],counts=q['counts'],kernel=q['kernel'],eigen=q['eigen'],
                  qtrace=q['qtrace'],subset=q['subset'],margin=q['margin'],width=f['width'],mass=f['mass'],
                  grid='\n'.join(' '.join(f'{x:2d}' for x in row) for row in f['grids'][2]),
                  variation=f['variation'][2][4],
                  depth=[next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),0)
                         for a,b in f['calibrated']])
    return {k:re.sub(r'@([A-Za-z]+)@',lambda m:fmt(fields[m[1]]),s) for k,s in TEXTS.items()}


def main():
    if sys.argv[1:]==['--write']:
        import subprocess
        return subprocess.call([sys.executable,'-I','-B','run_r4.py','--write','--jobs','2'])
    if sys.argv[1:] not in ([],['--check'],['--emit']):
        raise ValueError("usage")
    data = calculate()
    for name,expected in render(data).items():
        need(Path(name).read_bytes()==expected.encode('ascii'),"document "+name)
    raw = json.dumps(data,sort_keys=True,indent=2)+'\n'
    if '--emit' in sys.argv:
        sys.stdout.write(raw)
    else:
        need(Path('langlands_hg_certificates.json').read_bytes()==raw.encode(),"certificate")
        print("PASS primary")
    return 0


TEXTS = {
'MANUSCRIPT.md': r"""# What can a filtered operator recover?

A marked extension can measure a lattice defect exactly. A trace alone can miss the entire extension. A cubic can recover its own table from a small set of samples while missing which integral order supplies its rays. Even a unique trace self-dual order can carry periods of different signatures. We give precise observation maps for these phenomena and a common inverse problem for two flags.

## 1. Start with the operators

**Stage A.** Keep a square injection of finite free modules, an upper triangular lift, a symmetric cubic with a distinguished unit, a module with two turns, or a pair of filtrations. Specify which changes of basis are allowed. Ask whether the desired function is constant on every fibre of the observation. A single pair in one fibre with different answers disproves descent.

**Stage B.** The injections model integral legs. Composition models fusion with a chosen intermediate lattice. It does not merge strictly ordered jump labels. A closing operator is additional data. We use a central commutator as the algebraic part of a biextension and use a linking pairing for finite modules. We make no identification with a canonical global height. The compact cubic is the Albert norm. The two turns model a complex structure and an odd real descent operator. The two flags can be leg filtrations or split period filtrations. No general equivalence of these categories is assumed.

N0 marks prior results, background and arguments for which we claim no novelty. N1_prov marks proposed contributions within the stated scope. See the references below and the novelty discussion in the study report. All general proofs are written arguments. Computation checks finite instances.

## 2. The connecting map as a measuring device

Work over a discrete valuation ring $R$ with parameter $p$, field $K$, length $\ell$ and valuation $v(p)=1$. For a square injection $T:X\to Y$ write $C_T=Y/TX$ and
$$
I_T(n)=\ell(C_T/p^n C_T)=\sum_i\min(n,e_i)
$$
in terms of its Smith exponents. The first difference counts $e_i\ge n$ at positive depth $n$. Retain the rank for zero exponents. For another injection $U:Y\to Z$ there is an exact sequence
$$
0\to C_T\xrightarrow{U}C_{UT}\to C_U\to0.
$$
This follows by lifting to $Z$ and using injectivity. The middle module need not split.

**Theorem A (N0 exact sequence, N1_prov calibrated reading).** For a second square injection $V:P\to Q$ and $D:P\to Y$, put $E=\left(\begin{smallmatrix}T&D\\0&V\end{smallmatrix}\right)$. There is a natural exact sequence
$$
C_V[p^n]\xrightarrow{\partial_n} C_T/p^n C_T\to C_E/p^n C_E\to C_V/p^n C_V\to0,
\qquad \partial_n[q]=[-Du],\quad Vu=p^nq.
$$
The lengths of the images are precisely $I_T(n)+I_V(n)-I_E(n)$. With $P=Q=Y$, $V=p^r1$, $D=t1$ and $s=\min(r,v(t))$ including $v(0)=\infty$, the loss at depth $r$ is
$$
I_T(r)-I_T(s).
$$
Thus a unit closing class, probed with this family of lifts at every depth, reads the entire type. A fixed nonunit loses all contributions below its valuation.

**Proof.** Projection onto the second component gives an extension of $C_V$ by $C_T$. Lifting $q$ by $(0,q)$ and multiplying by $p^n$ gives $(-Du,0)$ modulo the columns. Changing $q$ by $Vw$ adds $p^nw$ to $u$. Conversely the same column calculation expresses every element of the kernel in this way. Splitting changes by $T H+J V$ leave the boundary unchanged. The free resolution by $V$ identifies the extension parameter space with
$$
\operatorname{Ext}^1_R(C_V,C_T)=
\operatorname{Hom}(P,Y)/(T\operatorname{Hom}(P,X)+\operatorname{Hom}(Q,Y)V)
$$
up to the sign of the presentation. The construction commutes with maps of the presentations, including compatible changes of basis. For the scalar lift the image is $t(C_T/p^r C_T)$. Subtract the length of its quotient. In particular for fixed $t$ the successive losses as $r$ increases detect precisely the tails above $v(t)$.

There is a perfect pairing
$$
C_{T^*}\times C_T\longrightarrow K/R,\qquad (f,y)\longmapsto f(T^{-1}y)\bmod R .
$$
Here $T^*$ is the dual map. Changes of representatives give integral terms. Smith reduction gives the cyclic pairings with denominators $p^{e_i}$, proving perfection. Pair the boundary with the $p^n$-torsion on the left. These are exactly the characters annihilating $p^n C_T$. On the free lifts the commutator of upper unipotent blocks in positions $12,23$ has corner equal to their product. Taking the row $fT^{-1}$ and column $-Du$ realizes this pairing modulo $R$. Pulling back the central multiplication law gives a bilinear reading with the two additive laws of a biextension. No metric enters.

**Closing class.** Over $R'=\mathbb Z_3[i]$ with $i^2=-1$, conjugation $\sigma$ and $F_c=(1+cE_{12})\sigma$, a splitting change adds $(\sigma-1)b$ to $c$. The quotient is $\mathbb Z_3$ by $t=c+\sigma c$, since $2$ is a unit and the kernel is the imaginary line. This also holds modulo every power of $3$. Taking $R=\mathbb Z_3$ in the scalar lift defines an additive map from these marked classes to the displayed extension group. Its kernel is $3^{\min(r,\max e_i)}\mathbb Z_3$ for positive rank, by the image formula. Scalar multiplication of the identification between the two copies of $Y$ is part of this experiment. Without it the map is unspecified. All $F_c$ preserve the standard lattice and $F_c^2=1+tE_{12}$ has constant power traces. For block upper triangular words, erasing strict blocks preserves the trace because diagonal blocks multiply separately. Testing against matrix units inside the diagonal blocks proves that the trace radical of the full block triangular algebra is precisely the strict part.

**Sharp failures.** At rank one on each side, $T=V=3$ and $t=0,1$ give respective types @small@. This is the smallest positive depth and smallest possible pair of nonzero ranks. Conversely varying $t$ leaves the original $T$ unchanged. There is no unmarked implication from trace blindness to a particular Smith loss.

For translations $1+aE_{12},1+bE_{23},1+zE_{13}$ the diagonal lattice of exponents $k_i$ is stable precisely when
$$
x\ge-v(a),\quad y\ge-v(b),\quad x+y\ge-v(z),\qquad
x=k_2-k_1,\ y=k_3-k_2.
$$
These are entrywise integrality tests. For nonzero entries the lowest sum gives a segment of $1+\max(0,v(ab)-v(z))$ vertices. We only use this apartment. Independent graded scalings preserve $z/(ab)$. With $a=b=3$ and $z=1,2$ both tips have three vertices, but the ratios are @link@. Insert the same strict entries above the constant diagonal $9$. The Smith types are @corners@. Indeed the least entry valuation is zero and the second determinantal valuation is $\min(3,v(9-9z))$. The total is six. This is minimal in the constant diagonal family $3^d$ with fixed nonzero adjacent entries and unit corner. At $d=1$ cancellation requires $v(ab)=1$, so a unit adjacent entry already supplies a minor of valuation one. Otherwise the smaller of $v(ab)$ and one decides the minor. At $d=0$ the matrix is invertible. Three ranks are necessary for a composable pair of strict scalar steps. The fixed sector misses a unit change that affects this coupled type. Neither the sector nor an integral Smith list selects a real splitting norm.

**Two tests at three.** Take
$$
A=\begin{pmatrix}1&3&0\\0&3&0\\0&0&9\end{pmatrix},\qquad
B=\begin{pmatrix}9&0&0\\0&3&3\\0&0&1\end{pmatrix}.
$$
The types of $A,B,BA,A^2$ are @legs@. Their last two unit loss profiles at depths one through four are @fusion@. One may check these by successive gcds of minors.

For the divided-power comparison on a binary module in degree $m$, orbit sums map to monomials with coefficients $\binom mi$. For evaluation of the cyclic group ring of order $p^a$ at the successive cyclotomic orders, divide by the last monic cyclotomic polynomial. The remainder gives an identity block of size $\varphi(p^a)$ and subtraction of its lower evaluations leaves $p$ times the previous comparison. Indeed the last polynomial evaluates to $p$ on every lower root. Starting at order one gives exponents $a-j$ with multiplicity $\varphi(p^j)$. Tensoring the two diagonalizations adds the exponents pairwise. At three, degree three and order three are the first simultaneous nontrivial cases for this prime since smaller positive degrees have unit binomials. The diagonal @binomial@ tensored with evaluation rows @nu@ gives type @tensor@. The unit loss profile is @profile@. Both tests use the same boundary, without equating the two input maps.

## 3. What the cubic remembers

**Real form and frame (N0).** On imaginary octonions with metric $g$, write $uv=-g(u,v)+u\times v$ and $\varphi(u,v,w)=g(u\times v,w)$. In the split Witt model the form is $123+2(567)+145+246+347$ in blade notation. Its metric pairs three hyperbolic pairs and has a negative middle line, of inertia $(3,4)$. Its diagonal torus has weights $a,b,-a-b,0,-a,-b,a+b$ in additive notation, by setting the five blade sums to zero. The compact metric is positive. There is no real isometry between these forms. In the compact case the positive prior $G$ selects $G^{-1}$ by minimizing $\operatorname{tr}(GX)-\log\det X$ on positive matrices, since each eigenvalue of $G^{1/2}XG^{1/2}$ minimizes $u-\log u$ at one. This selection forgets the alternating tensor.

Use the oriented compact multiplication lines $123,145,176,246,257,347,365$, with $e_0=1$. For background on the Albert algebra see [4, 5]. In this algebra let $d$ be the diagonal and $x_1,x_2,x_3$ the entries in positions $23,31,12$. Define
$$
N=d_1d_2d_3-\sum d_i|x_i|^2+2\operatorname{Re}((x_1x_2)x_3),\quad
D=\partial^3 N,\quad T(X,Y)=\sum d_i d'_i+2\sum\langle x_i,x'_i\rangle .
$$
For pure imaginary inputs in three separate slots $D=-2\varphi$. Together with the unit and metric this recovers multiplication. Conversely the metric and tensor define $N$ by the product rule. Thus simultaneous compact octonion automorphisms preserve the unit and cubic and act by Albert automorphisms, giving the diagonal $G_2$ inside $F_4$. This is a statement about framed slot evaluations.

On orientation preserving signed frames there are @orbit@ compact forms in @supports@ supports. A reflection of the seventh coordinate translates the alternative convention $123+145+167+246-257-347-356$ to ours. Each support has eight sign patterns. To verify the counts, start at the displayed lines and close under adjacent quarter turns, which generate permutations with determinant corrected and all even sign flips by squaring and conjugation. Count distinct coefficient vectors. Each of the 35 basis triples meets six supports, so at least three hits per support to encode eight signs require at least @asksn@ fixed queries. The list @asks@ gives distinct words by enumeration. Only the signed compact experiment has this query count.

**Theorem B (N1_prov, sharp regular compression).** Write $T(X\times Y,Z)=D(X,Y,Z)$ and $X\star Y=\tfrac12\operatorname{tr}(X\times Y)1-X\times Y$. Read $D$ on multisets of three entries from
$$
(1,A,B,C,A\star B,B\star C,C\star A)
$$
indexed from zero. In the normal chart $A=\operatorname{diag}(a_1,a_2,a_3)$, $B$ has diagonal $b$ and slots $s,t,u+iv$ with $i=e_1$ and $s,t,v>0$. Let
$$
h=(a_1-a_2)(a_2-a_3)(a_1-a_3)stv .
$$
For $h\ne0$, exactly @minimum@ continuous scalar readings suffice and are necessary to recover the full @size@ entries on this chart. The following fixed sublist works.

* Pair readings use $001,011,111,002,012,112,022,122,044,222$.
* Linear readings use @linear@.
* Quadratic readings use @quad@.
* The last reading is $333$.

With a known normal pair the optimum is @known@. These counts concern recovery of the table, without claiming minimality for a single invariant or for singular charts.

**Proof.** The first three entries determine the characteristic polynomial of $A$ by expanding $N(X1+YA)$ with $N(1)=1$. Order the distinct roots. The next three give $D(A-a_j1,A-a_j1,B)$, hence each $b_j$ by the nonzero complementary product. Subtract diagonal terms from the following three. Up to nonzero row factors the coefficient columns for the squared slot lengths are $(1,a_j,a_j^2)$ since $A\star B$ has slots $a_j B_j$. The last pair entry gives $stu$ from $N(B)$. This recovers the chosen pair with ordered diagonal, or one can work throughout on the chamber $a_1>a_2>a_3$. For another ordering a simultaneous permutation of rows and columns of the complex Hermitian pair, with a phase correction as below, gives the ordered chart. Indeed diagonal unitary phases make the first two slots positive, and simultaneous complex conjugation if needed makes the last imaginary part positive.

Write $C=(H,Z)$ with complex Hermitian part $H$ and three rows of transverse complex coordinates in the basis $e_2,e_4,e_6$ with imaginary multiples $e_3,e_5,-e_7$. Then
$$
N(C)=\det H-\sum_{j,k}H_{jk}z_j\cdot\bar z_k-2\operatorname{Re}\det Z .
$$
To verify, the slot triple with three complex factors takes the real part of their product. With one complex slot $i$ and two transverse slots the contribution inside the real product is $-\operatorname{Re}(x_i z_{i+1}\cdot\bar z_{i+2})$ cyclically. Two complex factors give zero against a transverse one. Three transverse factors give the negative real determinant. Both computations check all @basis@ basis triples. This also proves invariance under $(H,Z)\mapsto(VHV^*,\bar V Z)$ for special unitary $V$, and simultaneous conjugation. A scalar phase corrects the determinant of a unitary change without affecting conjugation of $H$.

For complex $P$, polarization gives the transverse part of $P\star C$ as $P^t Z$, and its complex part depends only on $H$. Indeed the mixed term in the norm is $-\operatorname{tr}(H^t Z\bar Z^t)$ and the transverse metric is twice the real inner product. Consequently every real linear combination of the seven entries has complex part known from $H,A,B$ and transverse part $MZ$ with $M$ a real linear combination of $I,B^t,A^t$. **This matrix is Hermitian.** Its determinant is real, so the entire norm pencil uses only $H$, $Z\bar Z^t$ and $\operatorname{Re}\det Z$ beyond the pair. Polarizing recovers the entire table. In particular no imaginary determinant can reappear in a different cubic row.

The linear rows read the nine real coordinates of $H$ in diagonal then successive real and imaginary slot order. Subtract the quadratic rows evaluated with $Z=0$. The remaining rows read the Gram coordinates $11_R,12_R,12_I,13_R,13_I,22_R,23_R,23_I,33_R$ of $\bar z_i\cdot z_j$. In these orders the two determinants are
$$
@detL@h^3,\qquad @detH@h^3 .
$$
We include the determinant argument (N0). Counting letters in each row gives total bidegree $(9,9)$ in the pair for each determinant. On each of the six factor hyperplanes the complex pair can be made real. For missing slots use phases on a forest, for $v=0$ it is real, and for a repeated diagonal eigenvalue first diagonalize the corresponding block of $B$. The special unitary transformation above changes both coordinate systems invertibly. Conjugation now kills the three imaginary columns in each system. Rank at most six on the hyperplane forces order at least three by column expansion in the normal direction. The degrees exhaust the product. At $a=(1,0,-1)$, $b=(2,3,4)$ and slots $(1,1,i)$ one has $h=@h@$ and determinants @dets@ by the two explicit matrices in the certificate. This fixes the factors. The last row $333$ gives the real determinant by the norm formula.

Conversely the ten pair parameters vary freely in an open chamber. So do the nine real coordinates of $H$ and nine of a positive definite Gram matrix. Given the latter, take its positive square root and multiply one column by a unit phase, letting the real determinant range over the open interval between the two extreme values. On one open semicircle this is a continuous section. These parameters are recovered by the displayed rows. Fewer continuous scalar readings would give a continuous injection of an open real set into a lower dimensional space, impossible by invariance of domain after padding with zeros. Fixing the pair removes ten parameters. At the calibration pair, transverse slots $(e_2,e_4,e_6\pm e_7)$ with zero complex part already give equal tables and opposite imaginary determinants. The two determinants of the reading systems vanish on the excluded locus. The proof makes no assertion of full recovery there.

**Finite rank check.** At the calibration pair take the three slots of $C$ to be $(e_2,e_4,e_6+e_7)$ with zero diagonal. The transverse determinant has nonzero imaginary part. The selected readings have Jacobian rank @minimum@ over $\mathbb Q$. Removing any one gives rank @dropped@ and holding the pair fixed gives rank @known@. This checks a regular point. The preceding dimension argument covers arbitrary continuous readings.

## 4. A lattice input that the table cannot replace

**Theorem B, integral part (N1_prov for the probe bounds).** Fix the same multiplication frame. Among the coordinate order and the seven Coxeter orders below, three fixed binary tests suffice and are necessary to detect a change from the coordinate order. @least@ suffice and are necessary to identify the order. Among the 35 tests, @triples@ three-subsets and @fours@ four-subsets separate all eight orders. A test asks for membership of a specified half-unit ray in the eligible hull. This result allows a frame. No list of readings of the real cubic on common inputs, even including the full table, can identify an unreported lattice.

**Proof.** For integral octonions and maximal orders see [2, 3]. Label the eight basis positions by binary triples with integer labels zero through seven. Take the code of affine binary functions on these positions and exchange position zero with position $a$, $1\le a\le7$. Let $O_a$ consist of vectors with twice their coordinates integral and reducing to that code. Its @index@ codewords are the empty and full supports and fourteen four-sets, the exchanged lines with zero adjoined and their complements. For closure it suffices to multiply the coordinate units and half-indicators of the exchanged planes through the original zero, which span modulo integers. With doubled inputs $u,v$, check $uv$ even and $(uv)/2$ in the code modulo two. Both finite calculations verify closure for every $a$. The norm is integral by the weights. The polar form twice the dot product has determinant $2^8/@index@^2=1$, hence no larger norm-integral lattice contains it. This gives explicit maximal orders. The slot units are signed axes and, in the enlarged orders, all sign choices on half of a weight four support. The two unit counts are @units@.

For the cube $6N$ and functional $12\operatorname{tr}$ impose $r\operatorname{tr}(g)=2$ on positive primitive rank one rays for some positive integer $r$. Diagonal entries are nonnegative integers and vanishing diagonal cofactors force $|x_i|^2=d_jd_k$. Trace one gives the three axes. Trace two on one axis is imprimitive. Two diagonal ones leave one unit slot, and conversely these two by two blocks are positive of rank one. Hence the counts are @rays@. The coordinate hull is $d_i\ge\|x_j\|_1+\|x_k\|_1$ for all three indices by subtracting signed axes in each slot and retaining diagonal slack. Each of $3\cdot2^{16}=@facets@$ sign choices gives a distinct facet. The other two diagonal axes, the eight opposite slot directions from differences, and sixteen incident signed generators span dimension 26 in the wall. These facets concern the coordinate hull only.

Test a trace two block of this kind with slot $(e_0+e_i+e_j+e_k)/2$. In a convex combination at the same diagonal, the vanishing diagonal excludes both other slots. The triangle inequality and strict convexity of the Euclidean unit ball force the entire mass to be on that same unit. Thus the test reads a codeword. For a Fano line $ijk$ its positive answers are the three labels on the line. For a nonline the answer is the single label $i\mathbin{\mathrm{xor}} j\mathbin{\mathrm{xor}} k$, by the exchanged affine plane condition. Complements give identical tests. Two tests cover at most six labels, while the three lines through a point cover all seven. To distinguish eight candidates with three bits would require four positive answers per bit, impossible. The list @tests@ gives words @words@ in label order followed by the coordinate case. Enumeration of the subsets gives the two counts in the theorem. After recovering the form, one may choose any compatible signed frame and relabel these probes. The change of frame permutes Fano lines and their complements, hence permutes the seven exchanged codes. Signs have no effect modulo two. This is a two-stage protocol, with separate costs for scalar and binary questions.

A stronger restriction applies to unframed point tests. Imaginary unit vectors are in one compact $G_2$ orbit, as is seen by extending a unit imaginary vector to a Cayley basis using an orthogonal second direction and a unit perpendicular to the quaternion span. Within an enlarged order take a purely imaginary half-unit from a complementary support. It and an imaginary coordinate axis give equivalent real blocks but only the axis is in the coordinate hull, by the one-norm inequality. Thus even all invariant scalar functions of a single real block fail to decide coordinate membership.

The mixed Cartan integer also has no lattice input. In fundamental coweight coordinates for $G_2$ the Cartan determinant is one. Expand
$$
[x y (x+y)(2x+y)(3x+y)(3x+2y)]^2=\sum c_i x^iy^{12-i}.
$$
The gcd of $i!(12-i)!c_i$ is @mixed@, with prime support $2,3,5$ through Coxeter number six. Indeed the terms are evaluations of the full polarization on basis tuples, spanning by multilinearity. This integer stays fixed while the order index is a power of two. A Coxeter number and a maximal order enter different operations.

## 5. Rigidity and the sign of a period

**Theorem C (N1_prov, finite lattice model).** Take a product of $m$ rational Hamilton quaternion algebras with coordinate order $Y$ on $1,i,j,k$ in each factor. Let $\tau$ sum scalar parts, half the sum of reduced traces. Use the following finite analogue of low height. A full lattice lies inside $Y$ and contains the separate copies of $1,j$. Equivalently its coordinate denominators and the denominators of these anchors in its basis all have bound one. Shortness is stability under $F$, right multiplication by $i$, an isometry of the coordinate norm. Then $Y$ is the unique low short lattice. For any positive integer $b$,
$$
x\in b^{-1}Y\quad\Longleftrightarrow\quad \tau(Yx)\subset b^{-1}\mathbb Z.
$$
Even requiring compatibility with both left turns $J=L_i$, $K=L_j$, a unimodular period alternating form invariant under $F$ may fail positivity up to overall sign. The minimum nonzero real dimension for this failure with both turns and nondegenerate form is @rank@.

**Proof.** Right translates of the anchors supply $i,-k$, completing a basis. The trace matrix on one copy is $\operatorname{diag}(1,-1,-1,-1)$ of determinant @disc@. This proves the equivalence by coordinate tests. The order is unital and multiplicatively closed with the usual product of bounds. The low condition alone permits proper sublattices, for instance by doubling both missing generators.

The turns satisfy $J^2=K^2=-1$ and $JK=-KJ$. Thus $K$ is an antilinear odd descent operator for $J$, both commuting with $F$. Require $S$ alternating and nondegenerate, $J$ symplectic and $K$ antisymplectic for $S$. Then $Q(x,y)=S(Jx,y)$ is symmetric and invariant under both turns. Conversely such $Q$ gives $S(x,y)=-Q(Jx,y)$. We test the weight one sign convention $Q>0$. Any nonzero vector generates a four-dimensional space on $x,Jx,Kx,JKx$ by the quaternion division law. The four vectors are pairwise orthogonal for $Q$, with equal squared value. A nonisotropic vector exists by polarization. Its span is nondegenerate and the orthogonal complement is stable, so induction gives a basis of such blocks. Thus positivity up to sign holds precisely when all block values have one sign. One block forces it. On two blocks take the coordinate metric with signs $+,+$ or $+,-$. Both give integral unimodular alternating forms and the same low short trace data, with inertias @inertia@. With fixed sign even negation on one block matters. Without the second turn the analogous orthogonal pairs have size two. This construction uses associative multiplication throughout. The failure needs no exceptional algebra. A positive rescaling of a real splitting metric cannot remove mixed signs.

**Scope.** The anchor and denominator bounds define the finite lattice problem here. The bound on trace functionals follows from the displayed trace matrix. We do not assert an instance of the full adelic axioms. The twistor descent relation alone supplies neither a polarization nor its scale.

**Averaging test (N0).** For equiangular lines and spherical codes see [6, 7]. The subset contradiction below concerns global realization of a spectrum. It leaves the primitive form positive. At $(a,d,n)=@parameters@$ take the proposed Seidel spectrum $(-7)^{45},9^9,11^{20},14^1$ for a zero diagonal symmetric sign matrix $S$. The power traces through degree four are @traces@. The matrix $I+S/a$ would have rank $d$. Removing repeated indices gives triangle and four-cycle means
$$
t=\frac{\operatorname{tr}S^3}{n(n-1)(n-2)}=@t@,\qquad
v=\frac{\operatorname{tr}S^4-n(n-1)(2n-3)}{n(n-1)(n-2)(n-3)}=@v@ .
$$
Switch the first vertex positive. Assign remaining signs $x,y,z$ the mass
$$
(1+t(x+y+z+xyz)+v(xy+xz+yz))/8 .
$$
The sums of signs are invariant sums over triangles and four-cycles. The probabilities are positive and sum to one, with the same triangle marginal by deletion. Multiplying the three orbit masses by $\binom n4$ gives @counts@ in positive, mixed, negative order. On distinct labels the four by four Gram matrices are positive by diagonal dominance.

For unordered pairs of labels $P,R$ put $h_0=1-a^{-2}$ and let $\Pi_P$ be orthogonal projection onto their span. For background on Lorentzian polynomials see [8]. In the symmetric divisor determinant model the raw degree two pairing is $\det G_4$ on the four vectors with repetitions. Indeed this is the coefficient of the four rank one variables in $\det(I+\sum t_i x_i x_i^t)$ by the determinant lemma. Primitive projection gives
$$
K(P,R)=\det G_4-\frac{d-3}{d-2}h_0^2
\left(\frac d{d-1}-\operatorname{tr}(\Pi_P\Pi_R)\right).
$$
To see the normalization, take the fourth derivative at the identity. On a pair and $(I,X)$ it gives $(d-3)h_0\operatorname{tr}((I-\Pi_P)X)$ by restricting to the complement. On $(I,X),(I,Y)$ it gives $(d-2)(d-3)(\operatorname{tr}X\operatorname{tr}Y-\operatorname{tr}(XY))$ by homogeneity. Invert the trace operator by $Z\mapsto\operatorname{tr}(Z)I/(d-1)-Z$ and subtract the projection. The raw diagonal vanishes by repetition. The averaged projected entries for equal, intersecting and disjoint pairs are @kernel@. On constants, zero-sum vertex lifts $u_i+u_j$, and arrays with zero vertex sums the eigenvalues for entries $A,B,C$ are
$$
A+146B+2628C,\quad A+71B-72C,\quad A-2B+C .
$$
These follow by counting pairs adjacent to each fixed pair and using the vertex sums. The summands exhaust the space since the vertex lift is injective and its transpose takes vertex sums. The values @eigen@ are strictly positive.

Yet switch to even negative degrees by switching the even set of odd vertices, possible at odd order. Let
$$
M=77I+4S-S^2,\qquad Q=(S+7I)(S-9I)(S-11I).
$$
Then $M_{ii}=3$ and $M\equiv3\mathbf1\mathbf1^t\pmod4$ by expanding $S=\mathbf1\mathbf1^t-I-2A$ with $A$ the negative adjacency. The diagonal of $S^3$ is $74\cdot73-4t_i$, with $t_i$ the number of negative triangles through $i$. Modulo two each $t_i$ equals the total negative edge count since incident edges contribute an extra $72$ times the degree. So the diagonal of $Q$ is constant modulo eight, necessarily one from its trace @qtrace@. On the four eigenvalues direct substitution gives
$$
Q\succeq0,\quad M\succeq-2Q/5,\quad M^2\preceq32M+19Q .
$$
At least @subset@ vertices have $Q_{ii}=1$ since all others cost at least nine. For their set $W$ of size $l$, positivity bounds the sum of its compressed entries by $l^2$. All $M_{ij}^2\ge1$ and on this square $M_{ij}^2\ge3+2M_{ij}$ by the congruence. Summing rows and applying both operator bounds gives
$$
75l+6l^2/5\le\operatorname{tr}_W M^2\le115l .
$$
The lower bound exceeds the upper by at least @margin@. The averaged pair test therefore cannot certify existence. This argument eliminates the specified spectrum only.

## 6. A common inverse problem for two filtrations

Take finite decreasing flags $P,Q$ over a field with grades $0,\ldots,d$. Let $m_{ij}$ be the dimension of $P^i\cap Q^j$ modulo the sum of the next intersections in either direction. Lifting bases of these quotients in decreasing total degree spans every intersection by induction. The dimension formula telescopes by inclusion-exclusion since the overlap of the next intersections is $P^{i+1}\cap Q^{j+1}$. The lifts therefore form a simultaneous basis. Conversely any nonnegative integral table occurs. Record
$$
f(x,y)=\sum m_{ij}x^iy^j,\qquad
\operatorname{pos}(P,Q)=\biguplus_{i,j}\{j-i\}^{[m_{ij}]}.
$$
The marginals give the two types. Difference and sum projections read position and total weight. A split rational mixed Hodge model realizes every symmetric table. Take conjugate lines on rational planes for paired off-diagonal entries and rational lines on the diagonal, with weight $i+j$ and the indicated Hodge bidegrees. This concerns split data, without an extension claim. In pure weight the difference already determines the bidegree once the weight is fixed.

**Unrestricted tables (N0).** L. Hajdu and R. Tijdeman, *Algebraic aspects of discrete tomography*, J. reine angew. Math. 534 (2001), 119-128, Theorem 1 and Remark 1 [1], give the rectangular-grid kernel. For distinct primitive directions up to sign, the integer tables with zero line sums are unique integral combinations of shifts of
$$
\prod_d (1-x^{a_d}y^{b_d}).
$$
Clear negative powers by a monomial and take the shifts supported on the grid. This is the restriction of the principal Laurent ideal to the rectangle. On an $m$ by $n$ grid the kernel is nonzero exactly when $m>\sum_d |a_d|$ and $n>\sum_d |b_d|$. The product has precisely these two sums as its coordinate spans, which add under multiplication. Both the kernel and the sharp width criterion are established prior art.

The margins, position and weight correspond to $(1,0),(0,1),(1,1),(1,-1)$. The projection $sj-i$ and its transpose give $(s,1),(1,s)$. With both directions for each $s$ the unrestricted first square width is $3+\sum_{s\in S}(s+1)$ since a square of width $d$ has $d+1$ sites per side.

**Theorem D (N0 unrestricted kernel and width, N1_prov symmetric refinement, threshold rank and tensor calibration).** In addition to marginals and total weights, use position and any finite set $S$ of distinct integer slopes $s\ge2$ reading $sj-i$. Each difference reading, including slope one, may instead be made as follows. On the simultaneous basis use a leg with exponents $d+sj-i$, tensor with any known nonempty square injection, and retain just the scalar unit losses of Theorem A at every depth. In the symmetric class the smallest square width $d$ admitting two different tables with these same data is
$$
w=4+\sum_{s\in S}(s+1).
$$
At that width every signed difference is an integral multiple of
$$
B_S=(1-x)(1-y)(1-xy)(y-x)^2
\prod_{s\in S}(1-x^s y)(1-xy^s).
$$
More generally the kernel in width $d\ge w$ consists exactly of this polynomial times symmetric integral polynomials of separate degrees at most $d-w$. The minimum common rank of a collision at the threshold is half the coefficient one-norm of $B_S$.

**Proof.** In the split model, relative position records the differences of the two grades. The jet filtration here means truncation modulo successive powers of the parameter. For background on jets and local shtukas see [9, 10]. From the losses recover the Smith multiset by first differences and the known rank. Its generating polynomial is $t^d f(t^{-1},t^s)\sum_k t^{e_k}$, with $e_k$ the calibration exponents. Cancel the nonzero calibration factor in the Laurent domain. Conversely the projection gives this product and thus every unit loss by Theorem A. This identifies the ambiguity of the calibrated jet readings with that of the indicated line sums. Thus tensor defects can be arbitrarily large without affecting this inverse problem. The model uses chosen split bases over a valuation ring, without any change of characteristic of the original field.

For a difference polynomial the two margins force factors $1-x,1-y$. Position forces $1-xy$, weight forces $y-x$ and slope $s$ forces $1-x^s y$. For example the quotient by $1-x^s y$ is the Laurent ring in $x$ by substitution $y=x^{-s}$. Hence the kernel is exactly that prime ideal. The same substitution argument or evaluation handles the other factors. Symmetry forces the transposed slope factors. After division by $y-x$ the quotient is antisymmetric and vanishes on the diagonal, forcing a second copy. This adds exactly one to each coordinate span. The distinct primes multiply, and the remaining quotient is symmetric. Degree in each variable adds without cancellation. Conversely all these multiples vanish in the readings. At threshold the quotient is a constant. Splitting the primitive polynomial into positive and negative parts realizes a collision. Their masses agree by evaluation at $(1,1)$, and any common overlap only increases rank. This proves sharpness.

With only marginals and position the primitive product is $(1-x)(1-y)(1-xy)$, already symmetric. With weights but without symmetry add one factor $y-x$. The four successive experiments, ending with symmetry and then slope two, have widths @width@ and threshold ranks @mass@. For the symmetric case without extra slopes one can inspect the signed table directly.

```
@grid@
```

Its two parts have the same marginals, positions and weights, while slope two separates them with projected one-norm @variation@. Tensor the last two symmetric examples with the degree three, order three comparison above. At slopes one, two and three in each case, the first depth of unequal unit losses is @depth@, with zero denoting agreement at all depths. Both calculations go beyond the largest possible exponent. The certificate includes the signed tables and projection variations in order $i,j,j-i,i+j,2j-i,3j-i$. Independent integer elimination checks the kernel both at and one below each threshold.

**Boundary.** Recovering a pair of flags up to simultaneous basis change does not recover a closing map, a choice of integral order or a period pairing. The extra operators in the preceding sections specify exactly which fibres they test.

## References

1. L. Hajdu and R. Tijdeman, *Algebraic aspects of discrete tomography*, J. reine angew. Math. 534 (2001), 119-128, Theorem 1 and Remark 1. DOI 10.1515/crll.2001.037.
2. H. S. M. Coxeter, *Integral Cayley numbers*, Duke Math. J. 13 (1946), 561-578.
3. J. H. Conway and D. A. Smith, *On Quaternions and Octonions*, A K Peters, 2003.
4. N. Jacobson, *Structure and Representations of Jordan Algebras*, AMS Colloq. Publ. 39 (1968).
5. T. A. Springer and F. D. Veldkamp, *Octonions, Jordan Algebras and Exceptional Groups*, Springer, 2000.
6. P. W. H. Lemmens and J. J. Seidel, *Equiangular lines*, J. Algebra 24 (1973), 494-512.
7. P. Delsarte, J. M. Goethals and J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6 (1977), 363-388.
8. P. Branden and J. Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020), 821-891.
9. M. Mustata, *Jet schemes of locally complete intersection canonical singularities*, Invent. Math. 145 (2001), 397-424.
10. U. Hartl and E. Viehmann, *The Newton stratification on deformations of local G-shtukas*, J. reine angew. Math. 656 (2011), 87-129.
""",
'STUDY_REPORT.md': r"""# Which measurements determine the object?

The strongest positive results require a specified observation map. A calibrated extension measures a whole Smith profile. A regular Albert triple admits a minimal continuous description of its cubic table. A second calibration by slopes gives an exact recovery threshold for symmetric filtration data.

## Results and limits

**Integral extensions.** For a square injection $T$ write $I_T(r)=\sum\min(r,e_i)$ for the truncated Smith length. The upper triangular lift with diagonal $T,p^r I$ and strict block $tI$ loses $I_T(r)-I_T(\min(r,v(t)))$ at depth $r$ relative to the direct sum. The connecting map followed by the finite linking pairing gives the corresponding central commutator. A unit reads the complete profile over all depths at fixed rank. Marking and the scalar lift matter. At three the two-step minimal types @small@ have identical triangular trace observations. In three steps the ratios @link@ have the same sector and give different coupled types @corners@. These are local obstructions to recovery, with no global height formula.

The leg matrices in Section 2 and their two composites have types @legs@ and the composite unit profiles are @fusion@. The binary divided-power map of degree three tensored with evaluation at order three has type @tensor@ and profile @profile@. These are different inputs to one theorem.

**Exceptional cubic.** For the compact real normal chart with $h=(a_1-a_2)(a_2-a_3)(a_1-a_3)stv\ne0$, the determinants $@detL@h^3,@detH@h^3$ give @dets@ at $h=@h@$. Exactly @minimum@ continuous scalar readings recover the complete @size@ entries, or @known@ with the normalized pair fixed. Every transverse determinant in the norm pencil has a real coefficient because its multiplier is Hermitian. This is the sufficiency step beyond recovery of a squared invariant. The dimension lower bound uses an open family with independent real determinant. The claim excludes the singular chart. Split torus weights cannot be transferred by a real isometry to the compact metric.

The @asksn@ fixed compact tensor queries separate @orbit@ forms, a different task. With a known frame the unit counts @units@ give @rays@ rays. The coordinate hull has @facets@ facets. Three binary half-unit probes detect enlargement. @least@ suffice and are necessary to identify the order. Among the 35 tests, @triples@ three-subsets and @fours@ four-subsets separate all eight orders. The real table on common triples and the mixed Cartan gcd @mixed@ cannot select the order. A real invariant of a single block misses coordinate membership even within an enlarged order.

**Periods.** A low short quaternion lattice can be unique and trace self-dual with trace determinant @disc@ per block. For nondegenerate compatible periods, positivity up to overall sign is equivalent to agreement of the quaternion block signs. The minimal failure with both turns has real dimension @rank@ and inertias @inertia@ for the positive and mixed examples. This finite model leaves adelic existence open. At @parameters@ the averaged orbit counts @counts@ give positive primitive eigenvalues @eigen@. The raw repeated-vector determinant has zero diagonal. The margin @margin@ instead refutes realization of the specified spectrum by a global subset test on at least @subset@ vertices. It is not a negative primitive eigenvalue.

**Two flags.** For symmetric bidegree tables of square width $d$ with known margins, weights and position, include integer slopes $s\ge2$ in a finite set $S$. Even after tensoring the leg for each slope with a known nonempty Smith list, the full unit loss profiles have exactly the ambiguity ideal generated within symmetric polynomials by
$$
(1-x)(1-y)(1-xy)(y-x)^2\prod_{s\in S}(1-x^s y)(1-xy^s).
$$
The first ambiguous width is $4+\sum_{s\in S}(s+1)$, with a unique primitive difference up to sign. The minimum common rank there is half its coefficient one-norm. Starting from margins and position, adding weights, imposing symmetry and then adding slope two gives widths @width@ and ranks @mass@. Pure fixed weight is a special case in which position determines the table.

## Testing the underlying assumption

Work backwards from the required answer. The hidden assumption is that a quantity determined in a simultaneous basis descends to the multiset left after that basis is discarded. The four tests distinguish a label, a representation choice, a conditional inference and a deciding proof or remaining boundary.

| Target | T1 label | T2 representation | T3 condition | T4 decision |
|---|---|---|---|---|
| Extension | Height | Integral splitting and apartment | Supply a scalar identification | Boundary reads lengths, unit ratio escapes the tip |
| Cone | Exceptional symmetry | Signed compact basis | Supply a lattice membership oracle | @least@ probes are optimal in this family |
| Positivity | Duality | Trace order and turns | All block signs agree | Mixed signs first occur on two blocks |
| Filtration | Relative position | Difference projection | Fix weight or stay below the width threshold | Polynomial kernel and explicit positive and negative parts |

## Novelty and prior art

The References in MANUSCRIPT.md give the sources for discrete tomography [1], integral octonions [2, 3], the Albert algebra [4, 5], equiangular lines and determinant methods [6-8], jets and local shtukas [9, 10]. Sections 2 to 5 state the examples and give the arguments used here. N0 includes elementary Smith and extension theory, the determinant calculation, the signed facet count, the averaging test and invariance of domain. N1_prov covers the calibrated extension comparison and corner example, the regular table minimum, the framed order probes and the simultaneous lattice and period example. These are proposals without a claim of worldwide priority.

**Theorem D, N0.** L. Hajdu and R. Tijdeman, *Algebraic aspects of discrete tomography*, J. reine angew. Math. 534 (2001), 119-128, Theorem 1 and Remark 1, establish the unrestricted rectangular-grid line-sum kernel and sharp width mechanism. The integer kernel consists of sums of shifts of $\prod_d(1-x^{a_d}y^{b_d})$ after clearing negative powers. It is nonzero exactly when the two grid sizes exceed $\sum_d |a_d|$ and $\sum_d |b_d|$, respectively. The directions are $(1,0),(0,1),(1,1),(1,-1),(s,1),(1,s)$ for the margins, position, weight, slopes and their transposes.

**Theorem D, N1_prov.** We propose only the symmetry argument forcing the extra $y-x$ and the exact increase of one in width, the minimum symmetric threshold rank $\|B_S\|_1/2$, and the equivalence between tensor-calibrated loss profiles and the indicated projections of relative-position and jet-filtration data.

## Verification and integrity

**Certificate fields.** Of 66 fields, @computed@ are independently computed mathematical results and @specified@ are specification inputs or proof-backed structural constants. The classification metadata is separate. The latter group consists of extension.evaluation, extension.link, chart.h, chart.keep, chart.linear, chart.quad, frames.asks, orders.tests, orders.facets, period.signs and average.parameters. Agreement on these fields checks consistency of the chosen examples and conventions. It supplies no independent proof of their selection or of the general formulas. The certificate and receipt name these fields and give both counts.

**Independent computations.** One implementation uses local pivoting, a polarised tensor, signed quarter turns, projector traces and polynomial products. The other uses determinantal divisors, quaternion doubling and adjoints, permutations with sign choices, orthogonal plane bases and elimination of projection equations. Both check the reading matrices, @basis@ basis identities, the opposite determinant example, seven order codes and four threshold tables. The two symmetric examples first differ after tensor calibration at depths @depth@ for slopes one through three in succession, with zero indicating equality.

At the calibration pair the two implementations reconstruct @size@ entries from @minimum@ readings on one sample with complex part $\operatorname{diag}(1,0,0)$ and transverse matrix the identity. The first ten readings identify the known pair by the pencil argument. The sample decoder uses unit Gram and real phase. The separate Jacobian test in Section 3 uses a nonreal transverse determinant. Exact cubic interpolation on @minimum@ coordinate directions and differentiation by the product rule on all 37 directions give rank @minimum@ over $\mathbb Q$, rank @dropped@ for every single deletion and rank @known@ with the pair fixed. General continuous minimality uses invariance of domain.

For each of the three wall families, both implementations check a supporting inequality on all 51 coordinate rays. The pairs of incident linear rank and affine dimension in the trace-one section are @walls@. The ambient dimensions are 27 and 26. Independent sign changes give the full count of @facets@ by the proof in Section 4. Only representatives undergo incidence checks. The minimum separating subset size follows from the live three-subset and four-subset counts since a smaller separating set would extend to a separating triple.

**Mutation evidence.** The 108 mutants comprise 66 json_value_mutants, 26 prose_mutants and 16 math_code_mutants. The 42 fresh_write_refusal_probes are the prose and code cases combined, counted once. The first category tests certificate byte comparison. The second tests text integrity. Only the third changes mathematical code. The receipt records survivors, misattributed rejections and exception-only failures from observed outcomes. Any such outcome prevents publication.

**Integrity boundary.** The primary rendering inserts computed values into both texts. The second implementation checks the minimum and both subset counts in a separate sentence template. Embedded text digests catch uncoordinated prose edits only. A coordinated change to a manuscript, its template and its pinned digest can re-seal a changed claim. Tamper evidence against coordinated re-sealing relies on publishing the digest of SHA256SUMS.txt externally, for example in a pull request or release manifest outside this bundle. The proofs supply the general conclusions.

For reproduction use the release runner in isolated mode with bytecode disabled, the check option and two jobs. Check mode needs a writable system temporary directory and supports a read-only bundle. Write mode regenerates the certificate, receipt and manifest only after successful comparison and mutation tests. Both paths exercise ordinary, optimised and warning-strict execution.
""",
}


if __name__=='__main__':
    try:
        sys.exit(main())
    except (OSError, ValueError, LookupError, ArithmeticError, TypeError) as exc:
        print("FAIL",str(exc),file=sys.stderr)
        sys.exit(1)
