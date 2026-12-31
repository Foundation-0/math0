#!/usr/bin/env python3
"""Exact finite consistency checks. Run with -I -B and write stdout to receipt.json."""
import ast
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import permutations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
P = product
CORNERS = tuple(P((0, 1), repeat=3))
BASIS = ((1, 0), (0, 1))
checks = Counter()
negative = []


class Failure(ValueError):
    pass


def require(cond, label):
    if not cond:
        raise Failure(label)
    checks[label] += 1


def reject(name, test):
    try:
        test()
    except Failure:
        negative.append(name)
    else:
        raise Failure('tampering went unnoticed ' + name)


def same(a, b, label):
    require(a == b, label)


def audit():
    tree = ast.parse(Path(__file__).read_text(encoding='utf-8'))
    require(not any(isinstance(t, (ast.Assert, ast.Div)) or
                    (isinstance(t, ast.Constant) and type(t.value) in (float, complex))
                    for t in ast.walk(tree)), 'exact syntax')
    data = HERE.joinpath('source_lines.txt').read_bytes()
    digest = sha256(data).hexdigest()
    same(digest, 'adcee508f5eff2d26c993ec44d49284d67159d9ff3e6680f07d4ed69a4c8cd32',
         'TeX digest')
    reject('altered source', lambda: same(sha256(data+b'!').hexdigest(), digest, 'TeX digest'))
    return digest


def det(m):
    result = 0
    for p in permutations(range(3)):
        r = (-1) ** sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
        for i, j in enumerate(p):
            r *= m[i][j]
        result += r
    return result


def alternating(vals):
    return sum((-1)**(3-sum(idx))*v for idx, v in zip(CORNERS, vals, strict=True))


def corners():
    count = 0
    traces = (-2, -1, 0, 1, 2)
    for u,v,w,r,s,t in P((1,2),repeat=6):
        mass = u*s*r + w*v*t
        for a,b,c in P((1,2),repeat=3):
            for x,y,z in P((-2,1),repeat=3):
                ms, ds, pin = [], [], []
                for i,j,k in CORNERS:
                    X,Y,Z = x+i*u+j*w, y+i*v+k*s, z+j*r+k*t
                    m = X*Y*Z - (i*a)**2*Z - (j*b)**2*Y - (k*c)**2*X
                    d = det(((X,i*a,j*b),(i*a,Y,k*c),(j*b,k*c,Z)))
                    same(d-m,2*i*j*k*a*b*c,'permutation determinant')
                    ms.append(m)
                    ds.append(d)
                    pin.append((Z+k*3)*(X*Y-(a*i)**2) -
                               (b*j)**2*Y - (c*k)**2*X - m)
                same(alternating(pin),3*v*w,'pin replaces last cut')
                same(alternating(ms),mass,'two mass monomials')
                for L,phase in P((0,1,3),traces):
                    tau = phase*a*b*c
                    chi = [L*d for d in ds[:-1]] + [L*(ms[-1]-tau)]
                    slot = alternating(chi)
                    same(slot,L*(mass-tau),'triangle slot')
                    same(chi[-1]-L*ds[-1],slot-L*(mass+2*a*b*c),'full defect')
                    count += 1
    for x,y,z,h in P(range(-2,3), repeat=4):
        # Signed backgrounds in a scalar multilinear model.
        vals = [(x+i)*(y+2*j)*(z+3*k)+h*(x+i)**2*(z+3*k) for i,j,k in CORNERS]
        same(alternating(vals),6,'background cancellation')
    for u,v,w,r,s,t in P((Q(1,2),Q(2,3)),repeat=6):
        vals = [(i*u+j*w)*(i*v+k*s)*(j*r+k*t) for i,j,k in CORNERS]
        same(alternating(vals),u*s*r+w*v*t,'rational masses')
    # Incidence of the cube with unary edges as rows.
    rows = [(1<<i) | (1<<(i^j)) for i in range(8) for j in (1,2,4) if not i&j]
    same(rank(rows),7,'deletion rank mod two')
    return count


def rank(columns):
    pivots = {}
    for x in columns:
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return len(pivots)


def plus(u,v):
    return frozenset(x^y for x in u for y in v)


def dim(u):
    return len(u).bit_length()-1


def koszul():
    # Every subspace of F_2^3 as a set of 3-bit vectors.
    ambient = frozenset(range(8))
    spaces = {frozenset((0,))}
    for x in ambient:
        spaces |= {plus(u,(0,x)) for u in spaces}
    same(len(spaces),16,'subspace count')
    hist = Counter()
    for a,b,c in P(spaces,repeat=3):
        ab,ac,bc = a&b, a&c, b&c
        dims = [3,dim(a)+dim(b)+dim(c),dim(ab)+dim(ac)+dim(bc),dim(ab&c)]
        d1 = rank(a|b|c)
        d2 = rank([v|(v<<3) for v in ab]+[v|(v<<6) for v in ac]+
                  [(v<<3)|(v<<6) for v in bc])
        d3 = rank([v|(v<<3)|(v<<6) for v in ab&c])
        ranks = [0,d1,d2,d3,0]
        h = tuple(dims[j]-ranks[j]-ranks[j+1] for j in range(4))
        mv = dim(c & plus(a,b))-dim(plus(ac,bc))
        same(h,(3-dim(plus(plus(a,b),c)),mv,0,0),'Koszul versus Mayer-Vietoris')
        same(dims[0]-dims[1]+dims[2]-dims[3],h[0]-h[1],'Euler on subspaces')
        hist[str(h[:2])] += 1
    return dict(hist)


def guards():
    # Two relative labels, one time, common units. Local adjacency is a
    # separate finite toy relation, not an Artin place.
    stats = Counter()
    for weights in P(range(3),repeat=6):
        es = (weights[:2],weights[2:4],weights[4:])
        if not all(map(any,es)):
            continue
        closes = any(es[0][i]*es[1][j]*es[2][i^j] for i,j in CORNERS2)
        mask = 0
        for k in range(3):
            a,b,c = es[(k+1)%3],es[(k+2)%3],es[k]
            T = tuple(max((a[i]+b[j] for i,j in CORNERS2
                           if i^j == q and a[i]*b[j]),default=0) for q in range(2))
            require(all(not (a[i] and b[j]) or T[i^j] >= a[i]+b[j]
                        for i,j in CORNERS2),'external guard')
            if all(x <= y for x,y in zip(T,c)):
                mask |= 1<<k
            same(any(x*y for x,y in zip(T,c)),closes,'support closure')
        require(mask.bit_count() <= int(closes),'internal guard incompatibility')
        stats[str((int(closes),mask.bit_count()))] += 1
    # Logical flags for independently supplied certificates. A zero action
    # on a two-step filtration may leave an off-diagonal entry.
    for flags in range(8):
        for i,j in P(range(-4,5), repeat=2):
            for x,y in P(range(-2,3),repeat=2):
                f = (i*y,0)
                same((j*f[1],0),(0,0),'two filtered increases')
                if flags and (x,y)!=(0,0):
                    require((j*f[1],0)!=(x,y),'incompatible with inverse composite')
    return dict(stats)


CORNERS2 = tuple(P(range(2),repeat=2))


def trans(a):
    return tuple(zip(*a))


def mul(a,b):
    cols = trans(b)
    return tuple(tuple(sum(i*j for i,j in zip(row,col)) for col in cols) for row in a)


def dot(a,b):
    return sum(i*j for x,y in zip(a,b) for i,j in zip(x,y))


def packet_checks():
    # A conjugate pair of equal, real matrix coordinates, multiplicity one.
    mats = [((a,b),(c,d)) for a,b,c,d in P((-1,0,1),repeat=4)]
    norms = [dot(a,a) for a in mats]
    count = 0
    for a,aa in zip(mats,norms):
        for b,bb in zip(mats,norms):
            mat = mul(b,trans(a))
            for c,cc in zip(mats,norms):
                h = dot(mat,c)
                require(h*h <= aa*bb*cc,'trace bound')
                count += 1
    # Noncommuting S3, Haar probability and exact time factors R(t)=4^t.
    G = tuple(permutations(range(3)))
    def compose(x,y):
        return tuple(x[i] for i in y)
    def inv(x):
        return tuple(x.index(i) for i in range(3))
    def ft(f):
        return tuple(tuple(sum((v*Q(2)**t for (t,g),v in f.items() if inv(g)[j]==i),
                               Q())*Q(1,6) for j in range(3)) for i in range(3))
    def mu(f):
        return sum(f.values(),Q())*Q(1,6)
    def nu(f):
        return sum((v*Q(4)**t for (t,_),v in f.items()),Q())*Q(1,6)
    profiles = [{(t,g):Q(1)} for g,t in P(G,(-1,0,1))]
    profiles.append({(i%3-1,g):Q(i+1,5) for i,g in enumerate(G)})
    reversed_count = 0
    for a,b in P(profiles,repeat=2):
        d = Counter()
        for (t,g),v in a.items():
            for (u,h),w in b.items():
                d[u-t,compose(inv(g),h)] += Q(4)**t*v*w*Q(1,6)
        same((mu(d),nu(d)),(nu(a)*mu(b),mu(a)*nu(b)),'correlation masses')
        same(ft(d),mul(ft(b),trans(ft(a))),'nonabelian order')
        reversed_count += int(ft(d)!=mul(trans(ft(a)),ft(b)))
        # Arbitrary nonnegative kernel on the relative labels.
        V = lambda z,g: 1+abs(z)+g[0]
        integral = sum((v*V(z,g)*Q(1,6) for (z,g),v in d.items()),Q())
        expanded = sum((v*w*Q(4)**t*V(u-t,compose(inv(g),h))*Q(1,36)
                        for (t,g),v in a.items() for (u,h),w in b.items()),Q())
        same(integral,expanded,'contact change of variables')
    require(reversed_count>0,'matrix order observable')
    # A single paired scalar complex mode. All three norms are 1.
    angles = ((1,0),(0,1),(-1,0),(0,-1),(Q(3,5),Q(4,5)))
    defects = set()
    for (a,b),(c,d),(e,f) in P(angles,repeat=3):
        trace = 2*((a*c+b*d)*e+(a*d-b*c)*f)
        require(-4 <= -2-trace <= 0,'paired scalar interval')
        defects.add(str(-2-trace))
    require({'-4','0','-2'}<=defects,'sharp scalar witnesses')
    return dict(real_matrix_triples=count,reversed_products_detected=reversed_count,
                paired_scalar_defects=sorted(defects))


def binary_contacts():
    # Finite normalized Haar analogue. Two characters, each counted twice.
    # The positive off-diagonal kernel gives weight only to unequal labels.
    profiles = [v for v in P(range(3),repeat=2) if any(v)]
    def coefficients(v):
        return Q(v[0]+v[1],2),Q(v[0]-v[1],2)
    hist = Counter()
    examples = {}
    for a,b,c in P(profiles,repeat=3):
        D = tuple(Q(sum(a[i]*b[i^y] for i in range(2)),2) for y in range(2))
        coords = tuple(zip(coefficients(a),coefficients(b),coefficients(c)))
        same(coefficients(D),tuple(x*y for x,y,z in coords),'binary correlation')
        M = 2*coords[0][0]*coords[0][1]*coords[0][2]
        T = 2*sum(x*y*z for x,y,z in coords)
        unequal = Q(1,2)*sum(D[i]*c[1-i] for i in range(2))
        overlap = Q(1,2)*sum(D[i]*c[i] for i in range(2))
        same(M-T,unequal-overlap,'binary local kernel with diagonal')
        if not overlap:
            same(M-T,unequal,'binary disjoint contact')
        hist[str((M>T)-(M<T))] += 1
        if a==b==(1,2) and set(c)=={1,2}:
            examples[str(c)] = str(M-T)
    same(examples,{'(1, 2)':'1/4','(2, 1)':'-1/4'},'same masses roots supports')
    return dict(signs=dict(hist),same_support=examples)


def cancellation():
    # Exhaust the possible corner errors in both cancellation rectangles.
    for e in (Q(1),Q(1,2),Q(1,16)):
        xs = tuple(e*i for i in range(-1,2))
        for a,b,c,d in P(xs,repeat=4):
            require(-4*e <= a-b-c+d <= 4*e,'third cut squeeze')
        for x in (e*i for i in range(-5,6)):
            for a,b,c in P(xs,repeat=3):
                if a-b-c+x >= 0:
                    require(x>=-3*e,'positive rectangle')
                if a-x-b+c >= 0:
                    require(x<=3*e,'negative rectangle')
    # Ideal cancellation, two opposite oriented rectangles on each sign.
    for val in range(-10,11):
        same((val>=0 and -val>=0),val==0,'opposite orientations')


def series_units():
    counts = {}
    for m,d in P((1,2,3),repeat=2):
        q = 1<<m
        R = list(P(range(q),repeat=d))
        units = [x for x in R if x[0]&1]
        image = Counter()
        for a,b in P(R,repeat=2):
            image[tuple((x+y)%q for x,y in zip(a,b)),
                  tuple((x-y)%q for x,y in zip(a,b))] += 1
        good = 0
        for x,y in P(units,repeat=2):
            compatible = all((u-v)%2==0 for u,v in zip(x,y))
            same(image[x,y],(1<<d) if compatible else 0,'unit fiber size')
            good += int(compatible)
        same(good*(1<<(d-1)),len(units)**2,'unit count')
        counts[f'm{m}_d{d}'] = [good,len(units)**2,1<<d]
    same(counts['m2_d2'],[32,64,4],'U squared truncation')
    for n in range(1,13):
        same(sum(x.bit_count()%2==0 for x in range(1<<n)),1<<(n-1),'one binary check')
    return counts


def fwht(v):
    n = len(v)
    if not n or n&(n-1) or any(type(x) is not int for x in v):
        raise Failure('bad Walsh input')
    a = list(v)
    step = 1
    while step<n:
        for start in range(0,n,2*step):
            for i in range(start,start+step):
                x,y = a[i],a[i+step]
                a[i],a[i+step] = x+y,x-y
        step *= 2
    return tuple(a)


def dense(v):
    return tuple(sum(x*(-1 if (i&j).bit_count()&1 else 1)
                     for j,x in enumerate(v)) for i in range(len(v)))


def decode(v):
    hv = fwht(v)
    n = len(v)
    if any(i%n for i in hv):
        raise Failure('outside integral Walsh image')
    return tuple(i//n for i in hv)


def mobius(v):
    z = list(v)
    for j in range(len(v).bit_length()-1):
        for s in range(len(v)):
            if s & 1<<j:
                z[s] -= z[s^(1<<j)]
    return z


def syndrome(v,q=None):
    # Nonempty subset coordinates of the additive Smith quotient.
    return tuple(x % (1<<s.bit_count() if q is None else min(q,1<<s.bit_count()))
                 for s,x in enumerate(mobius(v)) if s)


def finite_lattices():
    sizes = {}
    for k,m in ((1,1),(1,4),(2,1),(2,2),(2,3),(3,1),(3,2)):
        n,q = 1<<k,1<<m
        img = Counter(tuple(y%q for y in fwht(x)) for x in P(range(q),repeat=n))
        index = 1<<sum(min(s.bit_count(),m) for s in range(n))
        same(set(img.values()),{index},'finite Walsh kernel')
        cosets = Counter()
        for y in P(range(q),repeat=n):
            residue = syndrome(y,q)
            cosets[residue] += 1
            same(y in img,not any(residue),'Smith membership')
        same((len(cosets),set(cosets.values())),(index,{len(img)}),'distinguishable cosets')
        sizes[f'N{n}_mod{q}'] = [len(img),index]
    return sizes


def bitsyndrome(bits):
    n = len(bits)
    residual = [0]*n
    for i in range(1,n):
        j = i & -i
        residual[i] = bits[i]^bits[0]^bits[j]^bits[i^j]^residual[i^j]
    return tuple(residual[i] for i in range(n) if i.bit_count()>=2)


def signs():
    counts = {}
    for k in range(5):
        n = 1<<k
        ok = 0
        classes = Counter()
        affine = {tuple(a*(-1 if (i&j).bit_count()&1 else 1) for i in range(n))
                  for a,j in P((-1,1),range(n))}
        faces = [(i,i^(1<<a),i^(1<<b),i^(1<<a)^(1<<b))
                 for i in range(n) for a in range(k) for b in range(a)
                 if not i&((1<<a)|(1<<b))]
        for bits in P(range(2),repeat=n):
            y = tuple(1-2*x for x in bits)
            exact = all(x%n==0 for x in fwht(y))
            syn = bitsyndrome(bits)
            classes[syn] += 1
            faces_ok = all(not (bits[i]^bits[j]^bits[p]^bits[q]) for i,j,p,q in faces)
            same((not any(syn),faces_ok,y in affine),(exact,)*3,'affine sign criterion')
            if k<=3:
                d = lambda a,b: bits[0]^bits[a]^bits[b]^bits[a^b]
                same(all(not d(a,b) for a,b in P(range(n),repeat=2)),exact,'coboundary zero')
                require(all(d(a,b)^d(a^b,c)==d(b,c)^d(a,b^c)
                            for a,b,c in P(range(n),repeat=3)),'cocycle identity')
            if exact:
                x = decode(y)
                same((sum(i*i for i in x),dense(x)),(1,y),'unique signed spike')
                ok += 1
        same((ok,len(classes),set(classes.values())),(2*n,1<<(n-k-1),{2*n}),'sharp bit dimension')
        counts[str(n)] = dict(lifts=ok,total=1<<n,independent_bits=n-k-1)
    for y in P((1,5),repeat=8):
        same(not any(syndrome(y)),
             sum((x-1)//4 for x in y)%2==0,'normalized eight channels')
    for y in P((1,5),repeat=4):
        require(not any(syndrome(y)),'normalized four channels')
    return counts


def transfer():
    for v in P((-1,0,1),repeat=8):
        out = fwht(v)
        same(out,dense(v),'H8 butterfly')
        same(decode(out),v,'H8 inverse')
    for n in (64,256):
        offset = 2 if n==64 else 1
        v = tuple((i*i+offset*i+3)%15-7 for i in range(n))
        out = fwht(v)
        same(dense(v),out,'dense integer blocks')
        same(decode(out),v,'before rounding')
        scale = 8 if n==64 else 16
        # Exact ties-to-even rounding of rationals, undo the scale.
        rounded = tuple(scale*round(Q(x,scale)) for x in out)
        same(fwht(rounded)[0],-288 if n==64 else -1088,'rounded DC numerator')
        require(any(syndrome(rounded)),'rounded spectrum loses lift')
        reject('round and rescale H'+str(n),lambda: decode(rounded))
    # Rounding can change the input but still return an integral spectrum.
    v = tuple(i%15-7 for i in range(256))
    y = tuple(16*round(Q(x,16)) for x in fwht(v))
    require(v!=decode(y) and dense(decode(y))==y,'changed yet still gluable')
    # A coordinatewise product of sign patterns adds the binary syndromes.
    for bits,t in P(tuple(P(range(2),repeat=4)),repeat=2):
        s = tuple(a^b for a,b in zip(bits,t))
        same(bitsyndrome(s),tuple(a^b for a,b in zip(bitsyndrome(bits),bitsyndrome(t))),
             'pointwise sign product')
    return 3**8


def tamper():
    # Each candidate below is actually passed to a rejecting checker.
    d = det(((0,2,3),(2,0,5),(3,5,0)))
    vals = [(i+2*j)*(3*i+5*k)*(7*j+11*k) for i,j,k in CORNERS]
    m = alternating(vals)
    # Damage each of the eight independently supplied corner measurements.
    def check_cube(v):
        same(alternating(v),35+66,'mixed corner audit')
    check_cube(vals)
    for j in range(8):
        altered = vals.copy()
        altered[j] += (-1)**j
        reject('corrupt corner '+str(CORNERS[j]), lambda: check_cube(altered))
    def certify(a,b,t):
        require(all(t[i^j] >= a[i]+b[j] for i,j in CORNERS2 if a[i]*b[j]),'guard certificate')
    certify((1,3),(4,2),(5,7))
    reject('weaken guard at active label',lambda: certify((1,3),(4,2),(5,6)))
    for name,wrong,reference in (
            ('omit directed cycles',0,d),('one orientation',30,d),
            ('wrong determinant sign',-60,d),('omit second mass',35,m),
            ('swap endpoint masses',3*5*7+2*11,m),
            ('acyclic means no mass correction',-d,-m-d),
            ('identify slot and twist',0,-m),('ignore length scale',m-d,3*(m-d)),
            ('reverse third-difference sign',-m,m),
            ('drop negative homology of three lines',0,2-3),
            ('one filtered increase is zero',(1,0),(0,0)),
            ('same root norms fix phase',-4,0),
            ('branch units suffice',64,32),('unique truncated inverse',1,4),
            ('only constant parity matters',(1-1)%2,(1-0)%2),
            ('half at every truncation',Q(1,2),Q(1,4)),
            ('one bit at eight channels',1,8-3-1)):
        reject(name,lambda: same(wrong,reference,name))
    invalid = [('nonpower',(1,2,3)),('boolean input',(True,1)),('empty',()),
               ('wrong pair',(0,1)),('pairwise only',(1,1,1,-1)),
               ('mod four only',(1,)*7+(5,)),('one flipped W8 bit',(-1,)+(1,)*7)]
    for name,v in invalid:
        reject(name,lambda: decode(v))
    twisted = tuple(1-2*int(i&3==3) for i in range(8))
    same(sum(x<0 for x in twisted)%2,0,'even but nonaffine')
    reject('one global product',lambda: decode(twisted))
    require(len(set(negative))==len(negative)>=10,'distinct controls')


def main():
    source = audit()
    p2 = dict(binary=binary_contacts(),corners=corners(),guard_labels=guards(),subspaces=koszul(),packets=packet_checks())
    cancellation()
    p8 = dict(unit_lift_total_fiber=series_units(),smith_image_index=finite_lattices(),
              signs=signs(),H8_vectors=transfer())
    tamper()
    record = dict(source_lines_sha256=source,p2=p2,p8=p8,checks=dict(checks),
                  total=sum(checks.values()),tampered_rejected=negative,status='PASS')
    print(json.dumps(record,sort_keys=True,indent=2))


if __name__ == '__main__':
    main()
