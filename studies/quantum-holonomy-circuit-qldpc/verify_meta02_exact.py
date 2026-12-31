"""Binary circuit certificates. All masks are little endian, times start at one."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import reduce
from hashlib import sha256
from itertools import combinations, permutations, product, chain
from operator import xor
from pathlib import Path
import json
import lzma
import sys

ROOT = Path(__file__).resolve().parent
DATA = ROOT / 'evidence'
mutations = set()


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def reject(name, reason, f, *args):
    check(name not in mutations, 'duplicate test')
    try:
        f(*args)
    except ValueError as exc:
        check(str(exc) == reason, 'wrong rejection ' + name + ' ' + str(exc))
        mutations.add(name)
        return
    raise ValueError('accepted ' + name)


def forbidden(_):
    raise ValueError('noninteger')


def load(name):
    return json.loads((DATA / (name + '.json')).read_bytes(),
                      parse_float=forbidden, parse_constant=forbidden)


def bits(x):
    while x:
        u = x & -x
        yield u.bit_length() - 1
        x -= u


def mask(it):
    return sum(1 << i for i in it)


def linear(matrix, v):
    return reduce(xor, (matrix[j] for j in bits(v)), 0)


def dotrows(rows, v):
    return mask(i for i, r in enumerate(rows) if (r & v).bit_count() & 1)


def basis(rows):
    """Reduced echelon with high pivots."""
    piv = {}
    for r in rows:
        v = normal(piv, r)
        if v:
            p = 1 << (v.bit_length() - 1)
            for k, a in piv.items():
                if a & p:
                    piv[k] ^= v
            piv[p] = v
    return piv


def normal(piv, v):
    for p, r in piv.items():
        if v & p:
            v ^= r
    return v


def kernel(rows, n):
    b = basis(rows)
    return [p | sum(i for i, v in b.items() if v & p)
            for p in (1 << j for j in range(n)) if p not in b]


def words(gen):
    check(len(gen) <= 12, 'enumeration budget')
    ans = [0]
    for u in gen:
        ans += [v ^ u for v in ans]
    return ans


def css(n, k, x, z):
    for row in x + z:
        check(row and row == sorted(set(row)) and
              all(type(q) is int and 0 <= q < n for q in row), 'support')
    xm, zm = [list(map(mask, a)) for a in (x, z)]
    check(all(not (r & s).bit_count() % 2 for r in xm for s in zm), 'CSS')
    bx, bz = basis(xm), basis(zm)
    check(n - len(bx) - len(bz) == k > 0, 'dimension')
    return bx, bz


def schedule(n, x, z, ticks):
    edges = {(i, q) for i, h in enumerate(x, n) for q in h}
    edges |= {(q, j) for j, h in enumerate(z, n + len(x)) for q in h}
    times = {}
    for t, layer in enumerate(ticks, 1):
        check(layer and len(set(chain.from_iterable(layer))) == 2 * len(layer), 'matching')
        for a, b in layer:
            check((a, b) not in times, 'duplicate')
            times[a, b] = t
    check(times.keys() == edges, 'incidence')
    # The binary coefficient of each ordered length-two path.
    incoming, outgoing = [[] for _ in range(n)], [[] for _ in range(n)]
    for a, b in edges:
        if b < n:
            incoming[b].append(a)
        else:
            outgoing[a].append(b)
    curvature = [0] * len(x)
    for q in range(n):
        for i, j in product(incoming[q], outgoing[q]):
            if times[i, q] < times[q, j]:
                curvature[i - n] ^= 1 << (j - n - len(x))
    check(not any(curvature), 'ordered parity')
    return times


def planes(n, rows, rotations):
    v = n + len(rows)
    unused = {(q, i) for i, row in enumerate(rows, n) for q in row}
    check(len(unused) > 2 * v - 4, 'one plane bound')
    summary = []
    for rot in rotations:
        check(len(rot) == v, 'rotation size')
        step = {}
        for i, nbr in enumerate(rot):
            for p, j in enumerate(nbr):
                check((min(i,j), max(i,j)) in unused and (j,i) not in step, 'dart')
                step[j,i] = (i,nbr[p-1])
        check(set(step) == set(step.values()), 'dart inverse')
        unused.difference_update(step)
        unseen = set(range(v))
        count = 0
        while unseen:
            todo = [unseen.pop()]
            for a in todo:
                for b in rot[a]:
                    if b in unseen:
                        unseen.remove(b)
                        todo.append(b)
            darts = {(a,b) for a in todo for b in rot[a]}
            e, f = len(darts)//2, int(not darts)
            while darts:
                d = start = next(iter(darts))
                while d in darts:
                    darts.remove(d)
                    d = step[d]
                check(d == start, 'open face')
                f += 1
            check(len(todo) + f == e + 2, 'genus')
            count += 1
        summary.append(count)
    check(not unused, 'missing edge')
    return summary


def channels(n, nx, nz, ticks, flag=None):
    """Reverse sweep. Each wire carries its final X or Z image at this cut."""
    v = n + nx + nz
    tx = [1 << q for q in range(v)]
    tz = tx.copy()
    for t in range(len(ticks)+1, -1, -1):
        outer = t in (0, len(ticks)+1)
        layer = [] if outer else sorted(ticks[t-1])
        locs = [(q,) for q in range(n,v)] if outer else list(map(tuple,layer))
        active = set(chain.from_iterable(locs))
        locs.extend((q,) for q in range(v) if q not in active)
        for loc in locs:
            if outer and loc[0] >= n:
                only = 2 if loc[0] < n + nx or loc[0] == flag else 1
            else:
                only = None
            yield t, loc, only, tx, tz
        for a,b in layer:
            tx[a] ^= tx[b]
            tz[b] ^= tz[a]


def events(c, bases):
    n, x, z, ticks = c['n'], c['hx'], c['hz'], c['ticks']
    nx, nz = len(x), len(z)
    sizes = [0,0,0]
    action, local = {}, defaultdict(list)
    labels = [{},{}]
    read = [defaultdict(set),defaultdict(set)]
    H = [list(map(mask,h)) for h in (z,x)]
    for t, loc, only, tx, tz in channels(n,nx,nz,ticks):
        sizes[0 if only else len(loc)] += 1
        local[t].append((loc,only))
        for j,tab in enumerate((tx,tz)):
            if only and only != 1 << j:
                continue
            for u in range(1, 1 << len(loc)):
                v = reduce(xor,(tab[loc[i]] for i in bits(u)))
                e = v & ((1<<n)-1)
                m = v >> (n + nx) if j == 0 else (v >> n) & ((1<<nx)-1)
                s = dotrows(H[j], e)
                r = normal(bases[j],e)
                check(labels[j].setdefault(s,r) == r, 'ambiguous projection')
                read[j][s].add(m)
                action[t,loc,j,u] = (e,m,s)
    for j in range(2):
        check(labels[j].pop(0) == 0 and all(m.bit_count() <= 1 for m in read[j][0]),
              'null projection')
    ordered = [(t,loc,only) for t in sorted(local) for loc,only in local[t]]
    return sizes, action, labels, read, ordered


def decode_word(raw):
    return sum(u << (64*i) for i,u in enumerate(raw))


def replay(shots, actions, order, bases, widths):
    # All supplied traces, including first observed failures and fallbacks.
    for a in shots:
        for j, sec in enumerate(a['sectors']):
            e = m = s = 0
            for loc, pauli in a['faults']:
                t, wires, only = order[loc]
                p = only or pauli
                u = mask(i for i in range(len(wires)) if p & (1 << (2*i+j)))
                if u:
                    d,b,h = actions[t,wires,j,u]
                    e ^= d
                    m ^= b
                    s ^= h
            check(normal(bases[j],e) == decode_word(sec['data']), 'trace data')
            check(m | ((m^s) << widths[j]) == decode_word(sec['det']), 'trace detectors')
            check(bool(normal(bases[j], e ^ decode_word(sec['correction']))) == sec['failure'],
                  'trace class')


def witness(faults, actions, j, b):
    used = set()
    e = m = s = 0
    for t,w,p in faults:
        loc = (t,tuple(w))
        check(loc not in used and len(p)==len(w) and set(p)<=set('IXYZ') and set(p)!={'I'}, 'fault')
        used.add(loc)
        for h,pauli in enumerate(('XY','ZY')):
            u = mask(i for i,v in enumerate(p) if v in pauli)
            if u:
                check((*loc,h,u) in actions, 'illegal fault')
                if h == j:
                    d,a,c = actions[*loc,h,u]
                    e ^= d
                    m ^= a
                    s ^= c
                else:
                    check(False, 'mixed witness')
    check(m == s == 0, 'detector')
    check(normal(b,e), 'trivial')


def logical(row, n, d, h, b):
    check(len(row) == d and sorted(set(row)) == row and
          all(type(q) is int and 0 <= q < n for q in row), 'logical support')
    v = mask(row)
    check(not dotrows(h,v) and normal(b,v), 'logical class')


def translation(c):
    n, p = c['n'], c['lift']
    v = n + len(c['hx']) + len(c['hz'])
    minor = 6 if p == 72 else 2 if n == 160 else p
    def perm(i,g):
        j = ((i//minor + g//minor) % (p//minor)) * minor + (i+g) % minor
        return i//p*p+j
    moves = []
    for g in range(p):
        a = [perm(i,g) for i in range(v)]
        check(set(a)==set(range(v)) and all(len(h)%p==0 for h in (c['hx'], c['hz']))
              and n%p==0, 'translation')
        for layer in c['ticks']:
            check({(a[i],a[j]) for i,j in layer}==set(map(tuple,layer)), 'symmetry')
        moves.append(a)
    return moves


def timed(chosen, opts, slack):
    check(slack in (0,1), 'gap')
    l, r = {0}, {0}
    for group in sorted((opts[c] for c in chosen), key=len, reverse=True):
        if len(l) > len(r):
            l,r = r,l
        l = {x ^ y for x in l for y in group}
    check(l.isdisjoint(r), 'short failure')
    if slack:
        check(all((x^y).bit_count() > 1 for x in l for y in r), 'readout repair')


def exclude(labels, moves, cap, minimum, opts=None):
    """Translation orbits, branching at an unsatisfied equation, exact pair tails."""
    cols, roots, done = [], [], set()
    for v in sorted(labels, key=lambda i:(i.bit_count(),i)):
        if v in done:
            continue
        orbit = {mask(a[i] for i in bits(v)) for a in moves}
        check(done.isdisjoint(orbit) and orbit <= labels.keys(), 'orbit')
        roots.append(len(cols))
        cols.extend(sorted(orbit))
        done.update(orbit)
    check(len(cols) == len(labels), 'orbit coverage')
    N = len(cols)
    tests = [0] * max(cols).bit_length()
    tails = defaultdict(list)
    val = [labels[c] for c in cols]
    for i,c in enumerate(cols):
        bit = 1 << i
        for r in bits(c):
            tests[r] |= bit
        tails[c].append((bit,val[i]))
        for j in range(i):
            tails[c ^ cols[j]].append((bit | (1<<j), val[i]^val[j]))
    # Each possible nonzero syndrome of 1..3 columns sets a bit.
    # Packing eight candidate words per byte keeps this filter small.
    filt = cap >= 10 or (cap >= 7 and N >= 240)
    proj = [0]*N
    if filt:
        rows = [int.from_bytes(sha256(str(i+97).encode()).digest()[:4],'big') & ((1<<29)-1)
                for i in range(len(tests))]
        proj = [linear(rows,c) for c in cols]
        table = bytearray(1<<26)
        bit8 = [1<<i for i in range(8)]
        for i,x in enumerate(proj):
            table[x>>3] |= bit8[x&7]
            for j in range(i):
                y = x ^ proj[j]
                table[y>>3] |= bit8[y&7]
                for z in proj[:j]:
                    w = y ^ z
                    table[w>>3] |= bit8[w&7]
    witnesses = Counter()

    def hit(sel):
        h = sel.bit_count()
        check(opts is not None and h >= minimum, 'short projection')
        timed([cols[i] for i in bits(sel)],opts,cap-h)
        witnesses[h] += 1

    def visit(syn, label, allowed, sel, budget, h):
        if not syn:
            if label:
                hit(sel)
            return
        if budget <= 2:
            for subset,v in tails.get(syn,()):
                if subset & allowed == subset and v != label and subset.bit_count() <= budget:
                    hit(sel | subset)
            return
        pending = syn
        best = N+1
        union = lower = 0
        while pending:
            i = pending.bit_length()-1
            pending ^= 1<<i
            avail = tests[i] & allowed
            if not avail:
                return
            size = avail.bit_count()
            if size < best:
                best, branch = size, avail
            if not union & avail:
                union |= avail
                lower += 1
                if lower > budget:
                    return
        while branch:
            j = branch.bit_length()-1
            u = 1<<j
            branch -= u
            allowed -= u
            hv = h ^ proj[j]
            if budget != 4 or not filt or table[hv>>3] & bit8[hv&7]:
                visit(syn^cols[j], label^val[j], allowed, sel|u, budget-1, hv)
    for i in roots:
        visit(cols[i],val[i],(1<<N)-(2<<i),1<<i,cap-1,proj[i])
    check(min(witnesses,default=cap+1)==minimum, 'projected distance')
    return sorted(witnesses.items())


def minima(c,b,labels,opts,verbose=False):
    moves = translation(c)
    for j,ch in enumerate('XZ'):
        h = list(map(mask,c['hx' if j else 'hz']))
        data = {}
        for i in range(c['n']):
            v = dotrows(h,1<<i)
            r = normal(b[j],1<<i)
            check(data.setdefault(v,r)==r and (v or not r), 'data collision')
        data.pop(0,None)
        exclude(data,moves,c['d']-1,c['d'])
        cert = c['distance'][ch]
        d = len(cert['faults'])
        check(0 <= d-cert['projected_min'] <= 2, 'gap')
        t = exclude(labels[j],moves,d-1,cert['projected_min'],opts[j])
        if verbose:
            print(c['n'],c['k'],ch,t,flush=True)


def cayley(n, support, sign=1):
    return [mask((i+sign*s)%n for s in support) for i in range(n)]


def spectral(n, support):
    """Positive leading principal minors certify strict interior via Bareiss."""
    h = cayley(n,support)
    a = [[4*(len(support)-1)*(i==j)+1-(u&v).bit_count()
          for j,v in enumerate(h)] for i,u in enumerate(h)]
    prev = 1
    for k in range(n):
        pivot = a[k][k]
        if pivot <= 0:
            return k+1,pivot
        for i in range(k+1,n):
            for j in range(k+1,n):
                q,r = divmod(a[i][j]*pivot-a[i][k]*a[k][j],prev)
                check(not r, 'inexact minor')
                a[i][j] = q
        prev = pivot
    return n,prev


def rot_prisms(factors):
    # Single matching is the rung. The others trace the two rims.
    rung, u, *other = factors
    v = len(rung)
    if not other:
        return [[rung[i],u[i]] for i in range(v)]
    w, = other
    rot = [None]*v
    for i in range(v):
        if rot[i]:
            continue
        a,b = i,u[i]
        while not rot[b]:
            p = rung[b]
            c = w[b] if u[b] == a else u[b]
            check(not rot[p] and {u[p],w[p]}=={rung[a],rung[c]}, 'prism')
            rot[b] = [a,p,c]
            rot[p] = [rung[c],b,rung[a]]
            a,b = b,c
        check(a==i and b==u[i], 'rim closure')
    return rot


def build(m,n,sa,sb):
    h = m*n
    D = 7 if len(sa)==3 else 2+len(sb)
    ta,tb = ([1,4,7],[2,3,6]) if len(sa)==3 else ([1,D],list(range(2,D)))
    ticks = [[] for _ in range(D)]
    x,z = [[] for _ in range(h)], [[] for _ in range(h)]
    factors = [[-1]*(4*h) for _ in sa+sb]
    def put(f, u, v, t):
        check(factors[f][u]==factors[f][v]==-1, 'factor')
        factors[f][u],factors[f][v] = v,u
        ticks[t-1].append([u,v])
    for k in range(h):
        i,j = divmod(k,n)
        for f,(s,t) in enumerate(zip(sa,ta)):
            a,b = (i+s)%m*n+j,h+(i-s)%m*n+j
            x[k].append(a)
            z[k].append(b)
            put(f,2*h+k,a,t)
            put(f,b,3*h+k,D+1-t)
        for f,(s,t) in enumerate(zip(sb,tb),len(sa)):
            a,b = h+i*n+(j+s)%n,i*n+(j-s)%n
            x[k].append(a)
            z[k].append(b)
            put(f,2*h+k,a,t)
            put(f,b,3*h+k,D+1-t)
    parts = [[3,0,1],[2,4,5]] if len(sa)==3 else [[0,2,3],[1,*range(4,len(factors))]]
    rotations = [rot_prisms([factors[a] for a in part]) for part in parts]
    return list(map(sorted,x)),list(map(sorted,z)),ticks,rotations


def rank(seq):
    piv = {}
    for v in seq:
        while v:
            i = v.bit_length()
            if i not in piv:
                piv[i] = v
                break
            v ^= piv[i]
    return len(piv)


def product_proof(m,n,sa,sb,expected):
    x,z,ticks,rots = build(m,n,sa,sb)
    h = m*n
    k,d,D = expected
    check(len(ticks)==D and len(x[0])==len(sa)+len(sb), 'layers')
    b = css(2*h,k,x,z)
    schedule(2*h,x,z,ticks)
    components = planes(2*h,x+z,rots)
    # Project first half along the m-axis and second along the n-axis.
    # For Z, exchange halves and invert both shift sets.
    for j,sign in enumerate((1,-1)):
        ka = kernel(cayley(m,sa,sign),m)
        kb = kernel(cayley(n,sb,sign),n)
        wa = words(kernel(cayley(m,sa,-sign),m))[1:]
        wb = words(kernel(cayley(n,sb,-sign),n))[1:]
        da,db = (min(v.bit_count() for v in w) for w in (wa,wb))
        check(k == 2*len(ka)*len(kb) and min(da,db)==d, 'classical parameters')
        checks = list(map(mask,x if j else z))
        first,second = h*j,h*(1-j)
        projections = [[mask(first+i*n+r for i in bits(a)) for r in range(n)] for a in ka]
        projections += [[mask(second+i*n+r for r in bits(a)) for i in range(m)] for a in kb]
        P = list(chain.from_iterable(projections))
        check(all(not dotrows(P,v) for v in b[j].values()), 'projection on checks')
        check(rank(checks+P)==2*h-len(b[j]), 'separation')
        C = [cayley(n,sb,-sign)]*len(ka) + [cayley(m,sa,-sign)]*len(kb)
        # All factor parity equations are consequences of the closing syndrome.
        for f,rows in zip(projections,C):
            check(all(not normal(b[1-j],linear(f,r)) for r in rows), 'factor parity')
        if da<=db:
            y = next(bits(kb[0]))
            e = mask(second+i*n+y for i in bits(min(wa,key=int.bit_count)))
        else:
            i = next(bits(ka[0]))
            e = min(wb,key=int.bit_count) << (first+i*n)
        check(e.bit_count()==d and not dotrows(checks,e) and normal(b[j],e), 'upper')
        # For each projection, the projections of all sites of any own row
        # together occupy at most one output coordinate. This covers every cut.
        for f in projections:
            seen = {}
            for i,v in enumerate(f):
                for q in bits(v):
                    check(q not in seen, 'projection column')
                    seen[q]=i
            for row in (z if j else x):
                check(len({seen[q] for q in row if q in seen})<=1, 'hook compression')
    # Independent propagation through every gate, including joint faults.
    seen = [set(),set()]
    for t,loc,only,tx,tz in channels(2*h,h,h,ticks):
        for j,tab in enumerate((tx,tz)):
            if only and only!=1<<j:
                continue
            for u in range(1,1<<len(loc)):
                e = reduce(xor,(tab[loc[i]] for i in bits(u))) & ((1<<(2*h))-1)
                if e in seen[j]:
                    continue
                seen[j].add(e)
                a = e >> (h*j) & ((1<<h)-1)
                r = e >> (h*(1-j)) & ((1<<h)-1)
                check(len({q%n for q in bits(a)})<=1 and len({q//n for q in bits(r)})<=1,
                      'single-fault fibre')
    print('product',2*h,k,d,D,'components',components,'images',*map(len,seen),
          'B distance',db,'minor',*spectral(n,sb))


def products():
    for m,n,s,k,d in [(12,28,[0,1,2,11],12,12),(14,30,[0,1,2,7],12,14),
                      (13,42,[0,1,3,8],16,13),(13,63,[0,1,8],16,13)]:
        product_proof(m,n,[0,1],s,(k,d,len(s)+2))
    product_proof(21,21,[0,1,3],[0,1,3],(18,12,7))
    check(spectral(30,[0,1,2,7]) == (30,49626836076371308168347648), 'spectrum')
    check(spectral(28,[0,1,2,11])[1] < 0, 'nonexpander witness')
    reject('altered factor','dimension',product_proof,12,28,[0,1],[0,1,2,10],(12,12,6))
    reject('inflated distance','classical parameters',product_proof,12,28,[0,1],[0,1,2,11],(12,13,6))


def schedule_formula(c, width, proofs=None):
    """Generate the clauses in canonical signed lexicographic order."""
    x,z,n = c['hx'],c['hz'],c['n']
    rows = x+z
    N = len(x)
    sets = list(map(set,rows))
    ticks = range(width)
    incidence = [set() for _ in range(n)]
    slots = {}
    cnf = set()

    def put(*lits):
        cnf.add(tuple(sorted(lits)))

    def distinct(line,force):
        line = list(line)
        if force:
            put(*line)
        for a,b in combinations(line,2):
            put(-a,-b)

    for i,row in enumerate(rows):
        check(len(row)<=width and (proofs is None or len(row)==width), 'saturated row')
        for q in row:
            incidence[q].add(i)
            l = width*len(slots)+1
            slots[i,q] = tuple(range(l,l+width))
            distinct(slots[i,q],True)
        for t in ticks:
            distinct((slots[i,q][t] for q in row),len(row)==width)
    count = len(slots)*width
    prec = {}
    def tie(i,j,q,lit):
        for a,b,v in ((i,j,lit),(j,i,-lit)):
            for t,u in enumerate(slots[a,q]):
                put(-u,v,*slots[b,q][:t])
                put(-u,-v,*slots[b,q][t+1:])

    for q,adj in enumerate(incidence):
        for t in ticks:
            distinct((slots[i,q][t] for i in adj),proofs is None and len(adj)==width)
        if proofs is not None:
            for i,j in combinations(sorted(adj),2):
                count += 1
                prec[i,j,q],prec[j,i,q] = count,-count
                tie(i,j,q,count)
    for i,j in product(range(N), range(N,len(rows))):
        common = sets[i]&sets[j]
        check(len(common) in (0,2), 'pair geometry')
        if not common:
            continue
        if proofs is None:
            count += 1
            for q in common:
                tie(i,j,q,count)
        else:
            u,v = (prec[i,j,q] for q in common)
            put(u,-v)
            put(v,-u)
    if proofs is None:
        put(*next(iter(slots.values()))[:width//2])
        return count, sorted(cnf)

    # For every boundary gadget all partner choices must use one logical.
    cover = [defaultdict(list),defaultdict(list)]
    for side,own in enumerate((x,z)):
        b = basis(map(mask,own))
        H = list(map(mask,(z,x)[side]))
        check(len(proofs[side])==len(set(map(tuple,proofs[side])))==
              (1144 if width==5 else 560), 'support count')
        for f in proofs[side]:
            logical(f,n,c['d'],H,b)
            fset = frozenset(f)
            for p in combinations(f,2):
                cover[side][p].append(fset)

    def key(a,b):
        return (min(a,b),max(a,b))

    for i,row in enumerate(rows):
        s = int(i>=N)
        adj = [{j for j in js if int(j>=N)!=s} for js in incidence]
        for a,b in permutations(row,2):
            fs = cover[s].get(key(a,b))
            if not fs:
                continue
            for t,u,sign in ((0,1,1),(-1,-2,-1)):
                head = (-slots[i,a][t],-slots[i,b][u])
                put(*head,*(slots[j,b][t] for j in adj[b]))
                for j in adj[b]:
                    block = (*head,-slots[j,b][t])
                    for q in sets[j]-{a,b}:
                        with_q = [f for f in fs if q in f]
                        if not with_q:
                            continue
                        extra = sorted(adj[q]-{j})
                        put(*block,*(sign*prec[k,j,q] for k in extra))
                        both = (*block,-slots[j,q][u])
                        put(*both,*(slots[k,q][t] for k in extra))
                        if key(b,q) in cover[1-s]:
                            put(*both)
                        if width!=5:
                            continue
                        for pick in range(1,1<<len(extra)):
                            subset = [extra[r] for r in bits(pick)]
                            visited = set(subset)|{j}
                            earlier = [sign*prec[k,r,q] for k in adj[q]-visited for r in visited]
                            for f in with_q:
                                pool = f-{a,b,q}
                                for ws in product(*(pool&sets[r] for r in subset)):
                                    if len(set(ws))==len(ws):
                                        put(*block,*earlier,*(sign*prec[k,r,w]
                                            for r,w in zip(subset,ws) for k in adj[w]-{r}))
    return count, sorted(cnf)


def rup(base,variables,lines):
    db = dict(enumerate(base,1))
    last = len(db)
    ended = False
    for line in lines:
        nums = list(map(int,line.split()))
        split = nums.index(0)
        i = nums[0]
        claim = tuple(nums[1:split])
        check(not ended and i>last and nums[-1]==0 and
              all(1<=abs(v)<=variables for v in claim), 'lemma')
        false = set(claim)
        conflict = False
        for hint in nums[split+1:-1]:
            check(not conflict and hint in db, 'hint')
            new = [x for x in db[hint] if x not in false]
            if not new:
                conflict = True
            else:
                check(len(new)==1 and -new[0] not in false, 'unit')
                false.add(-new[0])
        check(conflict, 'no conflict')
        db[i] = claim
        last,ended = i,not claim
    check(ended, 'no contradiction')
    return len(db)-len(base)


def resolution(base,lines):
    def pack(cl):
        return mask(i for i in cl if i>0),mask(-i for i in cl if i<0)
    db = [(0,0)] + [pack(x) for x in base]
    steps = 0
    for row in lines:
        parents = list(map(int,row.split(b',')))
        check(min(parents)>0 and max(parents)<len(db), 'parent')
        a,b = db[parents[0]]
        for p in parents[1:]:
            u,v = db[p]
            cut = (a&v)|(b&u)
            check(cut.bit_count()==1, 'pivot')
            a,b = (a|u)^cut,(b|v)^cut
        steps += len(parents)-1
        db.append((a,b))
    check(len(db)>len(base)+1 and db[-1]==(0,0), 'empty resolvent')
    return len(db)-len(base)-1,steps


def obstructions():
    for w,case,file,want in [(5,'132-2-14','logicals132',(4620,183920,784)),
                             (6,'144-18-10','logicals',(6288,184624,15992))]:
        c,logs = load(case),load(file)
        n,db = schedule_formula(c,w,logs)
        with lzma.open(DATA / ('depth%d.lrat.xz'%w)) as fp:
            result = n,len(db),rup(db,n,fp)
        check(result==want, 'refutation')
        print('boundary',case,*result)
        reject(case+' proof removed','no contradiction',rup,db,n,[])
        bad = logs[0][0].copy()
        bad[0]=bad[1]
        reject(case+' support','logical support',logical,bad,c['n'],c['d'],[],{})
        del db
    n,db = schedule_formula(load('113-10-9'),6)
    check((n,len(db))==(3946,45219), 'depth formula')
    with lzma.open(DATA/'depth113.xz') as fp:
        result = resolution(db,fp)
    check(result==(332714,20316774), 'depth proof')
    print('depth 113',n,len(db),*result)
    reject('invalid resolution','pivot',resolution,[(1,),(2,)],[b'1,2'])
    reject('self reference','parent',resolution,[(1,)],[b'2'])
    reject('invalid unit','unit',rup,[(1,2)],2,[b'2 0 1 0'])
    reject('false conflict','no conflict',rup,[(1,)],1,[b'2 0 1 0'])


def rectangle(c,b):
    """All same-type subsets with >=2 inputs and >=2 consumers."""
    score = []
    for rows,span in zip((c['hx'],c['hz']),b):
        common = set()
        for a,d in combinations(map(set,rows),2):
            for r in range(2,len(a&d)+1):
                common.update(combinations(sorted(a&d),r))
        cheap = {0}|{normal(span,1<<i) for i in range(c['n'])}
        census = Counter()
        for s in sorted(common):
            t = sum(set(s)<=set(row) for row in rows)
            costly = normal(span,mask(s)) not in cheap
            census[len(s),t,int(costly)] += 1
        score.append(sorted(census.items()))
    return score


def tree(r=4,t=4,u=2,protected=True):
    n = r+u*t
    f = n+t
    children = list(range(n+1,n+t))
    gates = [[(f,n)]] if protected else []
    gates += [[(i,n)] for i in range(r)]
    gates += [[(n,j)] for j in children]
    gates += [[(r+i*u+k,n+i) for i in range(t)] for k in range(u)]
    if protected:
        gates += [[(f,j)] for j in range(n,n+t)]
    return n,t,r,u,gates,protected


def tree_check(n,t,r,u,gates,protected):
    f = n+t
    v = f+int(protected)
    rows = [(1<<r)-1 | (((1<<u)-1) << (r+i*u)) for i in range(t)]
    forms = [1<<i if i<n or i==f else 0 for i in range(v)]
    for layer in gates:
        check(len(set(chain.from_iterable(layer)))==2*len(layer),'copy matching')
        for a,b in layer:
            forms[b] ^= forms[a]
    check(forms[:n]==[1<<i for i in range(n)] and forms[n:f]==rows and
          (not protected or forms[f]==1<<f), 'dirty flag')
    stab = basis(rows)
    cheap = {0}|{normal(stab,1<<i) for i in range(n)}
    check(normal(stab,(1<<r)-1) not in cheap, 'cheap core')
    count = caught = large = 0
    for _,loc,only,tx,tz in channels(n,0,t+int(protected),gates,f):
        for p in ([only] if only else range(1,1<<(2*len(loc)))):
            count += 1
            ex,ez = (reduce(xor,(tab[q] for i,q in enumerate(loc) if (p>>(2*i+j))&1),0)
                     for j,tab in enumerate((tx,tz)))
            if ez >> f:
                caught += 1
                continue
            x,z = ex & ((1<<n)-1),ez & ((1<<n)-1)
            if (x|z).bit_count()>1:
                check(not x and not normal(stab,z), 'hidden hook')
                large += 1
    e = sum(map(len,gates))
    check(e==r+2*t+u*t and e<t*(r+u), 'CNOT saving')
    return e,len(gates),v*(len(gates)+2)-e,count,caught,large


def cse():
    print('copy tree gates depth locations events flagged benign-large',*tree_check(*tree()))
    reject('unprotected tree','hidden hook',tree_check,*tree(protected=False))
    n,t,r,u,g,p = tree()
    reject('missing flag reset','dirty flag',tree_check,n,t,r,u,g[:-1],p)
    reject('missing copy','dirty flag',tree_check,n,t,r,u,g[:r+1]+g[r+2:],p)
    reject('flag collision','copy matching',tree_check,n,t,r,u,g[:-2]+[g[-1]+g[-2]],p)
    reject('trivial reduced core','cheap core',tree_check,*tree(u=1))


def rational_rate(f,k):
    scale = 10**17
    lo,hi = 0,scale
    while hi-lo>1:
        mid = (lo+hi)//2
        if (scale-mid)**k*f.denominator > (f.denominator-f.numerator)*scale**k:
            lo = mid
        else:
            hi = mid
    return Q(lo,scale),Q(hi,scale)


def compare_rates(fail):
    a,b = fail['144-12-12'],fail['132-2-14']
    check(a==106 and b==1,'block counts')
    x,y = rational_rate(Q(a,131072),12),rational_rate(Q(b,131072),2)
    check(Q(1767,100)<x[0]/y[1] and x[1]/y[0]<Q(1768,100),'equivalent rate')
    print('block ratio',Q(a,b),'equivalent ratio bracket',x[0]/y[1],x[1]/y[0])


def full_case(name,c,thorough=True):
    x,z,n,k,d,ticks = (c[i] for i in ('hx','hz','n','k','d','ticks'))
    check(name=='%d-%d-%d'%(n,k,d),'parameters')
    b = css(n,k,x,z)
    edges = schedule(n,x,z,ticks)
    degree = max(Counter(chain.from_iterable(edges)).values())
    check(len(ticks)==degree+int(name in ('113-10-9','144-12-12')),'depth')
    rot = c['rotations']
    parts = planes(n,x+z,rot)
    sizes,act,lab,opts,order = events(c,b)
    check(sum(sizes)==(n+len(x)+len(z))*(len(ticks)+2)-len(edges),'locations')
    for j,ch in enumerate('XZ'):
        rec = c['distance'][ch]
        logical(rec['logical'],n,d,list(map(mask,(z,x)[j])),b[j])
        witness(rec['faults'],act,j,b[j])
        forged = [[len(ticks)+1,[q],ch] for q in (x,z)[j][0]]
        for fault,reason in [(forged,'trivial'),(forged[:1],'detector'),(forged[:1]*2,'fault')]:
            reject(name+ch+reason,reason,witness,fault,act,j,b[j])
    reject(name+' rank','dimension',css,n,k+1,x,z)
    reject(name+' site','support',css,n,k,[x[0]+[n]]+x[1:],z)
    add = next(q for row in z for q in row if q not in x[0])
    reject(name+' orthogonality','CSS',css,n,k,[sorted(x[0]+[add])]+x[1:],z)
    reject(name+' missing tick','incidence',schedule,n,x,z,ticks[1:])
    reject(name+' collision','matching',schedule,n,x,z,[ticks[0]+ticks[0][:1]]+ticks[1:])
    for i,j in combinations(range(len(ticks)),2):
        y = ticks.copy()
        y[i],y[j]=y[j],y[i]
        try:
            schedule(n,x,z,y)
        except ValueError:
            reject(name+' curvature','ordered parity',schedule,n,x,z,y)
            break
    else:
        raise ValueError('missing odd order')
    reject(name+' partial plane','missing edge',planes,n,x+z,rot[:1])
    for a in rot:
        for i,l in enumerate(a):
            if len(l)<3:
                continue
            l[0],l[1]=l[1],l[0]
            try:
                planes(n,x+z,rot)
            except ValueError:
                reject(name+' genus','genus',planes,n,x+z,rot)
                l[0],l[1]=l[1],l[0]
                break
            l[0],l[1]=l[1],l[0]
        else:
            continue
        break
    else:
        raise ValueError('missing rotation mutation')
    census = rectangle(c,b)
    if n not in (63,79):
        check(not any(census), 'unexpected common core')
    else:
        check(all(hard and (r-2)*(t-1)<=2 for part in census for (r,t,hard),_ in part),
              'profitable core')
    if any(census):
        print('rectangles',name,census)
    if c['samples']:
        check([a['u'] for a in c['samples']]==[1,2,3,5], 'grid')
        for a in c['samples']:
            check(a['shots']==131072 and a['sites']==sizes and
                  a['fail']==a['x']+a['z']-a['both'], 'counts')
            replay(a['audit'],act,order,b,[len(z),len(x)])
        print('samples',name,sizes,[a['fail'] for a in c['samples']],
              'fallback',a['osd'],'X Z both',a['x'],a['z'],a['both'])
    if thorough:
        minima(c,b,lab,opts)
    print('memory',name,degree,len(ticks),len(parts),len(edges),
          *[c['distance'][s]['projected_min'] for s in 'XZ'],
          *[len(c['distance'][s]['faults']) for s in 'XZ'])
    return (n+len(x)+len(z),k,len(ticks)+2)


def listing(file, digest, original):
    raw = file.read_bytes()
    check(sha256(raw).hexdigest()==digest, 'listing hash')
    clock = {}
    count = Counter()
    active = False
    for line in raw.splitlines():
        fields = line.partition(b'#')[0].split()
        if not fields:
            continue
        gate,*w = fields
        if gate==b'.v':
            clock = dict.fromkeys(w,0)
        if gate==b'BEGIN':
            active=True
            continue
        if gate==b'END':
            break
        if not active:
            continue
        check(1<=len(w)<=3 and len(set(w))==len(w) and all(q in clock for q in w), 'operands')
        if len(w)==3:
            check(original and gate in (b'tof',b'Z',b'Zd'), 'primitive')
            count['cubic']+=1
            count['swapbasis']+=2*(gate==b'tof')
        else:
            count['t']+=int(gate in (b'T',b'T*'))
            count['c']+=int(gate in (b'CNOT',b'tof') and len(w)==2)
            count['h']+=int(gate==b'H')
        count['g']+=1
        val=max(clock[q] for q in w)+int(gate in (b'T',b'T*'))
        for q in w:
            clock[q]=val
    else:
        raise ValueError('no end')
    return [len(clock),count['t']+7*count['cubic'],max(clock.values()),count['c'],count['h'],
            count['g']+16*count['cubic']+count['swapbasis']]


def audit_listings(path,source):
    out = {}
    for name,(row,h0,h1) in source.items():
        left = listing(path/'reference'/'qc'/(name+'.qc'),h0,True)
        right = listing(path/'circuits'/(name+'.qc'),h1,False)
        check(left[0]==right[0] and row==left[:2]+right[1:5],'resource recount '+name)
        out[name] = [left[-1],right[-1]]
    return out


def costs(mem,source,gates):
    check(len(source)==43 and source.keys()==gates.keys(), 'operator count')
    fields = ['operator','width','raw_T','T','T_depth','CX','H','raw_steps','steps','memory',
              'blocks','qubits','ticks_per_step','qubit_ratio','serial_T_volume',
              'serial_T_ratio','pooled_T_ratio','serial_all_volume','serial_all_ratio',
              'parallel_T_volume']
    lines = [','.join(fields)]
    for name, (row,_,_) in sorted(source.items()):
        l,t0,t,td,cx,h = row
        g0,g = gates[name]
        check(g>=cx+t+h and t>=td and t0>0 and g0>=t0, 'gate accounting')
        base = 288*((l+11)//12)
        for case in ('144-12-12','132-2-14','144-18-10','160-32-10'):
            V,k,ticks = mem[case]
            blocks = (l+k-1)//k
            q = V*blocks
            scale = q*ticks
            data = [name,*row,g0,g,case,blocks,q,ticks,Q(q,base),scale*t,
                    Q(scale*t,base*9*t0),Q(V*ticks*t,24*k*9*t0),
                    scale*g,Q(scale*g,base*9*g0),scale*td]
            lines.append(','.join(map(str,data)))
    return ('\n'.join(lines)+'\n').encode()


def records(thorough):
    mem,fail = {},{}
    for f in sorted(DATA.glob('[0-9]*.json')):
        c = load(f.stem)
        mem[f.stem] = full_case(f.stem,c,thorough)
        if c['samples']:
            fail[f.stem] = c['samples'][-1]['fail']
    check(len(mem)==16 and len(fail)==5,'inventory')
    compare_rates(fail)
    reject('wrong rate','block counts',compare_rates,dict.fromkeys(fail,1))
    return mem


def main():
    products()
    cse()
    obstructions()
    mem = records(True)
    s,g = load('synthesis'),load('steps')
    table = costs(mem,s,g)
    check(table==(ROOT/'costs.csv').read_bytes(), 'cost table')
    if len(sys.argv)>1:
        check(len(sys.argv)==3 and sys.argv[1]=='--audit-listings','arguments')
        check(audit_listings(Path(sys.argv[2]),s)==g,'gate totals')
    reject('unpriced gate','gate accounting',costs,mem,s,dict(g,adder_8=[1,1]))
    reject('false parity','short failure',timed,[1,2],{1:{1},2:{1}},0)
    reject('spare flip','readout repair',timed,[1],{1:{4}},1)
    reject('gap too big','gap',timed,[1],{1:{1}},2)
    reject('fractional literal','noninteger',forbidden,'1e-3')
    reject('faked separation','short projection',exclude,{1:1,2:2,3:4},[[0,1]],3,4)
    reject('lost projection','projected distance',exclude,{1:1,2:2},[[0,1]],2,2)
    reject('duplicate sampling','operator count',costs,mem,{},g)
    check(len(mutations)>=240, 'test count')
    print('PASS 32 sector minima, 5 products, 172 cost rows, rejected',len(mutations))


if __name__ == '__main__':
    main()
