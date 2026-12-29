"""Offline, exact, independent replay of the circuit and range certificates."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
P = {'G': 2**64-2**32+1, 'B': 2**31-2**27+1, 'K': 2**31-2**24+1,
     'M': 2**31-1, 'KEM': 3329, 'DSA': 2**23-2**13+1}
B = [[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]]
H = [[5, 7, 1, 3], [4, 6, 1, 1], [1, 3, 5, 7], [1, 1, 4, 6]]


class Rejected(ValueError):
    pass


def need(condition, detail):
    if not condition:
        raise Rejected(detail)


def disallow(x):
    raise Rejected(str(x))


def unique(items):
    need(len(dict(items)) == len(items), 'duplicate key')
    return dict(items)


def read(name):
    data = json.loads((ROOT.joinpath(name)).read_bytes(), parse_float=disallow,
                      parse_constant=disallow, object_pairs_hook=unique)
    def walk(x):
        if type(x) in (str, int):
            return
        need(type(x) in (dict, list), 'invalid JSON type')
        for item in x.values() if type(x) is dict else x:
            walk(item)
    walk(data)
    return data


def cen(x, p):
    return (x+p//2) % p - p//2


def pin(d):
    need(set(d) == {'Plonky3', 'HorizenLabs', 'zetas'}, 'parameter sections')
    for name, digest in [
        ('Plonky3', 'b1fce1125490f63bdf7c781d8c0721a7c5c1825aa0ac1806631bc7f55e479316'),
        ('HorizenLabs', 'c23f4d56308a6cea9cb7cd11e444f1634ad4373637c8e0bac24a4dfff7a4daf6'),
        ('zetas', '9068a8dc069ec10a8b57a4c718bc2382e23eea77e54d79abb85a4143e10b5e61')]:
        need(sha256(json.dumps(d[name], sort_keys=True).encode()).hexdigest() == digest,
             'source literal ' + name)


def primes(v):
    need(v == P, 'field moduli')


def reducer_values(v):
    rows = []
    for q, root, bits, w, shift in [(3329, 17, 7, 16, 26), (8380417, 1753, 8, 32, 23)]:
        r = 1 << w
        rows.append([q, root, bits, r, cen(pow(q, -1, r), r),
                     pow(1 << bits, -1, q)*r*r % q, ((1 << shift)+q//2)//q, shift])
    need(rows == v, 'reducer parameters')


def det(m):
    n = len(m)
    s = 0
    for a in permutations(range(n)):
        y = (-1)**sum(j < i for k, i in enumerate(a) for j in a[k+1:])
        for i, j in enumerate(a):
            y *= m[i][j]
        s += y
    return s


def minors(m):
    count = 0
    for k in range(1, 5):
        for rs in combinations(range(4), k):
            for cs in combinations(range(4), k):
                y = det([[m[i][j] for j in cs] for i in rs])
                need(all(y % p for p in P.values()), 'minor')
                count += 1
    need(count == 69, 'minor census')


def reference(kind):
    # The two exact source DAGs. A wire carries its row and its depth.
    a, b, c, d = [([int(i == j) for j in range(4)], 0) for i in range(4)]
    log = []
    def join(x, y):
        log.append(1)
        return [s+t for s, t in zip(x[0], y[0])], 1+max(x[1], y[1])
    def dbl(x):
        return join(x, x)
    u, v = join(a,b), join(c,d)
    if kind == 'B':
        t = join(u,v)
        h, k = join(t,b), join(t,d)
        out = join(h,u), join(h,dbl(c)), join(k,v), join(k,dbl(a))
    else:
        r, s = join(dbl(b),v), join(dbl(d),u)
        y3, y1 = join(dbl(dbl(v)),s), join(dbl(dbl(u)),r)
        out = join(s,y1), y1, join(r,y3), y3
    need([x for x,_ in out] == (B if kind == 'B' else H), 'baseline')
    return len(log), max(d for _, d in out)


def layer_minimum():
    # Independent enumeration over the complete 10-bit mask of level-one forms.
    basis = [tuple(int(i == j) for j in range(4)) for i in range(4)]
    plus = lambda a,b: tuple(x+y for x,y in zip(a,b))
    pairs = sorted({plus(x,y) for x in basis for y in basis})
    best, plans = 99, 0
    for mask in range(1 << len(pairs)):
        if mask.bit_count() > 4:
            continue
        w = [p for j,p in enumerate(pairs) if mask >> j & 1]
        l = {plus(x,y) for x in w for y in basis}
        r = {plus(x,y) for x in w for y in w}
        choices = [[] for _ in B]
        for a,b in product(l,r):
            s = list(plus(a,b))
            if s in B:
                choices[B.index(s)].append((a,b))
        for config in product(*choices):
            plans += 1
            best = min(best, 4+len(w)+len({x for pair in config for x in pair}))
    need(best == 13 and plans == 760, 'minimum at depth three')
    print('B depth 3 enumeration', plans, 'plans, minimum', best)


def wire(g, k, op, i, j, factors):
    need(type(i) is int and 0 <= i < k, 'left reference')
    if op in ('+', '-'):
        need(type(j) is int and 0 <= j < k, 'right reference')
        return [(i,1), (j,1 if op == '+' else -1)]
    if op == 'shift':
        need(type(j) is int and 0 < j <= 64 and not factors, 'shift')
        return [(i, 1 << j)]
    need(op == 'mul' and j in factors, 'multiplier')
    return [(i, factors[j])]


def replay(g, target, factors=None, moduli=(), test=False):
    need(set(g) == {'gates','n','depth','outputs'}, 'circuit keys')
    n = g['n']
    need(n == len(target[0]) and len(target) == len(g['outputs']), 'dimension')
    vals = [[int(i == j) for j in range(n)] for i in range(n)]
    depth, deps = [0]*n, []
    for op, i, j in g['gates']:
        k = len(vals)
        edges = wire(g,k,op,i,j,factors or {})
        vals.append([sum(c*vals[u][a] for u,c in edges) for a in range(n)])
        depth.append(1+max(depth[u] for u,_ in edges))
        deps.append(edges)
    out = g['outputs']
    need(all(n <= i < len(vals) for i in out), 'output wire')
    need(max(depth[i] for i in out) == g['depth'], 'DAG depth')
    need([vals[i] for i in out] == target, 'integer coefficients')
    for p in moduli:
        # Execute in the residue ring, projecting after each gate.
        w = vals[:n]
        for edges in deps:
            w.append([sum(c*w[u][a] for u,c in edges) % p for a in range(n)])
        need([w[i] for i in out] == [[x % p for x in r] for r in target], 'field rows')
    if test:
        # Re-evaluate each alternative gate on the same prefix. Propagate
        # its discrepancy with exact output coefficients of the suffix.
        effects = [[int(i == o) for o in out] for i in range(len(vals))]
        for k in range(len(vals)-1,n-1,-1):
            e = effects[k]
            need(any(e) and any(vals[k]), 'dead or zero wire')
            for u,c in deps[k-n]:
                effects[u] = [a+c*b for a,b in zip(effects[u], e)]
            op,i,j = g['gates'][k-n]
            reject(wire,g,k,op,k,j,factors or {})
            if op in ('+','-'):
                reject(wire,g,k,op,i,k,factors or {})
                replacement = ['-' if op == '+' else '+',i,j]
            elif op == 'shift':
                replacement = [op,i,j-1 if j > 1 else 2]
            else:
                replacement = [op,i,next(t for t in factors if factors[t] != factors[j])]
            saved = g['gates'][k-n]
            g['gates'][k-n] = replacement
            reject(changed_gate,g,k,e,vals,target,factors or {})
            g['gates'][k-n] = saved
        old = out[0]
        out[0] = out[1] if len(out) > 1 else 0
        reject(replay, g, target, factors)
        out[0] = old
        # Full replay independently tests one semantically corrupt graph.
        last = g['gates'][-1]
        op,i,j = last
        g['gates'][-1] = ['-' if op == '+' else '+',i,i if op != '-' else j]
        if op == '+' or op == '-':
            reject(replay,g,target,factors)
        g['gates'][-1] = last
    return vals


def changed_gate(g,k,effect,vals,target,factors):
    n = g['n']
    edges = wire(g,k,*g['gates'][k-n],factors)
    delta = [sum(c*vals[u][j] for u,c in edges)-vals[k][j] for j in range(n)]
    for i,c in enumerate(effect):
        if c:
            row = vals[g['outputs'][i]]
            need([x+c*y for x,y in zip(row,delta)] == target[i], 'mutated row')


def constant_products(data,d):
    expected = {3329,3327,1441,20159,8380417,58728449,41978}
    for table in d['zetas'].values():
        expected.update(abs(x) for x in table[1:] if abs(x) > 1)
    need(set(data) == {str(i) for i in expected}, 'constant product coverage')
    costs = [0,0]
    for k in sorted(expected):
        g = data[str(k)]
        need(all(t[0] in ('+','-','shift') for t in g['gates']), 'scalar gate')
        replay(g,[[k]],moduli=(3329,8380417),test=True)
        old,new = 2*k.bit_count()-1-(k&1),len(g['gates'])
        need(new <= old, 'binary shift baseline')
        costs[0] += old
        costs[1] += new
        if k in (3329,3327,1441,20159,8380417,58728449,41978):
            print('constant',k,'binary',old,'chosen',new,'depth',g['depth'])
    print('constant DAGs',len(expected),'binary/chosen',*costs)



def apply(g, xs):
    v = list(xs)
    for op,i,j in g['gates']:
        need(op == '+', 'positive addition circuit')
        v.append(v[i]+v[j])
    return [v[i] for i in g['outputs']]


def finish31(x,p):
    base = 1 << 40
    mu = base//p
    need(0 <= x < base and x*mu < 2**63, 'reciprocal input')
    r = x-((x*mu) >> 40)*p
    need(0 <= r < 2*p, 'reciprocal range')
    return r-p if r >= p else r


def finish64(low,high):
    # Two separate nonnegative signed 64-bit lanes per field element.
    b = 1 << 32
    high += low//b
    carry, h = divmod(high,b)
    x = low % b + carry*(b-1)
    t,v = h+x//b,x % b
    need(0 <= carry <= 112 and x < 113*b and t <= b+111, 'fold bounds')
    if t >= b or (t == b-1 and v >= 1):
        if v == 0:
            t,v = t-b,b-1
        else:
            t,v = t-(b-1),v-1
    need(0 <= t < b and 0 <= v < b, 'final limbs')
    return (t << 32) | v


def lazy_external(layer,dense,norm):
    for p in (P['B'],P['K'],P['M'],P['G']):
        n = len(dense)
        b = 1 << 32
        if p == P['G']:
            need(norm <= 112 and 113*b < 2**63 and (b+112)*b < 2*p, 'two limb bound')
        else:
            need(norm*(p-1) < 1 << 40 and (1 << 40)//p <= 1024, 'lane bound')
        for edge in [0,1,p-1,p-2,(p-1)//2,b-1,b]:
            for x in [[edge % p]*n,[(edge+i**4) % p for i in range(n)]]:
                oracle = [sum(u*v for u,v in zip(row,x)) % p for row in dense]
                if p == P['G']:
                    a = layer([u % b for u in x])
                    c = layer([u//b for u in x])
                    y = [finish64(i,j) for i,j in zip(a,c)]
                else:
                    y = [finish31(v,p) for v in layer(x)]
                need(y == oracle, 'lazy layer outputs')


def independent_ct():
    # Exact extremizers for canonical or centered products in a Cooley-Tukey
    # butterfly. Side subtrees realize any residue with one nonzero leaf.
    for p in P.values():
        for w in (32,64):
            bound = (1 << (w-1))-1
            for size in (p-1,p//2):
                if size > bound:
                    continue
                stages = bound//size-1
                z = 17
                leaf = size*pow(z,-1,p) % p
                if size == p//2:
                    leaf = cen(leaf,p)
                need(abs(leaf) <= size and (leaf*z) % p == size, 'side subtree')
                need((stages+1)*size <= bound < (stages+2)*size, 'first overflow')
                need(size*bound < (1 << (2*w-1)), 'wide twiddle')
    # Raw uncorrected pairs at the first signed 16-bit failure.
    need(8*3328 <= 32767 < 16*3328, 'inverse tree boundary')



def external(gs):
    layer_minimum()
    for k in (2,3,4,6):
        g = gs['outer'+str(k)]
        replay(g, [[1+int(i == j) for j in range(k)] for i in range(k)],
               moduli=P.values(), test=True)
        need((len(g['gates']),g['depth']) == {2:(3,2),3:(6,2),4:(7,3),6:(16,3)}[k],
             'outer counts')
    for kind, m in [('B', B), ('H', H)]:
        minors(m)
        a,d = reference(kind)
        block = gs[kind]
        replay(block,m,moduli=P.values(),test=True)
        num, dep = len(block['gates']), block['depth']
        need((a,d,num,dep) == ((11,4,13,3) if kind == 'B' else (14,5,15,4)), 'counts')
        print(kind,'reference',a,d,'optimized',num,dep)
        for k in (2,3,4,6):
            outer = gs['outer'+str(k)]
            depth = dep+outer['depth']
            total = num*k+4*len(outer['gates'])
            baseline = a*k+4*(2*k-1), d+(k-1).bit_length()+1
            n = 4*k
            dense = [[m[i%4][j%4]*(1+(i//4 == j//4)) for j in range(n)] for i in range(n)]
            norm = max(map(sum,dense))
            need(depth == (norm-1).bit_length() < baseline[1], 'sharp depth')
            def layer(x):
                v = [apply(block,x[i:i+4]) for i in range(0,n,4)]
                t = [apply(outer,y) for y in zip(*v)]
                return [t[i%4][i//4] for i in range(n)]
            lazy_external(layer,dense,norm)
            for j in range(n):
                y = layer([int(i == j) for i in range(n)])
                need(y == [row[j] for row in dense], 'Kronecker column')
            for p in P.values():
                peak = layer([p-1]*n)
                need(max(peak) == norm*(p-1), 'extreme')
                need([x % p for x in peak] == [(-sum(row)) % p for row in dense], 'residues')
                if p < 2**31:
                    need(max(peak) < 2**63, 'full layer width')
            print('width',n,'reference',*baseline,'optimized',total,depth,'norm',norm)

def internal(gs,d):
    for family in ('Plonky3','HorizenLabs'):
        for name, diag in sorted(d[family].items()):
            p,n = P[name[0]],int(name[1:])
            need(len(diag) == n and all(0 < x < p for x in diag), 'diagonal')
            rows = [[1+cen(diag[i],p)*(i == j) for j in range(n)] for i in range(n)]
            g = gs[family+'/'+name]
            vals = replay(g, rows, moduli=[p], test=True)
            # Exact extrema for the given lift on a centered input box.
            peak = max(sum(map(abs,v)) for v in vals)*(p//2)
            if family == 'Plonky3' and name[0] != 'G':
                need(peak < 2**63, 'centered internal width')
            print(family,name,'lift gates',len(g['gates']),'depth',g['depth'],
                  'signed bits',peak.bit_length()+1)
            if family == 'Plonky3' and name[0] == 'G':
                # Keep the field division operations exactly as published.
                small = [-2,1,2,Fraction(1,2),3]
                if n > 8:
                    small.append(4)
                small.extend([Fraction(-1,2),-3,-4])
                es = {8:[],12:[2,-2,3],16:[3,4,5,-3,-4,-5,32]}[n]
                small.extend(Fraction(1 if e > 0 else -1, 1 << abs(e)) for e in es)
                need([x.numerator*pow(x.denominator,-1,p) % p for x in small] == diag, 'dyadics')
                cost = {1:0,2:1,3:2,4:2}
                base = 2*n-1+sum(cost[abs(x.numerator)] for x in small)
                for j in range(n):
                    x = [int(j == i) for i in range(n)]
                    t = sum(x[1:])
                    y = [t-x[0]]+[t+x[0]+cen(diag[i],p)*x[i] for i in range(1,n)]
                    need(y == [r[j] for r in rows], 'shared tail')
                print(name,'fixed division gates',sum(x.denominator > 1 for x in small),
                      'additions',base,base-1)


def capacities(data):
    expected = {}
    for name,p in P.items():
        for w in (32,64):
            for kind in ('signed','centered','unsigned'):
                signed = kind != 'unsigned'
                upper = (1 << (w-signed))-1
                m = (p-1)//(2 if kind == 'centered' else 1)
                # Exact rational transfer, checked against attainability.
                ratio = Fraction(upper,m)
                n = ratio.numerator//ratio.denominator
                depth = -1
                while (1 << (depth+1))*m <= upper:
                    depth += 1
                need(n*m <= upper < (n+1)*m, 'boundary')
                if n:
                    need((1 << depth) <= n < (2 << depth), 'tree depth')
                    if signed:
                        need(-n*m >= -(1 << (w-1)), 'negative range')
                expected[f'{name}/{w}/{kind}'] = [n,n-1,depth,n*m,(n+1)*m]
    need(expected == data, 'capacity or endpoint')


def rev(i,b):
    ans = 0
    for _ in range(b):
        ans = ans*2+(i & 1)
        i >>= 1
    return ans


def reducers(params):
    for q,root,bits,r,inv,f,v,k in params:
        h = r//2
        need(q*inv % r == 1 and f*(1 << bits) % q == r*r % q, 'scales')
        need(pow(root,1 << bits,q) == q-1, 'twiddle order')
        for x in [-q*h,-q*h+1,-1,0,1,q*h-1]+[(q-1)*r-q*h, (1-q)*r+(h-1)*q]:
            t = redc(x,q,r,inv)
            need(-q < t < q and (r*t-x) % q == 0, 'redc')
        need(redc(q*h,q,r,inv) == q, 'open endpoint')
        need(redc((q-1)*r-q*h,q,r,inv) == q-1 and
             redc((1-q)*r+(h-1)*q,q,r,inv) == 1-q, 'tight Montgomery')
        # Exhaust all quotient cells for the large rounded reduction.
        if q == 3329:
            xs = range(-32768,32768)
            bound = (-1664,1664)
        else:
            dom = (-2**31,2**31-1-(1 << (k-1)))
            xs = []
            low = dom[0]
            for t in range(-256,256):
                a = max(dom[0],(t << k)-(1 << (k-1)))
                b = min(dom[1],(t << k)+(1 << (k-1))-1)
                need(a == low and a <= b, 'quotient cover')
                low = b+1
                xs.extend((a,b))
            need(low == dom[1]+1, 'last cell')
            bound = (-6283009,6283008)
        residues = []
        for x in xs:
            y = v*x+(1 << (k-1))
            t = y >> k
            need(-2**31 <= y < 2**31 and -2**31 <= t*q < 2**31, 'rounded width')
            rem = x-t*q
            need((rem-x) % q == 0, 'rounded remainder')
            residues.append(rem)
        need((min(residues),max(residues)) == bound, 'attained range')
        print(q,'rounded extrema',*bound,'witnesses',
              xs[residues.index(bound[0])],xs[residues.index(bound[1])])


def redc(x,q,r,inv):
    # Intentional low-word projections only. Never multiply an unreduced
    # double-width input by the inverse in a double-width signed lane.
    k = cen(x,r)*inv
    m = cen(k,r)
    w = r*r//2
    need(-w <= k < w and -w <= m*q < w and -w <= x < w, 'product width')
    a = x-m*q
    need(-w <= a < w and a % r == 0, 'cancellation')
    return a//r


def mont_cap(x,c,q,r):
    # Enclose a product of symmetric boxes and the signed correction.
    h = r//2
    max_t = x*c
    need(max_t+h*q < r*r//2 and (r//2)**2 < r*r//2, 'double-width arithmetic')
    lower = Fraction(-max_t-(h-1)*q,r)
    upper = Fraction(max_t+h*q,r)
    return max((-lower.numerator)//lower.denominator, upper.numerator//upper.denominator)


def inverse_ranges(row,table,kind,expected):
    q,_,bits,r,_,f,_,_ = row
    wide = kind == 'wide'
    cap = (1 << (31 if wide or q != 3329 else 15))-1
    a = [q-1]*256
    trace = []
    k = (1 << bits)-1
    n = 256 >> bits
    while n < 256:
        cuts, peak = [],0
        b = [0]*256
        for start in range(0,256,2*n):
            c = q//2 if kind == 'uniform' else abs(table[k])
            k -= 1
            for j in range(start,start+n):
                w = a[j]+a[j+n]
                peak = max(peak,w)
                need(w <= cap, 'inverse pair')
                if not wide:
                    need(w*c < q*(r//2), 'narrow product contract')
                b[j+n] = mont_cap(w,c,q,r)
                # A sum that survives must fit after pairing with a peer.
                if n < 128 and w*2 > cap:
                    need(q == 3329 and w < 32768, 'reset input')
                    cuts.append(j)
                    b[j] = q//2
                else:
                    b[j] = w
        a = b
        trace.append([peak,max(a),cuts])
        n *= 2
    need(k == 0, 'inverse block count')
    if expected is not None:
        need(trace == expected, 'inverse certificate')
    out = mont_cap(max(a),abs(f),q,r)
    need(out <= (11031 if wide else q-1), 'inverse output')
    if wide or q != 3329:
        need(max(a) == (q-1)*(1 << bits), 'all-plus extremum')
    return trace


def forward_ranges(row,table):
    q,_,bits,r,_,_,_,_ = row
    radii = [q-1]
    for s in range(bits):
        out = []
        for j,m in enumerate(radii):
            c = abs(table[(1 << s)+j])
            need(c*m < q*r//2, 'forward product range')
            t = mont_cap(m,c,q,r)
            need(m+t < r//2, 'forward sum range')
            out.extend([m+t]*2)
        radii = out
    print(q,'forward radius',max(radii))


def radix(gs, row, table):
    q,g,bits,r,_,_,_,_ = row
    # Compare every adjacent pair of transform levels to dense integer rows.
    count = 0
    for i in range(1,1 << (bits-1)):
        z,u,v = (cen(pow(g,rev(j,bits),q),q) for j in (i,2*i,2*i+1))
        c = dict(z=z,u=u,v=v,zu=z*u,zv=z*v)
        m = [[1,u,z,z*u],[1,-u,z,-z*u],[1,v,-z,-z*v],[1,-v,-z,z*v]]
        for kind,depth,muls in [('radix4',4,4),('fused',3,5)]:
            graph = gs[kind]
            need(graph['depth'] == depth and len(graph['gates']) == 8+muls and
                 sum(op == 'mul' for op,_,_ in graph['gates']) == muls, 'radix gates')
            replay(graph,m,c,[q],test=i == 1)
        count += 1
    for i in range(1,1 << bits):
        z = pow(g,rev(i,bits),q)
        need(cen(z*r,q) == table[i], 'root table')
    print(q,'radix-four groups',count)

def dense_ntt(row, table):
    # Every coordinate on every basis input, ordinary residues throughout.
    q,root,bits,r,_,_,_,_ = row
    k = 1 << bits
    stride = 256//k
    factors = [pow(root,2*rev(i,bits)+1,q) for i in range(k)]
    matrix = [[int(i == j) for j in range(256)] for i in range(256)]
    ri = pow(r,-1,q)
    t = 0
    n = 128
    while n >= stride:
        for a in range(0,256,2*n):
            t += 1
            z = table[t]*ri % q
            for i in range(a,a+n):
                u,w = matrix[i],matrix[i+n]
                matrix[i] = [(x+z*y) % q for x,y in zip(u,w)]
                matrix[i+n] = [(x-z*y) % q for x,y in zip(u,w)]
        n //= 2
    need(t == k-1, 'last root')
    for i,m in enumerate(matrix):
        point = factors[i//stride]
        ref = [pow(point,j//stride,q) if (i-j)%stride == 0 else 0 for j in range(256)]
        need(m == ref, 'DFT row')
    # Inverse as a second independent matrix on the spectral basis.
    matrix = [[int(i == j) for j in range(256)] for i in range(256)]
    n = stride
    while n <= 128:
        for a in range(0,256,2*n):
            z = table[t]*ri % q
            t -= 1
            for i in range(a,a+n):
                u,w = matrix[i],matrix[i+n]
                matrix[i] = [(x+y) % q for x,y in zip(u,w)]
                matrix[i+n] = [z*(y-x) % q for x,y in zip(u,w)]
        n *= 2
    for i,m in enumerate(matrix):
        ref = [pow(factors[j//stride],-(i//stride),q) if (i-j)%stride == 0
               else 0 for j in range(256)]
        need(m == ref, 'inverse DFT row')
    need(t == 0, 'inverse roots')
    return factors


def encode(v,q):
    return b''.join((x % q).to_bytes(2 if q == 3329 else 4,'little') for x in v)


def direct_inverse(x,points,q,r):
    k = len(points)
    out = [0]*256
    stride = 256//k
    for j,v in enumerate(x):
        recip = pow(points[j//stride],-1,q)
        t = v*r*pow(k,-1,q) % q
        for i in range(j % stride,256,stride):
            out[i] += t
            t = t*recip % q
    return encode(out,q)


def actual_inverse(xs,row,table,trace):
    q,_,bits,r,inv,f,_,_ = row
    x = list(xs)
    t = (1 << bits)-1
    for peak,after,cuts in trace:
        n = 256//(t+1)
        for a in range(0,256,2*n):
            z = table[t]
            t -= 1
            for j in range(a,a+n):
                u,v = x[j],x[j+n]
                s,d = u+v,v-u
                need(max(abs(s),abs(d)) <= peak, 'actual pair')
                x[j] = s-((20159*s+2**25)//2**26)*q if j in cuts else s
                x[j+n] = redc(d*z,q,r,inv)
        need(max(map(abs,x)) <= after, 'actual layer')
    raw = [redc(y*f,q,r,inv) for y in x]
    if q == 3329 and trace[-1][0] > 32767:
        need(max(map(abs,raw)) < 32768, 'last Barrett domain')
        raw = [y-((20159*y+2**25)//2**26)*q for y in raw]
    need(all(-q < y < q for y in raw), 'sign repair')
    return encode([y+q if y < 0 else y for y in raw],q)


def actual_forward(xs,row,table):
    q,_,bits,r,inv,_,_,_ = row
    x = list(xs)
    t = 0
    for s in range(bits):
        n = 128 >> s
        for a in range(0,256,2*n):
            t += 1
            for j in range(a,a+n):
                y = redc(x[j+n]*table[t],q,r,inv)
                x[j],x[j+n] = x[j]+y,x[j]-y
        need(max(map(abs,x)) < r//2, 'actual forward')
    return encode(x,q)


def transformations(gs,d,cert):
    schedules = cert['inverse']
    need(set(schedules) == {'uniform','specific','signature'}, 'schedule list')
    for row,key in zip(cert['reducers'],('kyber','dilithium')):
        q,_,bits,r,*_ = row
        table = d['zetas'][key]
        need(len(table) == 1 << bits, 'table size')
        radix(gs,row,table)
        forward_ranges(row,table)
        points = dense_ntt(row,table)
        paths = {}
        for mode in (('uniform','specific','wide') if q == 3329 else ('signature',)):
            trace = inverse_ranges(row,table,mode,schedules.get(mode))
            paths[mode] = trace
            count = sum(len(c) for _,_,c in trace)
            need(count == dict(uniform=52,specific=48,wide=0,signature=0)[mode], 'cut count')
            print(q,mode,'resets',count,'peaks',*[x[0] for x in trace])
            if mode != 'wide':
                for entry in trace:
                    for j in (0,1):
                        entry[j] -= 1
                        reject(inverse_ranges,row,table,mode,trace)
                        entry[j] += 1
                    old = entry[2]
                    entry[2] = old[1:] if old else [0]
                    reject(inverse_ranges,row,table,mode,trace)
                    entry[2] = old
        if q == 3329:
            # The eager reference reduces all 128 sum sites in each layer.
            paths['eager'] = [[32767,32767,[i for i in range(256) if not (i & (2 << s))]]
                              for s in range(bits)]
        h = q-1
        vectors = [[0]*256,[h]*256,[-h]*256,[1]+[0]*255,[0]*255+[h],
                   [h*(-1)**i for i in range(256)],
                   [((i+19)**5 % (2*h+1))-h for i in range(256)]]
        for s in range(bits):
            vectors.append([h if i & (256 >> (bits-s)) else -h for i in range(256)])
        stride = 256//len(points)
        for xs in vectors:
            oracle = direct_inverse(xs,points,q,r)
            for trace in paths.values():
                need(actual_inverse(xs,row,table,trace) == oracle, 'inverse bytes')
            x = [v % q for v in xs]
            direct = []
            for z in points:
                for i in range(stride):
                    val = 0
                    for coeff in x[i::stride][::-1]:
                        val = (val*z+coeff) % q
                    direct.append(val)
            need(actual_forward(x,row,table) == encode(direct,q), 'forward bytes')
        print(q,'basis entries',2*256*256,'edge vectors',len(vectors))


mutation_count = 0


def reject(f,*args):
    global mutation_count
    try:
        f(*args)
    except Rejected:
        mutation_count += 1
        return
    raise RuntimeError('accepted mutation in '+f.__name__)


def mutate(d,cert):
    for key in P:
        v = cert['primes']
        v[key] += 2
        reject(primes,v)
        v[key] -= 2
    for row in cert['reducers']:
        for i in range(len(row)):
            row[i] += 1
            reject(reducer_values,cert['reducers'])
            row[i] -= 1
    for group in d.values():
        for row in group.values():
            for j in range(len(row)):
                row[j] ^= 1
                reject(pin,d)
                row[j] ^= 1
    for row in cert['capacity'].values():
        for j in range(len(row)):
            row[j] += 1
            reject(capacities,cert['capacity'])
            row[j] -= 1


def main():
    d, cert = read('parameters.json'), read('certificates.json')
    need(set(cert) == {'capacity','circuits','scalars','primes','inverse','reducers'}, 'sections')
    pin(d)
    primes(cert['primes'])
    reducer_values(cert['reducers'])
    gs = cert['circuits']
    expected = {'B','H','outer2','outer3','outer4','outer6','radix4','fused'}
    for family in ['Plonky3','HorizenLabs']:
        expected.update(family+'/'+k for k in d[family])
    need(set(gs) == expected, 'graph coverage')
    external(gs)
    constant_products(cert["scalars"],d)
    internal(gs,d)
    capacities(cert['capacity'])
    independent_ct()
    reducers(cert['reducers'])
    transformations(gs,d,cert)
    mutate(d,cert)
    need(d == read('parameters.json') and cert == read('certificates.json'), 'restoration')
    for name,h in [('parameters.json','0d4e4102bf72ebc32470f7c4a18dbf7c4190087084e18542cdd152065d5e2cab'),
                   ('certificates.json','bac82f66fbb72f242744f75f696c4a1eeb75ae6f3406ae8ad82f79dd7bdc5707')]:
        need(sha256((ROOT.joinpath(name)).read_bytes()).hexdigest() == h,'serialized data digest')
    print('circuits',len(gs),'gates',sum(len(g['gates']) for g in gs.values()))
    print('mutations rejected',mutation_count)
    print('PASS')


if __name__ == '__main__':
    main()
