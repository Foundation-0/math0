"""Deterministic finite certificates. General arguments are in the mathematical note."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from math import comb, factorial, gcd, prod
from pathlib import Path


def require(test, *detail):
    if not test:
        raise ArithmeticError(str(detail))


def digest(values):
    return sha256(json.dumps(values, sort_keys=True, default=str).encode()).hexdigest()


def rotation(k, s):
    # Independent maximization of the three triangular waves at all pair crossings.
    a = k + s
    best = Q(0)
    for n in (k + 1, a + 1, a + k):
        top = 0
        for j in range(n // 2 + 1):
            b, c = k*j % n, a*j % n
            top = max(top, min(j, b, n-b, c, n-c))
        best = max(best, Q(top, n))
    return best


def sector(k, s, w):
    j = (k-1)*w // (s+2)
    j -= (j-k+1) % 2
    return min((max(Q(u, k+1), Q(u+w, k+s+1), Q(abs(s*u-k*w), 2*k+s)), u)
               for u in (j, j+2) if u >= 0)


def loss(k, s):
    w0 = s % 2
    best, u = sector(k, s, w0)
    win = w0
    for w in range(w0+2, int((s+2)*best)+1, 2):
        e, v = sector(k, s, w)
        if e < best:
            best, u, win = e, v, w
    x = max(Q(0), (u-best)/k, (u+win-best)/(k+s))
    require(x <= best and abs(x*k-u) <= best and abs(x*(k+s)-u-win) <= best,
            'three intervals', k, s)
    return best, u, win


def last(s):
    if s % 2 == 0:
        m = s//2
        return max(0, m*(m-m%2)-2)
    if s <= 5:
        return 0
    a, r = divmod(s, 6)
    return s*(a-1)+2 if r == 1 else s*a-2


def words(n, forbidden):
    states = [0]
    for i in range(n):
        mask = sum(1 << (i-d) for d in forbidden if d <= i)
        states += [x | (1 << i) for x in states if x & mask == 0]
    return states


def graph_bound(forbidden, bound, tight=False):
    # Scale edge cost to integers. A feasible vertex potential excludes every
    # positive cycle. Equality is detected by a directed cycle of tight edges.
    n = max(forbidden)
    nodes = words(n, forbidden)
    mask = (1 << n)-1
    stop = sum(1 << (d-1) for d in forbidden)
    edges = [(x, (2*x+b) & mask, b*bound.denominator-bound.numerator)
             for x in nodes for b in range(1 if x & stop else 2)]
    h = dict.fromkeys(nodes, 0)
    for _ in nodes:
        old = h.copy()
        for x, y, cost in edges:
            h[y] = max(h[y], h[x]+cost)
        if h == old:
            break
    require(all(h[y] >= h[x]+c for x, y, c in edges), 'positive cycle', forbidden, bound)
    if tight:
        live = set(nodes)
        while live:
            new = {x for x, y, c in edges if y in live and h[y] == h[x]+c}
            if new == live:
                break
            live = new
        require(live, 'unattained', forbidden, bound)
    return len(nodes)


def gap_checks():
    cases = []
    graph = states = 0
    table = {}
    for s in range(1, 41):
        exceptions = []
        for k in range(1, max(126, last(s)+6)):
            e, u, w = loss(k, s)
            d = (1-e)/2
            require(d == rotation(k, s), 'rotations', k, s)
            if w != s % 2:
                exceptions.append(k)
            if k+s <= 12:
                states += graph_bound({1, k, k+s}, d, True)
                graph += 1
            cases.append([k, s, e, u, w])
        require(max(exceptions, default=0) == last(s), 'last exception', s)
        table[s] = [len(exceptions), last(s)]
    # Test exact polynomial slacks for the infinite odd witness families.
    for s in range(7, 1002, 2):
        k = last(s)
        a, r = divmod(s, 6)
        v = 3*a-2 if r == 1 else 3*a-1
        b = a-2
        signs = {1: (4, 12*b+18, -6*b-7), 3: (12*b+22, 4, 6*b+9),
                 5: (12*b*b+70*b+90, 12*b*b+70*b+102, 6*b+11)}
        require(((s-2)*(k+1)-v*(2*k+s), (s-2)*(k+s+1)-(v+3)*(2*k+s),
                 3*k-s*v) == signs[r], 'polynomial', s)
    for s in range(4, 1002):
        k = last(s)
        if k:
            require(sector(k, s, s%2+2)[0] < sector(k, s, s%2)[0], 'witness', s)
            for j in [k+1, k+2, k+s, s*s, s*s+1]:
                require(loss(j, s)[2] == s%2, 'onset', j, s)
    for s, bad in ((1,[]),(3,[]),(5,[]),(7,[2]),(9,[2,4,7]),(11,[2,4,7,9])):
        require([k for k in range(1,s*s+2) if loss(k,s)[2]!=1]==bad,'small cutoff',s)
    for k in range(14, 2000, 9):
        e = loss(k, 7)[0]
        u = (k+13)//9
        require(9*u==k+13 and max(Q(u,k+1),Q(u+1,k+8))==e and
                Q(abs(7*u-k),2*k+7)<=e<=Q(abs(7*(u-2)-k),2*k+7),'active',k)
        require((1-e)/2 == (Q(4*k-2, 9*(k+1)) if k < 41 else Q(4*k+25, 9*(k+8))),
                'gap seven', k)
    require(Q(22, 51)-rotation(50, 7) == Q(1, 2958), 'published miss')
    return dict(cases=len(cases), tuples_hash=digest(cases), exceptions_count_last=table,
                graph_certificates=graph, graph_states=states, witness_max_s=1001,
                gap_7={k: str(rotation(k, 7)) for k in [2, 14, 23, 32, 41, 50, 59]},
                rejected_first_sector_2_7=str((1-sector(2, 7, 1)[0])/2))


def blocked_sums():
    records = []
    mult = 0
    for a,b,c in combinations(range(1,10),3):
        if gcd(a,b,c) != 1:
            continue
        P = (a+b,a+c,b+c)
        delta = max(Q(max(min(min(j*d % n, -j*d % n) for d in (a,b,c))
                          for j in range(n)),n) for n in P)
        S = [p for p in P if (p*delta).denominator == 1]
        require(S,'attaining sum',a,b,c)
        M = max(S)
        B = [(1,0)]+[(q,(q*delta.numerator-1)//delta.denominator) for q in P]
        for t in (1,2):
            forbidden = {sum(v) for v in product(S,repeat=t)}
            bound = max((t*M*delta+h)/(t*M+q) for q,h in B)
            require(bound < delta,'strict run loss')
            if t*M <= 13:
                nodes = graph_bound({a,b,c}|forbidden,bound)
                records.append((a,b,c,t,S,bound,nodes))
                mult += len(S)>1
    require(mult>0,'multiple sums')
    d = rotation(50,7)
    P = (51,58,107)
    require([p for p in P if (d*p).denominator==1]==[58],'58 only')
    B = [(1,0)]+[(q,(q*25-1)//58) for q in P]
    return dict(checked=len(records), multiple=mult, records_hash=digest(records),
                example58=str(max(Q(25+h,58+q) for q,h in B)))


def bans():
    payload = []
    total = 0
    for a in range(2, 8):
        for b in range(1, a):
            if gcd(a, b) != 1:
                continue
            for k, m in product(range(1, 5), repeat=2):
                z, r = divmod(a-b, k+m+1)
                length = a*k+b*m
                if not r or length+a > 16:
                    continue
                p, h, q, c = length+b, b+k*z, length+a, a-m*(z+1)
                if r > m:
                    p, h, q, c = q, c, p, h
                d = {i*a+j*b for i in range(k+1) for j in range(m+1) if i+j}
                require(c*p < h*q, 'strict count')
                for x in words(max(p, q), d):
                    if x & 1:
                        total += 1
                        require((x % (1 << p)).bit_count() <= h or
                                (x % (1 << q)).bit_count() <= c, 'dichotomy', a,b,k,m,x)
                for t in range(1, 4):
                    bound = max(Q(t*h, t*p+1), Q(t*h+c, t*p+q))
                    require(bound < Q(h,p), 'loss', a,b,k,m)
                    if t*p <= 13:
                        n = graph_bound(d | {t*p}, bound)
                        payload.append((a,b,k,m,t,bound,n))
    for t in range(1, 129):
        n = 7*t+1
        chosen = {7*j+r for j in range(t) for r in (0,2)}
        require(len(chosen) == 2*t and all((x+d)%n not in chosen for x in chosen
                for d in (1,3,4,7*t)), 'four differences', t)
        require(max(Q(2*t+1,7*t+5), Q(2*t,n)) == Q(2*t,n), 'sharp', t)
    # An independent triple at density 2/7 survives an extra difference 8.
    require(all((x+d)%7 not in {0,2} for d in (1,3,4,8) for x in (0,2)), 'off period')
    return dict(anchored=total, graph_bounds=len(payload), hash=digest(payload),
                sharp_family_to=128, period7=[0,2], off_period=8)


def transpose(A):
    return tuple(zip(*A))


def compound(A):
    pairs = list(combinations(range(len(A)), 2))
    return tuple(tuple(A[i][p]*A[j][q]+A[j][p]*A[i][q] for p,q in pairs)
                 for i,j in pairs)


def mv(A, x):
    return [sum(a*b for a,b in zip(row,x)) for row in A]


def spectrum_bounds(P, denom, norm=True):
    # Collatz upper bound and Rayleigh lower bound for C^t C or C itself.
    x = [1]*len(P)
    T = transpose(P)
    for _ in range(14):
        y = mv(P,x)
        if norm:
            y = mv(T,y)
        if not all(y):
            break
        x = y
    y = mv(P,x)
    if norm:
        y = mv(T,y)
    scale = denom**(4 if norm else 2)
    lo = Q(sum(a*b for a,b in zip(x,y)), scale*sum(a*a for a in x))
    hi = max(Q(b,a*scale) for a,b in zip(x,y))
    return lo,hi


def spectral():
    tested = tight = sym = 0
    data = []
    for n in range(3, 8):
        idx = range(n)
        perms = list(permutations(idx))
        if n == 3:
            triples = product(perms, repeat=3)
        else:
            triples = [(tuple(idx),p,tuple(idx)) for p in perms[:20]] + [
                (p,perms[-1-i],perms[(7*i+3)%len(perms)]) for i,p in enumerate(perms[:16])]
        samples = {tuple(tuple(sum(p[i]==j for p in pp) for j in idx) for i in idx)
                   for pp in triples}
        for A in sorted(samples):
            B = tuple(tuple(3-a for a in row) for row in A)
            P, R = compound(A), compound(B)
            N = comb(n,2)
            energy = Q(sum(c*c for row in A for c in row),9)-1
            mean = Q(n-1,n)+energy/(2*N)
            ell = Q(1,n-1)
            shift = (1-ell**2)*energy/(2*N)
            require(Q(sum(map(sum,P)),9*N)==mean and
                    Q(sum(map(sum,R)),9*N*(n-1)**2)==mean-shift,'subpermanents')
            residual = [Q(x,9)-mean for M in [P,transpose(P)] for x in map(sum,M)]
            other = [Q(x,9*(n-1)**2)-mean+shift for M in [R,transpose(R)] for x in map(sum,M)]
            require(other == [v*ell**2 for v in residual], 'residual transform')
            var = sum(x*x for x in residual)/(2*N)
            gap = Q(n-1,n)-ell
            extra = Q(1,2)-ell**4/gap
            require(extra > 0, 'positive remainder')
            lo, _ = spectrum_bounds(P,3)
            _, hi = spectrum_bounds(R,3*(n-1))
            # Verify lower/upper envelopes separately, using squares for norms.
            require(lo >= (mean+var/2)**2 and hi <= (mean-shift+var*ell**4/gap)**2,
                    'singular values', n,A)
            if not var:
                tight += 1
                require(lo==mean**2 and hi==(mean-shift)**2,'attained')
            if A==transpose(A):
                sym += 1
            tested += 1
            data.append([A,energy,var,shift])
    # A directed obstruction. Ax <= (13/16)x for a strictly positive x.
    A = ((1,1,0),(0,0,2),(1,1,0))
    B = tuple(tuple(2-a for a in row) for row in A)
    P,R=compound(A),compound(B)
    x=[13,8,13]
    require(all(16*y<=13*4*z for y,z in zip(mv(P,x),x)), 'directed upper')
    # Lower bound via an integer subeigenvector, avoiding a root computation.
    y=mv(R,mv(R,[1]*3))
    low=min(Q(a,16*b) for a,b in zip(mv(R,y),y))
    require(Q(13,16)-low < Q(1,8), 'directed lower',low)
    return dict(matrices=tested, symmetric=sym, equality=tight, hash=digest(data),
                obstruction=dict(A_twice=A,vector=x,upper='13/16',Tvector=y,Tlower=str(low),
                                 target='1/8'))


def support_slack(rows, weights, caps):
    return min(sum(caps[j] for j in range(len(caps)) if any(rows[i][j] for i in H))
               -sum(weights[i] for i in H)-len(H)+1
               for n in range(1,len(rows)+1) for H in combinations(range(len(rows)), n))


def injections(rows, weights, caps):
    # Leibniz expansion with repeated labelled rows and distinguishable slots.
    slots = [j for j,b in enumerate(caps) for _ in range(b)]
    flat = [r for r,w in zip(rows,weights) for _ in range(w)]
    nonzero = []
    for cols in combinations(range(len(slots)),len(flat)):
        val = sum(prod(r[slots[j]] for r,j in zip(flat,pi)) for pi in permutations(cols))
        if val:
            nonzero.append((frozenset(cols),val))
    return nonzero


def grid(rows, caps, constants):
    return sum(all(sum(a*x for a,x in zip(r,point)) != target
                   for r,target in zip(rows,constants))
               for point in product(*(range(b+1) for b in caps)))


def grid_min(caps,degree):
    return min(prod(b+1-e for b,e in zip(caps,exp))
               for exp in product(*(range(b+1) for b in caps)) if sum(exp)==degree)


def expansion():
    slots_tested = evaluations = minors = vanish = 0
    counts = []
    for caps, weights in [((2,1),(1,1)), ((2,2),(2,1)), ((1,2,2),(2,1)),
                          ((1,1,1,1),(1,1)), ((2,1,1),(1,1,1))]:
        n, D = sum(caps),sum(weights)
        limit = grid_min(caps,D)
        vectors = list(product((-1,0,1), repeat=len(caps)))
        for rows in product(vectors, repeat=len(weights)):
            h = support_slack(rows,weights,caps)
            if h < 0:
                continue
            slots_tested += 1
            fam = injections(rows,weights,caps)
            require(fam and len(fam) >= h+1 and len(fam)*comb(n-D,h)>=comb(n,h),
                    'resilience',rows,caps,weights)
            for gone in combinations(range(n),h):
                require(any(g.isdisjoint(gone) for g,_ in fam),'hit',rows,gone)
            # Recover each surviving coefficient by mixed finite differences.
            slots = [j for j,b in enumerate(caps) for _ in range(b)]
            for g,val in fam:
                ex = [sum(slots[j]==i for j in g) for i in range(len(caps))]
                mixed = sum((-1)**(D-sum(z))*prod(comb(e,i) for e,i in zip(ex,z))*
                            prod(sum(a*b for a,b in zip(r,z))**w for r,w in zip(rows,weights))
                            for z in product(*(range(e+1) for e in ex)))
                require(mixed==val,'polarization',rows,caps,g)
                minors += 1
            for const in product((0,1),repeat=len(rows)):
                size = grid(rows,caps,const)
                require(size>=limit,'footprint',rows,weights,caps,size,limit)
                evaluations += 1
                vanish += size==limit
            counts.append([h,len(fam)])
    # Nonvacuous 3-row signed tests with positive slack.
    robust = 0
    for tail in product((-1,1),repeat=10):
        rows = ((1,)*6,(1,)+tail[:5],(1,)+tail[5:])
        family = injections(rows,(1,1,1),(1,)*6)
        require(len(family)>=2 and all(any(i not in g for g,_ in family)
                                         for i in range(6)), 'deletion',rows)
        robust += 1
    require(not injections(((1,1),(1,-1)),(1,1),(1,1)),'one-slot failure')
    require(not injections(((1,),),(2,),(1,)), 'capacity loss')
    require(factorial(3)%3==0 and injections(((1,),),(3,),(3,))[0][1]==6,
            'positive characteristic guard')
    # Sharp essential covers with private vertices.
    for n in range(1,10):
        rows = [tuple(int(j==2*i)-int(j==2*i+1) for j in range(n)) for i in range(n//2)]
        const = [0]*len(rows)
        for t in range(n//2,(n+1)//2+1):
            rows.append((1,)*n)
            const.append(t)
        require(len(rows)==(n+1)//2+1 and grid(rows,(1,)*n,const)==0,'cover')
        for i in range(len(rows)):
            require(grid(rows[:i]+rows[i+1:],(1,)*n,const[:i]+const[i+1:])>0,'private')
    for k in range(5):
        caps = (2,1)+(1,1)*k
        mixed = [(1,-1)+(0,0)*k]*2 + [
            (0,0)+(0,0)*j+(1,-1)+(0,0)*(k-j-1) for j in range(k)]
        mixed.append((1,2)+(1,1)*k)
        const = [0,1]+[0]*k+[2+k]
        require(len(mixed)==(sum(caps)+1)//2+1 and grid(mixed,caps,const)==0 and
                all(grid(mixed[:i]+mixed[i+1:],caps,const[:i]+const[i+1:])>0
                    for i in range(len(mixed))), 'mixed sharp', k)
    return dict(expanding=slots_tested, coefficients=minors, assignments=evaluations,
                equality=vanish, signed_six=robust, digest=digest(counts),
                mixed_family_k_max=4, boolean_to=9)


def searles_control():
    # Public mathematical data from farilyaz, PR 2566, witnesses.csv.
    rows = (
        (23,32,16,32,42,62,84,173,182,348),
        (28,33,14,30,40,60,80,165,174,332),
        (29,34,20,38,52,78,104,215,226,432),
        (32,26,12,24,32,48,64,137,142,272),
        (35,68,18,36,46,70,94,199,206,396),
        (39,80,18,36,48,70,94,199,206,396),
        (40,69,16,34,44,68,90,189,196,376),
        (41,70,22,42,56,86,114,239,248,476),
        (44,81,16,34,46,68,90,191,198,380),
        (45,82,22,42,58,86,114,241,250,480),
        (48,73,12,26,34,50,68,143,148,284),
        (49,74,18,34,46,68,92,193,200,384),
        (55,128,16,32,42,62,84,175,182,348),
        (60,129,14,30,40,60,80,167,174,332),
        (61,130,20,38,52,78,104,217,226,432),
        (66,36,14,30,38,58,78,161,170,324),
        (70,48,14,30,40,58,78,163,172,328),
        (72,38,18,36,48,74,98,205,216,412),
        (76,50,18,36,50,74,98,205,216,412),
        (80,42,14,28,38,56,76,157,166,316),
        (98,132,14,30,38,58,78,165,172,328),
        (102,144,14,30,40,58,78,165,172,328),
        (104,134,18,36,48,74,98,207,216,412),
        (108,146,18,36,50,74,98,207,216,412),
        (112,138,14,28,38,56,76,159,166,316),
        (128,58,12,24,32,48,64,135,142,272),
        (130,93,12,27,34,51,68,145,151,290),
        (131,100,18,36,46,70,94,195,204,392),
        (135,112,18,36,48,70,94,197,206,396),
        (136,101,16,34,44,68,90,187,196,376),
        (137,102,22,42,56,86,114,237,248,476),
        (140,113,16,34,46,68,90,189,198,380),
        (141,114,22,42,58,86,114,239,250,480),
        (144,105,12,26,34,50,68,141,148,284),
        (145,106,18,34,46,68,92,191,200,384),
    )
    w = (35,73,96,143,192,402,420,804)
    signs = [v for v in product((-1,0,1),repeat=8)
             if sum(x*y for x,y in zip(v,w))>0]
    require(len(signs)==(3**8-1)//2,'tie')
    # Each open facet is certified by a point in its relative interior.
    walls = set()
    for left,right,*u in rows:
        a = tuple(((right>>i)&1)-((left>>i)&1) for i in range(8))
        d = sum(x*y for x,y in zip(a,w))
        e = -sum(x*y for x,y in zip(a,u))
        require(d>0 and e>0 and min(u)>0 and not left&right,'crossing')
        z = tuple(e*x+d*y for x,y in zip(w,u))
        require(all(sum(x*y for x,y in zip(b,z))>0 if b!=a else
                    sum(x*y for x,y in zip(b,z))==0 for b in signs),'wall')
        walls.add(a)
    # Adjacent translations can be counted by the multiplicity of each
    # ternary normal among all successive differences of subset vectors.
    order = sorted(product((0,1),repeat=8),key=lambda v:sum(x*y for x,y in zip(v,w)))
    edges = [tuple(y-x for x,y in zip(r,t)) for r,t in zip(order,order[1:])]
    eligible = {a for a in edges if edges.count(a)==2**a.count(0)}
    require(len(walls)==35 and walls==eligible,'facets')
    return dict(positive_normals=len(signs), facets_at_least=len(walls),
                flippable=len(eligible), translated_edges=sum(2**v.count(0) for v in walls))


def main():
    record = dict(schema='portfolio.1', scope='finite checks, general proofs in companion note',
                  gaps=gap_checks(), forbidden_period=bans(), all_sums=blocked_sums(), compounds=spectral(),
                  PR2566=searles_control(), capacities=expansion(), sha256_verifier=sha256(Path(__file__).read_bytes()).hexdigest())
    target = Path(__file__).with_name('PORTFOLIO_1337_UNLOCKS_CERT.json')
    raw = (json.dumps(record,sort_keys=True,indent=2,default=str)+'\n').encode()
    target.write_bytes(raw)
    print('PASS',sha256(raw).hexdigest())


if __name__ == '__main__':
    main()
