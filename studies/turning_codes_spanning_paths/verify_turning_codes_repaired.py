#!/usr/bin/env python3
"""Exact turning-code audit. No code imports from the work under review.
Usage: python3 -I -B verify_turning_codes_repaired.py
Reads the coordinate fixture ots7_135_reps.json from the same directory.
"""
from ast import Assert, Constant, parse, walk
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import combinations as choose, permutations, product, combinations_with_replacement
from json import loads
from math import comb, factorial, prod
from pathlib import Path


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


traps = []


def reject(label, test, message):
    try:
        test()
    except ArithmeticError as exc:
        check(str(exc) == message, "wrong failure: " + label)
        traps.append(label)
        return
    raise ArithmeticError("escaped trap: " + label)


def area(p, q, r):
    return sum(a[0]*b[1] - a[1]*b[0] for a,b in ((p,q), (q,r), (r,p)))


def rot(t):
    return (t, t[1:]+t[:1], t[2:]+t[:2])


def alternating(n, values):
    d = {}
    for t, s in zip(choose(range(n), 3), values, strict=True):
        check(s in (-1, 1), "singular triple")
        for a,b,c in rot(t):
            d[a,b,c], d[a,c,b] = s, -s
    return d


def signs(points):
    def value(t):
        a = area(*t)
        return (a > 0) - (a < 0)
    return alternating(len(points), map(value, choose(points, 3)))


def key(n, d):
    """At a hull pivot the angular order is a transitive tournament."""
    candidates = []
    for pivot in range(n):
        rest = [i for i in range(n) if i != pivot]
        order = sorted(rest, key=lambda j: sum(d[pivot,i,j] for i in rest if i != j))
        if all(d[pivot,i,j] > 0 for i,j in choose(order, 2)):
            candidates.append(tuple(d[t] for t in choose(order, 3)))
            candidates.append(tuple(-d[t] for t in choose(order[::-1], 3)))
    check(candidates, "no hull pivot")
    return min(candidates)


def upper_atlas(n):
    """Necessary four-index slope tests after sending a hull pivot to infinity."""
    slots = list(choose(range(1, n), 3))
    ending = [[] for _ in slots]
    for four in choose(range(1, n), 4):
        ids = [slots.index(t) for t in choose(four, 3)]
        ending[ids[-1]].append(ids)
    def generate(v):
        if len(v) == len(slots):
            yield v
            return
        for s in (1, -1):
            w = v+(s,)
            if all(sum(w[i]!=w[j] for i,j in zip(ids,ids[1:]))<=1 for ids in ending[len(v)]):
                yield from generate(w)
    canonical = set()
    count = 0
    for w in generate(()):
        count += 1
        d = alternating(n, (1,)*comb(n-1, 2) + w)
        canonical.add(key(n, d))
    return count, canonical


def paths(n, d):
    """Packed polynomial DP. Digit j is the multiplicity of word j, L bit = 1."""
    width = factorial(n).bit_length()
    table = {(1 << i | 1 << j, i, j): 1 for i,j in permutations(range(n), 2)}
    for length in range(2, n):
        shift = width << (length-2)
        dest = defaultdict(int)
        for (subset, i, j), row in table.items():
            for k in range(n):
                if not subset >> k & 1:
                    dest[subset | 1 << k, j, k] += row << (shift if d[i,j,k] > 0 else 0)
        table = dest
    total = sum(table.values())
    f = [(total >> (i*width)) % (1 << width) for i in range(1 << (n-2))]
    check(sum(f) == factorial(n) and min(f) > 0, "path mass")
    return f


def fourier(f):
    a = f.copy()
    h = 1
    while h < len(f):
        for i in range(len(f)):
            if not i & h:
                r, l = a[i], a[i+h]
                a[i], a[i+h] = r+l, l-r
        h *= 2
    return a


def alpha(d, v, tri):
    count = sum(d[a,b,v] != d[a,b,c] for a,b,c in rot(tri))
    check(count <= 2, "barycentric signs")
    result = (6, 2, -2)[count]
    check(result == sum(d[a,b,c]*d[b,c,v] for a,b,c in permutations(tri)),
          "endpoint sign sum")
    return result


def convex4(d, four):
    i, *others = four
    for j in others:
        k, l = (x for x in others if x != j)
        if d[i,j,k] != d[i,j,l] and d[k,l,i] != d[k,l,j]:
            return 1
    return 0


def halving(d, six):
    # Independent signed product at both endpoints, including anchors that vanish.
    total = 0
    for u,v in choose(six, 2):
        rest = [x for x in six if x not in (u,v)]
        a, *partners = rest
        line = 0
        for b in partners:
            c, e = (x for x in partners if x != b)
            def side(i):
                return d[u,v,i]
            delta = (side(a)-side(b))*(side(c)-side(e))
            block = -2*delta*(d[a,b,u]*d[c,e,v] + d[a,b,v]*d[c,e,u])
            check(block in (-16, 0, 16), "matching multiplicity")
            if delta:
                def region(i, j):
                    return (d[i,j,u]+d[i,j,v])*side(i)//2
                t, w = region(a,b), region(c,e)
                check(block == 16*((t == w == 0)-t*w), "intersection sign")
            line += block
        check(not line or sum(d[u,v,i] for i in rest) == 0, "unbalanced line")
        total += line
    return total


def split(d, seven):
    value = 0
    for v in seven:
        a, *tail = (x for x in seven if x != v)
        for i,j in choose(tail, 2):
            opp = tuple(x for x in tail if x != i and x != j)
            value += 2*alpha(d,v,(a,i,j))*alpha(d,v,opp)
    return value


def spectral(points, full):
    n = len(points)
    d = signs(points)
    f = paths(n, d)
    c = fourier(f)
    cr = sum(convex4(d, t) for t in choose(range(n), 4))
    modes = {0: factorial(n)}
    for r, pattern, value in (
            (4, 3, 8*cr),
            (6, 15, sum(halving(d, t) for t in choose(range(n), 6))),
            (7, 27, sum(split(d, t) for t in choose(range(n), 7)))):
        if n >= r:
            for i in range(n-r+1):
                modes[pattern << i] = factorial(n-r)*value
    check(all(c[k] == v for k,v in modes.items()), "subset lift")
    if n >= 6:
        check(c[15] % (16*factorial(n-6)) == 0, "divisibility")
    if full:
        check(all(x == modes.get(i,0) for i,x in enumerate(c)), "spurious Fourier mode")
        for word, freq in enumerate(f):
            prediction = sum((-1)**((word & mask).bit_count())*v for mask,v in modes.items())
            check(len(f)*freq == prediction, "inverse transform")
    z = sum(1 << k for k in range(0, n-2, 2))
    zig = (z, z ^ (len(f)-1))
    least = min(f[i] for i in range(len(f)) if i not in zig) - min(f[i] for i in zig)
    most = f[0]-max(f[1:-1])
    check(f[0] == f[-1] and most > 0 and least > 0, "extremal words")
    if full:
        check(f[zig[0]] == f[zig[1]], "complement tie")
    if n == 5:
        check(least == most == 2*cr, "five point gap")
    return cr, least, most, c[3], (c[15] if n >= 6 else 0), (c[27] if n >= 7 else 0), f[-1]


def order_types(blob):
    reps = loads(blob)
    check(len(reps) == 135, "fixture size")
    atlas = {n:{} for n in (5,6,7)}
    for pts in reps:
        check(len(pts) == 7 and all(len(p)==2 and all(type(x) is int for x in p) for p in pts),
              "coordinate format")
        for n in atlas:
            for t in choose(pts, n):
                name = key(n, signs(t))
                if n == 7:
                    check(name not in atlas[n], "duplicate type")
                atlas[n].setdefault(name,t)
    for n, data in atlas.items():
        raw, possible = upper_atlas(n)
        check(possible == set(data), "coverage")
        rows = [spectral(p, True) for p in data.values()]
        gaps = min(r[1] for r in rows), min(r[2] for r in rows)
        check(gaps == {5:(2,2), 6:(6,2), 7:(12,12)}[n], "gap range")
        print("atlas", n, "normalized", raw, "types", len(rows), "words", len(rows) << (n-2),
              "min gaps", gaps)
        if n == 5:
            check({r[0] for r in rows} == {1,3,5}, "convex counts")
        def bounds(k, expected):
            vals = [Q(r[k], r[3]) for r in rows]
            check((min(vals),max(vals)) == expected, "ratio range")
            for v in expected:
                j = vals.index(v)
                print(" W"+("4" if k == 4 else "22")+"/W2", str(v), "row", j+1,
                      "cr W2 W4 W22", rows[j][0], *rows[j][3:6])
        if n == 6:
            low = min(planar_six(signs(p)) for p in data.values())
            print(" planar six lower entropy", low, "/", UNIT)
            bounds(4, (Q(-3,4),Q(2,3)))
            check(any(r[4] == 96 and r[0] == 9 for r in rows), "upper witness")
            check(any(r[4] == -48 and r[0] == 4 for r in rows), "lower witness")
        if n == 7:
            bounds(4, (Q(-6,11),Q(32,69)))
            bounds(5, (Q(-1,3),Q(17,33)))
            neg = [(i+1,r[5]) for i,r in enumerate(rows) if r[5] < 0]
            check(len(neg)==4 and min(v for _,v in neg)==-144, "negative split")
            print(" negative W22", neg)
            reject("wrong split multiplicity", lambda: check(neg[0][1]//2 == neg[0][1], "factor two"),
                   "factor two")
    reject("collinearity", lambda: signs([(1,3),(2,4),(0,2)]), "singular triple")
    reject("duplicate reflection", lambda: check(key(7, signs(reps[0])) !=
           key(7, signs([(-x,y) for x,y in reps[0][::-1]])), "equivalent"), "equivalent")


# Geometry, circulation and the entropy identity
CUBE = tuple(product((0,1), repeat=3))  # x, y, z
CYCLES = {t for t in choose(range(12),3) if max((b-a)%12 for a,b,_ in rot(t)) < 6}
LEGAL = {r for t in CYCLES for r in rot(t)}


def active(h):
    x,y,z = h
    return (x, 3-y, 4+z, 7-x, 8+y, 11-z)


def decompose():
    # Keep exactly triples having a disjoint legal partner at the same corner.
    groups = {}
    for h in CUBE:
        live = set(active(h))
        parts = {t for t in CYCLES if set(t) <= live and tuple(sorted(live-set(t))) in CYCLES}
        check(len(parts) == (8 if len(set(h)) == 1 else 4), "corner cover")
        groups[h] = parts
    check(len(CYCLES)==40 and len(LEGAL)==120 and
          Counter(t for g in groups.values() for t in g)==Counter(CYCLES), "cycle partition")
    return groups


GROUP = decompose()


def validate(flow, target):
    incoming, outgoing, used = Counter(), Counter(), Counter()
    for t, weight in flow.items():
        check(weight > 0, "positive support")
        for i,j,k in rot(t):
            used[i] += weight
            outgoing[i,j] += weight
            incoming[j,k] += weight
    check(used==target and sum(used.values())==sum(target.values()), "bad marginal")
    check(incoming==outgoing, "bad circulation")


def shannon():
    check(LEGAL=={t for t in permutations(range(12),3) if angular(t,6)}, "angle rule")
    rows = defaultdict(list)
    for h, cycles in GROUP.items():
        # One unit here is 1/24 of total path length.
        amount = 8//len(cycles)
        validate(dict.fromkeys(cycles, amount), Counter(dict.fromkeys(active(h), 4)))
        for t in cycles:
            for i,j,k in rot(t):
                rows[i,j].append((h, amount))
    expected = Counter()
    for i in range(3):
        for sign in (0,1):
            def atom(bits, num=2):
                b = tuple(j ^ sign for j in bits)
                return (b[i:]+b[:i],num)
            a = atom((1,1,1),1)
            b = atom((1,0,1))
            c = atom((1,1,0))
            d = atom((1,0,0))
            for row in ((a,a), (b,a,a), (b,a,a), (b,c,a,a), (d,b), (d,d,c,c)):
                expected[tuple(sorted(row))] += 1
    actual = Counter(tuple(sorted(row)) for row in rows.values() if len(row)>1)
    check(len(rows)==48 and actual==expected, "formal entropy rows")
    bad = dict.fromkeys(GROUP[CUBE[0]], 1)
    bad[min(bad)] += 1
    reject("corrupt corner", lambda: validate(bad, Counter(dict.fromkeys(active(CUBE[0]),4))),
           "bad marginal")
    print("cycle partition", len(LEGAL), len(CYCLES), "symbolic branching rows", actual.total())


# Directed graph computations on two-letter states
def components(ts):
    adj = defaultdict(set)
    for t in ts:
        for i,j,k in rot(t):
            adj[i,j].add((j,k))
    todo = set(adj)
    result = []
    while todo:
        seen = set()
        frontier = [min(todo)]
        while frontier:
            state = frontier.pop()
            if state not in seen:
                seen.add(state)
                frontier.extend(adj[state]-seen)
        check(seen <= todo and all(adj[p] <= seen for p in seen), "SCC partition")
        # Every edge is on a directed triangle, so reachability is symmetric.
        result.append(seen)
        todo -= seen
    return result


def connected(hs):
    seen = {min(hs)}
    while True:
        new = {b for a in seen for b in hs if sum(i!=j for i,j in zip(a,b))==1} - seen
        if not new:
            return seen==hs
        seen |= new


def advance(i,j):
    return (j//2-i//2)%6


def endpoints(comps, h):
    # Last three emitted letters of the tour are the forced closing triangle.
    choices = sorted(r for t in GROUP[h] for r in rot(t))
    for triples in product(choices, repeat=len(comps)):
        if not all(sum(t[:2] in comp for t in triples)==1 for comp in comps):
            continue
        a,b = triples[0][:2]
        e,f = triples[-1][1:]
        if advance(a,b)<2 or advance(e,f)<2 or advance(a,f)%2==0:
            continue
        if len(comps)==2:
            seam = triples[0][1:]+triples[1][:2]
            if seam[:3] not in LEGAL or seam[1:] not in LEGAL:
                continue
        return triples
    raise ArithmeticError("missing endpoint-compatible seam")


def rounded(m, counts):
    # counts = (mx,my,mz), not raw p counts.
    mass = {h:prod(c if bit else m-c for c,bit in zip(counts,h)) for h in CUBE}
    heavy = max(CUBE, key=mass.get)
    flow = {}
    for h, group in GROUP.items():
        number = mass[h]//(m*m*(len(group)//2))
        if number:
            flow.update(dict.fromkeys(group,number))
    capacity = Counter()
    for h in CUBE:
        for a in active(h):
            capacity[a] += mass[h]
    check(all(c%(m*m)==0 for c in capacity.values()), "nonintegral bin")
    return flow, heavy, Counter({i:c//(m*m) for i,c in capacity.items()})


def supports():
    strata = Counter()
    subsets = Counter()
    pairs = 0
    for size in range(1,9):
        for sub in choose(CUBE,size):
            hs = set(sub)
            if not connected(hs):
                continue
            cc = components(set.union(*(GROUP[h] for h in sub)))
            count = len(cc)
            subsets[count] += 1
            if prod(len(set(col)) for col in zip(*sub))==size:
                strata[count] += 1
            for h in sub:
                endpoints(cc,h)
                pairs += 1
    check(strata == {1:15, 2:12} and subsets == {1:155, 2:12} and pairs==728, "cube atlas")
    check(128**3 >= 2*128**2*4**3, "modal threshold")
    print("SCC strata", sorted(strata.items()), "connected subsets", sorted(subsets.items()),
          "rooted cases", pairs)
    broken, _, _ = rounded(9,(0,4,4))
    check(len(components(broken)) == 3, "floor witness")
    reject("floor preserves SCC bound", lambda: check(len(components(broken))<=2, "three SCCs"),
           "three SCCs")
    check(not rounded(6,(3,3,3))[0], "empty floor witness")
    check(area((100,10),(-100,-20),(-1,-2))==-630, "step six witness")
    reject("diameter step", lambda: check((0,6,8) in LEGAL, "unsafe step"), "unsafe step")


# Logs always have argument >= 1. Scale each log separately before multiplying.
UNIT = 10**18
TERMS = 20


@cache
def mantissa(a,b):
    # 1 <= a/b <= 2. Each partial summand loses < 1 unit. Tail < 1 unit.
    check(b <= a <= 2*b, "log reduction")
    r, s = a-b, a+b
    top, bot = 2*UNIT*r, s
    low = 0
    for odd in range(1,2*TERMS,2):
        low += top//(bot*odd)
        top *= r*r
        bot *= s*s
    return low, low+TERMS+1


@cache
def logpair(a,b=1):
    check(a>=b>0, "log domain")
    k = a.bit_length()-b.bit_length()
    if (b << k)>a:
        k -= 1
    return tuple(m+k*r for m,r in zip(mantissa(a,b<<k), mantissa(2,1)))


@cache
def binary_mass(i,j,side):
    if not i or not j:
        return 0
    return i*logpair(i+j,i)[side] + j*logpair(i+j,j)[side]


def upper(box):
    # Fixed denominator avoids any rescaling when bisecting a single axis.
    den = 1 << 14
    lo = tuple(l for l,_ in box)
    comp = tuple(den-r for _,r in box)
    a = prod(lo)+prod(comp)
    power = den**3
    gain = 0
    for left,right in box:
        center = min(right, max(left,den//2))
        gain += binary_mass(center,den-center,1)*den**2
    cost = (power+8*a)*logpair(2)[0]
    for u,v in ((lo,comp),(comp,lo)):
        for i in range(3):
            j,k = (i+1)%3,(i+2)%3
            cost += u[i]*binary_mass(den*u[j], v[j]*u[k], 0)
    return -((cost-gain)//power)


def intervals():
    # All coordinates use 1/16384. The initial sorted grid covers the closed F.
    den = 1<<14
    step = den//16
    pending = [tuple((step*i,step*(i+1)) for i in cell)
               for cell in combinations_with_replacement(range(16),3)]
    leaves = []
    while pending:
        box = pending.pop()
        (a,b),(c,d),(e,f) = box
        if a>d or c>f or a+e>den:
            continue
        if b<=step and 7*step<=c and d<=9*step and 15*step<=e:
            continue
        u = upper(box)
        if u<0:
            leaves.append((u,box))
            continue
        i = max(range(3), key=lambda j: box[j][1]-box[j][0])
        x,y = box[i]
        check(y-x>=2, "unresolved interval")
        mid = (x+y)//2
        for half in ((x,mid),(mid,y)):
            pending.append(box[:i]+(half,)+box[i+1:])
    worst, where = max(leaves)
    check(len(leaves)==3043 and worst*10**9 < -5017*UNIT, "exterior bound")
    print("outside analytic box", len(leaves), "max upper", worst, "/", UNIT,
          "at", where, "/", den)


def analytic():
    t = 2*TERMS+1
    check(18*UNIT < 8*t*3**t, "series tail")
    L,H = logpair(2)
    b = Q(1,16)
    top, low = Q(1,2)+b,Q(1,2)-b
    gain = (1+b)*b/2 + 4*b*top
    penalty = 8*low*(1-b)*Q(L,UNIT)
    check(Q(1,2*top*low) <= Q(25,12), "entropy curvature")
    square = -4*(1-b)+Q(25,12)
    check(gain==Q(89,512) and penalty>13*gain and square==Q(-5,3), "central bound")
    check(5045378**4 < 648*10**24 < 5045379**4, "fourth root")
    check(binary_mass(1,9999,0)*10000 > 10*9999*H, "concavity shortcut")
    print("local coefficients", str(gain), "penalty >=", str(penalty), "quadratic", str(square))
    intervals()


def tour(counts, close):
    # Splice whole directed triangles, keeping one prescribed return to the root.
    left = counts.copy()
    left[min(rot(close))] -= 1
    check(min(left.values())>=1, "reserved copy")
    states = [close[:2]]
    while left:
        visit = {pair:i for i,pair in enumerate(states)}
        found = next((r for t in left for r in rot(t) if r[:2] in visit), None)
        check(found is not None, "unreachable triangle")
        k = visit[found[:2]]
        states[k:k] = [r[:2] for r in rot(found)]
        t = min(rot(found))
        left[t] -= 1
        if not left[t]:
            del left[t]
    states[-1:] = [r[:2] for r in rot(close)]
    labels = tuple(x for x,y in states)
    check(labels[:2]==close[:2] and labels[-2:]==close[1:], "closing excursion")
    check(Counter(zip(labels, labels[1:]+labels[:1], labels[2:]+labels[:2]))
          == Counter({r:c for t,c in counts.items() for r in rot(t)}), "tour multiplicity")
    return labels


def peel(groups, sectors, direction):
    # Directed tangent by exhaustive half-plane tests.
    rest = set().union(*groups)
    s,t = sectors
    def supports_edge(a,b):
        return all(direction*area(a,b,c)>0 for c in rest-{a,b})
    start = next((a for a in groups[s] if any(supports_edge(a,b) for b in groups[t])), None)
    check(start is not None, "missing hull edge")
    word = [start]
    rest.remove(start)
    while rest:
        tip = next((p for p in sorted(rest) if supports_edge(word[-1],p)), None)
        check(tip is not None, "no tangent")
        word.append(tip)
        rest.remove(tip)
    check(word[1] in groups[t], "wrong tangent")
    return word[::direction]


def verify_path(all_points, path):
    check(len(path)==len(all_points)==len(set(path)) and set(path)==all_points, "not bijective")
    check(all(area(*t)>0 for t in zip(path,path[1:],path[2:])), "failed splice")


def live(m, counts, extra):
    flow,h,cap = rounded(m, counts)
    cc = components(flow)
    tail = endpoints(cc,h)
    labels = ()
    for close in tail:
        comp = next(c for c in cc if close[:2] in c)
        labels += tour({t:v for t,v in flow.items() if t[:2] in comp}, close)
    check(all(t in LEGAL for t in zip(labels,labels[1:],labels[2:])), "illegal seam")
    check(Counter(labels)<=cap and 0<=6*m-len(labels)<120, "overdraw")
    # Very thin point clouds on opposite parabolic arcs. Slopes k are strictly increasing.
    parts = [[] for _ in range(12)]
    leftover = [[] for _ in range(6)]
    n = 6*m+12+extra
    k = 100*n
    for i in range(6):
        for j in (i,i+6):
            s = j//2
            sign = 1 if s<3 else -1
            reserve = (2+(extra if s==0 else 0)) if j%2==0 else 0
            for z in range(cap[j]+reserve):
                k += 1
                pt = (sign*k,sign*k*k)
                (parts[j] if z<cap[j] else leftover[s]).append(pt)
    universe = {p for g in parts+leftover for p in g}
    check(len(universe)==n, "input cardinality")
    for i in range(0,6,2):
        lower = parts[i]+parts[i+6]
        higher = parts[i+1]+parts[i+7]
        check(len(lower)==len(higher)==m and max(abs(x) for x,_ in lower) <
              min(abs(x) for x,_ in higher), "median cut")
    core = [parts[i].pop() for i in labels]
    for j,g in enumerate(parts):
        leftover[j//2].extend(g)
    s,t = labels[0]//2, labels[-1]//2
    def pool(index):
        return [row if (i-index)%2==0 else [] for i,row in enumerate(leftover)]
    before = peel(pool(s), ((s-2)%6,(s-4)%6), -1)
    after = peel(pool(t), ((t+2)%6,(t+4)%6), 1)
    word = before+core+after
    verify_path(universe, word)
    check(all(area((0,0),a,b)>0 for a,b in zip(core,core[1:])), "origin side")
    if "duplicate endpoint" not in traps:
        reject("duplicate endpoint", lambda: verify_path(universe,word[:-1]+word[:1]), "not bijective")
    return n-2


def live_cases():
    turns = 0
    residues = set()
    for i,shape in enumerate(product(range(3),repeat=3)):
        m = 128+i%2
        extra = (i//2)%6
        counts = tuple((0,m//2,m)[s] for s in shape)
        t = live(m,counts,extra)
        turns += t
        residues.add((t+2)%12)
    turns += live(131,(1,129,51),5)
    check(len(residues)==12, "residue coverage")
    print("spanning paths", 28, "turns", turns, "residue classes", len(residues))


# Fixed-origin benchmarks
def angular(t, half):
    return all(0 < (b-a)%(2*half) < half for a,b,c in rot(t))


def clusters():
    letters = dict(zip("ABCDEF", (0,2,4,7,9,11)))
    rules = {"".join(t) for t in product(letters, repeat=3)
             if angular(tuple(letters[i] for i in t), 6)}
    merge = str.maketrans("AF","UU")
    words = {t.translate(merge) for t in rules}
    check(len(rules)==24 and words=={u for t in ("UBD","UCD","UCE","BCE","BDE")
                                   for u in rot(t)}, "cluster language")
    blocks = {t for t in words if "U" in t and (("B" in t)==("D" in t))}
    links = {(a,b) for a,b in permutations(blocks,2) if
             a[1:]+b[0] in words and a[-1]+b[:2] in words}
    check(links=={("UBD","UCE"),("UCE","BDU"),("BDU","CEU"),("EUC","DUB")}
          and len(blocks)==6, "phase transitions")
    check(all(a[1:]+a[0] in words and a[-1]+a[:2] in words for a in blocks), "loops")
    @cache
    def count(last,nb,nc):
        if nb+nc==0:
            return 1
        return sum(count(t,nb-("B" in t),nc-("C" in t)) for t in blocks
                   if (not last or last==t or (last,t) in links)
                   and nb>=("B" in t) and nc>=("C" in t))
    check(all(count("",m,m)==m*m+3 for m in range(1,33)), "cluster polynomial")
    small = ["".join(t) for t in permutations(letters)
             if all("".join(t[i:i+3]) in rules for i in range(4))]
    check("ACEBDF" in small and len(small)==8, "permutation witness")
    reject("exact periodic count", lambda: check(len(small)==2, "extra words"), "extra words")
    check(4762203**3 < 108*10**18 < 4762204**3, "cube root")
    print("fixed origin", len(rules), "triples", len(small), "paths at m=1, factor m^2+3")


def hankel():
    steps = range(2,6)
    matrix = [[int(angular((0,i,i+j),6)) for j in steps] for i in steps]
    check(sum(map(sum,matrix))==10 and all(matrix[i][j] == (i+j>=3)
          for i,j in product(range(4),repeat=2)), "Hankel transfer")
    # Newton identities, leading coefficient first.
    powers = matrix
    poly, traces = [1], []
    for k in range(1,5):
        traces.append(sum(powers[i][i] for i in range(4)))
        term = -sum(a*t for a,t in zip(poly,traces[::-1]))
        check(term%k==0, "nonintegral coefficient")
        poly.append(term//k)
        powers = [[sum(a*b for a,b in zip(r,c)) for c in zip(*matrix)] for r in powers]
    check(poly==[1,-2,-3,1,1], "Hankel polynomial")
    lo,hi = Q(2879385,10**6),Q(2879386,10**6)
    def cubic(x):
        return (x-3)*x*x+1
    check(cubic(lo)<0<cubic(hi) and Q(4167555,10**6)<12/hi<12/lo<Q(4167557,10**6),
          "Perron bound")
    check(len(components(CYCLES))==1, "lift connectivity")
    print("Hankel charpoly", poly, "12/rho in (4.167555,4.167557)")


def quantiles():
    q = 20
    half = q+4
    a,b,d,e = 0,2,half+1,half+3
    cs, fs = range(4,half), range(half+4,2*half)
    flow = {(a,b,d):2280, (b,d,e):2280}
    for i,c in enumerate(cs):
        flow[a,c,e] = 247
        for j,f in enumerate(fs):
            if i>j:
                flow[a,c,f] = 12
            if i<j:
                flow[c,e,f] = 12
    for f in fs:
        flow[b,d,f] = 247
    bins = Counter(dict.fromkeys([a,b,d,e],9500))
    bins.update(dict.fromkeys([*cs,*fs],475))
    validate(flow,bins)
    check(all(angular(t,half) for t in flow), "quantile geometry")
    comps = components(flow)
    check(len(comps)==2 and not any((d,a) in s and (cs[0],e) in s for s in comps)
          and angular((d,a,cs[0]),half) and angular((a,cs[0],e),half), "quantile seam")
    reject("reversed bin order", lambda: check(angular((a,cs[0],fs[1]),half),"outside"),"outside")
    rows = defaultdict(list)
    for t,weight in flow.items():
        for i,j,k in rot(t):
            rows[i,j].append(weight)
    check(len(rows)==504 and len(flow)==422, "quantile support")
    total = bins.total()
    def net(side):
        part = sum(v*logpair(total,v)[side] for v in bins.values())
        cond = sum(v*logpair(sum(row),v)[1-side] for row in rows.values() for v in row)
        return Q(part-cond, total*UNIT)
    lower, upper_bound = net(0), net(1)
    barrier = Q(3*logpair(6)[0]-logpair(2)[1],3*UNIT)
    check(Q(1559668081294,10**12)<lower<=upper_bound<Q(1559668081295,10**12)<
          Q(1560710,10**6)<barrier, "quantile certificate")
    reject("truncated ceiling", lambda: check(lower<=Q(1559668,10**6), "inward"), "inward")
    print("q20 transitions",3*len(flow),"states",len(rows),"log base in (1.559668081294,1.559668081295)")


def stress():
    # Only coordinates and reported target counts are inputs to this independent DP.
    pin = [(100001,2998),(-53456,84609),(-45655,-89080),(200002,11996),
           (-111249,166707),(-87860,-180182),(300003,26994),(-174238,245805),
           (-124869,-274284),(400004,47992),(-242423,321903)]
    base = [(0,0),(2,14),(4,285),(6,10010),(8,10024)]
    clouds = [
        [(0,1),(2,7),(2,8),(3,0),(3,8),(4,6),(6,0),(9,2)],
        [(-23,-58),(0,0),(9974,9891),(10000,10000),(20000,40000),
         (30000,90000),(40000,160000),(50000,250000)],
        *(pin[:k] for k in range(8,12)),
        base+[(1,912275),(3,912289),(5,912665),(7,912679)],
        base+[(1,1102750),(3,1102764),(5,1103035),(7,1112760),(9,1112774)],
        [(-20,10004),(-10,10001),(0,10000),(10,10001),
         (-29,-10009),(-19,-10004),(-9,-10001),(1,-10000),(11,-10001)],
        [(-30,10009),(-20,10004),(-10,10001),(0,10000),(10,10001),
         (-29,-10009),(-19,-10004),(-9,-10001),(1,-10000),(11,-10001)]]
    totals = [1826,1666,912,4437,24704,151003,10021,56024,6927,40850]
    print("stress n cr min-gap max-gap all-left")
    for i,points in enumerate(clouds):
        n = len(points)
        cr,g1,g2,_,_,w22,all_l = spectral(points,False)
        check(all_l == totals[i] and all_l*(1<<(n-2))>factorial(n), "stress input")
        if i<2:
            check(w22 == (3072,2560)[i], "eight point split")
        print(n, cr, g1, g2, all_l)


def planar_six(d):
    """Full left-turn language on six equal, sufficiently small GP clusters."""
    flow = {t:3000 for t,s in d.items() if s>0}
    check(len(components(flow))==1, "planar SCC")
    target = logpair(60000,24006)[1]

    def rewards(f):
        rows = Counter()
        for t,m in f.items():
            rows[t[:2]] += m
        return {t:logpair(rows[t[:2]],m)[0] for t,m in f.items()}

    def value(f):
        return sum(f[t]*v for t,v in rewards(f).items())//180000

    # Search is only a witness finder. Validate its final flow independently.
    moves = []
    for k in range(3,7):
        for cycle in permutations(range(6),k):
            if min(cycle)!=cycle[0]:
                continue
            seq = cycle+cycle[:2]
            use = set(zip(seq,seq[1:],seq[2:]))
            if use <= flow.keys():
                moves.append({t:30*(t in use)+2*k-5*sum(i in cycle for i in t) for t in flow})
    for _ in range(100):
        if value(flow)>target:
            break
        g = rewards(flow)
        def dot(m):
            return sum(g[t]*m[t] for t in m)
        move = max(moves, key=lambda m:abs(dot(m)))
        sign = 1 if dot(move)>0 else -1
        candidates = [{t:v+sign*k*move[t] for t,v in flow.items()} for k in (1,4,16,32,64,96,128)]
        flow = max((f for f in candidates if min(f.values())>0), key=value, default=flow)
    out, inc, counts = Counter(), Counter(), Counter()
    for (a,b,c),v in flow.items():
        check(v>0 and d[a,b,c]==1, "planar support")
        out[a,b] += v
        inc[b,c] += v
        counts[a] += v
    check(inc==out and counts==dict.fromkeys(range(6),30000), "planar flow")
    lower = value(flow)
    check(lower>target, "planar log bound")
    return lower


def profiles():
    for counts, size, uses in [((5,6,7),26208,24), ((0,12,0),41472,72)]:
        f,_,cap = rounded(12,counts)
        check(sum(prod(cap[i] for i in t) for t in LEGAL)==size, "profile products")
        check(3*sum(f.values())==uses and len(components(f))==2, "source profile")
    print("two 84-point profiles checked by bin counts")


def main():
    tree = parse(Path(__file__).read_bytes())
    check(not any(isinstance(x,Assert) for x in walk(tree)), "assertion node")
    check(not any(isinstance(x,Constant) and isinstance(x.value,(float,complex)) for x in walk(tree)),
          "inexact literal")
    data = (Path(__file__).resolve().parent / "ots7_135_reps.json").read_bytes()
    digest = sha256(data).hexdigest()
    check(digest=="e6321f2502ffcbb590b0ac854d78fc2e6dba409ab0c3f7b011500c1bf08a1070",
          "fixture bytes")
    print("fixture sha256", digest)
    shannon()
    analytic()
    supports()
    profiles()
    live_cases()
    order_types(data)
    clusters()
    hankel()
    quantiles()
    stress()
    check(len(traps)>=5, "missing negative controls")
    print("traps", len(traps), ", ".join(traps))
    print("PASS: repaired claims and counterexamples")


if __name__ == "__main__":
    main()
