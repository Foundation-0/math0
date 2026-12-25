#!/usr/bin/env python3
"""Independent, exact check of the five-colour certificate. Shares no code with
verify_erdos23_k5.py.

Run without arguments to read ERDOS23_K5_CERT.json next to this file. A single optional argument replaces
the JSON path for negative tests. No graph files or precomputed pattern tables.
"""
import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd
from pathlib import Path

INPUT = Path(__file__).resolve().parent / "ERDOS23_K5_CERT.json"
C = range(5)
BITS = range(2)
FOUR = range(4)
PAIRS = list(combinations(FOUR, 2))
TYPES = list(product(BITS, C))
LOW = Fraction(1, 121)
HIGH = Fraction(1, 4)


def require(test, message):
    if not test:
        raise ValueError(message)


def unique(entries):
    ans = dict(entries)
    require(len(ans) == len(entries), "repeated JSON key")
    return ans


def no_real(token):
    raise ValueError("nonintegral token " + token)


def numbers(a, length):
    require(type(a) is list and len(a) == length and all(type(x) is int for x in a),
            "bad integer vector")
    return tuple(a)


def forbidden(a, b, c):
    # Input in increasing order. Zero stands for a missing short walk.
    if b == 0:
        return False
    if a == 0:
        return b+c <= 4
    return c > a+b or a+b+c in (3, 5, 7, 9)


BAD = {abc for abc in combinations_with_replacement(C, 3) if forbidden(*abc)}
TRI = {abc for abc in product(C, repeat=3) if tuple(sorted(abc)) not in BAD}
INDEX = {q: {flag: i for i, flag in enumerate(
    (s, r, t) for s, r, t in product(BITS, C, C) if (q, r, t) in TRI)}
         for q in C}


def orbit_space():
    # All ordered strings modulo simultaneous bit complement. Encode a 4-set
    # of labels as a mask with bit 0 zero. No vertex-distinctness condition.
    actions = []
    for p in permutations(FOUR):
        pull = [PAIRS.index(tuple(sorted((p[i], p[j])))) for i, j in PAIRS]
        masks = {m: sum((((m >> p[i]) ^ (m >> p[0])) & 1) << i for i in FOUR)
                 for m in range(0, 16, 2)}
        actions.append((pull, masks))
    owner, classes = {}, []
    valid = 0
    for word in product(C, repeat=6):
        a, b, c, d, e, f = word
        if any(tri not in TRI for tri in ((a,b,d), (a,c,e), (b,c,f), (d,e,f))):
            continue
        valid += 1
        for m in range(0, 16, 2):
            if word+(m,) in owner:
                continue
            group = {tuple(word[i] for i in pull)+(masks[m],) for pull, masks in actions}
            require(24 % len(group) == 0, "orbit-stabilizer mismatch")
            for item in group:
                require(item not in owner, "overlapping orbits")
                owner[item] = len(classes)
            classes.append(tuple(sorted(group)))
    require(len(owner) == 8*valid and len(classes) == 1359, "orbit count")
    print("colourings", valid, "ordered with bits", 16*valid, "orbits", len(classes),
          "sizes modulo complement", sorted(Counter(map(len, classes)).items()))
    return owner, classes


def dot(a, b):
    require(len(a) == len(b), "dot product dimensions")
    return sum(x*y for x, y in zip(a, b))


def positive(p):
    # Construct unit lower L and positive diagonal D directly, maintaining
    # both L and L*D and reconstructing the entire packed input.
    lower, weighted = [], []
    for i, row in enumerate(p):
        v, u = [], []
        for j in range(i):
            residual = Fraction(row[j]) - dot(v, weighted[j][:j])
            u.append(residual)
            v.append(residual / weighted[j][j])
        pivot = row[i] - dot(v, u)
        require(pivot > 0, "nonpositive pivot at " + str(i))
        weighted.append(u + [pivot])
        lower.append(v + [1])
    for i, row in enumerate(p):
        for j, a in enumerate(row):
            require(dot(lower[i][:j+1], weighted[j]) == a, "LDL reconstruction")


def integer_basis(columns):
    """Primitive column echelon basis over Q. Every operation is integral."""
    basis = {}
    for vector in columns:
        v = list(vector)
        for i in range(len(v)):
            if v[i] == 0:
                continue
            if i not in basis:
                g = gcd(*v)
                basis[i] = [x//g for x in v]
                break
            b = basis[i]
            s, t = b[i], v[i]
            g = gcd(s,t)
            v = [(s//g)*x-(t//g)*y for x,y in zip(v,b)]
    return basis


def kind(t):
    q = numbers(t, 2)
    require(q in TYPES, "invalid root")
    return q


def decode(path):
    obj = json.loads(path.read_bytes(), object_pairs_hook=unique,
                     parse_float=no_real, parse_constant=no_real)
    require(set(obj) == set("points colours odd_girth bound den cuts mincut stationarity blocks".split()),
            "unexpected certificate fields")
    require(numbers([obj[k] for k in ("points", "colours", "odd_girth")], 3) == (4, 5, 11)
            and obj["bound"] == "1/121", "wrong theorem")
    den = obj["den"]
    require(type(den) is int and den > 0, "bad denominator")
    cuts, minimum, station = defaultdict(list), {}, {}
    for coeff, t, table in obj["cuts"]:
        key = kind(t)
        vec = numbers(table, len(INDEX[key[1]]))
        require(type(coeff) is int and coeff > 0 and set(vec) <= {0,1,2}, "cut data")
        cuts[key].append((coeff, vec))
    for key, coeff in obj["mincut"]:
        q = kind(key)
        require(type(coeff) is int and q not in minimum, "minimum data")
        minimum[q] = coeff
    for key, coeff in obj["stationarity"]:
        q = numbers(key, 3)
        require(q in TRI and q[0] >= q[1] and q not in station and type(coeff) is int, "stationarity data")
        station[q] = coeff
    require((sum(map(len, cuts.values())),len(minimum),len(station)) == (260,8,42), "row counts")
    print("denominator bits", den.bit_length(), "cuts 260 minimum 8 stationarity 42")
    matrices, factors, ranks = {}, {}, []
    for block in obj["blocks"]:
        require(set(block) == {"type","P","R"}, "block fields")
        k = block["type"]
        if k != "pair":
            k = kind(k)
        require(k not in matrices, "duplicate matrix")
        n = 15 if k == "pair" else len(INDEX[k[1]])
        r = len(block["P"])
        require(0 < r <= n and len(block["R"]) == n, "matrix size")
        rect = [numbers(row,r) for row in block["R"]]
        packed = [numbers(row,i+1) for i,row in enumerate(block["P"])]
        require(len(integer_basis(zip(*rect))) == r, "rank deficient R")
        positive(packed)
        # Form R P by visiting each lower-triangular cell exactly once.
        mid = [[0]*r for _ in range(n)]
        for i,row in enumerate(packed):
            for j,entry in enumerate(row):
                for h,vec in enumerate(rect):
                    mid[h][j] += entry*vec[i]
                    if i != j:
                        mid[h][i] += entry*vec[j]
        q = [[dot(row, col) for col in rect] for row in mid]
        require(all(q[i][j] == q[j][i] for i,j in combinations(range(n), 2)), "symmetry")
        matrices[k], factors[k] = q, rect
        ranks.append((n,r))
    require(set(matrices) == set(TYPES) | {"pair"} and sum(r for n,r in ranks)==234, "PSD counts")
    print("PSD", ranks, "positive pivots 234")
    return den, cuts, minimum, station, matrices, factors


def encode(word):
    a,b,c,d,e,f,m = word
    u, v, w = ((m >> i) & 1 for i in (1,2,3))
    t = (u,a)
    i,j = INDEX[a][v,b,d], INDEX[a][w,c,e]
    # Sums of the two labels index unordered label multisets.
    left, right = 5*u+a, 5*(v+w)+f
    rev_left, rev_right = 5*(2-u)+a, 5*(2-v-w)+f
    return (t, i, j, left, right, rev_left, rev_right, f==1,
            f==1 and v==w, (max(a,b),min(a,b),d), c==1 and w==0)


def signed_terms(data, state):
    _,cuts,minimum,station,matrices,_ = data
    t,i,j,l,r,L,R,edge,mono,h,hit = state
    # (intercept,slope) scaled by 8*den. s/2 is the probability of side A.
    total = 0
    same = 0
    for coeff, table in cuts[t]:
        total += coeff
        if edge:
            a,b = table[i],table[j]
            same += coeff*(a*b+(2-a)*(2-b))
    m = minimum.get(t,0)
    s = station.get(h,0)
    pair = matrices["pair"]
    return ((same, -8*total), (4*mono*m, -8*m), (8*hit*s, -16*s),
            (8*matrices[t][i][j], 0), (8*(pair[l][r]+pair[L][R]), 0))


def cycle_faces(owner):
    # Fix a split class 0. All ten other classes alternate. With a split,
    # both bits are available on class 0, independently at every draw.
    avail = [(i,i%2) for i in range(11)] + [(0,1)]
    seen = [set(), set()]
    for indices in product(range(12), repeat=4):
        vs, sides = zip(*(avail[i] for i in indices))
        mask = sum((s^sides[0]) << i for i,s in enumerate(sides))
        lengths = [abs(vs[i]-vs[j]) for i,j in PAIRS]
        word = tuple((2,1,2,3,4,0)[min(d,11-d)] for d in lengths)+(mask,)
        num = owner[word]
        seen[1].add(num)
        if 11 not in indices:
            seen[0].add(num)
    print("C11 ordinary/split-inclusive", *map(len,seen))
    require(tuple(map(len,seen)) == (157,190), "cycle faces")
    return seen[1]


def evaluate(data, classes, face):
    den = data[0]
    totals, tight = [], set()
    for num, group in enumerate(classes):
        parts = [signed_terms(data, encode(w)) for w in group]
        factor = 24//len(group)
        const, slope = [factor*sum(p[k] for row in parts for p in row) for k in range(2)]
        at_low = -(121*const+slope)
        at_high = -(4*const+slope)
        if at_low == 0:
            tight.add(num)
        totals.append((at_low,at_high))
    print("sign violations", sum(a<0 for a,b in totals),sum(b<=0 for a,b in totals),
          "zeros",len(tight))
    require(all(a>=0 and b>0 for a,b in totals), "bad endpoint")
    require(tight == face, "tight set")
    for i, endpoint in enumerate((LOW, HIGH)):
        raw, ix = min((row[i], j) for j,row in enumerate(totals) if row[i])
        exact = Fraction(raw, 24*8*den*endpoint.denominator)
        print("minimum positive mean slack",endpoint,exact,"word",classes[ix][0])
    return totals


def face_rank(groups, face, data):
    # Rebuild the homogeneous constraints with every multiplier and every
    # free symmetric P entry treated as an independent unknown. Exploit
    # sparsity by pivoting first on columns of low support.
    _,cuts,minimum,station,_,rects = data
    sparse = {k:[[(j,v) for j,v in enumerate(row) if v] for row in r]
              for k,r in rects.items()}
    columns = {}
    for k,idx in enumerate(sorted(face)):
        row = Counter()
        for word in groups[idx]:
            t,i,j,l,r,L,R,edge,mono,h,hit = encode(word)
            for n,(_,table) in enumerate(cuts[t]):
                row["cut",t,n] += 121*edge*(1+(table[i]-1)*(table[j]-1))-4
            if t in minimum:
                row["min",t] += 121*mono-2
            if h in station:
                row["station",h] += 121*hit-2
            for tag,x,y in ((t,i,j), ("pair",l,r), ("pair",L,R)):
                for a,u in sparse[tag][x]:
                    for b,v in sparse[tag][y]:
                        row["square",tag,min(a,b),max(a,b)] += u*v
        for key,v in row.items():
            if v:
                columns.setdefault(key,[0]*len(face))[k] = v
    # Primitive integer elimination. Dependent columns reduce to zero.
    order = sorted(columns.values(), key=lambda x: len(x)-x.count(0))
    basis = integer_basis(order)
    rank = len(basis)
    print("tight linear system",len(face),"active columns",len(columns),"rank",rank)
    require(rank == 176, "tight rank")


def cycle(n):
    return [(x,(x+1)%n) for x in range(n)]


def expanded(sizes):
    classes = [j for j,count in enumerate(sizes) for _ in range(count)]
    edges = [(i,j) for i,j in combinations(range(len(classes)),2)
             if (classes[i]-classes[j]) % len(sizes) in (1,len(sizes)-1)]
    return classes, edges


def graph_distances(n, edges):
    # Walk expansion, with no initial distance zero. Independently compute
    # odd girth as the first odd return at any point.
    nbr = [set() for _ in range(n)]
    for i,j in edges:
        require(0<=i<n and 0<=j<n and i!=j and j not in nbr[i], "bad graph")
        nbr[i].add(j)
        nbr[j].add(i)
    dist = [[0]*n for _ in range(n)]
    odd = n+1
    for a in range(n):
        layer = {a}
        for k in range(1,max(4,n)+1):
            layer = {y for x in layer for y in nbr[x]}
            if k<=4:
                for b in layer:
                    if not dist[a][b]:
                        dist[a][b] = k
            if k%2 and a in layer:
                odd = min(odd,k)
        require(dist[a][a] == (2 if nbr[a] else 0), "positive return")
    require(odd>n or odd>=11, "short odd cycle")
    return nbr, dist, (odd if odd<=n else None)


def optimize(nbr, weights):
    # Exhaustive except for a global flip and branches whose already charged
    # monochromatic edges alone exceed the incumbent.
    n = len(nbr)
    unseen = set(range(n))
    seq = []
    while unseen:
        v = max(unseen, key=lambda x:(len(nbr[x]-unseen),len(nbr[x]),-x))
        seq.append((v,sorted(nbr[v]-unseen)))
        unseen.remove(v)
    best = sum(weights)**2
    answers = []
    lab = [0]*n

    def step(k, charged):
        nonlocal best
        if k == n:
            if charged < best:
                answers.clear()
                best = charged
            answers.append(tuple(lab))
            return
        v, prev = seq[k]
        more = [0,0]
        for u in prev:
            more[lab[u]] += weights[u]*weights[v]
        for s in sorted(BITS if k else [0], key=more.__getitem__):
            if charged + more[s] <= best:
                lab[v] = s
                step(k+1,charged+more[s])
    step(0,0)
    return best, answers


def bilinear(q, hist):
    result = sum(a*b*q[i][j] for i,a in hist.items() for j,b in hist.items())
    require(result>=0, "negative square")
    return result


def graph_test(data, owner, totals, name, n, edges, expected, girth, mode,
               weights=None, classes=None):
    # Compare a direct conditional evaluation with a separate sum over V^4.
    # mode 'average' uses the uniform distribution over all optimal cuts.
    # mode 'cycle' uses the 11 lifted single-defect cuts.
    # mode 'probe' deliberately omits the optimal-weight hypothesis.
    den,cuts,minimum,station,Q,_ = data
    V = range(n)
    w = weights if weights else [1]*n
    W = sum(w)
    nbr,dist,odd = graph_distances(n,edges)
    require(odd==girth, name+" girth")
    D, opt = optimize(nbr,w)
    require(D==expected and 121*D<=W*W, name+" min-cut value")
    if mode == "cycle":
        mix = [tuple(((j-i)%11)%2 for j in classes) for i in range(11)]
    else:
        mix = opt
    # One optimal cut for the conditional computations below. On C11[2]
    # deliberately split a twin class.
    chi = mix[0]
    if name == "C11[2]":
        chi = next(b for b in opt if any(b[i]!=b[i+1] for i in range(0,n,2)))
    masses = [[sum(w[j] for j in nbr[i] if b[i]==b[j]) for i in V] for b in mix]
    require(all(dot(w,m)==2*D for m in masses), name+" mixture not optimal")
    residual = [W*sum(col)-2*D*len(mix) for col in zip(*masses)]
    if mode != "probe":
        require(not any(residual), name+" expected constant gradient")
    chosen = [sum(w[j] for j in nbr[i] if chi[i]==chi[j]) for i in V]
    # Label-free conditioning weights for all stationarity columns.
    masks = defaultdict(Counter)
    pair_hist = [Counter(), Counter()]
    used = set()
    cut_sum = root_sum = 0
    checks = 0
    for a,b in product(V,repeat=2):
        mass = w[a]*w[b]
        r = dist[a][b]
        t = (chi[a]^chi[b],r)
        for sign in BITS:
            pair_hist[sign][5*((chi[a]^sign)+(chi[b]^sign))+r] += mass
        ids = []
        flags = Counter()
        for x in V:
            s,z = dist[a][x],dist[b][x]
            h = (max(r,s),min(r,s),z)
            masks[h][a] += mass*w[x]
            j = INDEX[r][chi[x]^chi[a],s,z]
            ids.append(j)
            flags[j] += w[x]
        root_sum += mass*bilinear(Q[t],flags)
        if t in minimum:
            mono_cost = sum(w[x]*w[y] for x,y in edges if chi[x]==chi[y])
            require(mono_cost==D, name+" minimum row")
        used.add(t)
        for coeff,table in cuts[t]:
            vals = [table[i]-1 for i in ids]
            # P(same) = (1 + vals[x]*vals[y])/2 on each (unordered) edge.
            excess2 = sum(w[x]*w[y]*(1+vals[x]*vals[y]) for x,y in edges)-2*D
            require(excess2>=0, name+" random cut cheaper than minimum")
            cut_sum += mass*coeff*excess2
            checks += 1
    pair_sum = sum(bilinear(Q["pair"],hist) for hist in pair_hist)
    bad = {}
    stat_sum = 0
    for h,coeff in station.items():
        err = sum(num*residual[i] for i,num in masks[h].items())
        if err:
            bad[h] = Fraction(err,len(mix)*W**5)
        stat_sum += coeff*sum(num*(W*chosen[i]-2*D) for i,num in masks[h].items())
    if mode != "probe":
        require(not bad, name+" stationarity")
    if name == "C11+K1":
        require(bad.get((0,0,0)), "missing isolated-vertex obstruction")
        print(name,"stationarity h000",bad[0,0,0])
    if name == "C11 uneven":
        require(bad and len(opt)==1, "missing unique-minimum obstruction")

    # Direct sum scaled by 8*den*W^6, at F=D/W^2, for the single chi.
    direct = (4*cut_sum+8*(root_sum+pair_sum))*W*W + 8*stat_sum*W
    hist = Counter()
    for a,b,x in product(V, repeat=3):
        m = ((chi[a]^chi[b])<<1) | ((chi[a]^chi[x])<<2)
        wt = w[a]*w[b]*w[x]
        r,s,z = dist[a][b],dist[a][x],dist[b][x]
        for y in V:
            word = (r,s,dist[a][y],z,dist[b][y],dist[x][y],m | ((chi[a]^chi[y])<<3))
            hist[owner[word]] += wt*w[y]
    require(sum(hist.values())==W**4, name+" sampling mass")
    combined = 0
    for idx,count in hist.items():
        lo,hi = totals[idx]
        combined += count*((hi-lo)*W**2+(4*lo-121*hi)*D)
    require(combined==117*24*direct, name+" tuple mismatch")
    if not stat_sum:
        require(direct>=0, name+" negative expectation")
    if 121*D==W*W:
        require(direct==0 and not root_sum and not pair_sum and not cut_sum, name+" equality")
    print(name,"N",n,"odd",odd or "inf","D/W^2",str(D)+"/"+str(W**2),"opt",len(opt),
          "orbits",len(hist),"root cuts",checks,"min types",len(used & minimum.keys()),
          "station failures",len(bad),mode,"one-cut phi sign",(direct>0)-(direct<0))


def stress(data, owner, totals):
    def test(*args):
        graph_test(data,owner,totals,*args)
    for n in range(1,11):
        test("path"+str(n),n,[(i,i+1) for i in range(n-1)],0,None,"average")
    test("K3,4+K1",8,list(product(range(3),range(3,7))),0,None,"average")
    for n in (11,13,15):
        test("C"+str(n),n,cycle(n),1,n,"average")
    test("C11+K1",12,cycle(11),1,11,"probe")
    test("C11+C13",24,cycle(11)+[(a+11,b+11) for a,b in cycle(13)],2,11,"probe")
    test("M20",20,cycle(20)+[(i,i+10) for i in range(10)],2,11,"average")
    for n,k,d in ((11,1,2),(22,10,4)):
        edges = cycle(n)+[(i,i+n) for i in range(n)]+[(i+n,n+(i+k)%n) for i in range(n)]
        test("GP(%d,%d)"%(n,k),2*n,edges,d,11,"average")
    test("Cayley(Z33,+-1,+-3)",33,cycle(33)+[(i,(i+3)%33) for i in range(33)],4,11,"average")
    classes,edges = expanded([2]*11)
    test("C11[2]",22,edges,4,11,"average")
    sizes = [1,1,2,3,1,2,1,2,2,1,2]
    classes,edges = expanded(sizes)
    test("C11 uneven",len(classes),edges,1,11,"probe")
    w = [6//sizes[j] for j in classes]
    test("C11 reweighted",len(classes),edges,36,11,"cycle",w,classes)


def main():
    require(len(sys.argv) <= 2, "usage: independent_verify_k5.py [certificate]")
    require(len(BAD) == 14, "triple count")
    print("forbidden", ' '.join(''.join(map(str,t)) for t in sorted(BAD)))
    owner, groups = orbit_space()
    data = decode(Path(sys.argv[1]) if len(sys.argv)>1 else INPUT)
    face = cycle_faces(owner)
    totals = evaluate(data, groups, face)
    face_rank(groups, face, data)
    stress(data, owner, totals)
    print("PASS")


if __name__ == "__main__":
    main()
