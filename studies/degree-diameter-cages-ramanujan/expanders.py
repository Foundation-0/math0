"""Exact generators for benchmark interconnects and voltage covers."""
from hashlib import shake_256
from itertools import product
from math import isqrt, comb
from fractions import Fraction
from functools import lru_cache
from graph_core import need, digest, adjacency, claims, measures, write, RES
from spectra import signed_poly, primitive, trim, sturm, largest, derivative


def cayley(identity, gens, mul, order):
    need(len(set(gens)) == len(gens) and identity not in gens, "generators")
    verts = [identity]
    idx = {identity:0}
    arcs = set()
    for i,u in enumerate(verts):
        for g in gens:
            v = mul(u,g)
            if v not in idx:
                idx[v] = len(verts)
                verts.append(v)
            arcs.add((i,idx[v]))
    need(len(idx) == order and len(arcs) == order*len(gens), "group order")
    need(all((j,i) in arcs and i!=j for i,j in arcs), "inverse closure")
    return sorted([i,j] for i,j in arcs if i<j)


def lps():
    p,q = 5,13
    root = 5
    need(root**2 % q == q-1, "sqrt(-1)")

    def norm(a,b,c,d):
        need((a*d-b*c)%q, "singular")
        z = next(t for t in (a,b,c,d) if t%q)
        return tuple(t*pow(z,-1,q)%q for t in (a,b,c,d))

    def mul(u,v):
        a,b,c,d = u
        e,f,g,h = v
        return norm(a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)

    r = isqrt(p)
    gens = [norm(a+root*b, c+root*d, -c+root*d, a-root*b)
            for a,b,c,d in product(range(-r,r+1),repeat=4)
            if a>0 and a%2 and not (b%2 or c%2 or d%2) and a*a+b*b+c*c+d*d==p]
    need(len(gens)==p+1, "quaternion count")
    return cayley((1,0,0,1), gens, mul, q**3-q), dict(family="LPS",p=p,q=q,
        generators=[list(t) for t in gens], group="PGL(2,13)")


def morgenstern():
    # F_4 is encoded in the basis 1,x with x^2=x+1.
    def times(a,b):
        return (a if b&1 else 0) ^ ((0,2,3,1)[a] if b&2 else 0)

    def mul(u,v):
        a,b,c,d = u
        e,f,g,h = v
        return (times(a,e)^times(b,g), times(a,f)^times(b,h),
                times(c,e)^times(d,g), times(c,f)^times(d,h))
    x,L = 2,2
    z = next(k for k in range(4) if times(times(k,k),1^x)==1)
    gens = [tuple(times(z,t) for t in (1,a,times(b,x),1)) for a,b in ((L,L^1),(1,1),(L^1,L))]
    need(all(times(a,d)^times(b,c)==1 for a,b,c,d in gens), "SL condition")
    return cayley((1,0,0,1),gens,mul,60), dict(family="Morgenstern", group="SL(2,4)",
        generators=[list(t) for t in gens], field_modulus=[1,1,1])


def polarity(q):
    pts = [u for u in product(range(q),repeat=3) if next((x for x in u if x),0)==1]
    edges,absolute = [],[]
    for i,x in enumerate(pts):
        for j in range(i,len(pts)):
            if sum(a*b for a,b in zip(x,pts[j]))%q==0:
                if i==j:
                    absolute.append(i)
                else:
                    edges.append([i,j])
    need(len(absolute)==q+1, "conic")
    mat = [absolute[i:i+2] for i in range(0,q+1,2)]
    return sorted(edges+mat), dict(family="ER polarity plus matching", q=q, matching=mat)


def slim(q):
    need(q in (5,13,17), "prime 1 mod 4")
    squares = {i*i%q for i in range(1,q)}
    def idx(a,x,y):
        return (a*q+x)*q+y
    edges = []
    for x,y in product(range(q),repeat=2):
        for t in range(q):
            edges.append([idx(0,x,y),idx(1,t,(y-t*x)%q)])
        for z in range(y+1,q):
            a = int(z-y not in squares)
            edges.append([idx(a,x,y),idx(a,x,z)])
    return sorted(edges), dict(family="MMS",q=q)


def blocks(c):
    return [signed_poly([[(-1)**((a&t).bit_count()%2) for a in row] for row in c["voltage"]])
            for t in range(1<<c["rank"])]


def lift(c):
    w = 1 << c["rank"]
    n = len(c["voltage"])
    return sorted([i*w+a, (j+n)*w+(a^v)] for i,row in enumerate(c["voltage"])
                  for j,v in enumerate(row) for a in range(w)), c


def walsh(rank, seed):
    """Candidate voltage matrix from a SHAKE-256 seed stream, for search only.
    Low bit changes sheet on precisely two perfect matchings."""
    need(1<=rank<=9, "voltage rank")
    rnd = shake_256(f"walsh-{seed}".encode()).digest(100)
    mat = [[2*(rnd[10*i+j] % (1<<(rank-1)))+int((j-i)%10<2)
            for j in range(10)] for i in range(10)]
    return dict(family="Walsh",rank=rank,seed=seed,voltage=mat)


# Shipped rank-7 benchmark matrix, located by the find_lift seed search and
# fixed explicitly here so the recorded graph does not depend on a search
# namespace. Its low bit is one on two disjoint perfect matchings, as in
# walsh(); the remaining bits are the searched high bits.
WALSH_7_VOLTAGE = [
    [117, 99, 2, 92, 40, 70, 74, 92, 66, 74],
    [14, 81, 97, 74, 118, 126, 80, 94, 78, 94],
    [8, 120, 95, 73, 18, 14, 106, 24, 60, 112],
    [20, 86, 64, 119, 7, 122, 2, 120, 34, 20],
    [22, 104, 10, 40, 85, 31, 70, 108, 40, 112],
    [16, 98, 56, 116, 98, 93, 29, 18, 56, 108],
    [14, 94, 80, 116, 106, 34, 47, 99, 120, 118],
    [82, 2, 56, 96, 40, 108, 86, 45, 23, 126],
    [48, 26, 72, 30, 112, 62, 32, 80, 55, 49],
    [59, 20, 60, 58, 88, 66, 28, 28, 56, 109]]


def find_lift(rank, start, stop):
    for seed in range(start, stop):
        c = walsh(rank,seed)
        for t in range(2,1<<rank):
            poly = signed_poly([[(-1)**((a&t).bit_count()%2) for a in row]
                                for row in c["voltage"]])[::2]
            if any(sum(v*comb(i,j)*36**(i-j) for i,v in enumerate(poly) if i>=j)<0
                   for j in range(len(poly))):
                break
        else:
            return seed
    return None


def squarefree(p):
    """Monic gcd and square-free part over Q via exact Euclid."""
    def div(a,b):
        a = [Fraction(x) for x in a]
        q = [Fraction(0)]*max(0,len(a)-len(b)+1)
        while len(a)>=len(b):
            j = len(a)-len(b)
            c = a[-1]/b[-1]
            q[j] = c
            for i,x in enumerate(b):
                a[i+j] -= c*x
            trim(a)
        return q,a
    a,b = p,derivative(p)
    while b:
        a,b = b,div(a,b)[1]
    sf,r = div(p,[x/Fraction(a[-1]) for x in a])
    need(not r and all(x.denominator==1 for x in sf), "squarefree")
    return [int(x) for x in sf]


@lru_cache(maxsize=1)
def mss():
    # K4,4. Switching along a spanning tree sets row 0 and column 0 positive.
    def matrix(mask):
        return [[(mask >> (3*(i-1)+j-1))&1 if i and j else 0 for j in range(4)] for i in range(4)]
    polys = [signed_poly([[1-2*v for v in row] for row in matrix(m)]) for m in range(512)]
    def mean(prefix,k):
        p = list(map(sum,zip(*polys[prefix::1<<k])))
        need(all(x%(512>>k)==0 for x in p), "average integrality")
        return [x//(512>>k) for x in p]
    prefix,path = 0,[]
    parent = mean(0,0)
    need(parent[::2] == [24,-96,72,-16,1], "matching polynomial")
    for k in range(9):
        choices = [mean(prefix+b*(1<<k),k+1) for b in (0,1)]
        need([2*x for x in parent] == [x+y for x,y in zip(*choices)], "interlacing average")
        bounds = [largest(sturm(squarefree(p)),4,28) for p in choices]
        pick = int(bounds[1][1] < bounds[0][1])
        # A child with smaller largest root has the requisite upper bound.
        need(choices[0]==choices[1] or bounds[pick][1]<=bounds[1-pick][0], "unresolved comparison")
        path.append(dict(children=choices, bit=pick))
        prefix += pick*(1<<k)
        parent = choices[pick]
    return dict(family="MSS",rank=1,voltage=matrix(prefix), path=path)


CASES = {"lps_5_13":lps, "morgenstern_4":morgenstern,
         "mss_k44":lambda:lift(mss()), "walsh_128":lambda:lift(
             dict(family="Walsh",rank=7,voltage=WALSH_7_VOLTAGE))}
for _q in (11,13,17,19):
    CASES[f"polarity_{_q}"] = lambda q=_q:polarity(q)
for _q in (5,13,17):
    CASES[f"slim_{_q}"] = lambda q=_q:slim(q)


def source(name):
    edges, c = CASES[name]()
    base = dict(scope="spectral benchmark")
    if name in RECORDS:
        need(1+max(v for _,v in edges)==RECORDS[name],"diameter-two order")
        base = dict(category="general",order=RECORDS[name],
                    url="https://leapsinbounds.org/families/degree-diameter/")
    return dict(id=name, label="N0", construction=c, directed=False, edges=edges,
                n=1+max(v for _,v in edges), baseline=base)


def verify_special(doc):
    other = {k:v for k,v in doc.items() if k!="claims"}
    need(digest(other)==digest(source(doc["id"])), "expander construction")


def proof_inputs(doc):
    c = doc["construction"]
    if c.get("kind") == "graph6":
        from graph_core import ROOT,load
        perms = load(ROOT/"cages_src"/"automorphisms.json").get(doc["id"])
        if perms:
            n = doc["n"]
            edges = {tuple(e) for e in doc["edges"]}
            for p in perms:
                need(sorted(p)==list(range(n)) and all(type(x) is int for x in p), "permutation")
                need(all(tuple(sorted((p[i],p[j]))) in edges for i,j in edges), "edge image")
            seen,reps = set(),[]
            for i in range(n):
                if i not in seen:
                    orbit = [i]
                    seen.add(i)
                    for x in orbit:
                        for p in perms:
                            if p[x] not in seen:
                                seen.add(p[x])
                                orbit.append(p[x])
                    reps.append((i,len(orbit)))
            return None,reps
    if c.get("kind") in ("Loz","Haar"):
        # A Haar graph has two regular orbits. For a balanced bipartite
        # adjacency, both sides have the same traces at each power.
        return None, [(0,doc["n"])]
    if c.get("family") in ("LPS","Morgenstern"):
        return None, [(0,doc["n"])]
    if c.get("family") in ("MSS","Walsh"):
        return blocks(c), None
    return None,None


def generate():
    for name in CASES:
        doc = source(name)
        doc["claims"] = claims(measures(doc,adjacency(doc)))
        write(RES/("degree_diameter" if name in RECORDS else "expanders")/(name+".json"),doc)
        print(name,doc["n"],doc["claims"],flush=True)


def symmetrize(doc):
    # The undirected simple projection forgets direction, identifying digons.
    edges = sorted({(min(u,v),max(u,v)) for u,v in doc["edges"]})
    return dict(id=doc["id"],n=doc["n"],directed=False,edges=[list(e) for e in edges],
                directed_witness_sha256=digest(doc),construction=dict(family="simple projection"))


def spectral_graph(doc):
    if not doc["directed"]:
        return doc, adjacency(doc), *proof_inputs(doc)
    need(doc["id"].startswith("vt_directed_"),"directed spectrum domain")
    simple = symmetrize(doc)
    return simple, adjacency(simple), None, [(0,doc["n"])]


def efh16():
    """Even-order ER graph plus a second copy of the nucleus."""
    def fmul(x,y):
        z = 0
        while y:
            if y&1:
                z ^= x
            y >>= 1
            x <<= 1
            if x&16:
                x ^= 0b10011
        return z
    field = range(16)
    table = [[fmul(i,j) for j in field] for i in field]
    need(all(sorted(row)==list(field) for row in table[1:]),"F16 multiplication")
    pts = [u for u in product(field,repeat=3) if next((x for x in u if x),0)==1]
    edges = []
    for i,(a,b,c) in enumerate(pts):
        for j in range(i,len(pts)):
            x,y,z = pts[j]
            if table[a][x]^table[b][y]^table[c][z]==0:
                edges.append([i,j if i!=j else len(pts)])
    need([i for i,j in edges if j==273]==[i for i,(a,b,c) in enumerate(pts) if a^b^c==0],
         "absolute point line")
    return sorted(edges),dict(family="EFH-Brown",q=16,modulus=[1,1,0,0,1],nucleus=[1,1,1])


CASES["polarity_16"] = efh16
RECORDS = {"polarity_11":133, "polarity_13":183, "polarity_16":274, "polarity_17":307,
           "polarity_19":381, "slim_13":338, "slim_5":50}
