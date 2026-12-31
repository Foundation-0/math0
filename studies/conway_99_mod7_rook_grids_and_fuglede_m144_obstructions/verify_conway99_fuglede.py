"""Exact finite checks for the accompanying report. Python 3, standard library."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import (combinations as pairs_of_size, combinations_with_replacement as multisets,
                       permutations, product)
from math import gcd

checks = 0


def require(condition, tag):
    global checks
    checks += 1
    if not condition:
        raise ArithmeticError(tag)


def pairs(items):
    return pairs_of_size(items, 2)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def mul(x, y):
    # Basis I,A,J
    a, b, c = x
    d, e, f = y
    return (a*d+12*b*e, a*e+b*d-b*e,
            a*f+c*d+2*b*e+14*(b*f+c*e)+99*c*f)


def algebra():
    B = (-3, 1, 0)
    require(tuple(x % 7 for x in mul(B, B)) == (0, 0, 2), "mod seven")
    require(11 % 7 == 4 and 4*4 % 7 == 2 and 99 % 7 == 1, "line")
    require(1+54+44 == 99 and 14+3*54-4*44 == 0, "multiplicities")
    T = (1, 2, -1)
    require(mul(T, T) == (49, 0, 49) and sum(a*b for a,b in zip(T,(1,14,99))) == -70,
            "lift identity")
    K = (27, -9, 1)
    require(mul(K, K) == tuple(63*x for x in K), "projector")
    require(mul(K, (4, 1, 0)) == (0, 0, 0), "eigenspace")
    require(mul(K, (0, 0, 1)) == (0, 0, 0), "augmentation")
    require([7*(36-2*e) for e in (17, 18, 19)] == [14, 0, -14], "edge interval")
    require(4*2 > 7 and 7*6 == 2*21, "short vector saturation")


def lift_ok(c):
    for k in (1, 2, 3):
        z = [(k*x+3) % 7-3 for x in c]
        values = (1, 2, 3, -1, -2, -3)
        for shifts in product(*(range(z.count(a)+1) for a in values)):
            t = sum(z)+7*(sum(shifts[3:])-sum(shifts[:3]))
            changes = [a+b for a,b in zip(shifts, shifts[3:])]
            n = dot(z,z)+dot(changes,(35,21,7))
            odd = sum(x % 2 for x in z)+dot(changes,(-1,1,-1))
            for r in range(-2,3):
                if n+t*t+20*r*t+99*r*r < (odd if (t+r)%2 == 0 else 99-odd):
                    return False
    return True


def words():
    candidates = total = 0
    left = []
    for w in range(1,15):
        for c in multisets(range(1,7), w):
            total += 1
            if (dot(c,c)-sum(c)*sum(c)) % 7:
                continue
            candidates += 1
            if lift_ok(c):
                left.append(c)
    require(total == 38759, "word compositions")
    require(left == [(a,)*7+(7-a,)*7 for a in range(1,4)], "lift survivors")
    require(7*3 % 2 == 1, "a cubic side needs an extra incidence")
    # A local support model and a separate exterior triple design.
    F = [{(i+j)%7 for j in (0,1,3)} for i in range(7)]
    H = [{j for j in range(7) if j not in line} for line in F]
    for side in (H, [{i for i in range(7) if j in H[i]} for j in range(7)]):
        require(all(len(s)==4 for s in side), "four")
        require(all(len(a & b)==2 for a,b in pairs(side)), "saturation")
    require(sum(2-int(j in r) for r in H for j in range(7)) == 70, "paired count")
    require((28-2-8)//2 == 9 and 14-2-9 == 3 and 99-14-70 == 15, "partition")
    lines = {tuple(sorted((a,b,a^b))) for a,b in pairs(range(1,16))}
    require(len(lines)==35 and all(sum(a in l and b in l for l in lines)==1
                                  for a,b in pairs(range(1,16))), "triple design")
    print("words", total, "quadratic", candidates, "survivors", len(left))
    perm = [0,1,2,4,3,5,6,8,7,9,10,12,11,14,15,13]
    design = lines | {tuple(sorted(perm[i] for i in line)) for line in lines}
    require(len(design)==70 and all(sum(a in l and b in l for l in design)==2
                                   for a,b in pairs(range(1,16))), "simple double design")
    require(all(3*d>12 for d in range(5,7)), "same-side degrees")
    require(2*4>7 and 4+3*3>12, "four-neighbour restrictions")
    require(all(2*b*(b-1)<12*b for b in range(1,7)), "short supports")
    cross = [(i,7+j) for i in range(7) for j in H[i]]
    support_model(cross, -4, (15,70,0))
    shape = [(0,i) for i in range(1,5)]+[(1,2),(3,4),(1,5),(3,5),(2,6),(4,6),(5,6)]
    support_model(shape+[(a+7,b+7) for a,b in shape]+[(0,7)], 3, (17,61,7))


def support_model(edges, eigen, expected):
    # Complete all support degrees and common counts, leaving exterior edges unspecified.
    inside = [set() for _ in range(14)]
    for a,b in edges:
        inside[a].add(b)
        inside[b].add(a)
    outside = []
    def deficit(a,b):
        return 2-int(b in inside[a])-len(inside[a]&inside[b])-sum(
            a in block and b in block for block in outside)
    if eigen==3:
        D = [(a,b) for a,b in pairs(AX) if deficit(a,b)]
        require(D==[(1,4),(1,5),(2,3),(2,6),(3,5),(4,6),(5,6)], "same-sign deficits")
        require(all(sum(a in e and b in e for e in D)==deficit(a,b)
                    for a,b in pairs(AX)), "unit deficits")
        require(not any(all((a,b) in D for a,b in pairs(t)) for t in pairs_of_size(AX,3)),
                "triangle-free deficits")
        for i,j in enumerate((0,1,2,3,5,4,6)):
            outside.append(set(D[i])|{x+7 for x in D[j]})
    for a,b in product(AX,range(7,14)):
        outside.extend([{a,b} for _ in range(deficit(a,b))])
    outside.extend(set() for _ in range(85-len(outside)))
    require(len(outside)==85 and tuple(sum(len(b)==s for b in outside)
            for s in (0,2,4))==expected, "exterior sizes")
    require(all(len(s)+sum(i in b for b in outside)==14 for i,s in enumerate(inside)),
            "support degrees")
    require(all(deficit(i,j)==0 for i,j in pairs(range(14))), "support intersections")
    sign = [1]*7+[-1]*7
    require(all(sum(sign[j] for j in b)==eigen*t for b,t in
                zip(inside+outside,sign+[0]*85)), "integral eigen-equation")
    require(all(len(b&c)<=2 for b,c in pairs(outside)), "exterior overlaps")
    require(all(len(s&b)<=2-int(i in b) for i,s in enumerate(inside) for b in outside),
            "mixed quotas")


def nine():
    for k in range(1,4):
        possible = [p for p in range(min(k+2,5)+1) if 3*p+4*(5-p)<=16]
        require(not possible or (k>=2 and 2*min(possible)-(k+2)>2), "degree five")
    # Positive vertices 7 and 8 have disjoint triples among 0,...,6.
    fixed = [(i,7+i//3) for i in range(6)]
    tried = regular = 0
    for edges in pairs_of_size(tuple(pairs(range(7))),11):
        tried += 1
        deg = [0]*7
        for i,j in edges:
            deg[i] += 1
            deg[j] += 1
        if deg != [3]*6+[4]:
            continue
        regular += 1
        adj = [set() for _ in range(9)]
        for i,j in list(edges)+fixed:
            adj[i].add(j)
            adj[j].add(i)
        require(any(len(adj[i]&adj[j]) > 2-int(j in adj[i]) for i,j in pairs(range(9))),
                "17 edges")
    require(tried==352716, "nine coverage")
    grid = list(product(range(3),repeat=2))
    def meets(x,y):
        return x!=y and (x[0]==y[0] or x[1]==y[1])
    adj = [{y for y in grid if meets(x,y)} for x in grid]
    require(all(len(a)==4 for a in adj), "rook degrees")
    require(all(len(adj[i]&adj[j])==2-int(meets(grid[i],grid[j]))
                for i,j in pairs(range(9))), "rook pairs")
    # Four corners have two already specified neighbours in the rooted patch.
    C = list(product(range(2),repeat=2))
    sides = {e for e in pairs(C) if meets(*e)}
    for edges in pairs_of_size(tuple(pairs(C)),4):
        if edges != tuple(sorted(sides)):
            # Diagonals cannot occur in a regular completed patch. Each
            # same-coordinate pair must be adjacent if its two opposite
            # coordinate neighbours are to meet the shared-axis quotas.
            bad = any(sum(x in e for e in edges)!=2 for x in C)
            bad |= any(sum(y in e and x in e for e in edges)==0 and
                       sum(tuple(sorted((x,z))) in edges and tuple(sorted((y,z))) in edges
                           for z in C if z not in (x,y))>=2 for x,y in sides)
            require(bad, "four corners")
    print("nine",tried,"degree-compatible",regular,"17-edge survivors",0)


AX = range(7)
L = list(pairs(AX))
I = range(len(L))
N = [tuple(j for j in I if not set(a).intersection(L[j])) for a in L]


def matchings(S):
    if not S:
        yield ()
        return
    a,*tail = S
    for b in tail:
        if b in N[a]:
            for rem in matchings([x for x in tail if x!=b]):
                yield ((a,b),)+rem


def all_grids():
    # Each block triangle is tested in arbitrary coordinates with the
    # opposite involution x -> x xor 1 in each square.
    perms = list(permutations(range(4)))
    def good(a,b,c):
        return all(
                   b[a[x]] in (c.index(x), c.index(x^1), c.index(x)^1) for x in range(4))
    hist = Counter()
    for a,b,c in product(perms, repeat=3):
        if good(a,b,c) and good(b,c,a) and good(c,a,b):
            f = sum(c[b[a[x]]]==x for x in range(4))
            hist[f] += 1
    require(hist=={0:704,2:896,4:576}, "triangle permutations")
    # A permutation moving x within a pair of complementary fixed sets
    # as specified by the third two-step path must be a double swap.
    for p in perms:
        for q in perms:
            if sum(p[x]==x for x in range(4))!=2 or not all(
                    (p[x]==x)!=(q[x]==x) for x in range(4)):
                continue
            for d in (1,2,3):
                for r in perms:
                    if all(sorted((p[x],q[x],r[x]))==sorted((x,x^1,x^d)) for x in range(4)):
                        require(any(all(r[x]==x^k for x in range(4)) for k in (1,2,3)),
                                "third path")
    B = {}
    for i in I:
        M = list(matchings(N[i]))
        require(len(M)==6, "Petersen matchings")
        B[i] = [Counter(a+b) for a,b in multisets(M,2)]
    def extend(A, options):
        if not options:
            yield A
            return
        i = min(options,key=lambda j:len(options[j]))
        for t in options[i]:
            rem = {}
            for j in options:
                if j==i:
                    continue
                if j not in N[i]:
                    rem[j] = options[j]
                    continue
                common = [k for k in N[i] if k in N[j]]
                rem[j] = [u for u in options[j] if all(
                    u[min(i,k),max(i,k)]==t[min(j,k),max(j,k)] for k in common)]
                if not rem[j]:
                    break
            else:
                yield from extend(dict(list(A.items())+[(i,t)]),rem)
    triangles = [(i,j,k) for i,j,k in pairs_of_size(I,3) if j in N[i] and k in N[i] and k in N[j]]
    count = 0
    for A in extend({},B):
        count += 1
        H = []
        for i in I:
            edges = [e for e,n in A[i].items() if n==1]
            S = set(edges[0])
            for _ in range(8):
                for e in edges:
                    if S.intersection(e):
                        S.update(e)
            require(len(edges)==len(S)==8 and all(sum(a in e for e in edges)==2 for a in S),
                    "one eight-cycle")
            H.append(S)
        types = Counter((A[i][j,k],sum(b in H[a] for a,b in pairs((i,j,k))))
                        for i,j,k in triangles)
        require(types=={(1,3):56,(0,2):42,(2,0):7}, "triangle classes")
        require(all(any(k in H[i] and k in H[j] and A[i][min(j,k),max(j,k)]==0
                        for k in N[i] if k in N[j])
                    for i,j in pairs(I) if j in N[i] and j not in H[i]), "propagation")
    require(count==30, "matching assignments")
    require([m for m in range(64) if all(sum(m>>i&1 for i in s)%2==0
                for s in pairs_of_size(range(6),4))]==[0,63], "axis parity")
    require((42+12-4)%7!=0, "one axis")
    # Gram test on the 15 remaining vectors after fixing a six-vector star.
    edges = list(pairs(range(6)))
    def gram(rows):
        if len(rows)==15:
            return 1
        a,b = edges[len(rows)]
        positions = [i for i in range(6) if i not in (a,b)]
        total = 0
        for signs in product((1,-1),repeat=3):
            row = [0]*6
            for i,v in zip(positions,(1,)+signs):
                row[i]=v
            if all(abs(dot(row,t))==(2 if t[a]*t[b] else 0) for t in rows):
                total += gram(rows+[row])
        return total
    require(gram([])==0, "six dimensional Gram")
    print("full grids",sum(hist.values()),"compatible permutations;",count,"assignments; Gram 0")


def defects(q):
    # Sort axis degrees, then remove repetitions under equal-degree permutations.
    seen = set()
    for E in pairs_of_size(L,q):
        d = [0]*7
        for a,b in E:
            d[a] += 1
            d[b] += 1
        if 1 in d or sorted(d)!=d or E in seen:
            continue
        yield E
        groups = [[i for i in AX if d[i]==j] for j in sorted(set(d))]
        for t in product(*(permutations(g) for g in groups)):
            p = sum(t,())
            seen.add(tuple(sorted((min(p[a],p[b]),max(p[a],p[b])) for a,b in E)))


def null_rows(E):
    axes = [[j for j,e in enumerate(E) if i in e] for i in AX]
    def rec(v):
        for J in axes:
            free = [j for j in J if v[j] is None]
            s = -sum(v[j] for j in J if v[j] is not None)
            if not free and s:
                return
            if len(free)==1:
                if -2<=s<=3:
                    u = v[:]
                    u[free[0]]=s
                    yield from rec(u)
                return
        if None not in v:
            yield tuple(v)
            return
        i = v.index(None)
        for s in range(-2,4):
            u = v[:]
            u[i] = s
            yield from rec(u)
    return list(rec([None]*len(E)))


def refine(E):
    # Keep all 21 row blocks, projecting columns to the incomplete indices.
    V = null_rows(E)
    J = range(len(E))
    U = list(E)+[e for e in L if e not in E]
    base = [[2 if e==f else int(not set(e).intersection(f)) for f in U] for e in U]
    R = [[v for v in V if v[i]<=0 and all(0<=v[j]+base[i][j]<=4 for j in J)] for i in J]
    R.extend([[v for v in V if all(v[j]>=-1 and (base[i][j] or v[j]==0) for j in J)]
              for i in range(len(E),21)])
    while all(any(v[i] for v in R[i]) for i in J):
        def possible(i,v):
            n = [b+(v[j] if j in J else 0) for j,b in enumerate(base[i])]
            T=[]
            for j in I:
                if n[j]:
                    A=[w for w in R[j] if i not in J or w[i]+base[j][i]>0]
                    if not A:return False
                    T+=[A]*n[j]
            T.sort(key=len,reverse=True)
            lo=[[0]*len(J)]
            hi=[[0]*len(J)]
            for a in T:
                lo.append([lo[-1][k]+min(w[k] for w in a) for k in J])
                hi.append([hi[-1][k]+max(w[k] for w in a) for k in J])
            @lru_cache(None)
            def has(k,w):
                if any(x<l or x>h for x,l,h in zip(w,lo[k],hi[k])):return False
                if k==0:return True
                return any(has(k-1,tuple(x-y for x,y in zip(w,u))) for u in T[k-1])
            return has(len(T),tuple(-4*x for x in v))
        reduced = [[v for v in r if possible(i,v)] for i,r in enumerate(R)]
        if reduced==R:return R
        R=reduced
    return None


def aggregate(E,R):
    # Join partial Gram matrices on the required lower triangle.
    J=range(len(E))
    choices=[]
    for i,r in enumerate(R):
        A={}
        for T in multisets(r,4):
            a=tuple(map(sum,zip(*T)))
            if i in J:
                if a[i] not in (-4,-6,-8):continue
                if a[i]==-4 and sum(t[i]*t[i] for t in T)>6:continue
            elif any(a):continue
            A.setdefault(a,[]).append(T)
        choices.append(A)
    def gram(Z):
        return tuple(sum(t[i]*t[j] for T in Z.values() for t in T) for i in J for j in range(i+1))
    def search(A,Z,avail):
        if not avail:
            g=gram(Z)
            if 0 in Z:
                h=tuple(-7*A[i][j] for i in J for j in range(i+1))
                for Y in table.get(tuple(x-y for x,y in zip(h,g)),[]):
                    yield Z|Y
            else:table.setdefault(g,[]).append(Z)
            return
        i=min(avail,key=lambda j:sum(map(len,choices[j].values())))
        for a,opts in choices[i].items():
            if i not in J or all(a[j]==w[i] for j,w in A.items() if j in J):
                for T in opts:
                    yield from search(A|{i:a},Z|{i:T},avail-{i})
    table={}
    list(search({}, {},set(I)-set(J)))
    yield from search({}, {},set(J))


def encode(v):
    # Linear packing. A vanishing sum with digits of absolute value <128 is zero termwise.
    a=0
    for x in v:a=128*a+x
    return a


@lru_cache(None)
def sums(t,s):
    if len(t)==0:return not s
    return any(sums(t[1:],s-a) for a in t[0])


@lru_cache(None)
def opts(t,h,n,k,base):
    S=[encode(u) for b,u in enumerate(t) if h!=b and (k<0 or u[k]+base>0)]
    return tuple(sorted({sum(A) for A in pairs_of_size(S,n)}))


def local(E,Z):
    U=list(E)+[e for e in L if e not in E]
    J=range(len(E))
    for i in sorted(I,key=lambda a:len(set(Z[a]))):
        e=U[i]
        for v in set(Z[i]):
            h=Z[i].index(v)
            B=[]
            s=-4*encode(v)
            for j,f in enumerate(U):
                base=2 if e==f else int(not set(e)&set(f))
                n=base+(v[j] if j in J else 0)
                if n:
                    a=opts(Z[j],h if i==j else -1,n,i if i in J else -1,base)
                    if not a:return False
                    if len(a)==1:s-=a[0]
                    else:B.append(a)
            if not sums(tuple(sorted(B,key=len)),s):return False
    return True


@lru_cache(None)
def diff(B):
    return tuple(sorted(abs(2*encode(B[0])+2*encode(B[j])-sum(map(encode,B))) for j in range(1,4)))


@lru_cache(None)
def distinct(s):
    return tuple(sorted(set(s)))


@lru_cache(None)
def balance(V):
    return [t for t in product(*V) if sums(tuple((a,-a) for a in t),0)]


def labels(E,Z):
    U=list(E)+[e for e in L if e not in E]
    # Each axis chooses a partition of each incident block into two pairs.
    D=[diff(Z[i]) for i in I]
    A=[i for i,d in enumerate(D) if any(d)]
    def rec(S,T):
        if not S:return True
        B=[]
        for a in S:
            F=[i for i in A if a in U[i]]
            V=tuple(distinct(tuple(x for x in D[i] if x!=T.get(i) or D[i].count(x)>1)) for i in F)
            C=balance(V)
            if not C:return False
            B.append((len(C),a,F,C))
        _,a,F,C=min(B)
        return any(rec(S-{a},T|dict(zip(F,t))) for t in C)
    return rec(set(AX),{})


def grids():
    classes = []
    tested = []
    live = []
    for q in range(1,8):
        classes.append(0)
        for E in defects(q):
            classes[-1] += 1
            R = refine(E)
            if R is None:
                continue
            count = 0
            for Z in aggregate(E,R):
                count += 1
                if labels(E,Z) and local(E,Z):
                    live.append(E)
                    break
            tested.append((q,count))
    require(tested==[(4,1),(6,0),(6,7102),(6,123),(7,45),(7,1)], "Gram search sizes")
    require(classes==[0,0,1,1,2,6,10], "class totals")
    require(live==[((2,5),(2,6),(3,5),(3,6),(4,5),(4,6))], "remaining defect types")
    degree_lists = {()}
    for i in AX:
        degree_lists = {tuple(sorted([d[j]+int(j in S) for j in range(i)]+[k]))
                        for d in degree_lists for k in range(i+1)
                        for S in pairs_of_size(range(i),k)}
    require(len(degree_lists)==342, "degree lists")
    tight = []
    for d in sorted(degree_lists):
        e = sum(d)//2
        if 5 not in d and e<=15:
            twice = e*(e-1)-sum(x*(x-1) for x in d)
            require(twice>=12*e-92, "crossing")
            if twice==12*e-92:
                tight.append(d)
    require(tight==[(2,2,2,2,2,6,6)], "tight degrees")
    require(min(sum(((i^j)!=3 and (p[i]^p[j])!=3) for i,j in pairs(range(4)))
                for p in permutations(range(4)))==2, "square matching")
    require(99*84//4==2079 and 2*2079+99*46==121*72, "global grids")
    require(99//9==11 and 55%3!=0, "no triple partition")
    print("defect classes",*classes,"Gram searches",tested)
    print("grids local <=15, 14 excluded, global <=120")


D = tuple(d for d in range(2,145) if 144%d==0)
P = (2,4,8,16)
Q = (3,9)


def ram(d,k):
    return sum((d//a)*m for a,m in ((1,1),(2,-1),(3,-1),(6,1)) if d%a==0 and k%(d//a)==0)


phi = {d:ram(d,0) for d in D}
Rmat = {d:[-ram(d,144//u) for u in D] for d in D}


def optimum(S, scale=1):
    # Maximize scale + sum(phi) * offset + phi.z at R z <= b, z>=0.
    cols = sorted(S)
    offset = int(scale!=1)
    b = [scale-offset*sum(Rmat[d][i] for d in cols) for i in range(14)]
    const = scale+offset*sum(phi[d] for d in cols)
    require(min(b)>0, "slack basis")
    N = cols[:]
    B = [145+i for i in range(14)]
    tab = [[b[i]]+[Rmat[d][i] for d in N] for i in range(14)]+[[const]+[-phi[d] for d in N]]
    den = 1
    while True:
        j = min((j for j in range(1,len(N)+1) if tab[-1][j]<0),
                key=lambda j:N[j-1],default=None)
        if j is None:
            break
        k = None
        for i,r in enumerate(tab[:-1]):
            if r[j]>0 and (k is None or (r[0]*tab[k][j],B[i])<(tab[k][0]*r[j],B[k])):
                k=i
        require(k is not None, "bounded")
        p = tab[k]
        pivot = p[j]
        p[j] = den
        for i,r in enumerate(tab):
            if i!=k:
                v = r[j]
                r[j]=0
                update = [x*pivot-y*v for x,y in zip(r,p)]
                require(all(x%den==0 for x in update), "exact pivot")
                tab[i] = [x//den for x in update]
        den = pivot
        B[k],N[j-1] = N[j-1],B[k]
    # Independent certificate check in the ORIGINAL coordinates.
    primal = dict(zip(B,(r[0] for r in tab)))
    dual = dict(zip(N,tab[-1][1:]))
    z = [primal.get(d,0) for d in cols]
    y = [dual.get(145+i,0) for i in range(14)]
    value = tab[-1][0]
    require(den>0 and all(v>=0 for v in z+y), "signs")
    require(all(sum(Rmat[d][i]*v for d,v in zip(cols,z))<=den*b[i] for i in range(14)),
            "primal feasibility")
    require(all(dot(y,Rmat[d])>=den*phi[d] for d in cols), "dual majorization")
    require(value==den*const+dot(b,y)==den*const+sum(phi[d]*v for d,v in zip(cols,z)),
            "zero gap")
    return Fraction(value,den*scale)


def marginal(S,n,p,levels,other):
    states = {i:{0} for i in range(min(n,144//levels[-1])+1)}
    for l in reversed(levels):
        m = 1
        for q in other:
            if l*q in S:
                m *= 3 if p==2 else 2
        nxt = {}
        for t in multisets(sorted(states),p):
            if sum(t)>n or any((x-t[0])%m for x in t):
                continue
            diff = t[0]!=t[-1]
            if l in S and diff:
                continue
            flags = {1<<l if diff else 0}
            for x in t:
                flags = {a|b for a in flags for b in states[x]}
            nxt.setdefault(sum(t),set()).update(flags)
        states = nxt
    return sum(1<<l for l in levels if l not in S) in states.get(n,set())


def patterns():
    require(len(D)==14 and sum(phi.values())==143, "orders")
    for d in D:
        require(phi[d]==sum(gcd(j,d)==1 for j in range(d)), "totient")
    orders = (1,)+D
    for a,b in product(orders,repeat=2):
        require(sum(ram(a,144//k)*ram(k,144//b) for k in orders)==144*int(a==b),
                "radial inversion")
    stats = Counter()
    passed = Counter()
    last = []
    scale = 144*144
    for mask in range(1<<14):
        S = {d for j,d in enumerate(D) if mask>>j&1}
        v = optimum(S)
        u = 1
        for p in P:
            if p in S:
                u *= 2
        for q in Q:
            if q in S:
                u *= 3
        closed = all(p*q in S for p in P if p in S for q in Q if q in S)
        stats["T2"] += int(closed)
        if v.denominator!=1 or v.numerator%u:
            stats["arithmetic"] += 1
            continue
        n = v.numerator
        if n==u and closed:
            stats["CM"] += 1
            continue
        stats["nonCM"] += 1
        upper = optimum(set(D)-S,scale)
        require(v*upper<=144, "disjoint support")
        if v*upper!=144:
            continue
        passed[u,n] += 1
        if marginal(S,n,2,P,Q) and marginal(S,n,3,Q,P):
            last.append((sorted(S),n))
    require(stats=={"T2":7313,"arithmetic":10160,"CM":2093,"nonCM":4131}, "LP totals")
    require(passed=={(1,5):20,(2,10):41,(2,12):1,(12,12):5}, "positive complement")
    require(last==[([2,3,12,16,48,72],12)], "marginals")
    for S,n in last:
        require(all(d in S for d in (3,16,48,72)) and 24 not in S, "mixed target")
        for a,b in product(range(n//3+1),repeat=2):
            if a+b<=n//3 and a%2==b%2==0 and (a-b)%3==0:
                require(a==b, "forced zero at 24")
    print("LP",16384+stats["nonCM"],"certificates; T2",stats["T2"],"CM candidates",stats["CM"])
    print("non-CM",stats["nonCM"],"strict",sum(passed.values()),"marginal",len(last),"final 0")


def constructions():
    def order(x):
        return 144//gcd(x,144)
    def digits(U,spectrum):
        A = {0}
        for p,levels in ((2,P),(3,Q)):
            for l in levels:
                if l in U:
                    step = 144//l if spectrum else (9 if p==2 else 16)*(l//p)
                    A = {(x+k*step)%144 for x in A for k in range(p)}
        return A
    for mask in range(64):
        U = {d for j,d in enumerate(P+Q) if mask>>j&1}
        Z = U|{p*q for p in P if p in U for q in Q if q in U}
        A = digits(U,False)
        B = digits(set(P+Q)-U,False)
        F = digits(U,True)
        require(len(A)*len(B)==144 and len({(a+b)%144 for a in A for b in B})==144, "tiling")
        require(len(F)==len(A) and all(order(a-b) in Z for a,b in pairs(F)), "spectrum")
        require(all(any(d%p==0 and d%(p*(2 if p in P else 3))!=0 and
                        ((d//p) in (1,3,9) if p in P else (d//p) in (1,2,4,8,16))
                        for p in set(P+Q)-U) for d in set(D)-Z), "complement zeros")
    example = [0,2,3,4,6]
    require([d for d in D if not sum(ram(d,a-b) for a in example for b in example)]==[6],
            "unrestricted non-CM mask")
    A = list(range(6))
    F = list(range(0,144,24))
    require({order(a-b) for a,b in pairs(F)}=={2,3,6} and
            sorted(a+b for a in A for b in range(0,144,6))==list(range(144)), "six")
    H = ["000000","001122","010221","012012","022101","021210"]
    require(all(sorted((int(a)-int(b))%3 for a,b in zip(r,s))==[0,0,1,1,2,2]
                for r,s in pairs(H)), "BH(6,3)")
    for g in (1,)+D:
        require(sum((g*b)%48==0 for b in range(144//g))<=3, "cyclic restriction")
    print("CM digit choices 64; cyclic six yes; BH(6,3) abstract yes, cyclic no")


if __name__=="__main__":
    algebra()
    words()
    nine()
    all_grids()
    grids()
    patterns()
    constructions()
    print("PASS checks",checks)
