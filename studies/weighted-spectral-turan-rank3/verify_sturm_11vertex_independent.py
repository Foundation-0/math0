#!/usr/bin/env python3
"""Independent exact checks, written separately from the main verifier. No filesystem inputs, random
seeds, or optional packages. Run: python3 -I -B verify_sturm_11vertex_independent.py

Part 1 re-derives the odd-girth stationarity and ball inequalities on small labelled graphs.
Part 2 checks the 11-vertex rank-3 witness (K4-free, clique number 3): exact Gram ratio 466042/696303,
the characteristic polynomial, and a 40-digit Sturm-sequence isolation of the three largest
eigenvalues of A, which gives the spectral ratio R of the top three eigenvalues to 40 digits.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def cuts(n, edges, weights):
    # Vertex 0 has bit 0. Store actual monochromatic edge sets, including zero costs.
    best, active = None, []
    for bits in range(0, 1 << n, 2):
        same = [(a, b) for a, b in edges if ((bits >> a) ^ (bits >> b)) & 1 == 0]
        loss = sum(weights[a]*weights[b] for a, b in same)
        if best is None or loss < best:
            best, active = loss, []
        if loss == best:
            active.append((bits, same))
    return best, active


def bfs(root, adj):
    dist = [len(adj)+100] * len(adj)
    dist[root] = 0
    queue = [root]
    for v in queue:
        for u in adj[v]:
            if dist[u] > dist[v]+1:
                dist[u] = dist[v]+1
                queue.append(u)
    return dist


def solve_columns(columns, target):
    # Find a basic feasible solution to M p = target, p >= 0.
    def attempt(ids):
        m = len(ids)
        rows = [[Q(columns[j][i]) for j in ids]+[Q(v)] for i, v in enumerate(target)]
        for j in range(m):
            pivot = next((r for r in range(j, len(rows)) if rows[r][j]), None)
            if pivot is None:
                return None
            rows[j], rows[pivot] = rows[pivot], rows[j]
            rows[j] = [a/rows[j][j] for a in rows[j]]
            for r, row in enumerate(rows):
                if r != j and row[j]:
                    rows[r] = [a-row[j]*b for a, b in zip(row, rows[j])]
        if any(row[-1] for row in rows[m:]):
            return None
        p = [row[-1] for row in rows[:m]]
        if min(p) >= 0:
            return {i: a for i, a in zip(ids, p) if a}
        return None
    for m in range(min(len(columns), len(target)), 0, -1):
        for ids in combinations(range(len(columns)), m):
            sol = attempt(ids)
            if sol:
                return sol
    return None


def mixture(active, w, cost):
    indices = [i for i, a in enumerate(w) if a]
    profiles = {}
    for bits, same in active:
        g = [0]*len(w)
        for a, b in same:
            g[a] += w[b]
            g[b] += w[a]
        require(sum(x*y for x, y in zip(w, g)) == 2*cost, "Euler")
        profiles.setdefault((1,)+tuple(g[i] for i in indices), bits)
    cols = list(profiles)
    rhs = [1]+[Q(2*cost, sum(w))]*len(indices)
    sol = solve_columns(cols, rhs)
    if sol is None:
        return None
    for r, v in enumerate(rhs):
        require(sum(p*cols[j][r] for j, p in sol.items()) == v, "mixture equation")
    return {profiles[cols[j]]: p for j, p in sol.items()}


def check_graph(n, edges, w, label='', mode='arbitrary'):
    edges = sorted(edges)
    require(len(set(edges)) == len(edges) and len(w) == n and min(w) >= 0 and sum(w), "input")
    adj = [[] for _ in range(n)]
    for a, b in edges:
        require(0 <= a < b < n, "edge")
        adj[a].append(b)
        adj[b].append(a)
    D, _ = cuts(n, edges, [1]*n)
    distances = [bfs(v, adj) for v in range(n)]
    # Minimum odd closed walk from an equal-level edge over all BFS roots.
    og = min((2*d[a]+1 for d in distances for a, b in edges
              if d[a] == d[b] < n), default=None)
    require((og is None) == (D == 0), "bipartiteness")
    k = (og-1)//2 if og else n+2
    total = sum(w)
    cost, active = cuts(n, edges, w)
    for h in range(1, k+1):
        require(D*h*h <= 2*n*n and cost*h*h <= 2*total*total, "deletion bound")
    mix = mixture(active, w, cost) if mode != 'arbitrary' else None
    if mode == 'negative':
        require(mix is None, "nonstationary control")
    if mode in ('maximum', 'stationary'):
        require(mix, "missing mixture")
    if mode == 'maximum':
        require(cost*og**2 == total**2, "cycle-homomorphic optimum")
    failures = 0
    for root, d in enumerate(distances):
        spheres = [sum(a for a, j in zip(w, d) if j == i) for i in range(k+1)]
        mass = 0
        for i in range(k):
            mass += spheres[i]
            border = sum(w[a]*w[b] for a, b in edges if (d[a] <= i) != (d[b] <= i))
            require(border <= spheres[i]*spheres[i+1], "boundary capacity")
            require(all(d[a] != d[b] or d[a] > i for a, b in edges), "sphere")
            expected = 0
            for bits, same in active:
                inside = sum(w[a]*w[b] for a, b in same if max(d[a], d[b]) <= i)
                out = sum(w[a]*w[b] for a, b in same if (d[a] <= i) != (d[b] <= i))
                degree = sum(w[a]*w[b]*((d[a] <= i)+(d[b] <= i)) for a, b in same)
                require(degree == 2*inside+out and 2*(inside+out) <= border, "switch")
                if mix:
                    expected += mix.get(bits, 0)*degree
            if mix:
                require(expected*total == 2*cost*mass, "ball expectation")
            if mix or cost == 0:
                require(2*cost*mass <= border*total, "ball inequality")
                if w[root]:
                    require(2*total*mass >= cost*i*i, "growth")
                    if i == 0:
                        require(border == w[root]*spheres[1] and total*spheres[1] >= 2*cost, "base")
                    require(2*total*(mass+spheres[i+1]) >= cost*(i+1)**2, "next")
            elif w[root] and 2*cost*mass > border*total:
                failures += 1
    if mode == 'negative':
        require(failures > 0, "unconditional ball inequality should fail")
    if label:
        print(label, "n", n, "g", og, "D2", D, "f", Q(cost,total**2), "active", len(active),
              "mix", ' '.join(f'{b}:{p}' for b, p in (mix or {}).items()) or '-',
              "off-hypothesis failures", failures)
    return mix is not None, cost > 0


def cycle(g, start=0):
    return [(start+i, start+i+1) for i in range(g-1)] + [(start, start+g-1)]


def first():
    count = solved = positive = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            edges = [e for j, e in enumerate(pairs) if bits >> j & 1]
            check_graph(n, edges, [3**i for i in range(n)])
            feasible, nonzero = check_graph(n, edges, [1]*n, mode='probe')
            solved += feasible
            positive += feasible and nonzero
            count += 1
    print("labelled graphs n=1..5", count, "uniform mixtures", solved, "positive", positive)
    check_graph(9, [(0,1),(1,2),(2,3),(3,4),(5,6)], [1,0,7,2,4,6,7,1,0], "forest", "stationary")
    check_graph(5, cycle(3)+[(0,3),(0,4),(3,4)], [1]*5, "bowtie", "stationary")
    check_graph(10, cycle(5)+cycle(3,5)+[(8,9)], [1]*10, "split")
    check_graph(10, cycle(5)+cycle(5,5), [1]*5+[0]*5, "two-C5", "maximum")
    check_graph(6, cycle(5), [1,1,1,1,1,70], "heavy-isolate", "negative")
    check_graph(7, cycle(5)+[(0,5),(5,6)], [100]*5+[1,700], "thin-bridge", "negative")
    check_graph(10, cycle(7)+[(0,7),(7,8)], [1]*7+[0]*3, "tail-isolate", "maximum")
    for g in (3, 5, 9, 13):
        # Split mass 1000 into 999+1, other fibers singletons.
        check_graph(g+1, cycle(g)+[(1,g),(g-1,g)], [999]+[1000]*(g-1)+[1],
                    f"clone-C{g}", "maximum")
    fibers = [0,1,2,3,4,5,6,0,1,4]
    edges = [(i,j) for i,j in combinations(range(10),2) if (fibers[i]-fibers[j])%7 in (1,6)]
    check_graph(10, edges, [9,4,10,10,2,10,10,1,6,8], "three-splits-C7", "maximum")
    check_graph(11, cycle(5)+[(i,5+(i+d)%5) for i in range(5) for d in (-1,1)]
                +[(i,10) for i in range(5,10)], [1,100,3,0,2,89,41,1,2,5,11], "Grotzsch")
    check_graph(9, list(combinations(range(9),2)), [1,0,1,6,5,2,9,11,3], "K9")
    check_graph(17, cycle(17), [1]*17, "C17", "maximum")


# All polynomial coefficients in descending degree order.
def characteristic(A):
    n = len(A)
    coeff = [1]
    R = [[int(i == j) for j in range(n)] for i in range(n)]
    for k in range(1, n+1):
        R = [[sum(a*b for a, b in zip(row, col)) for col in zip(*R)] for row in A]
        c, rem = divmod(-sum(R[i][i] for i in range(n)), k)
        require(rem == 0, "Faddeev-LeVerrier division")
        coeff.append(c)
        for i in range(n):
            R[i][i] += c
    require(not any(map(any, R)), "Cayley-Hamilton")
    return coeff


def chain(p):
    seq = [p, [a*(len(p)-1-i) for i, a in enumerate(p[:-1])]]
    while len(seq[-1]) > 1:
        r, b = list(map(Q, seq[-2])), seq[-1]
        while len(r) >= len(b):
            q = r[0]/b[0]
            for i, c in enumerate(b):
                r[i] -= q*c
            while r and not r[0]:
                r.pop(0)
        require(r, "multiple root")
        den = lcm(*(v.denominator for v in r))
        integers = [-int(v*den) for v in r]
        common = gcd(*integers)
        seq.append([v//common for v in integers])
    return seq


def variations(seq, x):
    signs = []
    for j, p in enumerate(seq):
        value, power = p[0], 1
        for c in p[1:]:
            power *= x.denominator
            value = value*x.numerator+c*power
        require(value or j, "root at interval endpoint")
        if value:
            signs.append(value > 0)
    return sum(a != b for a, b in zip(signs, signs[1:]))


def spectral(A, norm, target):
    p = characteristic(A)
    print("charpoly", *p)
    require(p[2]*(-2) == norm, "quadratic coefficient")
    seq = chain(p)
    bound = 1+max(sum(map(abs, row)) for row in A)
    top, zero, bottom = [variations(seq, i) for i in (bound, 0, -bound)]
    require(bottom-top == len(A) and zero-top >= 3, "root counts")
    print("Sturm bound", bound, "V(-B),V(0),V(B)", bottom, zero, top)
    # Isolate roots in open intervals (a,a+1)/scale, prove their global order.
    scale = 10**42
    roots = []
    for rank in range(1, 4):
        a, b = 0, bound*scale
        while b-a > 1:
            mid = (a+b)//2
            if variations(seq, Q(mid, scale))-top >= rank:
                a = mid
            else:
                b = mid
        lo, hi = Q(a, scale), Q(b, scale)
        require(lo > 0 and variations(seq, lo)-top == rank
                and variations(seq, hi)-top == rank-1, "root ordering")
        roots.append((lo, hi))
        print("root", rank, "floor(10^42 lambda)", a)
    lo, hi = [sum(x*x for x in vals)/norm for vals in zip(*roots)]
    require(target < lo < hi < 1, "spectral comparison")
    floor = int(lo*10**40)
    require(hi*10**40 < floor+1, "rounding interval")
    print("spectral ratio strictly between", lo, "and", hi)
    print("spectral ratio floor(10^40 R)", floor)


VECTORS = [(10,2,-6), (-5,-4,-10), (9,-2,-7), (-2,-6,-10), (-5,5,-6),
           (-2,10,-7), (4,-6,-8), (-3,4,-5), (3,10,-5), (-7,1,-10), (8,7,-6)]
NEIGHBORS = [(2,4,6,7,8,9,10), (3,4,6,7,8,9,10), (3,4,5,6,7,10),
             (5,6,8,9), (5,8,9), (7,8,9,10), (), (8,9), (10,), (10,), ()]
PAIRS = [(i,j) for i, row in enumerate(NEIGHBORS) for j in row]
TARGET = Q(466042,696303)


def cliques(edges):
    triangles = [c for c in combinations(range(11),3) if set(combinations(c,2)) <= edges]
    tests = [set(combinations(c,2)) <= edges for c in combinations(range(11),4)]
    require(len(tests) == 330 and not any(tests), "K4")
    require(triangles, "no triangle")
    return triangles


def inner(A, B):
    return sum(x*y for u, v in zip(A,B) for x, y in zip(u,v))


def certificate(X, edges, supplied=None):
    T = cliques(edges)
    require(len(edges) == 35 and all(0 <= i < j < 11 for i,j in edges), "edge list")
    require(len(X) == 11 and all(len(v) == 3 for v in X), "shape")
    (a,b,c),(d,e,f),(g,h,i) = X[:3]
    minor = a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    require(minor, "rank")
    B = [[sum(s*t for s,t in zip(v,w)) for w in X] for v in X]
    A = [[0]*11 for _ in X]
    for i, j in edges:
        A[i][j] = A[j][i] = max(B[i][j],0)
    if supplied is not None:
        require(A == supplied, "matrix mismatch")
    require(A == list(map(list,zip(*A))) and all(A[i][i] == 0 for i in range(11)), "symmetry")
    support = {(i,j) for i,j in edges if A[i][j]}
    actual = cliques(support)
    require((0,2,6) in actual and len(support) == 28, "support")
    require(A[0][2]*A[3][6] != A[2][3]*A[0][6], "vertex-product obstruction")
    norm, gram, dot = inner(A,A), inner(B,B), inner(A,B)
    edge_sq = 2*sum(max(0,B[i][j])**2 for i,j in edges)
    require(edge_sq == dot == norm and Q(dot**2, norm*gram) == Q(edge_sq,gram)
            == TARGET > Q(2,3), "ratio")
    return A, B, (len(T), T[0], len(support), minor, norm, gram, dot)


def second():
    edges = set(PAIRS)
    require(len(edges) == len(PAIRS), "duplicate")
    A, B, info = certificate(VECTORS,edges)
    print("triangles, example, support, minor, normA2, normB2, dot", info)
    print("ratios", TARGET, "gap", TARGET-Q(2,3))
    for name, matrix in [('A', A), ('Gram', B)]:
        print(name)
        for row in matrix:
            print(*row)
    spectral(A,info[4],TARGET)
    extra = next(e for e in combinations(range(11),2) if e not in edges and
                 any(set(combinations(c,2)) <= edges | {e} for c in combinations(range(11),4)))
    changed = [row.copy() for row in A]
    changed[0][2] += 1
    changed[2][0] += 1
    for x, graph, candidate, reason in [
        (VECTORS, edges | {extra}, None, 'K4'),
        ([(11,2,-6)]+VECTORS[1:], edges, None, 'ratio'),
        (VECTORS, edges, changed, 'matrix mismatch')]:
        try:
            certificate(x, graph, candidate)
        except ValueError as exc:
            require(str(exc) == reason, "unexpected rejection")
        else:
            raise ValueError("tampering accepted")
    print("rejected extra edge", extra, "vector edit and symmetric matrix edit")


if __name__ == '__main__':
    first()
    second()
    print("PASS")
