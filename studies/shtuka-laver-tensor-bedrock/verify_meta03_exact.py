"""Small exact certificates. No network, external data or cached verifier output."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import gcd, prod

rejections = {}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def reject(label, attempt):
    try:
        attempt()
    except ValueError:
        rejections[label] = rejections.get(label, 0) + 1
        return
    raise ValueError("mutation survived " + label)


def rank(rows, p=0):
    """Gauss elimination over the rationals or a specified prime field."""
    if not rows:
        return 0
    n = len(rows[0])
    check(all(len(row) == n for row in rows), "matrix shape")
    convert = (lambda v: v % p) if p else Q
    a = [[convert(v) for v in row] for row in rows]
    r = 0
    for j in range(n):
        pivot = next((i for i in range(r, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[pivot], a[r] = a[r], a[pivot]
        inv = pow(a[r][j], -1, p) if p else Q(1, a[r][j])
        a[r] = [convert(x * inv) for x in a[r]]
        for i in range(r + 1, len(a)):
            if a[i][j]:
                a[i] = [convert(x - a[i][j] * y) for x, y in zip(a[i], a[r])]
        r += 1
    return r


def finite_model():
    pts = tuple(range(4))
    sub = [frozenset(i for i in pts if m >> i & 1) for m in range(16)]
    sub = [s for s in sub if 0 in s and all(x ^ y in s for x in s for y in s)]
    check(len(sub) == 5, "subspace census")
    dim = {s: rank([[x & 1, x >> 1] for x in s], 2) for s in sub}
    raw = list(product(sub, range(2)))
    height = lambda s, tag, test: dim[s] + 2 * (tag != test)
    low = lambda s: all(any(height(s, t, i) <= 1 for t in range(2)) for i in range(2))
    diag = frozenset((0, 3))
    short = lambda s: 3 in s
    good = [x for x in raw if low(x[0]) and short(x[0])]
    check(good == [(diag, 0), (diag, 1)], "selected representatives")
    check(not any(all(height(s, t, i) <= 1 for i in range(2)) for s, t in raw),
          "common presentation")
    check(sum(map(low, sub)) == 4 and sum(map(short, sub)) == 2, "essential tests")
    flip = lambda a: ((a & 1) << 1) | (a >> 1)
    for s in sub:
        swap = frozenset(map(flip, s))
        generated = {x & y for x in s for y in s} | s | {3}
        hull = min((u for u in sub if generated <= u), key=len)
        orth = frozenset(y for y in pts if all((x & y).bit_count() % 2 == 0 for x in s))
        check(dim[orth] + dim[s] == 2, "perfect dot product")
        if short(s) and low(s):
            check(swap == hull == orth == s, "transformed subspaces")
        for u in sub:
            check(not s < u or dim[s] < dim[u], "strict rank")
    # Same selection with mark e1. Its axis fails both swap and self-polarity.
    axis, = [s for s in sub if low(s) and 1 in s]
    check(2 not in axis and (1 & 1).bit_count() == 1, "axis obstruction")
    # The even-parity hyperplane is unital but not closed under multiplication.
    space = {v for v in range(16) if v.bit_count() % 2 == 0}
    marks = [3,5,15]
    check(rank([[(v>>i)&1 for i in range(4)] for v in marks], 2) == 3,
          "independent marks")
    check(set(marks) <= space and (3 & 5) not in space, "product obstruction")
    def certify(cap,mark,trace):
        kept = [s for s in sub if dim[s] <= cap and mark in s]
        check(kept == [diag], "height and mark select the diagonal")
        check(all((v in diag) == all(trace[v & w] == 0 for w in diag) for v in pts),
              "polar duality")
        check(all(trace[a ^ b] == trace[a] ^ trace[b] for a,b in product(pts,repeat=2)),
              "linear trace")
    tr = [0,1,1,0]
    certify(1,3,tr)
    for c in (0,2):
        reject("cap", lambda: certify(c,3,tr))
    for v in range(3):
        reject("mark", lambda: certify(1,v,tr))
    for j in range(4):
        changed = tr.copy()
        changed[j] ^= 1
        reject("trace", lambda: certify(1,3,changed))
    return "split algebra, 5 subspaces, 10 presentations, 2 selected"


def trace_twins():
    """Products in the basis 1,t with t*t=t+d. Truth tables packed by basis pair."""
    pts = range(4)
    def mul(d,x,y):
        a,b = x & 1, x >> 1
        c,f = y & 1, y >> 1
        return (a*c ^ d*b*f) + 2*(a*f ^ b*c ^ b*f)
    def pack(fn):
        return sum(fn(1 << i,1 << j) << (4*i+2*j)
                   for i,j in product(range(2), repeat=2))
    def atom(l,r,w):
        return pack(lambda x,y: w if x & l and y & r else 0)
    simples = {atom(l,r,w) for l,r,w in product(range(1,4), repeat=3)}
    check(len(simples) == 27, "simple census")
    pairs = {s ^ t for s,t in product(simples, repeat=2)}
    for d in (0,1):
        def trace(x):
            return (mul(d,x,1) & 1) ^ (mul(d,x,2) >> 1)
        for x in pts:
            check(trace(x) == x >> 1 and mul(d,1,x) == x, "regular trace")
            check((x < 2) == (trace(mul(d,1,x)) == 0), "unit line polar")
            for y in pts:
                check(trace(mul(d,x,y)) == (mul(1-d,x,y) >> 1), "identical trace Gram")
                check(mul(d,x,y) == mul(d,y,x), "symmetry")
                for z in pts:
                    check(mul(d,x,mul(d,y,z)) == mul(d,mul(d,x,y),z), "associativity")
        table = pack(lambda x,y: mul(d,x,y))
        check(table not in simples and (table in pairs) == (d == 0), "binary lower bound")
        terms = [atom(1,1,3), atom(3,3,2)] + ([atom(2,2,1)] if d else [])
        check(table == (terms[0] ^ terms[1] ^ (terms[2] if d else 0)), "binary upper bound")
        for bit in range(8):
            reject("binary coefficient", lambda: check((table ^ (1 << bit)) ==
                   pack(lambda x,y: mul(d,x,y)), "binary multiplication table"))
    return "equal regular trace pairings, 729 two-term formulas, ranks 2 and 3"


def split_fields():
    # A + B*t over F_3, with products represented in ascending coefficients.
    samples = list(product(range(3), repeat=2))
    def times(x, y):
        a,b = x
        c,d = y
        return (a*c%3,(a*d+b*c)%3,b*d%3)
    def diff(x,y):
        return tuple((a-b)%3 for a,b in zip(x,y))
    unit = (1,0)
    for a,b in product(samples,repeat=2):
        check((a == b) == (not any(diff(times(unit,a), times(unit,b)))),
              "separating trace probe")
        for z in samples:
            check(diff(times(z,a),times(z,b)) == times(z,diff(a,b)), "trace on diagonal")
        check(times(a,b) == times(b,a), "coordinate product")
    for a,b,z in product([Q(-3,7),Q(0),Q(1,5),Q(1)],repeat=3):
        check(z*a-z*b == z*(a-b) and ((a == b) == (a-b == 0)), "rational pairing")
    return "split filtrations over Q and F_3(t), trace tested on polynomial samples"


def frame_data():
    # At level four use D modulo four and the two rows of
    # (I + 2*swap) diag(2,4) modulo sixteen.
    def length(data):
        k = len(set(data))
        check(k > 0 and k & (k-1) == 0, "dyadic cardinality")
        return k.bit_length()-1
    result = []
    for step in (8,1):
        w = list(product(range(0,16,step),range(16)))
        trunc = [(a%4,b%4) for a,b in w]
        cov = [((2*a+8*b)%16,(4*a+4*b)%16) for a,b in w]
        seen = length(trunc)
        inc = sum(length([(t,z[i]) for t,z in zip(trunc,cov)])-seen for i in range(2))
        check(length(w) <= seen+3+inc, "joint covector allowance")
        result.append((length(w),seen,inc))
    check(result == [(5,2,0),(8,4,1)], "finite frame")
    return f"finite frame (source, projection, new information) {result}"


def test_systems():
    # Survivor sets on three raw states (two with the same generic label).
    rivals = (0, 1, 1)
    unique = lambda rows: len({g for i, g in enumerate(rivals)
                               if all(row >> i & 1 for row in rows)}) <= 1
    tried = 0
    for masks in product(range(8), repeat=3):
        if not unique(masks) or not all(row & 1 for row in masks):
            continue
        minimum = 4
        for keep in range(8):
            rows = [m for i, m in enumerate(masks) if keep >> i & 1]
            hits = all(any(not m >> k & 1 for m in rows) for k in (1, 2))
            check(hits == unique(rows), "hitting criterion")
            if hits:
                minimum = min(minimum, len(rows))
            tried += 1
        check(minimum <= 2, "finite core")
    check(unique([3, 5]) and not unique([3]) and not unique([5]), "raw rivals matter")
    for signs in product(range(2), repeat=3):
        sols = [x for x in product(range(2), repeat=3)
                if all(x[(i+1) % 3] == x[i] ^ signs[i] for i in range(3))]
        check(len(sols) == (0 if sum(signs) % 2 else 2), "cycle criterion")
    # All dilations in this test keep the three half-open windows disjoint.
    legs = [Q(1), Q(3), Q(9)]
    band = lambda z: sum(a < z for a in legs)
    for t in [Q(4, 3), Q(3, 2), Q(5, 2)]:
        for x in legs + [a*t for a in legs] + [a*(t+1)*Q(1, 2) for a in legs]:
            check(band(x) - band(x*Q(1, t)) == sum(a < x <= t*a for a in legs),
                  "leg convention")
    states = {(0, 0)}
    for row in [(0, 2), (-1, 1), (-2, 0)]:
        states = {z for s in states for d in (row, row[::-1])
                  if min(z := tuple(sorted((s[0]+d[0], s[1]+d[1])))) >= 0}
    check(not states, "total-zero leg obstruction")
    return f"{tried} thinning checks, 8 cycle signs, rational dilation endpoints"


def separation():
    for a,b in product((Q(-2,3),Q(0),Q(5,4)),repeat=2):
        trial = (0,1) if a else ((0,2) if b else (0,3))
        check((3 in trial) == (a == b == 0), "evaluation trial")
    # Two input functionals with anisotropic kernel over Q.
    forms = [[1, 0, 0, -1], [0, 1, 1, 0]]
    check(rank(forms) == 2, "slice certificate")
    for p in (3, 5, 7):
        invisible = [(a,b,c,d) for a,b,c,d in product(range(p), repeat=4)
                     if (a or b or c or d) and not (a*d-b*c) % p
                     and (a-d) % p == (b+c) % p == 0]
        check(len(invisible) == (8 if p == 5 else 0), "isotropy change")
    # In each small field a rank-one ball around zero has no silent vector
    # for the anisotropic choices. A single functional cannot separate it.
    check(rank([row[:2] for row in forms]) == 2, "two-dimensional flat")
    for n, e in [(2, 2), (3, 2), (4, 1)]:
        evals = [[a**i for i in range(n)] for a in range(1, n + 2*e + 1)]
        def resilient(rows):
            check(all(rank(keep) == n for keep in combinations(rows, n)), "puncture rank")
        resilient(evals)
        for j in range(len(evals)):
            corrupted = evals.copy()
            corrupted[j] = evals[j-1]
            reject("repeated evaluation row", lambda: resilient(corrupted))
        check(rank(evals[:n-1]) == n-1, "strict threshold")
    return "rank-one perturbations over three fields, exact rational puncturing"


def pole_certificate(q, i, weights, census):
    y = q**(i+1)
    d = sum(q**j for j in range(i+1))
    check(weights[0] == q**i and weights[-1] == d, "pole endpoints")
    check(all(q*b == y+a for a,b in zip(weights, weights[1:])), "pole transport")
    k = len(weights) + 1
    g2 = i*y - d + 1
    check(g2 % 2 == 0 and (q-1)*sum(weights[1:]) - weights[0]+1 == g2, "genus")
    check(census == [y+1, d, i+2, g2//2] and i+2 == k, "tower census")
    values = [0] + weights
    pairs = {a+b for a in values for b in values}
    check(len(pairs) == k*(k+1)//2, "distinct pole sums")
    bound = d
    for j in range(k-1):
        check(bound == weights[-1-j], "iteration")
        bound = q*bound - y
    check(bound == 0, "terminal degree")
    if q**i <= 4096:
        residues = [sum(a*b for a,b in zip(ds, weights[1:]))
                    for ds in product(range(q), repeat=i)]
        check(len({x % weights[0] for x in residues}) == weights[0], "pole residues")
        check(2*sum(x // weights[0] for x in residues) == g2, "gap count")
    return len(pairs)


def divisors():
    count = 0
    for q in (2, 3, 4, 5, 8, 16):
        for i in range(5):
            y = q**(i+1)
            w = [(y-q**(i-j))//(q-1) for j in range(i+1)]
            census = [y+1,w[-1],i+2,(i*y-w[-1]+1)//2]
            pole_certificate(q, i, w, census)
            for degree in range(1,q+1):
                sums = set()
                for factors in combinations_with_replacement([0]+w, degree):
                    value = sum(factors)
                    check(value not in sums, "first homogeneous collision too early")
                    sums.add(value)
            if i:
                check(q*w[1] == (q+1)*w[0], "homogeneous relation at the next degree")
            count += 1
            for j in range(i+1):
                bad = w.copy()
                bad[j] += 1
                reject("pole weight", lambda: pole_certificate(q, i, bad, census))
            for j in range(4):
                bad = census.copy()
                bad[j] += 1
                reject("tower census", lambda: pole_certificate(q, i, w, bad))
            if q in (2, 3, 5) and i <= 2:
                # The split affine points have arbitrary coordinates.
                k = i+2
                rows = []
                for coords in product(range(q), repeat=k-1):
                    x = (1,) + coords
                    check(all((a**q - a) % q == 0 for a in coords), "split equation")
                    check(all((a**q - a - 1) % q for a in range(q)), "shifted equation")
                    rows.append([x[a]*x[b] for a in range(k) for b in range(a,k)])
                check(rank(rows, q) == k*(k+1)//2 - (k-1 if q == 2 else 0),
                      "evaluation rank")
    check(pole_certificate(16, 2, [256,272,273], [4097,273,4,3960]) == 10, "level two")
    # A direct multiplication model over F_3(t) on span(1,t).
    for a,b,c,d in product(range(3), repeat=4):
        s = [(a*c)%3, ((a+b)*(c+d)-a*c-b*d)%3, (b*d)%3]
        check(s == [a*c%3, (a*d+b*c)%3, b*d%3], "polynomial product")
    return f"{count} pole profiles through degree q, affine product ranks, polynomial multiplication"


def radical(n):
    result = 1
    p = 2
    while p*p <= n:
        if not n % p:
            result *= p
            while not n % p:
                n //= p
        p += 1
    return result*n


def hall(x, y, k, weaken=False):
    small, big = sorted([x**3, y*y])
    g = gcd(small, big)
    d = big-small
    check(d > 0, "zero gap")
    a, b, c = small//g, d//g, big//g
    check(a+b == c and gcd(a,b) == 1, "normalization")
    r = radical(a*b*c)
    m = k+5
    support = Q(x*y*b, r)
    shape = Q(big**5, (x*y)**6)
    check(support % gcd(x,y) == 0 and shape >= 1, "loss factors")
    lhs = Q(big**k * g**6, d**(6*(m+1)))
    if not weaken:
        lhs *= support**(6*(m+1))*shape**(m+1)
    check(lhs == Q(c**m, r**(m+1))**6, "retained radical")
    return a,b,c


def arithmetic():
    count = 0
    for c in range(2, 27):
        for a in range(1, c):
            if gcd(a,c) == 1:
                for y in (a*a*c, a*c*c):
                    for k in (0, 1, 4):
                        check(hall(a*c,y,k) == (a,c-a,c), "section")
                        count += 1
    check(radical(72) == radical(12) == 6 and 9**5 > 6**6, "support collision")
    reject("deleted losses", lambda: hall(2,3,0,True))
    reject("zero gap", lambda: hall(4,8,1))
    return f"{count} reversible gap checks"


def strassen(terms):
    check(len(terms) == 7, "seven products")
    for i,j,k in product(range(4), repeat=3):
        expected = int(i % 2 == j // 2 and k == i//2*2 + j%2)
        check(sum(a[i]*b[j]*c[k] for a,b,c in terms) == expected, "matrix coefficient")


def matrix_work():
    terms = [
        [[1,0,0,1],[1,0,0,1],[1,0,0,1]],
        [[0,0,1,1],[1,0,0,0],[0,0,1,-1]],
        [[1,0,0,0],[0,1,0,-1],[0,1,0,1]],
        [[0,0,0,1],[-1,0,1,0],[1,0,1,0]],
        [[1,1,0,0],[0,0,0,1],[-1,1,0,0]],
        [[-1,0,1,0],[1,1,0,0],[0,0,0,1]],
        [[0,1,0,-1],[0,0,1,1],[1,0,0,0]],
    ]
    strassen(terms)
    check(sum(abs(x) for term in terms for row in term for x in row) == 36, "support")
    for i, term in enumerate(terms):
        reject("dropped product", lambda: strassen(terms[:i] + terms[i+1:]))
        for row in term:
            for j,x in enumerate(row):
                for y in (-1, 0, 1):
                    if x != y:
                        row[j] = y
                        reject("ternary coefficient", lambda: strassen(terms))
                        row[j] = x
    strassen(terms)
    # Compute the three-slice exterior flattening on I, E12, E21.
    acts = [[1,0,0,1], [0,1,0,0], [0,0,1,0]]
    blocks = [[[a[2*(i//2)+j//2] * (i%2 == j%2) for j in range(4)]
               for i in range(4)] for a in acts]
    z = [[0]*4 for _ in range(4)]
    eye,x,y = blocks
    neg = lambda mat: [[-v for v in row] for row in mat]
    wedge = []
    for u,v,w in [(neg(x),eye,z), (neg(y),z,eye), (z,neg(y),x)]:
        wedge.extend([a+b+c for a,b,c in zip(u,v,w)])
    check(rank(wedge) == rank(wedge, 2) == 12, "exterior minor")
    # A change of basis on a contracted index increases support with the same length.
    moved = []
    for a,b,c in terms:
        moved.append([[a[0]+a[1],a[1],a[2]+a[3],a[3]],
                      [b[0],b[1],b[2]-b[0],b[3]-b[1]],c])
    strassen(moved)
    support = sum(x != 0 for t in moved for r in t for x in r)
    check(support != 36, "shear support")
    # Same Gram and determinant, different Smith depths.
    for mat,r in [([[5,0],[0,5]],0), ([[3,-4],[4,3]],1)]:
        gram = [[sum(a*b for a,b in zip(u,v)) for u in mat] for v in mat]
        check(gram == [[25,0],[0,25]] and rank(mat,5) == r, "integral information")
    return f"seven products, support 36 and {support}, exterior rank 12"


def power(cols, k):
    out = [[1]]
    for _ in range(k):
        out = [[a*b for a in u for b in v] for u in out for v in cols]
    return out


def split_coefficients(primes):
    modulus = prod(primes)
    a = [(modulus//p)*pow(modulus//p,-1,p) for p in primes]
    a[0] += 1-sum(a)
    return a


def integral_terms(k, h):
    diagonal = power([[1,1,0,0],[0,0,1,1]], k)
    x = power([[int(h>=1),-1,0,0],[0,0,int(h>=2),-1]], k)
    y = power([[1,int(h>=1),0,0],[0,0,1,int(h>=2)]], k)
    d = 2**k
    check(rank(x+y) == 2*d and rank(diagonal) == d, "generic dimensions")
    for cols in (x,y):
        check(all(sum(a*b for a,b in zip(v,w)) == 0 for v,w in combinations(cols,2)),
              "orthogonality")
        check(prod(sum(a*a for a in v) for v in cols) == 2**(k*h*2**(k-1)), "Gram")
    places = (2,3,5)
    meets = [rank(x,p)+rank(y,p)-rank(x+y,p) for p in places]
    check(meets == [h**k,0,0], "local excess")
    check(all(rank(diagonal,p) == d for p in places), "local flattenings")
    needed = []
    for z in diagonal:
        needed.append([p for p in places if rank(x+[z],p)>d or rank(y+[z],p)>d])
    atoms = [(i,a) for i,ps in enumerate(needed) for a in split_coefficients(ps)]

    def certify(ts, b=1):
        for i in range(d):
            check(sum(a for j,a in ts if j == i) == 1, "integral reconstruction")
        loads = [[p in needed[i] and a % p != 0 for p in places] for i,a in ts]
        check(all(sum(row) <= b for row in loads), "per-term charge")
        check(all(d <= m + sum(col) for m,col in zip(meets,zip(*loads))), "local rank")
        demand = 3*d
        height = k*h*2**(k-1)
        check(demand == sum(meets)+len(ts)*b <= height+len(ts)*b, "sharp length")
        check(9*max(demand-len(ts)*b,0)**2 <= max(1,9*height**2), "squared price")

    certify(atoms)
    for j,(i,a) in enumerate(atoms):
        for bad in (atoms[:j]+atoms[j+1:], atoms[:j]+[(i,a+1)]+atoms[j+1:]):
            reject("integral atom", lambda: certify(bad))
    reject("budget violation", lambda: certify([(i,1) for i in range(d)]))
    return len(atoms)


def flag_tests():
    lengths = [[integral_terms(k,h) for h in range(3)] for k in (1,2)]
    check(lengths == [[6,5,4],[12,11,8]], "local lengths")
    for d in (2,3,4):
        for numer in product(range(5), repeat=d):
            if sum(numer) != 4:
                continue
            v = [d*Q(x,4) for x in numer]
            e = sum(x*x for x in v)
            defect = sum((1-x)**2 for x in v)
            check(defect == e-2*sum(v)+d and sum(x>0 for x in v)*e >= d*d, "energy")
            check((e <= d) == (defect == 0), "opposition")
    # Common lifts of the saturated lines (1,0), (1,4) at depths 1, 2, 3.
    check([len({a%2 for a in range(2**j) if 4*a % (2**j) == 0})
           for j in (1,2,3)] == [2,2,1], "depth profile")
    return f"opposition, common lifts, constrained lengths {lengths}"

def shelf_table(m):
    """Negated residues. Each new row uses only previously defined rows."""
    size = 1 << m
    table = [list(range(size))]
    for p in range(1, size):
        row = [0] * size
        row[-1] = p - 1
        for j in range(size - 1, 0, -1):
            row[j - 1] = table[row[j]][p - 1]
        table.append(row)
    return table


def check_shelf(table, prev):
    n = len(table)
    check(table[0] == list(range(n)), "identity row")
    for p, row in enumerate(table):
        check(row[-1] == (p - 1) % n, "predecessor column")
        for q, v in enumerate(row):
            check(0 <= v < n and row[q - 1] == table[v][row[-1]], "recursion")
            if prev:
                k = len(prev)
                check(v % k == prev[p % k][q % k], "projection")
            check(all(row[x] == table[v][row[j]] for j, x in enumerate(table[q])),
                  "left distributivity")


def decode_shelf(table, m):
    n = len(table)
    cuts = [p for p in range(n) if table[p][p] == 0]
    cuts.sort(key=lambda p: len(set(table[p])))
    check(cuts == [1 << i for i in range(m)] + [0], "cut chain")
    trunc = [table[p] for p in cuts]
    nums = range(m)
    codes = range(n)
    for i in nums:
        for s in codes:
            check((trunc[i][s] != trunc[i + 1][s]) == bool(s & (1 << i)), "digit")
    additions = set()
    for k, project in enumerate(trunc):
        full = {}
        for row in table:
            mask = project[row[-1]]
            image = [project[v] for v in row]
            if set(image) != {s for s in range(1 << k) if s & mask == s}:
                continue
            # Equality of kernels via cardinality of the joint image.
            levels = [i for i in range(k + 1)
                      if len(set(zip(image, trunc[i]))) == len(set(image)) == 1 << i]
            check(len(levels) == 1, "row kernel")
            full[mask] = levels[0]
        pairs = {(i, full[mask ^ ((1 << k) - 1)]) for mask, i in full.items()
                 if mask ^ ((1 << k) - 1) in full}
        check(pairs == {(i, k - i) for i in range(k + 1)}, "complementary rows")
        if k < m:
            additions.update((i, j, k) for i, j in pairs)
    divides = set()
    for x in nums:
        closed = [s for s in codes if s & 1 and
                  all(not (s >> i & 1) or (s >> t & 1)
                      for i, j, t in additions if j == x)]
        divides.update((x, z) for z in nums if all(s >> z & 1 for s in closed))
    for x in nums:
        for y in range(x, m):
            if x < 2:
                out = 0 if x == 0 else y
            else:
                out = min((z for w, j, z in additions if j == x and z > x
                           and (y, z) in divides and (y - 1, w) in divides), default=None)
            check(out == (x * y if x * y < m else None), "partial product")


def shelf_bounds(table, m):
    n = len(table)
    labels = range(n)
    rows = table[1:] + table[:1]  # first input indexed by z = p - 1
    check(rows[-1] == list(labels), "independent slices")
    diagonal = []
    for z, row in enumerate(rows):
        check(row[-1] == z and all(v & z == v for v in row), "triangular slices")
        d = len(set(row))
        check(d & (d - 1) == 0 and all(row[q] == row[q % d] for q in labels),
              "dyadic periods")
        diagonal.append([int(v == z) for v in row])
        check(diagonal[-1] == [int((q + 1) % d == 0) for q in labels], "diagonal")
    dim = rank(diagonal)
    check(dim == m + 1 and rank(diagonal,2) == dim, "substitution codimension")
    if m <= 3:
        check(rank(power(diagonal,2),2) == dim**2, "power codimension")
    if m >= 2:
        h = n // 4
        a, b = table[3 * h], table[2 * h]
        check(a == [q % h + 2 * h * ((q // h) % 2) for q in labels], "deposit row")
        comm = [[int(r == a[b[q]]) - int(r == b[a[q]]) for q in labels] for r in labels]
        check(rank(comm) == h, "commutator rank")
    return 2 * n - dim


def check_shelf_upper(table, terms):
    # Two input support masks and an output basis vector or difference.
    check(len(terms) == 5, "length")
    for z, row in enumerate(table[1:] + table[:1]):
        for q, v in enumerate(row):
            for r in range(4):
                entry = sum(int(r == plus) - int(r == minus)
                            for s, t, plus, minus in terms if s >> z & 1 and t >> q & 1)
                check(entry == int(v == r), "width two coefficient")


def verify_shelves():
    prev = None
    bounds = []
    for m in range(1, 6):
        table = shelf_table(m)
        check_shelf(table, prev)
        decode_shelf(table, m)
        bounds.append(shelf_bounds(table, m))
        for row in table:
            for j in range(len(row)):
                row[j] ^= 1
                reject("shelf entry", lambda: check_shelf(table, prev))
                row[j] ^= 1
        check_shelf(table, prev)
        prev = table
    tiny = shelf_table(2)
    terms = [(15, 15, 0, None), (10, 10, 1, 0), (4, 10, 2, 0),
             (8, 4, 2, 0), (8, 8, 3, 1)]
    check_shelf_upper(tiny, terms)
    check(bounds[1] == len(terms), "sharp lower bound")
    for i, term in enumerate(terms):
        reject("shelf length", lambda: check_shelf_upper(tiny, terms[:i]+terms[i+1:]))
        for j, bit in product(range(2),range(4)):
            new = list(term)
            new[j] ^= 1 << bit
            altered = terms[:i]+[new]+terms[i+1:]
            reject("shelf factor", lambda: check_shelf_upper(tiny, altered))
    reject("shelf upper", lambda: check_shelf_upper(tiny, terms[:-1] + [(8, 8, 3, 0)]))
    return "shelf widths 1..5, substitution bounds " + str(bounds) + ", width two rank 5"

def main():
    for suite in (finite_model, trace_twins, split_fields, test_systems, separation, matrix_work,
                  frame_data, flag_tests,
                  divisors, arithmetic, verify_shelves):
        print(suite())
    for key,value in sorted(rejections.items()):
        print(f"rejected {key} = {value}")
    print(f"PASS | rejected mutations = {sum(rejections.values())}")


if __name__ == "__main__":
    main()
