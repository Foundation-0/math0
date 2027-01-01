"""Independent exact checks of the finite certificates. No code from the references."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from pathlib import Path
import ast
import re


ROOT = Path(__file__).resolve().parent
SOURCES = """
30ecc527a55082aaa5c343ecc54f2434a10a8818c87edd81b5c279b4ce9c596e  pillar1_shtuka_bedrock/SHTUKA_BEDROCK_INTEGRAL_SPECTRAL_THEORY.md
35669e3ac04205eebbba24c06625c12c393028c8bc22922e5295a120872329f3  pillar1_fmm_tensor/FMM_OBLIQUE_TENSOR_COMPLEXITY_THEORY.md
b86636df6c7c593ef5b01e485e421ffd755999fa29d1b97ceb218136db8dd369  pillar2_ns388_gr390/NS388_GR390_ANALYTIC_FRONTIER.md
841485cda1ccfea3ae568fcec67cddfdc3aa53223d8bd1418b00f67886b1d8ed  pillar2_blowup_resolution/UNIFIED_BLOWUP_COMPUTATION_EQUILIBRIUM.md
0a4491b52167d5b7d9ca9467885458974c16f314209cc30e2a75b9676a39dfc6  pillar3_egha/EGHA_POST_TRANSFORMER_THEORY.md
b8952305bd1d7ed3d1554b85cc9e9581c9bc488c2d9f5a714238d58f26448993  pillar3_stein_deconv/HYBRID_INFERENCE_DEPTH_DECONV_THEOREMS.md
343b4971872a4391d6db42a5ee02322372bfc8d38ca1511b9884c604f4ba24df  pillar4_comparator_titans/COMPARATOR_TITANS_SOLVES.md
96babef4f754d78df99b290879fd73d0c8b4fd14984c6771a0f3087a41feefc5  pillar4_comparator_w2/COMPARATOR_WAVE2_SOLVES.md
"""
REJECTED = set()


class Mismatch(ValueError):
    pass


def check(predicate, reason):
    if not predicate:
        raise Mismatch(reason)


def attack(reason, experiment):
    check(reason not in REJECTED, "repeated mutation")
    try:
        experiment()
    except Mismatch as failure:
        if failure.args != (reason,):
            raise
        REJECTED.add(reason)
        return
    raise Mismatch("accepted mutation " + reason)


def provenance():
    base = ROOT / "refs"
    if not base.exists():
        return "absent (only provenance skipped)"
    rows = [row.split() for row in SOURCES.strip().splitlines()]
    check(len(rows) == 8, "source inventory")
    for digest, name in rows:
        path = base / name
        check(path.is_file() and sha256(path.read_bytes()).hexdigest() == digest,
              "reference mismatch " + name)
    return "8/8"


def array(n, entry):
    return tuple(tuple(entry(i, j) for j in range(n)) for i in range(n))


def eye(i, j):
    return int(i == j)


def dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def transpose(a):
    return tuple(zip(*a, strict=True))


def multiply(a, b):
    columns = transpose(b)
    return tuple(tuple(dot(row, c) for c in columns) for row in a)


def diff(a, b, scale=1):
    return array(len(a), lambda i, j: a[i][j] - scale * b[i][j])


def signs(a):
    """Signs of leading principal determinants by symmetric elimination."""
    found, det = [], Q(1)
    while a:
        pivot = a[0][0]
        check(pivot != 0, "zero leading pivot")
        det *= pivot
        found.append("+" if det > 0 else "-")
        a = array(len(a)-1, lambda i, j:
                  a[i+1][j+1] - a[i+1][0] * Q(a[0][j+1], pivot))
    return "".join(found), det


def full_tail(n, shift=0, link=-1):
    m = ((Q(1, 4), Q(1, 4)), (0, Q(1, 16)))
    head = diff(array(2, eye), multiply(m, transpose(m)), 4)

    def jacobi(i, j):
        if i < 2 and j < 2:
            return head[i][j] - shift * eye(i, j)
        if i == j:
            return Q(5, 2) - shift
        return link * int(abs(i-j) == 2)

    return array(2*n+2, jacobi)


def gaps(n, lower, link=-1):
    for offset in (0, 1):
        test = signs(full_tail(n, Q(lower+offset, 10**6), link))
        check(test[1] < 0 if offset else set(test[0]) == {"+"}, "full gap")
    # Determinant of the tail alone is the square of a continuant.
    d = sum((-1)**j * comb(n-j, j) * Q(5, 2)**(n-2*j) for j in range(n//2+1))
    return signs(full_tail(n))[1] / d**2


def triple(z, shear=Q(7, 3)):
    x, y, s = z**11, z**4, shear
    return ((x*x, s*y*(x-y), s*s*z*(x+z-2*y)*Q(1, 2)),
            (0, y*y, s*z*(y-z)), (0, 0, z*z))


def dwell_defect(z, weight=4):
    m = triple(z)
    return diff(array(3, eye), multiply(transpose(m), m), weight)


def det3(a):
    return sum(a[0][i] * (a[1][i-2]*a[2][i-1] - a[1][i-1]*a[2][i-2])
               for i in range(3))


def variations():
    # Scale U by 18. Expand det(VV' - 4(DVD)(DVD)') by permutations
    # and transform coefficients analytically, without sampling the polynomial.
    v = ((18,42,49),(0,18,42),(0,0,18))
    rates = (11,4,1)
    coeff = Counter()
    for perm in permutations(range(3)):
        inversions = sum(perm[i]>perm[j] for i,j in combinations(range(3),2))
        for cols in product(range(3),repeat=3):
            w = (-1)**inversions * prod(v[i][k]*v[perm[i]][k] for i,k in enumerate(cols))
            if not w:
                continue
            for mask in product((0,1),repeat=3):
                degree = sum(mask[i]*(rates[i]+rates[perm[i]]+2*rates[k])
                             for i,k in enumerate(cols))
                coeff[degree] += w*(-4)**sum(mask)
    check(max(d for d,c in coeff.items() if c) == 64, "degree bound")
    for z in (Q(1,3),Q(1),Q(32,33)):
        check(sum(c*z**d for d,c in coeff.items())==18**6*det3(dwell_defect(z)),
              "congruence polynomial")
    coefficients = [sum(c*comb(64-i,j-i) for i,c in coeff.items() if i<=j)
                    for j in range(65)]
    check(all(coefficients) and "".join("+" if v > 0 else "-" for v in coefficients)
          == "+"*26 + "-"*30 + "+"*8 + "-", "root budget")


def dwell(weight=4):
    z = Q(32, 33)
    samples = [signs(dwell_defect(z**k, weight))[0] for k in (0, 1, 10, 31, 32)]
    check(samples == ["-+-", "--+", "++-", "++-", "+++"], "inertia")
    check(all("-" in signs(dwell_defect(z**k, weight))[0] for k in range(32)),
          "first safe integer")


def register(r, steps=1, high=False):
    project = (lambda y: y >> (5-r)) if high else (lambda y: y % 2**r)
    v = 8 * pow(3, -1, 32) % 32
    fibers, images = defaultdict(Counter), set()
    for x, y in product(range(32), repeat=2):
        a = (x+steps*v*y) % 32
        images.add((a, y))
        check((a-steps*v*y) % 32 == x, "micro inverse")
        fibers[x, project(y)][a, project(y)] += 1
    check(len(images) == 1024 and len(fibers) == 32*2**r, "permutation")
    split = 2**max(0, (2, 1, 2, 0)[steps-1]-r)
    check(all(len(c) == split and set(c.values()) == {2**(5-r)//split}
              for c in fibers.values()), "observed multiplicities")
    if split == 1:
        check(len({next(iter(c)) for c in fibers.values()}) == len(fibers),
              "quotient inverse")
    return split


def physics():
    check((gaps(2, 12548), gaps(3, -1569)) ==
          (Q(925, 112896), Q(-1891, 1849600)), "Schur complements")
    variations()
    dwell()
    for t in range(1, 5):
        for bits in range(6):
            register(bits, t)
    attack("full gap", lambda: gaps(2, 12548, Q(-9, 8)))
    attack("inertia", lambda: dwell(3))
    attack("observed multiplicities", lambda: register(2, high=True))


def leg_paths(rows, cap):
    # Keep the labels. No sorting or dynamic-programming quotient.
    n = len(rows[0])
    for choices in product(*(set(permutations(row)) for row in rows)):
        path = [tuple(0 for _ in range(n))]
        for step in choices:
            heights = tuple(a+b for a, b in zip(path[-1], step, strict=True))
            if min(heights) < 0 or max(heights) > cap:
                break
            path.append(heights)
        else:
            if path[-1] == path[0]:
                yield choices, tuple(path)


def flag_threshold(rows):
    check(not list(leg_paths(rows, 1)) and len(list(leg_paths(rows, 2))) == 2,
          "labelled prefix")


def combine(x, y, scale):
    return tuple(a+scale*b for a, b in zip(x, y, strict=True))


def canonical(term):
    # Normalize only the first two factors. Sign changes cancel on the third.
    a, b, c = term
    check(all(any(v) for v in term), "null factor")
    u, v = (1 if next(t for t in vector if t) > 0 else -1 for vector in (a, b))
    return tuple(tuple(sign*x for x in col) for sign, col in ((u,a), (v,b), (u*v,c)))


def contraction(terms):
    return tuple(sum(a[i]*b[j]*c[k] for a,b,c in terms)
                 for i,j,k in product(range(4), repeat=3))


def check_tensor(terms):
    target = tuple(int(i%2 == j//2 and j%2 == k//2 and k%2 == i//2)
                   for i,j,k in product(range(4), repeat=3))
    check(contraction(terms) == target, "multiplication tensor")


def flip_walk(corrupt=False):
    unit = array(4, eye)
    current = [(unit[2*i+j], unit[2*j+k], unit[2*k+i])
               for i,j,k in product(range(2), repeat=3)]
    check_tensor(current)
    states = [tuple(current)]
    for l,r,i,w in ((2,3,0,1), (5,4,0,1), (7,6,0,1), (7,2,1,1), (4,6,2,1),
                    (7,6,0,1), (1,0,0,1), (3,0,2,-1), (0,7,1,-1), (1,5,1,1)):
        left, right = list(current[l]), list(current[r])
        j, k = (i+1)%3, (i+2)%3
        if left[i] != right[i]:
            for d in (i,j):
                right[d] = tuple(-t for t in right[d])
        check(left[i] == right[i], "unaligned flip")
        left[j] = combine(left[j], right[j], w)
        right[k] = combine(right[k], left[k], w if corrupt else -w)
        current[l], current[r] = canonical(left), canonical(right)
        check_tensor(current)
        states.append(tuple(current))
    a,b,c = current[0]
    x,y,z = current[1]
    check(x == a and c in (z, tuple(-v for v in z)), "terminal pair")
    current[:2] = [canonical((a,combine(b, y, 1 if c == z else -1),c))]
    check_tensor(current)
    check(len(current) == 7 and all(len(set(column)) == 7 for column in transpose(current)),
          "flip isolation")
    check(all(len({tuple(v % 2 for v in x) for x in column}) == 7
              for column in transpose(current)), "binary isolation")
    # Source dimension injection m <= 2(h-m), with h=rank-2m, m=2.
    check([r for r in range(8) if 2 <= 2*(r-4-2)] == [7], "rank dimension count")
    return states + [tuple(current)]


def arithmetic():
    initial = ((0,2), (-1,1))
    flag_threshold(initial + ((-1,-1),))
    impossible = initial + ((-2,0),)
    check(not list(leg_paths(impossible, 3)), "odd obstruction")
    check(not list(leg_paths(((0,1),(-2,2),(-1,1),(-1,0)), 4)), "prefix trap")
    check(list(leg_paths(((1,),(-1,)), 1)) and not list(leg_paths(((-1,),(1,)), 1)),
          "order obstruction")
    flip_walk()
    attack("labelled prefix", lambda: flag_threshold(impossible))
    attack("multiplication tensor", lambda: flip_walk(True))


def stack(n, b=Q(1, 2)):
    return array(n, lambda i,j: Q(eye(i,j), 2) + b*eye(i,j+1))


def discounted(n, q, b=Q(1, 2)):
    # Invert the two Kronecker systems separately by row operations.
    # Symmetry and reversal are not used to obtain either solution.
    t = stack(n,b)
    pairs = list(product(range(n),repeat=2))
    bounds = []
    for a in (t,transpose(t)):
        rows = [[eye(i,k)*eye(j,l)-q*a[k][i]*a[l][j] for k,l in pairs] +
                [Q(eye(i,j))] for i,j in pairs]
        for col in range(n*n):
            check(rows[col][col]!=0, "discount pivot")
            rows[col] = [x/rows[col][col] for x in rows[col]]
            for r in range(n*n):
                if r!=col and rows[r][col]:
                    rows[r] = combine(rows[r],rows[col],-rows[r][col])
        solution = array(n,lambda i,j: rows[n*i+j][-1])
        check(solution==transpose(solution), "Stein symmetry")
        back = multiply(transpose(a), multiply(solution, a))
        check(diff(solution, back, q) == array(n, eye) and
              signs(solution)[0] == "+"*n, "Stein identity")
        # Direct 2n by 2n rational transport on the discounted lift.
        f = array(2*n,lambda i,j: (q if i<n else 1)*a[i%n][j%n] if
                  (i<n)!=(j<n) else 0)
        metric = array(2*n,lambda i,j: (1 if i<n else q)*solution[i%n][j%n] if
                       (i<n)==(j<n) else 0)
        base = array(2*n,lambda i,j: (1 if i<n else q)*eye(i,j))
        check(diff(metric,multiply(transpose(f),multiply(metric,f)))==base and
              rank(f)==2*n, "discounted lift")
        bounds.append(signs(diff(array(n, eye), solution, 1-q))[0] == "+"*n)
    return tuple(bounds)


def cap(n, b):
    t = stack(n, b)
    check(signs(diff(array(n, eye), multiply(transpose(t),t)))[0] == "+"*n,
          "stack defect")


def protected(data):
    # Systematic 629-to-640 map, including the last parity bit.
    columns = [v for v in range(1,640) if v & (v-1)]
    check(len(columns) == 629 and 0 <= data < 2**629, "page dimensions")
    word = data << 10
    for index, col in enumerate(columns):
        if data >> index & 1:
            word ^= col
    return word | ((word.bit_count() % 2) << 639)


def transaction(addr, old, new, dirty=0):
    offset = 128 * (addr % 4)
    mask = 2**128 - 1
    check(max(old, new, dirty) <= mask and addr < 2**32, "row width")
    data = ((2**117-1) << 512) | (old << offset)
    original = protected(data)
    slot = (addr << 128) | old
    staged = protected(data ^ ((old ^ dirty ^ new) << offset))
    staged_data = (staged >> 10) % 2**629
    check((staged_data >> offset) & mask == new, "clean slot")
    saved = slot & mask
    restored = protected(staged_data ^ ((saved ^ new) << offset))
    check(restored == original and slot >> 128 == addr, "page rollback")


def retrieval(k, messages):
    labels = tuple(product((0,1), repeat=k))
    # Exact minimum average Hamming loss over all codebooks.
    return min(sum(min(sum(a != b for a,b in zip(x,y, strict=True)) for y in code)
                   for x in labels) for code in combinations(labels,messages))


def inference():
    for n in (1, 2, 3, 5):
        cap(n, Q(1,2))
        for q in (Q(1,3), Q(2,3), Q(15,16)):
            check(discounted(n,q) == (True,True), "discount caps")
    cap(2,Q(2,3))
    check(discounted(3,Q(1,3),Q(2,3)) == (False,False) and
          discounted(3,Q(2,3),Q(2,3)) == (True,True), "isolated discount")
    bad = tuple(dot(row,(1,1,0)) for row in stack(3,Q(2,3)))
    check(dot(bad,bad) == Q(74,36) > 2, "three-layer amplification")
    check([retrieval(3,m) for m in range(1,9)] == [12,6,5,4,3,2,1,0],
          "bit separation")
    for addr, old, new in product((0,1,2,2**32-1), (0,1,2**128-1), (0,3,2**127)):
        transaction(addr, old, new)
    attack("stack defect", lambda: cap(3, Q(2,3)))
    attack("clean slot", lambda: transaction(0, 1, 0, 1))


def oblique(extra=0):
    # Restrict tr(ABC), then obtain the entire binary quadratic pencil
    # from three values. Its kernel direction is unique for W.
    indices = tuple(product(range(2), repeat=3))
    terms = tuple(t for t in indices if sum(t) == 1)
    check(len(terms) == 3 and all(not all(a <= b for a,b in zip(u,v, strict=True))
                                for u,v in permutations(terms,2)), "oblique support")
    entries = {}
    for i,j,k in indices:
        a = ((i,1-i), (1-i,extra*i))
        b = ((1-j,0), (j,0))
        c = ((1-k,k), (0,0))
        out = multiply(multiply(a,b),c)
        entries[i,j,k] = out[0][0] + out[1][1]
    def pencil(x,y):
        m = array(2,lambda j,k: x*entries[0,j,k]+y*entries[1,j,k])
        return m[0][0]*m[1][1] - m[1][0]*m[0][1]
    check([pencil(1,0),pencil(0,1),pencil(1,1)] == [-1,0,-1], "single pencil root")
    check([entries[t] for t in indices] == [int(t in terms) for t in indices],
          "rank three expansion")
    for axis in range(3):
        e = [0]*3
        e[axis] = 1
        check(entries[tuple(e)] == 1 and entries[0,0,0] == 0, "flattening")
    # Coefficients of the forward secant in degree 0 and 1.
    check([tuple(int(sum(t)==d) - int(d==0 and sum(t)==0) for t in indices)
           for d in (0,1)] == [(0,)*8, tuple(entries.values())], "leading jet")


def log_interval(x):
    check(x >= 1, "log domain")
    t = Q(x-1,x+1)
    n = 19
    start = sum(2*t**k/k for k in range(1,2*n,2))
    return start, start + 2*t**(2*n+1)/((2*n+1)*(1-t*t))


def entropy_rows(u=Q(3,5)):
    r,s = Q(33,64), Q(31,64)
    w = r, r*s, s*s*u, s*s*(1-u)
    check(sum(w) == 1 and max(w) == r, "branch mass")
    for i in range(4):
        conditional = [p/sum(w[i:]) for p in w[i:]]
        check(conditional[0] > Q(1,2) and
              all(p*r**(h-1) <= Q(1,2**h) for p in conditional[1:]
                  for h in range(1,7)), "heavy descendant")
    # Directly bound six times the divergence, using four logarithms.
    low,high = log_interval(2)
    partial = sum(Q(1,factorial(k)) for k in range(12))
    inv_lo, inv_hi = 1/(partial+Q(13,12*factorial(12))), 1/partial
    div = 6*(2*high-sum(v*log_interval(1/v)[0] for v in w))
    check(div < Q(5,4) < Q(4,3) < 3*low-2*inv_hi, "dimension two violation")
    a = Q(7,20)
    b = 3*low/4
    check(a*a < Q(1,8) < Q(9,25)**2 and 3*a > 1 and high < 2*inv_lo,
          "dimension three parameters")
    # Minima in the four cases for k1,k2 in the reference proof.
    margins = (2*b-high, 2*b*a-Q(3,10)*log_interval(Q(10,3))[1],
               b*(a+Q(1,2))-inv_hi, Q(17,32)*low-inv_hi)
    check(1-2*a <= Q(3,10) < inv_lo and 3*high/4 < 1 and min(margins)>0,
          "dimension three alternatives")
    return div-3*low+2*inv_hi, margins


def rank(rows):
    vectors = [list(map(Q, row)) for row in rows]
    pivots = 0
    for j in range(len(vectors[0])):
        i = next((k for k in range(pivots,len(vectors)) if vectors[k][j]), None)
        if i is None:
            continue
        vectors[pivots],vectors[i] = vectors[i],vectors[pivots]
        row = vectors[pivots]
        for k in range(pivots+1,len(vectors)):
            vectors[k] = list(combine(vectors[k],row,-vectors[k][j]/row[j]))
        pivots += 1
    return pivots


def interpolation(nodes=tuple(range(1,8)), colors=16):
    # The coefficient extraction calculation only needs distinct nodes.
    rows = [tuple(z**i for i in range(7)) for z in nodes]
    top = (0,)*6 + (1,)
    for n in range(1,8):
        check(rank(rows[:n]) == n and rank(rows[:n]+[top]) == min(n+1,7),
              "interpolation rank")
    weights = [Q(z*z,prod(z-y for y in nodes if y!=z)) for z in nodes]
    moments = tuple(dot(weights,[Q(z)**i for z in nodes]) for i in range(-2,5))
    check(moments == top and sum(weights)==0, "Laurent moments")
    check(Q(len(nodes),colors) < Q(1,2), "color margin")


def ordered(m=2, collide=False):
    # All protected selections, then every path truth table.
    pairs = list(product(range(m),repeat=2))
    triples = [(x,y,x if collide else (x+y)%m) for x,y in pairs]
    check(all({(v[i],v[j]) for v in triples} == set(pairs)
              for i,j in combinations(range(3),2)), "protected selections")
    target = (1,0,1,1)
    for plus,minus,leaf in product(range(2),repeat=3):
        rectangles = ((1,plus,1,1), (1,0,1,minus), (plus,leaf,1,1), (leaf,minus,1,1))
        check(target in rectangles, "shared leaf")
    # h=1. Verify the anchor tests used for rigidity and count ordered
    # completions in all six modes after the row-major dummy repairs.
    check(m==2 and (64*6+4)*m == 776, "host size")
    anchor = array(64,lambda i,j: ((i-32) >> (63-j)) & 1 if i>=32 and j>=59
                   else int(i!=j))
    for a, minimum in ((anchor,58),(transpose(anchor),48)):
        check(len(set(a)) == 64 and min(map(sum,a)) >= minimum and
              min(sum(t[:32]) for t in a) >= 31, "anchor separation")
    check(len({t[-5:] for t in anchor[32:]})==32, "word block")
    minus,leaves,plus,dummy = [range(i,i+2) for i in (0,2,4,6)]
    star,pos,children,neg = [range(i,i+2) for i in (0,2,4,6)]
    modes = [(leaves,plus,star,pos), (minus,leaves,star,neg)]
    for j in range(2):
        modes.extend([((2+j,),dummy,pos,(4+j,)),((2+j,),dummy,(4+j,),neg)])
    def incidence(i,j,e):
        if i in dummy and j in children:
            return int(2*(i-6)+j-4 >= e)
        if i in leaves and j in children:
            return int(i-2<=j-4)
        return int(i in dummy or j in star or
                   ((i in leaves or i in plus) and j in pos))
    counts = []
    for edits in range(6):
        count = 0
        for roles in modes:
            for i,j,k,l in product(*roles):
                check(i<j and k<l, "host order")
                block = tuple(incidence(a,b,edits) for a,b in product((i,j),(k,l)))
                count += int(block == target)
        counts.append(count*m**128)
    check(counts == [2**129*i for i in (4,3,2,1,0,0)], "repair profile")
    return counts


def packing(scale=3):
    # Normalized slot witnesses give k on array k e_(1,...,1).
    # Distinct evaluations exclude paths of length <=h for every T.
    packed = array(4, lambda i,j: scale*eye(i,j))
    check(all(max(abs(a-b) for a,b in zip(u,v,strict=True))>2
              for u,v in combinations(packed,2)), "packing separation")
    check(rank(packed)==4, "packed rank")
    s = 24
    h = 3**(s-1)
    r = 2*h*s*s
    # D=r^h is never expanded. Divide the exponent identity by r^(h-1).
    check(h>=1 and r>2 and r%2 == 0 and Q(h*s*s,r)==Q(1,2), "exponent budget")
    modulus = 19
    u_mod = s*h*pow(r,h,18) % 18
    h_mod = s*s*pow(2,u_mod,modulus) % modulus
    numerators = (-7,5,6,-1)
    check(sum(map(abs,numerators)) == modulus and
          all(s*abs(x)>modulus for x in numerators), "signed mass")
    # Remainders after mathematical floor, including negative signed weights.
    check(tuple((x*h_mod)%modulus for x in numerators)==(15,11,17,13),
          "signed code")
    radii = [3**i-1 for i in range(s+1)]
    check(all(3*x+2==y for x,y in zip(radii,radii[1:])) and radii[-2]==h-1,
          "telescoping radii")
    check(3*2*sum([Q(1,s)]*4) == 1 < Q(24,s-1), "polar estimate")


def comparators():
    entropy_rows()
    interpolation()
    ordered()
    packing()
    attack("heavy descendant", lambda: entropy_rows(Q(33,64)))
    attack("interpolation rank", lambda: interpolation((1,2,3,4,5,6,6)))
    attack("color margin", lambda: interpolation(colors=13))
    attack("protected selections", lambda: ordered(collide=True))
    attack("packing separation", lambda: packing(2))


def label_quotient(limit=2):
    # Every assignment to ordered slots commutes with observation, even
    # across ties. Retain the old sorting order to invert an accepted step.
    answers = {}
    for h in product(range(limit+1), repeat=2):
        order = sorted(range(2),key=h.__getitem__)
        obs = tuple(h[i] for i in order)
        for action in ((0,2),(2,0),(-1,1),(1,-1),(-1,-1)):
            y = tuple(h[i]+action[order.index(i)] for i in range(2))
            legal = min(y)>=0 and max(y)<=limit
            projected = tuple(sorted(y)) if legal else obs
            check(answers.setdefault((obs,action),(legal,projected)) == (legal,projected),
                  "label quotient")
            if legal:
                permutation = array(2,lambda i,j: eye(order[i],j))
                check(multiply(permutation,transpose(permutation)) == array(2,eye),
                      "permutation energy")
                check(sum(y)-sum(h) == sum(action) and
                      tuple(y[i]-action[order.index(i)] for i in range(2)) == h,
                      "leg journal")


def normalized_chart(parameter=2):
    terms = flip_walk()[-1]
    left = ((1,0),(parameter,1))
    right = transpose(left)
    undo = ((1,0),(-parameter,1))

    def reshape(t):
        return t[:2],t[2:]

    def flat(t):
        return t[0]+t[1]

    def first(i,j):
        m = array(2,lambda u,v: left[u][i]*right[j][v])
        return tuple(dot(a,flat(m)) for a,_,_ in terms)

    factors = first(0,0)
    check(all(factors), "normalization")
    s,z = (tuple(Q(t,c) for t,c in zip(first(i,j),factors,strict=True))
           for i,j in ((1,0),(0,1)))
    images = tuple(flat(multiply(undo,transpose(reshape(c)))) for _,_,c in terms)

    def output(v):
        return tuple(dot(v,a) for a in transpose(images))

    basis = []
    for j in range(2):
        def second(i):
            m = array(2, lambda u,v: undo[i][u]*eye(v,j))
            return tuple(f*dot(b,flat(m)) for f,(_,b,_) in zip(factors,terms,strict=True))
        x,y = second(0),second(1)
        sy,zy,sx = [tuple(i*j for i,j in zip(a,b,strict=True))
                    for a,b in ((s,y),(z,y),(s,x))]
        kernel = combine(x,zy,-1)
        check(all(not any(output(v)) for v in (y,sy,kernel)), "kernel columns")
        check(output(zy)==output(x)==array(4,eye)[j] and
              output(sx)==array(4,eye)[j+2], "output separation")
        basis.extend([y+(0,)*7, (0,)*7+y, sy+kernel])
    check(rank(images)==4 and rank(basis)==6, "dimension injection")


def audit_source(script):
    tree = ast.parse(script)
    check(all(not isinstance(node, ast.Assert) for node in ast.walk(tree)), "bare check")
    check(all(type(node.value) not in (float,complex) for node in ast.walk(tree)
              if isinstance(node, ast.Constant)), "inexact constant")


def strip_lean(source):
    # Keep newlines and discard nested comments and string contents.
    out, index, depth, quoted = [], 0, 0, False
    while index < len(source):
        c, pair = source[index],source[index:index+2]
        index += 1
        if quoted:
            if c == '\\':
                index += 1
            elif c == '"':
                quoted = False
        elif pair == '/-':
            depth += 1
            index += 1
        elif depth:
            if pair == '-/':
                depth -= 1
                index += 1
        elif pair == '--':
            index = source.find('\n',index)
            if index == -1:
                break
        elif c == '"':
            quoted = True
        else:
            out.append(c)
            continue
        out.append('\n' if c == '\n' else ' ')
    check(depth == 0 and not quoted, "unfinished Lean comment or string")
    return ''.join(out)


def lean_scan(text):
    check('uncompiled_source' in text, "source label")
    code = strip_lean(text)
    check(re.findall(r'(?m)^\s*import[ \t]+([^\n]+)',code) == ['Mathlib'], "Lean imports")
    banned = r'\b(?:sorry|admit|axiom|sorryAx|unsafe|native_decide|implemented_by|extern|run_tac|run_cmd|opaque)\b'
    check(not re.search(banned,code), "Lean escape")
    stack = []
    for c in code:
        if c in '([{⟨':
            stack.append(')]}⟩'['([{⟨'.index(c)])
        elif c in ')]}⟩':
            check(stack and stack.pop() == c, "Lean delimiters")
    check(not stack, "Lean delimiters")
    names = re.findall(r'(?m)^\s*(?:theorem|lemma)\s+([\w.\']+)',code)
    core = ("balance","cycle_zero","dual_step","two_sided","lift_word","rollback",
            "global_uniform_conservation","price_bound","sharp_threshold","sharp_uniform",
            "guarded_bit_specialization","shtuka_specialization")
    check(all(names.count(name)==1 for name in core), "core declarations")
    for name in ("GQTS","A1","A2","A3","A4"):
        check(re.search(r"(?m)^structure +"+name+r"\b",code), "Lean structures")
    namespaces = []
    for word,name in re.findall(r"(?m)^(namespace|end) +(\w+)\s*$",code):
        if word == "namespace":
            namespaces.append(name)
        else:
            check(namespaces and namespaces.pop()==name, "Lean namespace")
    check(not namespaces,"Lean namespace")
    check(all(names.count(f'drop_A{i}_counterexample') == 1 for i in range(1,5)),
          "drop declarations")
    return names


def circle():
    # Work directly in 2 by 2 rational blocks for complex multiplication.
    one,zero = array(2,eye),array(2,lambda i,j:0)
    def point(t):
        a,b = Q(1-t*t,1+t*t), Q(2*t,1+t*t)
        return ((a,-b),(b,a))
    def power(a,k):
        acc = one
        for _ in range(abs(k)):
            acc = multiply(acc,a if k>=0 else transpose(a))
        return acc
    def reciprocal(a):
        norm = dot(a[0],a[0])
        check(norm!=0, "coincident nodes")
        return array(2, lambda i,j: a[j][i]/norm)
    nodes = tuple(map(point,range(7)))
    weights = []
    for z in nodes:
        check(multiply(z,transpose(z))==one, "circle norm")
        w = power(z,2)
        for t in nodes:
            if t!=z:
                w = multiply(w,reciprocal(diff(z,t)))
        weights.append(w)
    for d in range(-2,5):
        total = zero
        for z,w in zip(nodes,weights,strict=True):
            total = diff(total,multiply(power(z,d),w),-1)
        check(total == (one if d==4 else zero), "circle extraction")
    doubled = array(14,lambda i,j:power(nodes[i//2],j//2)[i%2][j%2])
    ranks = []
    for k in range(1,8):
        rows = doubled[:2*k]
        ranks.append(rank(rows))
        check(rank(rows + array(14,eye)[-2:]) == min(14,2*k+2), "leading coefficient")
    check(ranks==list(range(2,15,2)), "complex rank doubling")
    return [v//2-7 for v in ranks]


def minors(matrix):
    return tuple(signs(tuple(row[:k] for row in matrix[:k]))[1]
                 for k in range(1,len(matrix)+1))


def tail_vector(n):
    # Minimize the full form for a fixed head using backwards ratios.
    response = [Q(0)]
    for _ in range(n):
        response.append(1/(Q(5,2)-response[-1]))
    matrix = full_tail(n)
    h = diff(tuple(row[:2] for row in matrix[:2]), array(2,eye), response[-1])
    x = (-h[0][1],h[0][0])
    v = list(x)
    for g in reversed(response[1:]):
        v.extend([t*g for t in v[-2:]])
    residual = tuple(dot(row,v) for row in matrix)
    check(not any(residual[2:]) and h[0][0]>0 and
          dot(residual,v) == h[0][0]*signs(h)[1], "tail lift")
    return minors(matrix)


def gate_walk():
    # Execute the page permutations literally on full wire pairs.
    mask = 2**128-1
    data_mask = 2**629-1

    def toggle(word):
        data = (word >> 10) & data_mask
        return word ^ protected(data) ^ (data << 10)

    def gates(word, slot, addr, value, reverse):
        shift = 10 + 128*(addr % 4)
        word = toggle(word)
        if reverse:
            word ^= value << shift
        slot ^= addr << 128
        delta = ((word >> shift) ^ slot) & mask
        word ^= delta << shift
        slot ^= delta
        if not reverse:
            word ^= value << shift
        return toggle(word),slot

    columns = [1<<i for i in range(10)] + [v for v in range(1,640)
                                            if v.bit_count()>1] + [0]
    check(len(columns) == len(set(columns)) == 640 and
          all(a^b for a,b in combinations(columns,2)), "fault separation")
    observations = {}
    messages = set()
    for app, bits in product((0,2**117-1),product(range(2),repeat=3)):
        initial = protected(app<<512)
        word, history = initial, []
        def row(i):
            return (word >> (10+128*i)) & mask
        def record(step):
            visible = tuple(map(row,range(4))),tuple(history)
            check(observations.setdefault((bits,step),visible)==visible, "page quotient")
            check(protected((word>>10)&data_mask)==word and
                  ((word>>522) & (2**117-1))==app, "canonical page")
        for i in range(3):
            y = ((i+1)%3) | (bits[i]<<32)
            word, saved = gates(word,0,i,y,False)
            check(saved == i<<128 and row(i)==y, "commit")
            history.append(saved)
            record(i)
        cursor, result = 0, []
        for _ in range(3):
            item = row(cursor)
            result.append(item>>32)
            cursor = item % 2**32
        check(tuple(result)==bits and cursor==0, "graph lap")
        messages.add(tuple(result))
        for y in (3,5):
            previous = row(1)
            word, saved = gates(word,0,1,y,False)
            check(saved == ((1<<128)|previous), "journal address")
            history.append(saved)
            record(y+1)
        while history:
            saved = history.pop()
            addr = saved >> 128
            word, cleared = gates(word,saved,addr,row(addr),True)
            check(cleared==0 and row(addr)==saved & mask, "reverse gates")
            record(10+len(history))
        check(word==initial, "LIFO return")
    check(len(messages)==8 and set(Counter(x[0] for x in messages).values())=={4},
          "balanced fibers")
    return len(messages)


def profiles():
    # Build every price row from native data before supplying the proposed
    # bound. Negative rows are retained as failed local tests.
    rows = ((0,2),(-1,1),(-1,-1))
    yield "flags",2,{n:(int(any(leg_paths(rows,n)))-1,) for n in range(4)}
    bound = len(flip_walk()[-1])
    yield "M222",bound,{n:(2*(n-4-2)-2,) for n in range(9)}
    oblique()
    yield "W",3,{n:(n-2,n-3) for n in range(5)}
    yield "jet",2,{n:(n-2,) for n in range(4)}
    yield "tail",1,{j:tail_vector(3-j) for j in (0,1)}
    yield "dwell",32,{t:minors(dwell_defect(Q(32,33)**t)) for t in range(33)}
    yield "resolution",2,{r:(1-register(r),) for r in range(6)}
    candidates = [stack(3,Q(4-j,6)) for j in (0,1)]
    yield "depth",1,{j:minors(diff(array(3,eye),multiply(transpose(t),t)))
                     for j,t in enumerate(candidates)}
    demand = gate_walk()
    yield "messages",8,{m:(m-demand,) for m in range(1,9)}
    low,high = entropy_rows()
    yield "dimension",3,{2:(low,),3:high}
    yield "evaluation",7,{n:(v,) for n,v in enumerate(circle(),1)}
    yield "edits",4,{n:(-v,) for n,v in enumerate(ordered()[:5])}
    packing()
    yield "packed",4,{n:(n-4,) for n in range(5)}


def branch(table, advertised, unreachable=False, damaged=False):
    # A transition is (input, output, fee, ledger increment, erased slot).
    start,goal = "s","t"
    balance = {start:0,goal:0}
    price = {start:0,goal:advertised}
    edges = []
    width = 1+max(map(len,table.values()))
    for n, tests in table.items():
        check(type(n) is int and n>=0 and tests, "budget domain")
        edges.append((start,(n,0),n,len(tests),None))
        for j,margin in enumerate(tests):
            check(type(margin) in (int,Q), "exact row")
            balance[n,j] = len(tests)-j
            price[n,j] = min(n,advertised)
            ratio = 1-Q(margin,1+abs(margin))
            check(0 < ratio < 2 and (1-ratio**2>=0)==(margin>=0), "signed Schur test")
            if 1-ratio**2 < 0:
                if unreachable:
                    continue
                break
            nxt = (n,j+1) if j+1<len(tests) else goal
            edges.append(((n,j),nxt,0,-1,j))
    check(min(balance.values())>=0 and all(balance[x]+d==balance[y] for x,y,_,d,_ in edges),
          "branch balance")
    # Each accepted operator, its transpose and journal reconstruction are linear.
    # Their values on the entire standard basis determine them exactly.
    identity = array(width,eye)
    # The quadratic Young defect equals the Gramian of (u,v) -> u-v.
    difference = tuple(e+tuple(-a for a in e) for e in identity)
    gram = multiply(transpose(difference),difference)
    check(gram==array(2*width,lambda i,j: eye(i%width,j%width) *
                      (1 if i//width==j//width else -1)) and
          all(not any(dot(row,z+z) for row in difference) for z in identity),
          "Young contact")
    actions = set()
    for x,y,c,d,j in edges:
        action = c if x==start else "advance"
        check((x,action) not in actions, "observed transition")
        actions.add((x,action))
        ratio = Q(1)
        erased = None
        if j is not None:
            m = table[x[0]][j]
            ratio = 1-Q(m,1+abs(m))
            erased = j+1
        def diagonal(k):
            return ratio if k==0 else int(k!=erased)
        matrix = array(width,lambda a,b: diagonal(a)*eye(a,b))
        projection = multiply(transpose(matrix),matrix)
        defect = array(width,lambda a,b:(1-ratio**2)*int(a==b==0)+int(a==b==erased))
        check(matrix==transpose(matrix) and diff(identity,projection)==defect and
              min(defect[i][i] for i in range(width))>=0, "two-sided contraction")
        for u in identity:
            journal = (x,0 if damaged or erased is None else u[erased])
            out = tuple(dot(row,u) for row in matrix)
            recovered = (out[0]/ratio,) + tuple(t+journal[1]*int(k==erased)
                                              for k,t in enumerate(out[1:],1))
            check((journal[0],recovered)==(x,u), "coordinate rollback")
        check(price[y]-price[x] <= c, "dual feasibility")
    # Check the coarser read (number cleared, remaining rows) as well.
    def read(x):
        if x in (start,goal):
            return x
        n,j = x
        return j,tuple(table[n][j:])
    buckets = {}
    for x in balance:
        options = frozenset((c if j is None else "advance",read(y),c,True)
                            for origin,y,c,d,j in edges if origin==x)
        data = (balance[x],x==goal,options)
        check(buckets.setdefault(read(x),data)==data, "suffix observation")
    # Compose operators on arbitrary coordinate symbols. The product is
    # diagonal. Each passed check kills one previously live coordinate.
    products = {start:(Q(1),)*width}
    for x,y,c,d,j in edges:
        diagonal = list(products[x])
        if j is not None:
            m = table[x[0]][j]
            diagonal[0] *= 1-Q(m,1+abs(m))
            diagonal[j+1] = 0
        paid = 0 if j is None else j+1
        check(sum(t!=0 for t in diagonal)==width-paid and diagonal[0]>0,
              "prefix rank")
        check(all(1-t*t>=int(0<k<=paid) for k,t in enumerate(diagonal)),
              "journal energy")
        if y!=goal:
            products[y] = tuple(diagonal)
    # Enumerate paths independently of the dual, including all dead ends.
    reached,done = {start},[]
    todo = [(start,0,0,0)]
    while todo:
        x,cost,tally,slack = todo.pop()
        check(tally == balance[x] and cost == price[x]+slack, "telescoping")
        if x==goal:
            done.append(cost)
        for a,b,c,d,j in edges:
            if a==x:
                check(b==goal or b not in reached, "prefix tree")
                reached.add(b)
                todo.append((b,cost+c,tally+d,slack+c+price[a]-price[b]))
    check(set(balance)==reached and sorted(done)==sorted(n for n,w in table.items() if min(w)>=0),
          "reachable decisions")
    check(done and min(done)==advertised, "tight word")
    return len(edges)


def independence(drop):
    # Common two-control system. Compute premises and global failures as
    # separate predicates. All actions and both source states are present.
    controls = (0,1)
    pi = (0,0) if drop==3 else (0,1)
    gain = 2 if drop==2 else 1
    edges = {}
    for x,a in product(controls,repeat=2):
        delta = 1 if drop==1 else 1-x
        fee = 0 if drop==4 and a==0 else 1-x
        edges[x,a] = (1,delta,fee,True,0 if drop==3 else x)
    a1 = min(controls)>=0 and all(x+d==y for (x,_),(y,d,_,_,_) in edges.items())
    # With base, primal and dual all [1], these are the two scalar defects.
    a2 = all(1-m*m>=0 for m in (gain,gain))
    a3 = True
    for x,z,a in product(controls,repeat=3):
        y,d,c,g,log = edges[x,a]
        t,e,b,k,_ = edges[z,a]
        if pi[x]==pi[z]:
            a3 &= (x,x==1,pi[y],c,g)==(z,z==1,pi[t],b,k)
        if g:
            a3 &= log==x and Q(1,gain)*gain==1
    a4 = (all(y-x<=c for (x,_),(y,d,c,g,l) in edges.items()) and
          edges[0,1][:3:2]==(1,1))
    check((a1,a2,a3,a4)==tuple(i!=drop for i in range(1,5)), "drop signature")
    # Global countertraces. Loop returns to its initial state, gain acts
    # on 1, two starts collide, or cost zero reaches the terminal.
    loop = edges[1,1]
    collision = {(edges[x,1][0],gain,edges[x,1][-1]) for x in controls}
    fail = (loop[0]==1 and loop[1]!=0, gain**2>1,
            len(collision)<2, any(edges[0,a][0]==1 and edges[0,a][2]<1 for a in controls))
    check(fail==tuple(i==drop for i in range(1,5)), "global countertrace")


def common_word(split_cost=1):
    # Two hidden controls, a shared observation and a common terminal.
    unit = array(2,eye)
    zero = array(2,lambda i,j:0)
    a,b = ((1,0),(0,0)),((0,0),(0,1))
    moves = [(0,unit,zero),(0,zero,unit),(split_cost,a,b),(2,unit,unit)]
    def exterior(m,d):
        if d==0:
            return ((1,),)
        if d==1:
            return m
        return ((m[0][0]*m[1][1]-m[0][1]*m[1][0],),)
    for d in range(3):
        prices = []
        goal_columns = []
        separate = [[],[]]
        for fee,left,right in moves:
            for index,m in enumerate((left,right)):
                check(m==transpose(m) and m==multiply(m,m), "hidden contraction")
                if rank(m)>=d:
                    separate[index].append(fee)
            u,v = exterior(left,d),exterior(right,d)
            tensor = tuple(tuple(a*b for a in x for b in y) for x in u for y in v)
            goal_columns.extend((fee,col) for col in transpose(tensor))
            check(any(map(any,tensor))==(min(rank(left),rank(right))>=d), "exterior witness")
            if any(map(any,tensor)):
                prices.append(fee)
        check(max(map(min,separate))==0 and min(prices)==d, "common price")
        # Direct membership in the proposed goal filtration, including the
        # zero subspace and the extra mixed column at required rank one.
        size = len(tensor)
        unit_columns = list(array(size,eye))
        for price in (0,1,2):
            allowed = unit_columns if price>=2 or d==0 else (
                [unit_columns[1]] if d==1 and price==1 else [])
            images = [col for cost,col in goal_columns if cost<=price]
            check(rank(images)==rank(images+allowed)==len(allowed), "filtered spans")


def exposure(gain=2):
    base = array(2,eye)
    p = ((1,0),(0,4))
    dual = ((1,0),(0,Q(1,4)))
    f = ((0,gain),(0,0))
    ft = transpose(f)
    check(multiply(p,dual)==base and multiply(f,f)==((0,0),(0,0)), "inverse or nilpotent")
    check(diff(p,multiply(ft,multiply(p,f)))==((1,0),(0,0)) and
          diff(dual,multiply(f,multiply(dual,ft)))==((0,0),(0,Q(1,4))) and
          dot(ft[1],ft[1])==4, "exposed ceiling")


def main():
    audit_source(Path(__file__).read_text(encoding="utf-8"))
    sources = provenance()
    exposure()
    attack("exposed ceiling",lambda:exposure(3))
    common_word()
    attack("common price",lambda:common_word(0))
    arithmetic()
    label_quotient()
    normalized_chart()
    attack("normalization",lambda:normalized_chart(0))
    attack("single pencil root",lambda:oblique(1))
    physics()
    inference()
    comparators()
    tables = {name:(best,table) for name,best,table in profiles()}
    sizes = [branch(table,best) for best,table in tables.values()]
    check(len(sizes)==13,"profile inventory")
    attack("dual feasibility",lambda:branch(tables["dwell"][1],32,unreachable=True))
    attack("tight word",lambda:branch(tables["flags"][1],1))
    attack("coordinate rollback",lambda:branch(tables["tail"][1],1,damaged=True))
    for i in range(5):
        independence(i)
    source = (ROOT / "KeystoneMasterTheorem.lean").read_text(encoding="utf-8")
    names = lean_scan(source)
    attack("Lean escape",lambda:lean_scan(source+"\nexample : False := by sorry\n"))
    attack("Lean delimiters",lambda:lean_scan(source+"\n("))
    attack("drop declarations",lambda:lean_scan(source.replace("drop_A4_counterexample",
                                                              "other_drop")))
    attack("core declarations",lambda:lean_scan(source.replace("theorem sharp_threshold",
                                                              "-- theorem sharp_threshold")))
    check(len(REJECTED)>=10, "mutation inventory")
    print("Independent exact audit | reference hashes",sources)
    print("Phi1-Phi4 |",", ".join(f"{k}={n}" for k,(n,_) in tables.items()))
    print("A1-A4 |",len(sizes),"profiles |",sum(sizes),"edges | 4 isolated drops")
    print("Lean | uncompiled_source |",len(names),"theorems/lemmas | lexical checks only")
    print("Rejected",len(REJECTED),"distinct mutations | PASS")


if __name__ == "__main__":
    main()
