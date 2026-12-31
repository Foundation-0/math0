"""Exact independent checks for quotient laws, transfers and their boundaries.

Only the stated examples and parameters are inputs. No other source, data or
output file is used. A comparison is recorded after its witnesses have passed.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, gcd, prod


def check(condition, *where):
    if not condition:
        raise ArithmeticError(where)


def same(found, expected, *where):
    check(found == expected, *where, "got", found, "expected", expected)


comparisons = {}


def record(pair, kind="T"):
    check(pair not in comparisons, "duplicate pair", pair)
    comparisons[pair] = kind


def grid(p, n):
    return list(product(range(p), repeat=n))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def transpose(matrix):
    return list(zip(*matrix, strict=True))


def matmul(left, right):
    columns = transpose(right)
    return [[dot(row, col) for col in columns] for row in left]


def identity(n):
    return [[int(i == j) for i in range(n)] for j in range(n)]


def lincomb(values, weights):
    return tuple(dot(col, weights) for col in transpose(values))


def row_basis(vectors, p=0):
    """Online elimination over a prime field or over Q. Keep leading ones."""
    lead = {}
    for v in vectors:
        w = [x % p for x in v] if p else list(map(Q, v))
        for i in range(len(w)):
            x = w[i]
            if not x:
                continue
            if i not in lead:
                if p:
                    c = pow(x, -1, p)
                    lead[i] = [y*c % p for y in w]
                else:
                    lead[i] = [y/x for y in w]
                break
            base = lead[i]
            if p:
                w = [(a-x*b) % p for a, b in zip(w, base, strict=True)]
            else:
                w = [a-x*b for a, b in zip(w, base, strict=True)]
    return lead


def rank(vectors, p=0):
    return len(row_basis(vectors, p))


def kernel(rows, n, p=0):
    """Return independent annihilators and verify against the original rows."""
    lead = row_basis(rows, p)
    out = []
    for free in range(n):
        if free in lead:
            continue
        v = [0]*n
        v[free] = 1
        for index in sorted(lead, reverse=True):
            z = -dot(lead[index], v)
            v[index] = z % p if p else z
        for r in rows:
            same(dot(r, v) % p if p else dot(r, v), 0, "kernel")
        out.append(v)
    same(rank(out, p), n-len(lead), "nullity")
    return out


def group_by(data, key):
    cells = defaultdict(list)
    for v in data:
        cells[key(v)].append(v)
    return cells


def why():
    # T1 and T2. Enumerate candidate factorizations of every tiny output.
    for quotient in product(range(2), repeat=3):
        for out in product(range(2), repeat=3):
            count = sum(all(f[u] == z for u, z in zip(quotient, out))
                        for f in grid(2, 2))
            constant = all(quotient[i] != quotient[j] or out[i] == out[j]
                           for i, j in combinations(range(3), 2))
            same(count, (2 if len(set(quotient)) == 1 else 1)*constant,
                 "descent and uniqueness")
    # Additive outer map versus squaring, and an arbitrary binary residual.
    for a, b, c, m in product(range(4), repeat=4):
        same(m*a-c, m*(a-b)+(m*b-c), "composition")
        same((a-b)+(b-c), a-c, "fibre")
    check(2**2-1**2 != (2-1)**2, "nonadditive outer law")
    check(not cocycle([[0, 1], [0, 1]], 2), "arbitrary difference")
    same((1+1) % 2, 0, "reduction")
    same(carries([0, 1])[1][1], 1, "section")


def factors(b):
    q = {}
    a = b
    for i in range(2, b+1):
        while a % i == 0:
            q[i] = q.get(i, 1)*i
            a //= i
    same(prod(q.values()), b, "primary factors")
    return q


def carries(section):
    b = len(section)
    same(section[0], 0, "normalized")
    same([s % b for s in section], list(range(b)), "section")
    return [[((a+c-section[(i+j) % b])//b) % b
             for j, c in enumerate(section)] for i, a in enumerate(section)]


def cocycle(table, b):
    return all((table[x][y]+table[(x+y) % b][z]
                -table[y][z]-table[x][(y+z) % b]) % b == 0
               for x, y, z in product(range(b), repeat=3))


def register(section, table):
    b = len(section)
    # Walk the full register once, recording its actual high coordinate.
    stream = [((z-section[z % b])//b) % b for z in range(b*b)]
    first = stream[:b+1]
    word = [(y-x) % b for x, y in zip(first, first[1:])]
    same(sum(word) % b, 1, "closure")
    same(word, [(row[1]+(1-section[1])//b) % b for row in table],
         "carry determines the increment")
    stream *= 2
    for k in range(1, b+1):
        histories = {tuple(stream[z:z+k]) for z in range(b*b)}
        if len(histories) == b*b:
            check(k >= min(3, b), "delay lower bound", b)
            return k
    raise ArithmeticError(("unrecovered register", b))


def assemble(residues, modulus):
    return sum(v*(modulus//q)*pow(modulus//q, -1, q)
               for q, v in residues.items()) % modulus


def local_section(q):
    # Direct prefix formula, including the wrap at the end.
    w = [0, 1] if q == 2 else list(range(q))
    if q > 2:
        w[0 if q % 2 else q//2] = 1
    same(sum(w) % q, 1, "local word")
    return [(i-q*sum(w[:i])) % (q*q) for i in range(q)]


def lower(section, table, split):
    b = len(section)
    same(sum(row[1] for row in table) % b, 1, "non-split")
    for p, q in split.items():
        m = b//q
        restricted = [[table[m*i][m*j] % p for j in range(q)] for i in range(q)]
        same(rank(restricted, p), q-1, "subgroup rank", b, q)
        h = [(section[m*i]-m*i)//b for i in range(q)]
        for i, j in product(range(q), repeat=2):
            same(restricted[i][j], ((i+j)//q+h[i]+h[j]-h[(i+j) % q]) % p,
                 "local coboundary")
        # Invert binomial evaluation by forward differences on both axes.
        diffs = [[(-1)**(i-j)*comb(i, j) if j <= i else 0
                  for j in range(q)] for i in range(q)]
        coeff = matmul(matmul(diffs, restricted), transpose(diffs))
        for i in range(1, q):
            same([x % p for x in coeff[i][q-i:]], [1]+[0]*(i-1),
                 "unit antidiagonal")


def sections():
    for b in range(2, 37):
        split = factors(b)
        width = max(split.values())-1
        plain = list(range(b))
        ordinary = carries(plain)
        same(register(plain, ordinary), b, "ordinary delay")
        same(rank(ordinary, min(split)), b-1, "ordinary rank")
        local = {q: local_section(q) for q in split.values()}
        chosen = [assemble({q*q: s[i % q] for q, s in local.items()}, b*b)
                  for i in range(b)]
        if b == 12:
            same(chosen, [0, 97, 14, 27, 16, 113, 126, 43, 32, 81, 142, 59],
                 "base twelve")
        table = carries(chosen)
        lower(chosen, table, split)
        same(register(chosen, table), min(3, b), "joint delay")
        # CRT idempotents let us use actual rows of the global table as
        # right factors. Row j represents component j mod q whenever j<q.
        coeff = [[assemble({q: int(j < q and x % q == j) for q in local}, b)
                  for j in range(1, width+1)] for x in range(b)]
        expansion = matmul(coeff, table[1:width+1])
        same([[x % b for x in r] for r in expansion], table, "length witness")
        shift = [(s-i)//b for i, s in enumerate(chosen)]
        for x, y in product(range(b), repeat=2):
            v = table[x][y]
            same(v, (ordinary[x][y]+shift[x]+shift[y]-shift[(x+y) % b]) % b,
                 "change of section")
            same(next(i for i in range(1, b+1) if i*v % b == 0),
                 b//gcd(v, b), "additive order")
        check(cocycle(table, b) and cocycle(ordinary, b), "associativity")
        if b <= 5:
            delays = Counter()
            for t in product(range(b), repeat=b-1):
                s = [0]+[i+b*x for i, x in enumerate(t, 1)]
                c = carries(s)
                check(cocycle(c, b), "all small sections")
                lower(s, c, split)
                delays[register(s, c)] += 1
            same((min(delays), max(delays), sum(delays.values())),
                 (min(3, b), b, b**(b-1)), "all delays")
        if all(p == q for p, q in split.items()):
            mult = [assemble({p*p: pow(x, p, p*p) for p in split}, b*b)
                    for x in range(b)]
            carries(mult)
            check(all((mult[x]*mult[y]-mult[x*y % b]) % (b*b) == 0
                      for x, y in product(range(b), repeat=2)), "multiplicative CRT")
        else:
            p = next(p for p in split if split[p] != p)
            q = split[p]
            e = next(j for j in range(2, b+1) if p**j == q)
            z = assemble({r: p if r == q else 0 for r in split.values()}, b)
            same(pow(z, e, b), 0, "nilpotent")
            check(all(pow(lift, e, b*b) for lift in range(z, b*b, b)),
                  "no multiplicative section", b)
    for pair in ("15", "16", "56"):
        record(pair)
    record("36", "S")
    print("Sections 2..36 | exhaustive to 5 | base 12 (11,12) -> (3,3)")


def evaluation_orders(p):
    # Diagonalize monomial evaluation over Z/p² by unit pivots. Once no
    # unit remains, repeat over the residue field on the divided submatrix.
    m = p*p
    a = [[pow(i, j, m) for j in range(m)] for i in range(m)]
    units = 0
    while a:
        pos = next(((i, j) for i, row in enumerate(a)
                    for j, x in enumerate(row) if x % p), None)
        if pos is None:
            break
        i, j = pos
        row = a.pop(i)
        unit = pow(row[j], -1, m)
        a = [[(x-r[j]*unit*row[k]) % m for k, x in enumerate(r) if k != j]
             for r in a]
        units += 1
    singles = rank([[v//p for v in r] for r in a], p)
    return [0]*units+[1]*singles+[2]*(m-units-singles)


def jets():
    for p in (2, 3, 5):
        m = p*p
        unary = evaluation_orders(p)
        clipped = Counter(min(2, i+j) for i, j in product(unary, repeat=2))
        # Independent calculation using actual values of each falling
        # factorial, taking the content of its column including p².
        contents = []
        for i in range(m):
            values = [prod(x-k for k in range(i)) for x in range(m)]
            same(values, [comb(x, i)*factorial(i) for x in range(m)], "Newton")
            contents.append(gcd(m, *values))
        same(contents, [p**i for i in unary], "unary evaluation")
        for i, j in product(range(m), repeat=2):
            same(gcd(m, contents[i]*contents[j]), p**min(2, i//p+j//p),
                 "factorial position")
        same(clipped, {0: m, 1: 2*m, 2: m*m-3*m}, "binary layers")
        same(sum((2-k)*n for k, n in clipped.items()), 4*m, "length")
        for x in range(m):
            same(p*(x**p-x) % m, 0, "null polynomial")
            same(p*(p*x**(p-1)-1) % m, m-p, "formal derivative")
        # An actual polynomial, tested at every base point in every direction.
        def poly(x, y):
            return x**p+y**2+3*x*y+x
        for a, b in grid(p, 2):
            slope = (p*a**(p-1)+3*b+1, 2*b+3*a)
            values = []
            for u, v in grid(p, 2):
                inc = (poly(a+p*u, b+p*v)-poly(a, b)) % m
                same(inc, p*(dot(slope, (u, v)) % p), "first jet")
                values.append(inc//p)
            same(set(Counter(values).values()), {p**(2-rank([slope], p))},
                 "fibre sensor")
        # Lifting a progression with a prescribed section.
        for s in (list(range(p)), [pow(x, p, m) for x in range(p)]):
            c = carries(s)
            for x, y in grid(p, 2):
                z = (2*y-x) % p
                residual = (s[x]+s[z]-2*s[y]) % m
                same(residual, p*((c[x][z]-c[y][y]) % p), "progression lift")
        # Scalar tangent correction kills a raw carry, a nonzero target
        # can change the class when the derivative vanishes.
        same(sum([1]*p)//p, 1, "scalar carry")
        same(sum([1-p]+[1]*(p-1)) % m, 0, "scalar lift")
        check(all((p*x*p*y*p*z-p) % m for x, y, z in grid(p, 3)),
              "zero factors cannot lift target p")
    for p, n in ((2, 2), (3, 2), (5, 1)):
        points = grid(p, n)
        ix = {x: i for i, x in enumerate(points)}
        ap = [(i, j, ix[tuple((2*b-a) % p for a, b in zip(x, y))])
              for i, x in enumerate(points) for j, y in enumerate(points)]
        linear = {tuple(dot(x, v) % p for x in points) for v in points}
        accepted = set()
        for tail in product(range(p), repeat=len(points)-1):
            h = (0,)+tail
            if all((h[i]+h[k]-2*h[j]) % p == 0 for i, j, k in ap):
                accepted.add(h)
        if p == 2:
            check((0, 0, 0, 1) in accepted-linear, "binary midpoint")
            same(len(accepted), 8, "binary progression test is vacuous")
        else:
            same(accepted, linear, "midpoint equivalence")
    for pair in ("13", "17", "23", "35", "37"):
        record(pair)
    print("Binary evaluation lengths 16,36,100 | fibre midpoint controls passed")


def projective(p, n):
    return [v for v in grid(p, n) if next((x for x in v if x), 0) == 1]


def monomial(v, slots):
    return prod(v[k] for k in slots)


def probe_rank(p, probes):
    forms, weights = transpose(probes)
    n = len(forms[0])
    # Direct table from evaluation of the section sum as a single function.
    points = grid(p, n)
    values = {x: sum(w*pow(dot(x, v), p, p*p) for v, w in probes) % (p*p)
              for x in points}
    table = []
    for x in points:
        row = []
        for y in points:
            z = tuple((i+j) % p for i, j in zip(x, y))
            r = (values[x]+values[y]-values[z]) % (p*p)
            same(r % p, 0, "probe residue")
            row.append(r//p)
        table.append(row)
    actual = rank(table, p)
    # Independent tensor moments with equal-index permutations compressed.
    slots = [list(combinations_with_replacement(range(n), k)) for k in range(p+1)]
    moment = {idx: sum(w*monomial(v, idx) for v, w in probes) % p for idx in slots[p]}
    blocks = []
    for j in range(1, p):
        blocks.append(rank([[moment[tuple(sorted(a+b))] for a in slots[j]]
                            for b in slots[p-j]], p))
    same(actual, sum(blocks), "flattening identity", p, blocks)
    same(actual == 0, not any(moment.values()), "tensor detection")
    if actual:
        low_zero = all(x % p == 0 for x in lincomb(forms, weights))
        check(min(blocks) >= 1+int(low_zero), "rank gap", p)
    return actual


def larger_kernels():
    for p, n, dim in ((2, 4, 5), (5, 3, 10), (7, 3, 21)):
        points = projective(p, n)
        moments = [[monomial(v, slots) for v in points]
                   for slots in combinations_with_replacement(range(n), p)]
        relations = kernel(moments, len(points), p)
        same(len(relations), dim, "moment nullity", p, n)
        if p == 2:
            hist = Counter(sum(x % 2 for x in lincomb(relations, coeff))
                           for coeff in grid(p, dim))
            same(hist, {0: 1, 7: 15, 8: 15, 15: 1}, "binary space")
        else:
            pencils(points, moments, dim, p)
        if p == 5:
            plane_census(relations)


def pencils(points, moments, dim, p):
    # Check the entire homogeneous evaluation space against the moment
    # kernel. Each union of p-2 concurrent lines gives a zero locus in
    # this space by multiplying its equations.
    forms = [[monomial(v, t) for v in points]
             for t in combinations_with_replacement(range(3), p-2)]
    same(rank(forms, p), dim, "cone dimension")
    check(all(dot(f, r) % p == 0 for r in moments for f in forms), "cone kernel")
    lines = [frozenset(v for v in points if dot(v, a) % p == 0) for a in points]
    zeros = set()
    for centre in points:
        through = [line for line in lines if centre in line]
        same(len(through), p+1, "lines through a point")
        for selected in combinations(through, p-2):
            union = frozenset.union(*selected)
            same(len(points)-len(union), 3*p, "pencil support")
            zeros.add(union)
    count = (p-1)*len(zeros)
    same(count, (p-1)*len(points)*comb(p+1, p-2), "distinct pencils")
    same(count, {5: 2480, 7: 19152}[p], "minimum relations from pencils")
    print("Concurrent line products | p =", p, "| weight", 3*p, "| count", count)


def plane_census(relations):
    # Enumerate the ten-dimensional kernel modulo common rescaling.
    # Split the coefficient vector in half. Normalize the first half only
    # if nonzero. Every such representative accounts for four codewords.
    def pack(rows, coeff):
        return sum((x % 5) << (5*i) for i, x in enumerate(lincomb(rows, coeff)))

    left = [pack(relations[:5], v) for v in projective(5, 5)]
    right = [pack(relations[5:], v) for v in grid(5, 5)]
    units = sum(1 << (5*i) for i in range(31))
    flag, five = 16*units, 5*units

    def support(x):
        # Each five-bit lane contains a sum in [0,8]. Subtracting this
        # value or its XOR with 5 from 16 never borrows across lanes.
        # The high bit survives exactly for a sum of 0 or 5.
        absent = (flag-x) | (flag-(x ^ five))
        return 31-(absent & flag).bit_count()

    for i in range(9):
        same(support(units*i), 31*int(i % 5 != 0), "packed support")
    hist = Counter(support(x) for x in right)
    reps = Counter(support(x+y) for x in left for y in right)
    hist.update({k: 4*v for k, v in reps.items()})
    same((sum(hist.values()), hist[0]), (5**10, 1), "plane total")
    del hist[0]
    same((min(hist), hist[15]), (15, 2480), "plane minimum")
    print("Plane p=5 | 9765625 relations | 2480 of minimum nonzero weight 15")


def tensor_columns(vectors, degree):
    return [[monomial(v, idx) for v in vectors]
            for idx in product(range(len(vectors[0])), repeat=degree)]


def probe_tests():
    for p in (2, 3, 5, 7):
        tau = [x**p % (p*p) for x in range(p)]
        table = carries(tau)
        for x, y in grid(p, 2):
            same(pow(x+p*y, p, p*p), tau[x], "lift independence")
            same(tau[x]*tau[y] % (p*p), tau[x*y % p], "multiplicativity")
            mixed = sum(comb(p, j)//p*x**j*y**(p-j) for j in range(1, p))
            same(table[x][y], -mixed % p, "Witt coefficients")
        line = projective(p, 2)
        same(rank(tensor_columns(line, p), p), p+1, "projective line")
        if p <= 3:
            plane = projective(p, 3)
            equations = tensor_columns(plane, p)
            relations = kernel(equations, len(plane), p)
            same(rank(equations, p), {2: 6, 3: 10}[p], "plane rank")
            hist = Counter()
            for w in grid(p, len(relations)):
                coeff = [x % p for x in lincomb(relations, w)]
                support = [(v, x) for v, x in zip(plane, coeff) if x]
                hist[len(support)] += 1
                if support:
                    same(probe_rank(p, support), 0, "all small cancellations")
                    if p == 3:
                        absorbed = [tuple(x*t % p for t in v) for v, x in support]
                        same(lift(three_copies(absorbed), True, True), (7, 7),
                             "plane tied ranks")
            same(hist, {0: 1, 7: 1} if p == 2 else {0: 1, 9: 26}, "plane census")
        if p == 2:
            block = [(v, 1) for v in plane]
        else:
            block = [((1, a, b), (1, -2, 1)[a]) for a in range(3) for b in range(p)]
        balanced = [(v, 1) for v in line if p == 2 or v[0]]
        results = [probe_rank(p, family) for family in (block, block[:-1], balanced)]
        same(results, [0, p-1, 2*(p-1)], "sharp ranks")
        same(probe_rank(p, [(line[0], 1), (line[0], -1)]), 0,
             "duplicate direction destroys support bound")
        same(probe_rank(p, [(line[0], 1), (line[-1], 1)]), 2*(p-1), "two probes")
        if p > 2:
            weighted = [((1, t), t) for t in range(1, p)]
            same(probe_rank(p, weighted), 3*p-5, "weighted line")
        if p == 3:
            changed = [((2, 0, 0), -1)]+block[1:]
            same(probe_rank(3, changed), 0, "rescaling")
            same(sum(w*((2*v[0])//3) for v, w in changed) % 3, 2,
                 "ordinary section breaks cancellation")
            same((table[1][1], carries(range(3))[1][1]), (1, 0), "sections differ")
        print("Probes", p, "| evaluated and flattened ranks", *results)


def three_copies(rows):
    return [[v, v, v] for v in rows]


def tensor_sum(terms):
    d = len(terms[0][0])
    return [sum(x[i]*y[j]*z[k] for x, y, z in terms)
            for i, j, k in product(range(d), repeat=3)]


def lift(terms, tied, possible):
    # Differentiate numerically with steps of three, including all the
    # higher order terms before reducing. Solve for corrections by finding
    # a relation on columns in which the divided error has coefficient 1.
    d = len(terms[0][0])
    original = tensor_sum(terms)
    check(all(x % 3 == 0 for x in original), "zero mod three")
    moves = list(product(range(len(terms)), ((0, 1, 2),) if tied else ((0,), (1,), (2,)),
                         range(d)))

    def perturb(weights):
        new = [[list(v) for v in t] for t in terms]
        for w, (i, slots, coord) in zip(weights, moves, strict=True):
            for j in slots:
                new[i][j][coord] += 3*w
        return tensor_sum(new)

    cols = [[(x-y)//3 % 3 for x, y in zip(perturb(e), original)]
            for e in identity(len(moves))]
    error = [x//3 % 3 for x in original]
    equations = transpose(cols+[error])
    pivots = row_basis(equations, 3)
    ok = len(cols) not in pivots
    same(ok, possible, "tangent equation", d, tied)
    r = rank(cols, 3)
    same(len(pivots), r+int(not possible), "augmented rank")
    if possible:
        trial = [0]*len(cols)+[1]
        for i in sorted(pivots, reverse=True):
            trial[i] = -dot(pivots[i], trial) % 3
        same([x % 9 for x in perturb(trial[:-1])], [0]*(d**3), "actual lift")
        if d == 4:
            same(3**(len(cols)-r), 3**120, "independent lift count")
    return r, len(pivots)


def ternary():
    # Normalize each direction by its first nonzero entry. Merge scalar
    # coefficients in the field before choosing representatives.
    merged = Counter()
    for a, b in grid(3, 2):
        for v in ((1, a, b, 0), (a, 1, 0, b)):
            u = next(t for t in v if t)
            merged[tuple(u*t % 3 for t in v)] += u
    rows = [tuple(t*c % 3 for t in v) for v, c in merged.items() if c % 3]
    same(len(rows), 15, "projective merge")
    same(probe_rank(3, [(v, 1) for v in rows]), 0, "fifteen probes")
    same([sum(x**3 for x in col) % 9 for col in transpose(rows)],
         [6, 6, 0, 0], "diagonal obstruction")
    terms = three_copies(rows)
    same(lift(terms, True, False), (16, 17), "tied cubes")
    same(lift(terms, False, True), (60, 60), "independent triples")
    print("Plane kernels 6/10 | weights 7x1,9x26 | tied 16/17, free 60/60")


def positions(first, second, p=0):
    # Rows of each stage cut out the subspace, starting with no tests.
    d = len(first[-1][0])
    end = len(first)-1
    same(len(second), end+1, "flag lengths")
    r = [[len(kernel(a+b, d, p)) for b in second] for a in first]
    same((r[0][0], r[-1][0], r[0][-1]), (d, 0, 0), "proper flag tails")
    weights = []
    for i, j in product(range(end), repeat=2):
        m = r[i][j]-r[i+1][j]-r[i][j+1]+r[i+1][j+1]
        check(m >= 0, "negative multiplicity")
        weights.extend([j-i]*m)
    same(len(weights), d, "joint splitting")
    gains = [sum(rank(a+b, p)-rank(c, p)
                 for a, b, c in zip(first, second, single, strict=True))
             for single in (first, second)]
    same(gains, [sum(max(0, sign*w) for w in weights) for sign in (-1, 1)],
         "directional rank gains")
    same(sum(gains), sum(map(abs, weights)), "absolute mass")
    same(sum(weights), sum(r[0])-sum(col[0] for col in r), "balance")
    return tuple(sorted(weights)), gains


def feasible(legs):
    start = (0,)*len(legs[0])
    layer = {start}
    for differences in legs:
        layer = {v for prev in layer for change in permutations(differences)
                 if min(v := tuple(x+y for x, y in zip(prev, change))) >= 0}
    return start in layer


def flags():
    basis = identity(2)
    lines = [[[], [r], basis] for r in projective(2, 2)]
    for i, j in grid(3, 2):
        same(positions(lines[i], lines[j], 2)[0],
             (0, 0) if i == j else (-1, 1), "binary lines")
    def labels(path):
        return tuple(positions(a, b, 2)[0] for a, b in zip(path, path[1:]))
    def single(weights):
        return [[], [e for e, k in zip(basis, weights) if not k], basis]
    for mid in (lines[2], single((1, 1))):
        a, b = lines[:2]
        # For the three-line loop, use the remaining third line as endpoint.
        start, end = (a, b) if mid is lines[2] else (single((1, 0)), single((0, 1)))
        same(labels((start, mid, start)), labels((start, mid, end)), "same increments")
        check(labels((start, start)) != labels((start, end)), "endpoint obstruction")
    path = [(0, 1), (-1, 1), (-1, 1), (-1, 0)]
    other = [path[0], (-2, 2), *path[2:]]
    same(list(map(sum, path)), list(map(sum, other)), "same step totals")
    same((feasible(path), feasible(other)), (True, False), "leg feasibility")
    record("12", "S")

    # Rational cyclic permutation. Delay rows are pulled back one step.
    unit = identity(3)
    cycle = unit[1:]+unit[:1]

    def histories(rows):
        stages = [[]]
        for _ in range(5):
            stages.append(stages[-1]+rows)
            rows = matmul(rows, cycle)
        return stages

    sensors = [histories([e]) for e in unit]
    for i, j in grid(3, 2):
        a, b = sensors[i], sensors[j]
        same([rank(x) for x in a], [0, 1, 2, 3, 3, 3], "observable")
        same([rank(x+y) for x, y in zip(a, b)][:4],
             [0, 1, 2, 3] if i == j else [0, 2, 3, 3], "stacked ranks")
        _, gains = positions(a[:4], b[:4])
        same(gains, [0, 0] if i == j else [2, 2], "cyclic gains")
    # Asymmetric profiles distinguish positive and negative parts.
    different = histories(unit[:2])
    same(positions(sensors[0][:4], different[:4]), ((-1, -1, 0), [2, 0]),
         "signed gains")
    hidden = histories([[1, -1, 0]])
    same([rank(x) for x in hidden], [0, 1, 2, 2, 2, 2], "rank plateau")
    same(kernel(hidden[-1], 3), [[1, 1, 1]], "persistent direction")
    check(rank(hidden[4]+sensors[0][4]) > rank(hidden[4]), "no zero tail at cutoff")


def trace(matrix):
    return sum(row[i] for i, row in enumerate(matrix))


def trace_tests():
    e = identity(2)
    x = [[1, 0], [0, 0]]
    y = [[0, 0], [0, 1]]
    z = [[0, 1], [0, 0]]
    for generators, ambient, target in (([e], [x, y], (1, 0, 1)),
                                         ([x, y], [x, y], (2, 0, 0)),
                                         ([e, z], [e, z], (1, 1, 0))):
        gram = [[trace(matmul(u, v)) for v in generators] for u in generators]
        flattened = [sum(u, []) for u in generators]
        rad = kernel(gram, len(generators))
        image = [lincomb(flattened, w) for w in rad]
        same((rank(gram), rank(image), len(ambient)-rank(flattened)), target,
             "trace radical and fullness")
        same(rank(image), rank(flattened)-rank(gram), "descent loss")
    # A realization with its own nontrivial kernel and a smaller reverse image.
    image = [[1, 0], [0, 1], [1, 1]]
    tests = [[1, 1]]
    null = kernel(matmul(tests, transpose(image)), 3)
    same((len(null), len(kernel(transpose(image), 3)), rank(matmul(null, image))),
         (2, 1, 1), "quotient of radicals")


def disagreement(cells, next_value):
    # Count ordered draws with replacement, via direct pairs on small cells.
    total = sum(map(len, cells.values()))
    prob = Q()
    for cell in cells.values():
        counts = Counter(map(next_value, cell))
        disagreements = sum(n*(len(cell)-n) for n in counts.values())
        prob += Q(disagreements, total*len(cell))
    check(prob == 0 or prob >= Q(1, total), "positive prediction defect")
    return prob


def prediction():
    # All binary colourings and permutations on up to four points.
    for n in range(2, 5):
        for perm in permutations(range(n)):
            for marks in grid(2, n):
                words = [()]*n
                for k in range(1, n+1):
                    words = [(marks[i],)+words[perm[i]] for i in range(n)]
                    cells = group_by(range(n), words.__getitem__)
                    nxt = lambda i: words[perm[i]][-1]
                    value = disagreement(cells, nxt)
                    brute = sum(Q(nxt(i) != nxt(j), n*len(cell))
                                for cell in cells.values() for i in cell for j in cell)
                    same(value, brute, "conditional collision")
                    pairs = sum(words[i] == words[j] for i, j in combinations(range(n), 2))
                    same(pairs, sum(comb(len(c), 2) for c in cells.values()), "inversion")
                    if n == 3 and marks == (0, 0, 1) and perm == (1, 2, 0):
                        same((value, pairs), (Q(1, 3), 1) if k == 1 else (0, 0),
                             "minimal split")
                    if perm == tuple(range(n)):
                        same(value, 0, "perfect prediction")
                        if len(set(marks)) < n:
                            check(pairs > 0, "hidden states")
    # Weighted trace projection, including unequal cells and a biased average.
    pull = [[1, 0], [1, 0], [0, 1]]
    gram = matmul(transpose(pull), pull)
    same(gram, [[2, 0], [0, 1]], "cell masses")
    adj = [[Q(x, gram[i][i]) for x in r] for i, r in enumerate(transpose(pull))]
    proj = matmul(pull, adj)
    same(matmul(proj, proj), proj, "idempotence")
    same(list(map(list, transpose(proj))), proj, "orthogonality")
    for f in grid(3, 3):
        residual = [x-dot(r, f) for x, r in zip(f, proj)]
        same([dot(r, residual) for r in transpose(pull)], [0, 0], "normal equations")
    check(matmul(pull, transpose(pull)) != proj, "unweighted adjoint fails")
    record("25")
    print("Flags | 9 binary line pairs, 9 cyclic pairs, asymmetric gains, trace and prediction")


def step(a, x):
    u, v = x
    return a*u+v, u


def advance(a, x, k):
    for _ in range(k):
        x = step(a, x)
    return x


def clock_matrix(a, n):
    # Construct by following the two coordinate vectors independently.
    return [[u-v for u, v in zip(advance(a, e, n), e)] for e in identity(2)]


def det2(b):
    return b[0][0]*b[1][1]-b[0][1]*b[1][0]


def smith(a, n):
    b = clock_matrix(a, n)
    u = [0, 1]
    for _ in range(n):
        u.append(a*u[-1]+u[-2])
    same(b, [[u[n+1]-1, u[n]], [u[n], u[n-1]-1]], "clock identity")
    g = gcd(*sum(b, []))
    h, r = divmod(abs(det2(b)), g)
    same((r, h % g, g), (0, 0, gcd(u[n], u[n-1]-1)), "Smith factors")
    return b, g, h


def word_cells(points, a, times, row, q):
    return group_by(points, lambda x: tuple(dot(row, advance(a, x, t)) % q for t in times))


def fixed(b, q):
    return [x for x in grid(q, 2) if all(dot(r, x) % q == 0 for r in b)]


def periods(c, g, h):
    # Probe every candidate cyclic shift by its action on a maximum.
    for period, f in ((c, lambda q: gcd(c, q)),
                      (h, lambda q: gcd(g, q)*gcd(h, q)//gcd(c, q))):
        full = [f(q) for q in range(1, 2*period+1)]
        same(full[:period], full[period:], "full cycle")
        same([i for i, x in enumerate(full[:period], 1) if x == max(full)],
             [period], "least period")
        if period > 1:
            check(min(full) >= 1 and max(full) > 1, "bounded nonconstant counts")


def schedules():
    samples = ((0,), (0, 1), (0, 2), (0, 3), (0, 2, 3))
    count = 0
    for a, n in product(range(1, 4), range(1, 9)):
        b, g, h = smith(a, n)
        for times in samples:
            c = gcd(g, *(advance(a, (0, 1), t)[0] for t in times))
            periods(c, g, h)
            for q in range(2, 9):
                states = fixed(b, q)
                same(len(states), gcd(q, g)*gcd(q, h), "return size")
                d = gcd(q, c)
                data = {}
                for row in grid(q, 2):
                    cells = word_cells(states, a, times, row, q)
                    sizes = set(map(len, cells.values()))
                    same(len(sizes), 1, "equal cosets")
                    size = sizes.pop()
                    same(size % d, 0, "fixed scalar lower bound")
                    if gcd(q, det2([row, step(a, row)])) == 1:
                        same(size, d, "universally optimal row")
                    data[row] = (size, len(cells))
                best = (d, gcd(q, g)*gcd(q, h)//d)
                same(data[1, 0], best, "coordinate sensor")
                same((min(x[0] for x in data.values()), max(x[1] for x in data.values())),
                     best, "minimax")
                if len(times) > 1:
                    prev = word_cells(states, a, times[:-1], (1, 0), q)
                    old = len(states)//len(prev)
                    same(disagreement(prev, lambda x: advance(a, x, times[-1])[0] % q),
                         1-Q(d, old), "refinement")
                if times in ((0, 1), (0, 2), (0, 3)):
                    extra = word_cells(states, a, range(0, 6*times[1], times[1]), (1, 0), q)
                    same(len(extra), best[1], "no third-stride gain")
                count += 1
    same(count, 840, "schedules")
    # Conversely test every row at the order of the clock, possibly >8.
    for a, q in product(range(1, 4), range(2, 9)):
        points = grid(q, 2)
        n = next(t for t in range(1, q**4+1)
                 if all(x % q == 0 for x in sum(clock_matrix(a, t), [])))
        same(fixed(clock_matrix(a, n), q), points, "full return")
        for u, v in points:
            size = len(word_cells(points, a, (0, 1), (u, v), q))
            same(size == q*q, gcd(q, u*u-a*u*v-v*v) == 1, "unit criterion")
    points = grid(2, 2)
    for a, n, ts, row in ((1, 3, (0, 3), (1, 0)), (2, 2, (0, 1), (1, 1))):
        same(fixed(clock_matrix(a, n), 2), points, "control grid")
        same(len(word_cells(points, a, ts, row, 2)), 2, "bad stride or primitive row")
        same(len(word_cells(points, a, (0, 1), (1, 0), 2)), 4, "optimal stride")
    same(len({(x[0], advance(1, x, 3)[1] % 2) for x in points}), 4, "switching sensors")
    # Without the zero time, spacing matters, not separate absolute indices.
    same(len(word_cells(points, 1, (1, 4), (1, 0), 2)), 2, "shifted schedule")
    same(gcd(2, advance(1, (0, 1), 1)[0]), 1, "unshifted formula fails")


def clock_lifts():
    seen = set()
    for p, a, n in product((2, 3, 5, 7, 11, 13, 17), range(1, 6), range(1, 25)):
        b = clock_matrix(a, n)
        if any(x % p for x in sum(b, [])):
            continue
        w = [[x//p for x in row] for row in b]
        r = rank(w, p)
        seen.add(r)
        lifted = group_by(fixed(b, p*p), lambda x: tuple(i % p for i in x))
        same(sum(map(len, lifted.values())), p**(4-r), "return lifts")
        for x in grid(p, 2):
            same(len(lifted[x]), 0 if any(dot(row, x) % p for row in w) else p*p,
                 "return obstruction")
    check({0, 2} <= seen, "both trivial and obstructed lifts")
    # Taking A itself modulo two violates the identity hypothesis.
    b = clock_matrix(1, 1)
    same((rank(b, 2), len(fixed(b, 4))), (2, 1), "nonzero derivative")
    record("14")


def full_observer(a, n, m, b, g, h):
    points = grid(m, 2)
    # Only the scalar reading is available. Form histories by actual
    # iteration and calculate conditional losses from integer sums of squares.
    def read(x):
        return (advance(a, x, n)[1]-x[1]) % m
    words = {}
    for x in points:
        w = (read(x), read(step(a, x)), read(advance(a, x, 2)))
        same(w[:2], tuple(dot(r, x) % m for r in reversed(b)), "two readings")
        words[x] = w
    first = group_by(points, read)
    both = group_by(points, lambda x: words[x][:2])
    s, t = gcd(m, g), gcd(m, h)
    same((len(first), len(both)), (m//s, m*m//(s*t)), "image sizes")
    same(disagreement(first, lambda x: words[x][1]), 1-Q(t, m), "collision")
    same(disagreement(both, lambda x: words[x][2]), 0, "perfect prediction")
    same(Q(len(both), len(points)), Q(1, s*t), "Bayes identification")
    total = 0
    for cell in both.values():
        same(len(cell), s*t, "hidden subgroup")
        for values in transpose(cell):
            counts = Counter(values)
            same((len(counts), set(counts.values())), (t, {s}), "coset marginals")
            total += len(cell)*sum(x*x for x in values)-sum(values)**2
    risk = Q(total, s*t*len(points))
    same(risk, Q(m*m*(t*t-1), 6*t*t), "conditional means")
    return len(first), len(both), 1-Q(t, m), risk


def torus():
    witnesses = {}
    count = 0
    for a, n in product(range(1, 11), range(1, 13)):
        b, g, h = smith(a, n)
        for m in range(2, 17):
            result = full_observer(a, n, m, b, g, h)
            count += 1
            if m == 4 and (a, n) in ((1, 3), (4, 1)):
                witnesses[a, n] = (g, h, *result)
        if a <= 4 and n <= 5:
            for p in (2, 3, 5):
                prev = 1
                for j in (1, 2):
                    k = p**j
                    cur = len(fixed(b, k))
                    same(cur, prev*p**int(g % k == 0)*p**int(h % k == 0),
                         "valuation recovery")
                    prev = cur
    same(witnesses, {(1, 3): (2, 2, 2, 4, Q(1, 2), 2),
                     (4, 1): (1, 4, 4, 4, 0, Q(5, 2))}, "trace twins")
    for a, n in witnesses:
        matrix = [advance(a, x, n) for x in identity(2)]
        same((trace(matrix), det2(matrix)), (4, -1), "characteristic polynomial")
        same([trace([advance(a, x, n*j) for x in identity(2)]) for j in range(12)],
             [trace([advance(4, x, j) for x in identity(2)]) for j in range(12)],
             "power traces")
        b = clock_matrix(a, n)
        same({dot(b[1], x) % 4 for x in fixed(b, 4)}, {0}, "wrong population")
    # The trace twins' risks also depend on the prior: a point mass gives
    # zero in both. A constant sensor on the whole grid gives 5/2 in both.
    same(sum(Q((2*x-3)**2, 8) for x in range(4)), Q(5, 2), "constant sensor")
    record("24", "S")
    record("45")
    print("Clocks | 840 schedules, all rows |", count, "full grids | twin risks 2,5/2")


def greedy():
    beta = Q(3722, 2705)
    def itinerary(x, k):
        digits = []
        for _ in range(k):
            digit, x = divmod(beta*x, 1)
            digits.append(digit)
        return x, tuple(digits)
    counts = []
    for k in range(1, 6):
        valid = {}
        for word in grid(2, k):
            # Compose inverse branches on 0 and solve the affine fixed
            # point equation, then check every forward branch.
            v = Q()
            for digit in reversed(word):
                v = (v+digit)/beta
            x = v/(1-beta**(-k))
            if 0 <= x < 1 and itinerary(x, k) == (x, word):
                valid[x] = word
        counts.append(len(valid))
    same(counts, [1, 1, 1, 1, 6], "greedy returns")
    same([beta**k*(beta-1) > 1 for k in (3, 4)], [False, True], "strict threshold")
    start = 1/(beta**5-1)
    same(valid[start], (0, 0, 0, 0, 1), "orbit digits")
    same(len({itinerary(start, k)[0] for k in range(5)}), 5, "primitive")
    word = valid[start]
    for i in range(5):
        word = tuple((y-x) % 5 for x, y in zip(word, word[1:]+word[:1]))
        if i == 3:
            same(word, (1,)*5, "last nonzero difference")
    same(word, (0,)*5, "difference exponent")
    # The mod-5 calculation does not transfer to characteristic two.
    word = valid[start]
    for _ in range(5):
        word = tuple((y-x) % 2 for x, y in zip(word, word[1:]+word[:1]))
    check(any(word), "wrong characteristic")
    record("47")
    same((3**2-2**2) % 5, 0, "formal modular return")
    for i in range(1, 5):
        x = Q(i, 5)
        for _ in range(2):
            x = (Q(3, 2)*x) % 1
        same(x.denominator % 2, 0, "denominator escapes the grid")
    # No common parameter for a higher-degree counting excess and a digit
    # budget was proposed. No polynomial or clock identity is inferred.
    record("46", "L")
    print("Greedy return counts", *counts, "| fourth difference constant, fifth zero")


@lru_cache(None)
def trees(size):
    if size == 1:
        return (None,)
    return tuple((l, r) for k in range(1, size)
                 for l in trees(k) for r in trees(size-k))


def depths(tree, d=0):
    if tree is None:
        return [d]
    return depths(tree[0], d+1)+depths(tree[1], d+1)


def contractions(tree):
    if tree is None:
        return
    left, right = tree
    if right is None and left and left[0] and left[0][0] is None:
        x, y = left[0][1], left[1]
        yield ((x, None), (y, None)), len(depths(x))
    for image, dx in contractions(left):
        yield (image, right), dx
    for image, dx in contractions(right):
        yield (left, image), dx


def descent():
    total = 0
    for n in range(1, 9):
        count = 0
        for tree in trees(n):
            total += 1
            for image, leaves in contractions(tree):
                same(len(depths(image)), n, "size preserving")
                same(sum(depths(tree))-sum(depths(image)), leaves, "strict descent")
                count += 1
    same((total, count), (626, 210), "tree census")
    # Dropping size preservation breaks strict descent already at z=(S S).
    z = (None, None)
    before = (((None, None), None), z)
    after = ((None, z), (None, z))
    check(sum(depths(after)) >= sum(depths(before)), "unrestricted contraction")
    record("34", "S")


def digits(value, b):
    result = []
    while value:
        value, x = divmod(value, b)
        result.append(x)
    return result or [0]


def flows(raw, b):
    value = sum(t*b**i for i, t in enumerate(raw))
    out = digits(value, b)
    # Recover each carry by comparing complete prefix evaluations. This
    # does not run the local normalization recurrence to produce digits.
    path = [0]
    partial = 0
    for i in range(max(len(out), len(raw))):
        x = raw[i] if i < len(raw) else 0
        y = out[i] if i < len(out) else 0
        partial += (x-y)*b**i
        c, rem = divmod(partial, b**(i+1))
        same(rem, 0, "prefix")
        same(x+path[-1], y+b*c, "local transport")
        check(c >= path[-1]//b, "path feasibility")
        path.append(c)
    same(path[-1], 0, "closed path")
    same(sum(raw)-sum(out), (b-1)*sum(path), "mass")
    same(any(path), max(raw) >= b, "zero test")
    return out, path


def radix():
    count = 0
    for b in range(2, 13):
        for n, k in product(range(b*b), (2, 3)):
            x, y = n % b, n//b
            raw = [comb(k, j)*y**j*x**(k-j) for j in range(k+1)]
            out, path = flows(raw, b)
            same(out, digits(n**k, b), "power")
            same(sum(raw), sum(digits(n, b))**k, "raw mass")
            check(sum(raw) >= b or not any(path), "small budget")
            count += 1
        for u, v in product(range(2*b+1), repeat=2):
            candidates = [a for a in range(b*(v+1)) if (u+a)//b == v]
            same(bool(candidates), v >= u//b, "path lift")
            if candidates:
                same(min(candidates), max(0, b*v-u), "least raw input")
        check(feasible([(b,), (-b,)]) and b//b > 0, "closed but not realizable")
        # Enumerate integer progressions in the entire two-digit alphabet,
        # then restrict it by the largest digit in the triple.
        first_bad = b
        for x, z in product(range(b*b), repeat=2):
            if (x+z) % 2:
                continue
            y = (x+z)//2
            if x % b+z % b != 2*(y % b):
                first_bad = min(first_bad, max(max(divmod(t, b)) for t in (x, y, z)))
        same(first_bad, (b+1)//2, "digit threshold")
        k = first_bad
        same((b-k) % b+(b+k) % b, b, "carry in progression")
    same(count, 1298, "power count")
    for b, raw, expected in ((2, [2], 1), (2, [1, 1], 0), (3, [4], 1),
                             (3, [1, 2, 1], 0), (12, [16], 1), (12, [1, 4, 6, 4, 1], 0)):
        same(sum(flows(raw, b)[1]), expected, "same mass, different carry")
    same(sum(digits(2**4, 12)), 5, "small final sum")
    same(sum(digits(13**4, 12)), 16, "large final sum")
    same(sum(flows([1, 2, 1], 2)[1]), 2, "propagation")
    record("26")
    record("67")
    print("Depth | 626 trees | 1298 powers, path lifting and digit thresholds")


def sic():
    # A concrete 3-dimensional example. Work in Z[w] with w²+w+1=0
    # and encode a+b*w by (a,b). Vectors below have squared norm two.
    def times(x, y):
        a, b = x
        c, d = y
        return a*c-b*d, a*d+b*c-b*d

    def bar(x):
        a, b = x
        return a-b, -b

    def add(items):
        return tuple(map(sum, transpose(items)))

    vectors = []
    for r, t in product(range(3), ((-1, 0), (0, -1), (1, 1))):
        u = [(0, 0), (1, 0), t]
        vectors.append(u[r:]+u[:r])
    projectors = [[[times(x, bar(y)) for y in v] for x in v] for v in vectors]
    gram = []
    for u in projectors:
        row = []
        for v in projectors:
            value, imag = add([times(u[i][j], v[j][i]) for i, j in grid(3, 2)])
            same(imag, 0, "real trace")
            row.append(Q(value, 4))
        gram.append(row)
    same(gram, [[Q(1+3*int(i == j), 4) for j in range(9)] for i in range(9)],
         "projector Gram")
    same(rank(gram), 9, "projector span")
    same(rank(gram[:-1]+gram[:1]), 8, "repeated line")
    # The proposed Gram in dimension six is only a conditional test.
    gram6 = [[6*int(i == j)+1 for i in range(36)] for j in range(36)]
    same(rank(gram6), 36, "conditional Gram rank")
    record("27")


def elementary(matrix, d):
    # Recover elementary symmetric functions from power traces. This
    # works on either side of a rectangular Gram factorization.
    a = matrix
    traces = [0]
    e = [Q(1)]
    for k in range(1, d+1):
        traces.append(trace(a))
        value = sum((-1)**(j+1)*traces[j]*e[k-j] for j in range(1, k+1))
        e.append(value/k)
        if k < d:
            a = matmul(a, matrix)
    return e


def bound(n, d):
    return Q(d*d*(n-d+1), n*(n-d-1))


def erasures(n, d, spectrum, scale, exact):
    # Input matrices may have a common positive integral scale.
    totals = [Q(0)]*(d+1)
    losses = []
    for i, j in combinations(range(n), 2):
        e = spectrum((i, j))
        check(e[d] > 0, "nonsingular erasures")
        losses.append(scale*e[d-1]/e[d])
        for k, x in enumerate(e):
            totals[k] += x
    full = spectrum(())
    same(totals, [comb(n-k, 2)*x for k, x in enumerate(full)], "minor sums")
    avg = scale*totals[d-1]/totals[d]
    same(avg, Q(n-d+1, n-d-1)*scale*full[d-1]/full[d], "weighted average")
    check(max(losses) >= avg >= bound(n, d), "two-erasure inequality")
    same(max(losses) == bound(n, d), exact, "equality test")
    return losses, avg


def frames():
    pairs = list(map(frozenset, combinations(range(5), 2)))
    h = [[3 if u == v else 1 if u & v else -1 for v in pairs] for u in pairs]
    same(matmul(h, h), [[6*x for x in row] for row in h], "tight Gram")
    same(rank(h), 5, "frame dimension")

    def restricted(drop):
        keep = [i for i in range(10) if i not in drop]
        return elementary([[h[i][j] for j in keep] for i in keep], 5)

    equal, avg = erasures(10, 5, restricted, 3, True)
    same(Counter(equal), {Q(15, 4): 45}, "all equality witnesses")
    same(avg, Q(15, 4), "equal losses")

    def repeated(drop):
        counts = [6]*6
        for i in drop:
            counts[i % 6] -= 1
        # Multiply polynomials (1 + count X) for a diagonal frame.
        poly = [1]
        for c in counts:
            poly = [x+c*y for x, y in zip(poly+[0], [0]+poly)]
        return list(map(Q, poly))

    losses, avg = erasures(36, 6, repeated, 1, False)
    same(Counter(losses), {Q(13, 12): 90, Q(16, 15): 540}, "repetition controls")
    same((avg, bound(36, 6)), (Q(31, 29), Q(31, 29)), "six-dimensional bound")
    same(Q(36-6, 6*35), Q(1, 7), "equality overlap")
    same(Q(4, 6)+Q(10)/(25-Q(1, 7)), Q(31, 29), "tight rank-two update")

    # Four rational unit directions, all pairwise independent, not tight.
    rows = [(5, 0), (0, 5), (3, 4), (4, 3)]
    check(all(dot(v, v) == 25 for v in rows), "unit rows after scaling")

    def uneven(drop):
        v = [x for i, x in enumerate(rows) if i not in drop]
        return elementary(matmul(transpose(v), v), 2)

    strict, avg = erasures(4, 2, uneven, 25, False)
    check(max(strict) > avg > bound(4, 2), "two independent strict gaps")
    repeated_rows = identity(2)*2
    same(rank([repeated_rows[i] for i in (0, 2)]), 1, "singular erasure")
    # Centre and shift the same four noise outcomes, check both covariances.
    for shift in (0, 1):
        errors = [(i+shift, j) for i, j in product((-1, 1), repeat=2)]
        means = [Q(sum(col), 4) for col in transpose(errors)]
        centred = [[x-m for x, m in zip(v, means)] for v in errors]
        same(matmul(transpose(centred), centred), [[4, 0], [0, 4]], "covariance")
        same(Q(sum(dot(v, v) for v in errors), 4), 2+shift, "mean shift")
    record("57")
    print("Erasure losses | 45 equal 15/4, 630 controls | bound 31/29 | bias 2 -> 3")


def main():
    why()
    sections()
    jets()
    probe_tests()
    larger_kernels()
    ternary()
    flags()
    trace_tests()
    prediction()
    schedules()
    clock_lifts()
    torus()
    greedy()
    descent()
    radix()
    sic()
    frames()
    same(set(comparisons), {str(i)+str(j) for i, j in combinations(range(1, 8), 2)},
         "complete pair coverage")
    same({k for k, v in comparisons.items() if v == "S"}, {"12", "24", "34", "36"},
         "obstructions")
    same(Counter(comparisons.values()), {"T": 16, "S": 4, "L": 1}, "scope")
    print("21 pairs | 16 typed, 4 obstructions, 1 untyped | T1-T4 passed")
    print("PASS")


if __name__ == "__main__":
    main()
