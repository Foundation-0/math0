"""Independent exact checks for the three mathematical arguments.

Run from any directory. Only the local statements and deliverable text are
inputs. No solver modules, generated fixtures or third-party packages are used.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache, reduce
from hashlib import sha256
from itertools import combinations, product
from math import lcm, prod
from operator import and_, or_
from pathlib import Path
import re


def check(ok, why):
    if not ok:
        raise ValueError(why)


# A setoid is encoded by its off-diagonal unordered pairs. After EqvGen,
# reversing any seed or adding a loop makes no difference. A zero mask is
# represented by a nonempty diagonal seed, even on the singleton carrier.
def partition_lab(n):
    points = range(n)
    edges = tuple(combinations(points, 2))
    bit = [[0] * n for _ in points]
    for k, (x, y) in enumerate(edges):
        bit[x][y] = bit[y][x] = 1 << k
    masks = range(1 << len(edges))
    full = masks[-1]
    members = [[k for k in range(len(edges)) if s >> k & 1] for s in masks]

    def is_setoid(s):
        # A triangle with exactly two sides is the only transitivity failure.
        return all(sum(bool(s & b) for b in (bit[i][j], bit[j][k], bit[k][i])) != 2
                   for i, j, k in combinations(points, 3))

    eqs = tuple(filter(is_setoid, masks))
    check(len(eqs) == (0, 1, 2, 5, 15)[n], "partition count")
    closures = [reduce(and_, (e for e in eqs if s | e == e)) for s in masks]
    maps = tuple(product(points, repeat=n))
    all_maps = (1 << len(maps)) - 1
    preserves = dict.fromkeys(eqs, 0)
    hits = [defaultdict(int) for _ in edges]
    for j, f in enumerate(maps):
        image = [bit[f[u]][f[v]] for u, v in edges]
        for k, b in enumerate(image):
            hits[k][b] |= 1 << j
        for e in eqs:
            if all(image[k] & ~e == 0 for k in members[e]):
                preserves[e] |= 1 << j

    # The four static color axioms give precisely a meet-closed family
    # of thresholds including equality and the total relation. Enumerate
    # these directly, before imposing the last axiom.
    pool = [e for e in eqs if 0 < e < full]
    meets = [(a, b, a & b) for a, b in combinations(pool, 2) if a & b not in (a, b)]
    families = set()
    invalid = 0
    for subset in range(1 << len(pool)):
        family = frozenset({0, full} | {e for i, e in enumerate(pool) if subset >> i & 1})
        if any(a in family and b in family and c not in family for a, b, c in meets):
            continue
        # Hull by descending subset dynamic programming, independent of paths.
        hull = [s if s in family else full for s in masks]
        for k in range(len(edges)):
            for s in masks:
                hull[s] &= hull[s | (1 << k)]
        colors = [hull[1 << k] for k in range(len(edges))]
        check(all(reduce(or_, (colors[k] for k in members[e]), 0) == e
                  for e in family), "order reflection")
        check(all(hull[bit[i][j]] & ~hull[bit[i][k] | bit[j][k]] == 0
                  for i, j, k in product(points, repeat=3)), "triangle")
        good = reduce(and_, (preserves[e] for e in family), all_maps)
        admissible = all_maps
        marked = []
        for k, color in enumerate(colors):
            mark = 0
            for b, which in hits[k].items():
                if b & ~color:
                    admissible &= ~which
                if which & good:
                    mark |= b
            marked.append(mark)
        check(good == admissible and good != 0, "maps preserving all thresholds")
        con = frozenset(e for e in eqs if good & ~preserves[e] == 0)
        connected = []
        for s in masks:
            generated = closures[reduce(or_, (marked[k] for k in members[s]), 0)]
            check(generated in con and s & ~generated == 0, "marked closure compatibility")
            check(generated & ~hull[s] == 0, "path escapes threshold")
            connected.append(generated)
        witness = connected == hull
        check(witness == (con == family), "connectivity versus extra congruences")
        if witness:
            families.add(family)
        else:
            invalid += 1
        if n == 4 and family == {0, full, bit[0][1], bit[2][3]}:
            seeds = bit[0][1] | bit[2][3]
            check(hull[seeds] == full and connected[seeds] == seeds and seeds in con,
                  "two disjoint pairs must fail the fifth axiom")
        if n == 3 and family == {0, full, bit[0][1], bit[1][2]}:
            check(witness and hull[bit[0][2]] == full, "two-atom diamond")
            adjacent = bit[0][1] | bit[1][2]
            check(marked[0] | marked[2] == adjacent != connected[adjacent] == full,
                  "unclosed images miss the third side")
            for f, target in (((0, 1, 1), bit[0][1]), ((1, 1, 2), bit[1][2])):
                check(good >> maps.index(f) & 1 and bit[f[0]][f[2]] == target,
                      "Boolean diamond placement")
        if n == 3 and family == {0, full}:
            restricted = [f for f in maps if f == tuple(points) or len(set(f)) == 1]
            image = reduce(or_, (bit[f[0]][f[1]] for f in restricted))
            check(witness and closures[image] == bit[0][1] != hull[bit[0][1]],
                  "constants and identity miss a required placement")
        if n == 3 and family == set(eqs):
            check(good.bit_count() == 4 and witness, "three-atom diamond")
        if n <= 3:
            # Recompute with every literal nonempty directed seed set.
            directed = tuple(product(points, repeat=2))
            for code in range(1, 1 << len(directed)):
                pairs = [p for i, p in enumerate(directed) if code >> i & 1]
                images = {(f[u], f[v]) for i, f in enumerate(maps)
                          if good >> i & 1 for u, v in pairs}
                paths = images | {(v, u) for u, v in images} | {(i, i) for i in points}
                for z in points:
                    paths.update((x, y) for x, y in directed
                                 if (x, z) in paths and (z, y) in paths)
                s = reduce(or_, (bit[x][y] for x, y in pairs))
                check(connected[s] == reduce(or_, (bit[x][y] for x, y in paths)),
                      "directed EqvGen")
    check(frozenset({0, full}) in families, "empty or trivial signature case")

    # A separate pass over all single-operation unary signatures. For
    # each partition require that every block maps into a single block.
    unary = set()
    for f in maps:
        con = set()
        for e in eqs:
            labels = [min(y for y in points if not bit[x][y] & ~e) for x in points]
            if len({(labels[x], labels[f[x]]) for x in points}) == len(set(labels)):
                con.add(e)
        unary.add(frozenset(con))
        check(frozenset(con) in families, "unary signature")
    if n == 4:
        check(len(maps) == 256 and len(unary) == 137, "unary family count")

    # Independent test of telescoping for arbitrary operation tables. The
    # quotient test groups input tuples by their coordinate classes.
    if n <= 3:
        arities = (0, 1, 2, 3) if n < 3 else (0, 1, 2)
        for arity in arities:
            inputs = tuple(product(points, repeat=arity))
            slots = {p: j for j, p in enumerate(inputs)}
            lines = [tuple(slots[p[:i] + (u,) + p[i+1:]] for u in points)
                     for i in range(arity) for p in inputs if p[i] == 0]
            index = {f: i for i, f in enumerate(maps)}
            blocks = {}
            for e in eqs:
                label = [min(y for y in points if bit[x][y] & ~e == 0) for x in points]
                blocks[e] = (label, [tuple(label[x] for x in p) for p in inputs])
            census = Counter()
            for table in product(points, repeat=len(inputs)):
                slices = reduce(or_, (1 << index[tuple(table[j] for j in line)]
                                      for line in lines), 0)
                congruences = set()
                for e, (label, classes) in blocks.items():
                    quotient = {}
                    stable = all(quotient.setdefault(c, label[v]) == label[v]
                                 for c, v in zip(classes, table))
                    check(stable == (slices & ~preserves[e] == 0), "coordinate replacement")
                    if stable:
                        congruences.add(e)
                census[frozenset(congruences)] += 1
                check(frozenset(congruences) in families, "algebra failed forward direction")
            if n == 3 and arity == 2:
                check(sum(census.values()) == 19683 and len(census) == 8, "binary family count")
    return len(families), invalid


def graphs():
    totals = [partition_lab(n) for n in range(1, 5)]
    check(totals == [(1, 0), (1, 0), (8, 0), (303, 1789)], "threshold family census")
    print("Threshold families (witness, rejected) for 1..4 points", totals)


# Logarithms are represented by their rational prime coefficients. This lets
# us compare KL decompositions identically, even for non-dyadic probabilities.
@lru_cache(None)
def valuations(z):
    check(z > 0, "undefined logarithm")
    factors = Counter()
    prime = 2
    while prime * prime <= z:
        while z % prime == 0:
            factors[prime] += 1
            z //= prime
        prime += 1
    if z > 1:
        factors[z] += 1
    return factors


def term(vector, weight, ratio):
    q = Q(ratio)
    for p, e in valuations(q.numerator).items():
        vector[p] += weight * e
    for p, e in valuations(q.denominator).items():
        vector[p] -= weight * e


@lru_cache(None)
def log_bounds(x):
    # Integrate 2/(1-u^2) from 0 to (x-1)/(x+1). The discarded
    # geometric tail is bounded using the final denominator throughout.
    x = Q(x)
    check(x >= 1, "log bound domain")
    if x > 2:
        k = (x.numerator // x.denominator).bit_length() - 1
        lo, hi = log_bounds(x / (1 << k))
        l, u = log_bounds(2)
        return lo + k * l, hi + k * u
    t = (x-1) / (x+1)
    low = sum(2*t**j/j for j in range(1, 26, 2))
    return low, low + 2*t**27/(27*(1-t*t))


def enclose(vector):
    low = high = Q(0)
    for p, w in vector.items():
        a, b = log_bounds(p)
        low += w * (a if w > 0 else b)
        high += w * (b if w > 0 else a)
    return low, high


@lru_cache(None)
def entropy_constants():
    # Alternating expansion of exp(-1) through degrees 11 and 12.
    a = inv_e = Q(1)
    for j in range(1, 12):
        a *= Q(-1, j)
        inv_e += a
    upper = inv_e - a/12
    l, u = log_bounds(2)
    check(Q(693, 1000) < l < u < Q(694, 1000), "log two endpoints")
    check(Q(367, 1000) < inv_e < upper < Q(368, 1000), "inverse e endpoints")
    check(log_bounds(Q(10, 3))[1] < Q(121, 100), "entropy endpoint")
    check(Q(7, 20)**2 < Q(1, 8) < Q(9, 25)**2, "dimension-three threshold")
    check(Q(17, 32)*693 > 368 and 3*693 - 2*368 > Q(4000, 3), "rounded margins")
    check(2*Q(7, 20)*Q(3, 4)*693 > Q(3, 10)*1210, "rounded two-cell margin")
    check(Q(2, 3) < l < u < 2*inv_e, "logarithmic stop allowance")
    check(3*l-2*upper > Q(4, 3), "two-dimensional separation target")
    check(6*l/4 > 1, "coarse dimension threshold")
    b = 3*l/4
    # At the fourth dyadic law the coarse b*q bound does not pay the
    # residual loss. The height-one and height-two split matters.
    check(3*u*Q(9, 64) < Q(7, 16)*log_bounds(Q(16, 7))[0], "coarse retry estimate")
    # In dimension three let a0=2^(-3/2). The following uses a
    # rational lower bound for a0 and the three possible first counts.
    a0 = Q(7, 20)
    check(a0*a0 < Q(1, 8) and 3*a0 > 1, "first-heavy count")
    check(1-2*a0 == Q(3, 10) < inv_e, "monotonic residual range")
    check(2*a0*b > Q(3, 10)*log_bounds(Q(10, 3))[1], "two first-level cells")
    check(b*(a0+Q(4, 8)) > upper, "one first-level and two second-level cells")
    check(2*b > u and 3*b > u, "large jumps")
    # phi_2'(1/8)=1+6b-3L, phi_2(1/8)=2b/8, b=3L/4.
    check(1 + 6*b - 3*u > 9*u/4, "second-level tangent slope")
    check((6*Q(3,4) - 3 - 9*Q(1,4))/8 == -Q(3,32), "second-level intercept")
    check(Q(17, 32)*l > upper, "single second-level allowance")
    check((3*Q(3, 4)-1)/2 - Q(3, 32) == Q(17, 32), "absorbed entropy cost")
    return l, u, inv_e, upper


def explore(n, distribution, *, inclusive=False, strict_stop=False, no_retry=False,
            skip_first=False):
    """Read disjoint uniform cylinders top-down using integer mass units.

    A prefix below a uniform block cannot become heavy before that block.
    Track the law at every attempted history by its full set of surviving
    input blocks, including when a residual is sent back to the same cell.
    """
    B = 1 << n
    check(sum(distribution.values()) == 1, "probability normalization")
    unit = lcm(*(Q(w).denominator for w in distribution.values()))
    weights = {p: int(unit*Q(w)) for p, w in distribution.items()}
    check(all(w > 0 and all(0 <= x < B for x in p) for p, w in weights.items()),
          "nonempty cylinders")
    initial = Counter()
    for p, w in weights.items():
        check(all(p[:j] not in weights for j in range(len(p))), "overlapping cylinders")
        term(initial, Q(w, unit), Q(w*B**len(p), unit))
    balance = Counter()
    terminal_cost = Counter()
    depth = tries = stopped = 0
    trace = Counter()
    visited = set()
    todo = [((), (), tuple(weights))]
    while todo:
        history, base, support = todo.pop()
        check(history not in visited, "duplicate run history")
        visited.add(history)
        total = sum(weights[p] for p in support)
        tries += total
        prefix = Counter()
        for p in support:
            check(p[:len(base)] == base, "event support outside cell")
            for h in range(len(base)+1, len(p)+1):
                prefix[p[:h]] += weights[p]
        heavy = set()
        for cell, value in prefix.items():
            diff = value*value*B**(len(cell)-len(base)) - total*total
            if diff > 0 or (inclusive and diff == 0):
                heavy.add(cell)
        groups = defaultdict(list)
        for p in support:
            levels = range(len(base)+1, len(p)+1)
            if skip_first:
                levels = reversed(levels)
            hit = next((p[:h] for h in levels if p[:h] in heavy), None)
            groups[hit].append(p)
        hop = stop_mass = 0
        local = Counter()
        for cell, paths in groups.items():
            w = sum(weights[p] for p in paths)
            delta = 0 if cell is None else len(cell) - len(base)
            hop += delta*w
            term(balance, Q(w, unit), Q(w*B**delta, total))
            if n >= 3:
                term(local, Q(w, total), Q(w*B**delta, total))
            if cell is not None:
                check(prefix[cell] == w, "overlapping first-heavy cells")
                todo.append((history+(cell,), cell, paths))
                continue
            if not no_retry and (2*w <= total if strict_stop else 2*w < total):
                check(w < total, "no progress")
                todo.append((history+(None,), base, paths))
                continue
            stop_mass = w
            stopped += w
            depth += len(base)*w
            trace[len(history)+1, len(base)] += Q(w, unit)
            terminal = Counter()
            for p in paths:
                for h in range(len(base)+1, len(p)+1):
                    terminal[p[:h]] += weights[p]
                term(terminal_cost, Q(weights[p], unit),
                     Q(weights[p]*B**(len(p)-len(base)), w))
            check(all(v*v*B**(len(c)-len(base)) <= 4*w*w for c, v in terminal.items()),
                  "terminal regularity")
        check(total <= 2*(hop+stop_mass), "attempt charge")
        if n >= 3:
            term(local, Q(4*stop_mass-n*hop, 4*total), 2)
            check(enclose(local)[0] >= 0, "one-step entropy inequality")
    check(stopped == unit and tries <= 2*(unit+depth), "run conservation")
    balance.update(terminal_cost)
    check(balance == initial, "KL identity at the original uniform reference")
    mean_depth = Q(depth, unit)
    slack = Counter(initial)
    slack.subtract(terminal_cost)
    term(slack, -n*mean_depth/4, 2)
    if n >= 3:
        check(enclose(slack)[0] + entropy_constants()[0] >= 0, "terminal budget")
        if n >= 6:
            check(enclose(slack)[0] >= 0, "tight budget without additive term")
    else:
        check(terminal_cost == Counter(), "nonuniform terminal cell")
    return trace, mean_depth, Q(tries, unit), initial


def expect_failure(callback, reason):
    try:
        callback()
    except ValueError as exc:
        check(str(exc) == reason, "wrong rejection reason")
        return
    raise ValueError("control accepted: " + reason)


def entropy():
    l, u, inv_e, upper = entropy_constants()
    retry = {(0,): Q(3, 4), **{(i,): Q(1, 16) for i in range(1, 5)}}
    half = {(0, 0): Q(1, 2), **{(i,): Q(1, 16) for i in range(1, 9)}}
    jump = {(i, 0): Q(1, 16) for i in range(16)}
    cases = [
        ({(): 1}, {(1, 0): 1}),
        (retry, {(2, 1): Q(3, 4), (3, 1): Q(1, 4)}),
        (half, {(1, 0): Q(1, 2), (3, 2): Q(1, 2)}),
        (jump, {(2, 2): 1}),
        ({(0, 0, 0): 1}, {(4, 3): 1}),
        ({(0,): Q(15, 16), (1,): Q(1, 16)}, {(2, 1): Q(15, 16), (3, 1): Q(1, 16)}),
    ]
    for law, expected in cases:
        check(explore(8, law)[0] == expected, "n=8 trace")
    check(explore(8, retry, inclusive=True)[0] == {(2, 1): 1}, "strict threshold mutant")
    check(explore(8, half, strict_stop=True)[0] != cases[2][1], "stop mutant")
    expect_failure(lambda: explore(8, retry, no_retry=True), "terminal regularity")
    check(explore(8, half, skip_first=True)[0] == {(1, 0): Q(1, 2), (2, 2): Q(1, 2)},
          "skipping a heavy ancestor changes the clock")
    # At the half-stop the regularity multiplier two is attained.
    check(2*half[(1,)] == Q(1, 8) > Q(1, 16), "regularity tightness")
    check(Q(1, 16)/Q(1, 4) > Q(2, 16), "premature stop loses regularity")
    for k in range(1, 65):
        small = {(i,): Q(1, k) for i in range(k)} if k <= 8 else {
            divmod(i, 8): Q(1, k) for i in range(k)}
        explore(3, small)

    # Exercise each boundary subcase. The first jump
    # distribution is determined independently from the displayed masses.
    for numerators, first_counts in [
        ({(i, 0): 20 for i in range(5)}, (0, 5)),
        ({(0,): 36, (1,): 36, (2,): 28}, (2, 0)),
        ({(0,): 40, (1, 0): 15, (1, 1): 15, (2,): 30}, (1, 2)),
        ({(0,): 36, (1, 0): 18, (2,): 23, (3,): 23}, (1, 1)),
        ({(0,): 36, (1, 0, 0): 12, (1, 1, 0): 12, (2,): 20, (3,): 20}, (1, 0)),
    ]:
        law = {p: Q(v, 100) for p, v in numerators.items()}
        trace = explore(3, law)[0]
        for h, count in enumerate(first_counts, 1):
            hits = [v for p, v in law.items() if len(p) == h and v*v*8**h > 1]
            check(len(hits) == count and trace[2, h] == sum(hits), "dimension-three case")
    # Replay the four dyadic boundary laws by their joint time and depth laws.
    # Every light remainder has mass below one half and retries. For
    # these four laws the remaining first-level cells then all jump.
    for blocks, numerators, one, two in (
        (("00", "10", "20", "3"), (4, 4, 4, 4), 0, 12),
        (("0", "1", "2"), (6, 6, 4), 12, 0),
        (("0", "10", "20", "3"), (6, 3, 3, 4), 6, 6),
        (("0", "10", "2", "3"), (6, 3, 4, 3), 6, 3),
    ):
        law = {tuple(map(int, p)): Q(v, 16) for p, v in zip(blocks, numerators)}
        want = {(2, 1): Q(one, 16), (2, 2): Q(two, 16), (3, 1): Q(16-one-two, 16)}
        check(explore(3, law)[0] == Counter(want), "dyadic boundary law")
    r, s = Q(33, 64), Q(31, 64)
    row = r, r*s, 3*s*s/5, 2*s*s/5
    for x, lower in zip((1/r, 1/s, Q(5, 3), Q(5, 2)), (662, 724, 510, 916)):
        check(1000*log_bounds(x)[0] > lower, "quoted logarithm")
    check(6*(1388-(1+s)*(662*r+724*s)-s*s*Q(3*510+2*916, 5)) < 1250,
          "rounded product bound")
    for j in range(4):
        law = [v/sum(row[j:]) for v in row[j:]]
        check(law[0] > Q(1, 2), "unique heavy child")
        for q in law[1:]:
            check(q <= Q(2, 5) and all(q*max(row)**(h-1)*2**h < 1 for h in range(1, 7)),
                  "masked descendant")
    check(s*r*r > Q(1, 8), "old split must admit a hidden heavy grandchild")
    leaves = {p: prod(row[x] for x in p) for p in product(range(4), repeat=6)}
    trace, depth, tries, cost = explore(2, leaves)
    check(depth == 6 and all(d == 6 for _, d in trace), "dimension-two terminal cells")
    check(tries == 1+6*sum((i+1)*w for i, w in enumerate(row)), "dimension-two attempts")
    analytic = Counter({2: Q(12)})
    for multiplier, split in ((1+s, r), (s*s, Q(3, 5))):
        for p in (split, 1-split):
            term(analytic, 6*multiplier*p, p)
    check(analytic == cost, "six-level product KL")
    check(enclose(cost)[1] < Q(5, 4) < Q(4, 3) < 3*l-2*upper, "dimension-two violation")
    print("Entropy: strict thresholds, retry, stop, jumps, n=3 bounds, n=2 counterexample",
          len(leaves), "leaves, expected attempts", tries)


# Complex arithmetic in Q[i], with explicit components. No native complex
# values enter any of the polynomial, bin or interpolation computations.
class GI(tuple):
    def __new__(cls, a=0, b=0):
        if isinstance(a, cls):
            return a
        return tuple.__new__(cls, (Q(a), Q(b)))

    def __add__(self, other):
        c, d = GI(other)
        return GI(self[0]+c, self[1]+d)

    __radd__ = __add__

    def __neg__(self):
        return GI(-self[0], -self[1])

    def __sub__(self, other):
        return self + (-GI(other))

    def __mul__(self, other):
        a, b = self
        c, d = GI(other)
        return GI(a*c-b*d, b*c+a*d)

    __rmul__ = __mul__

    def bar(self):
        return GI(self[0], -self[1])

    def __pow__(self, k):
        if k < 0:
            length = (self*self.bar())[0]
            check(length > 0, "repeated interpolation node")
            return (self.bar()*Q(1, length))**(-k)
        return prod([self]*k, start=GI(1))


I = GI(0, 1)


def circle(t):
    a, b = Q(1-t*t, 1+t*t), Q(2*t, 1+t*t)
    check(a*a+b*b == 1 and b/(1+a) == t, "circle inverse")
    return GI(a, b)


def gram_square(terms):
    # A term is a scalar, a monomial (a,b,d,z exponents), and an
    # independent vector. x,U,V denote the differentiated frame.
    # Compute the complete symmetric bilinear square before cancellation.
    relations = {
        'uu': (1, '1'), 'vv': (1, '1'), 'uv': (0, '1'),
        'Uu': (0, '1'), 'Vv': (0, '1'), 'Vu': (-1, 'Uv'),
    }
    poly = defaultdict(GI)
    for (f, p, i), (g, q, j) in product(terms, repeat=2):
        key = ''.join(sorted((i, j)))
        sign, key = relations.get(key, (1, key))
        coeff = GI(f)*g*sign
        a, b, d, z = map(sum, zip(p, q))
        if b == 2:  # b^2 = 1-a^2
            poly[a, 0, d, z, key] += coeff
            poly[a+2, 0, d, z, key] -= coeff
        else:
            poly[a, b, d, z, key] += coeff
    return {m: v for m, v in poly.items() if v != GI()}


def angular_identities():
    # Cleared polynomial identities for the circle and its derivative.
    A, B, C = (1, 0, -1), (0, 2, 0), (1, 0, 1)

    def times(p, q):
        return [sum(x*y for i, x in enumerate(p) for j, y in enumerate(q) if i+j == k)
                for k in range(5)]

    def deriv(p):
        return tuple(k*p[k] for k in range(1, len(p)))

    check([x+y for x, y in zip(times(A, A), times(B, B))] == times(C, C), "unit identity")
    for f, g in ((A, tuple(-x for x in B)), (B, A)):
        check([x-y for x, y in zip(times(deriv(f), C), times(f, deriv(C)))]
              == [2*v for v in g]+[0, 0], "quotient derivative")
    sq = gram_square([(1, (0, 0, 0, 0), 'x'), (1, (1, 0, 0, 0), 'U'),
                      (1, (0, 1, 0, 0), 'V'), (-1, (0, 1, 1, 0), 'u'),
                      (1, (1, 0, 1, 0), 'v')])
    expected = {
        (0, 0, 0): {'xx': 1, 'VV': 1}, (1, 0, 0): {'Ux': 2}, (0, 1, 0): {'Vx': 2},
        (2, 0, 0): {'UU': 1, 'VV': -1}, (1, 1, 0): {'UV': 2},
        (0, 0, 1): {'Uv': 2}, (0, 1, 1): {'ux': -2}, (1, 0, 1): {'vx': 2},
        (0, 0, 2): {'1': 1},
    }
    check(sq == {powers+(0, k): GI(c) for powers, terms in expected.items()
                 for k, c in terms.items()}, "real quadratic coefficients")
    # Substitute d=z^2 and a=(z+1/z)/2, b=(z-1/z)/(2i) directly
    # in the differentiated *real* frame. This bypasses isotropic bases.
    h = Q(1, 2)
    frame = [(1, 0, 'x'), (h, 1, 'U'), (h, -1, 'U'),
             (-I*h, 1, 'V'), (I*h, -1, 'V'), (I*h, 3, 'u'),
             (-I*h, 1, 'u'), (h, 3, 'v'), (h, 1, 'v')]
    laurent = gram_square([(c, (0, 0, 0, z), vector) for c, z, vector in frame])
    check({p[3] for p in laurent} == set(range(-2, 5)), "Laurent support")
    check({p: c for p, c in laurent.items() if p[3] >= 4} == {(0, 0, 0, 4, '1'): GI(1)},
          "Laurent normalization")
    return times(A, A), times(A, B), times(A, C), times(B, C), times(C, C)


def det(rows):
    # Signed exterior product of rows. The bit mask is the set of columns
    # already chosen. Sign counts reversals with the new column.
    current = {0: Q(1)}
    for row in rows:
        check(len(row) == len(rows), "square matrix required")
        after = defaultdict(Q)
        for s, v in current.items():
            for j, a in enumerate(row):
                if a and not s >> j & 1:
                    sign = (-1)**((s >> j).bit_count())
                    after[s | 1 << j] += sign*v*a
        current = after
    return current.get((1 << len(rows))-1, Q(0))


def bins(size, count):
    check(Q(size, count) < Q(1, 2), "insufficient bin resolution")
    # Check wraparound and signed floor semantics, including right endpoints.
    def color(x):
        return (count*(x - x//1))//1

    for k in range(-2*count, 2*count+1):
        for r in (Q(0), Q(1, 2), Q(999, 1000)):
            check(color((k+r)/count) == k % count, "signed fractional bin")
    # A whole table can meet the zero row sums and the half diagonal
    # while remaining monochromatic in coarse bins. This is a control on
    # the final inference alone, with no geometric realization assumed.
    table = []
    for i in range(size):
        deviations = [Q(-1, 2*size*(size-1))]*size
        deviations[i] *= 1-size
        # All off-diagonal deviations must be equal, independent of i.
        table.append([Q(1, size) - int(j == 0) + v for j, v in enumerate(deviations)])
    check(all(sum(row) == 0 for row in table), "control row sums")
    check(sum(row[i] for i, row in enumerate(table)) == Q(1, 2), "control diagonal")
    coarse = size//2
    check(len({tuple((v*coarse)//1 % coarse for v in row) for row in table}) == 1,
          "coarse bins do not separate the table")
    check(len({tuple(map(color, row)) for row in table}) == size, "fine bins separate the table")
    # A coarse bound permits size equal errors summing to a half.
    err = Q(1, 2*size)
    check((2*size-1)*err < 1 and size*err == Q(1, 2), "coarse bin control")


def nine(ts, polys):
    def vand(xs):
        return prod(y-x for x, y in combinations(xs, 2))

    def matrix(speeds):
        return [(1, a, b, a*a, a*b, d, d*a, d*b, d*d)
                for (a, b), d in zip(map(circle, ts), speeds)]

    aa, ab, ac, bc, cc = polys
    five = det([cc, ac, bc, aa, ab])
    three = det([(1, 0, 1), (1, 0, -1), (0, 2, 0)])
    check(five*three != 0, "cleared interpolation bases")
    speeds = [0]*5+[1]*3+[2]
    rows = matrix(speeds)
    determinant = det(rows)
    factor = (2*five*three*vand(ts[:5])*vand(ts[5:8]) /
              (prod(1+t*t for t in ts[:5])**2*prod(1+t*t for t in ts[5:8])))
    check(determinant == factor != 0, "block determinant")
    check(det(matrix(speeds[:-1]+[1])) == 0, "two-speed collapse")
    # Last-column cofactors, rather than solving the transposed system.
    c = [(-1)**i*det([row[:-1] for j, row in enumerate(rows) if j != i]) /
         (2*determinant) for i in range(9)]
    check([sum(w*x for w, x in zip(c, col)) for col in zip(*rows)]
          == [0]*8+[Q(1, 2)], "real weights")
    return determinant


def seven(ts):
    nodes = tuple(map(circle, ts))
    weights = []
    for i, z in enumerate(nodes):
        others = nodes[:i]+nodes[i+1:]
        weights.append(z**2 * prod((z-y for y in others), start=GI(1))**-1)
    for k in range(-2, 5):
        check(sum(w*z**k for z, w in zip(nodes, weights)) == GI(int(k == 4)),
              "seven-point Laurent coefficients")
    # In the stationary orthonormal frame the formal output has components
    # -b*z^2 and a*z^2. The Hermitian variant loses the top coefficient.
    values, wrong = [], []
    for z in nodes:
        a, b = z
        x, y = z**2*(-b), z**2*a
        check(x+I*y == I*z**3, "complex velocity")
        values.append(x*x + y*y)
        wrong.append(x*x.bar() + y*y.bar())
    check(sum(w*v for w, v in zip(weights, values)) == GI(1), "bilinear sum")
    # A moving frame in four coordinates, with a transverse component
    # in each derivative. Differentiate orthonormality at e1,e2.
    turn = GI(2, -3)
    U = (GI(), turn, GI(1, 4), GI(-2, 3))
    V = (-turn, GI(), GI(3, 2), GI(-5, -1))
    X = (GI(1, 2), GI(0, 1), GI(-3, 0), GI(-1, 7))
    observed = GI()
    for (a, b), z, w in zip(nodes, nodes, weights):
        velocity = [x+u*a+v*b for x, u, v in zip(X, U, V)]
        velocity[0] -= z**2*b
        velocity[1] += z**2*a
        observed += w*sum(v*v for v in velocity)
    check(observed == GI(1), "moving-frame weighted square")
    check(sum(w*v for w, v in zip(weights, wrong)) == GI(), "Hermitian mutant")
    check(sum(w*z**(-2)*v for w, z, v in zip(weights, nodes, values)) == GI(),
          "missing shift")
    return weights


def circles():
    polys = angular_identities()
    ts = tuple(range(9))
    determinant = nine(ts, polys)
    check(determinant == Q(4608, 2172015625), "rational determinant")
    weights = seven(ts[:7])
    expect_failure(lambda: seven(ts[:6]+(0,)), "repeated interpolation node")
    for den in (2, 5, 13):
        sample = [Q(x, den) for x in (0, 4, -1, 5, -2, 15, -7, 6, -12)]
        nine(sample, polys)
        seven(sample[:7])
    bins(9, 20)
    bins(7, 16)
    expect_failure(lambda: bins(9, 16), "insufficient bin resolution")
    expect_failure(lambda: bins(7, 12), "insufficient bin resolution")
    print("Circle identities: real determinant", determinant,
          "complex weights", len(weights), "Laurent powers -2..4")


ROOT = Path(__file__).resolve().parent
PROOF = 'COMPARATOR_WAVE2_SOLVES.md'
PINS = {
    'GaussianFiniteEntropy': (184, 199, '37eff76b72a2653affad98f7855e40a1bb1e518df2bf9b9ccdfd780e7b6e54b5'),
    'EuclideanRamseyNine': (26, 31, 'ab8ee7f671e70ade5db03334815dad6f6fc96010e2889b8be3b9fe2f81d99976'),
    'FiniteCongruenceGraph': (57, 59, '2ee495def2e1228bf13df520f6c66699ec22b2cd3bc1ae7383a30957aae9f967'),
}


def read_quotes(body, sources):
    # Work entirely on bytes. Check all citation-like tokens and all
    # source fences. Explicit lean4 sketches have a different language tag.
    rows = body.splitlines(keepends=True)
    seen = []
    fences = set()
    for i, row in enumerate(rows):
        if re.search(rb'\.lean\s*:', row):
            header = re.fullmatch(rb'([A-Za-z0-9_]+)\.lean:(\d+)-(\d+)\n', row)
            check(header is not None, "invalid source locator")
            name = header[1].decode('ascii')
            a, b = int(header[2]), int(header[3])
            check(name in sources and 1 <= a <= b <= len(sources[name]), "source range")
            end = i + 2 + (b-a+1)
            check(end < len(rows) and rows[i+1] == b'```lean\n'
                  and rows[end].rstrip(b'\n') == b'```', "source fence")
            check(rows[i+2:end] == sources[name][a-1:b], "source text")
            seen.append((name, a, b))
            fences.add(i+1)
        if row.strip() == b'```lean':
            check(i in fences, "unattributed quotation")
    return seen


def citations():
    refs_dir = ROOT / 'refs' / 'ComparatorChallenges'
    if not refs_dir.is_dir():
        print("SKIP source pins (refs/ComparatorChallenges not present)")
        return
    sources = {}
    for name, (_, _, digest) in PINS.items():
        data = (ROOT / 'refs' / 'ComparatorChallenges' / (name+'.lean')).read_bytes()
        check(sha256(data).hexdigest() == digest, "reference hash " + name)
        sources[name] = data.splitlines(keepends=True)
    expected = [(name, a, b) for name, (a, b, _) in PINS.items()]
    body = (ROOT / PROOF).read_bytes()
    seen = read_quotes(body, sources)
    check(Counter(seen) == Counter(expected), "theorem quotation coverage")
    for name, a, b in expected:
        line = sources[name][a-1]
        expect_failure(lambda: read_quotes(body.replace(line, b' '+line, 1), sources),
                       "source text")
        locator = f"{name}.lean:{a}-{b}".encode()
        shifted = f"{name}.lean:{a-1}-{b-1}".encode()
        expect_failure(lambda: read_quotes(body.replace(locator, shifted, 1), sources),
                       "source text")
    for doc in sorted(ROOT.glob('*COMPARATOR_WAVE2*.md')):
        if doc.name != PROOF:
            seen.extend(read_quotes(doc.read_bytes(), sources))
    print("Source pins", len(PINS), "verbatim blocks", len(seen),
          "lines", sum(b-a+1 for _, a, b in seen))


def main():
    citations()
    entropy()
    circles()
    graphs()
    print("PASS independent exact checks")


if __name__ == '__main__':
    main()
