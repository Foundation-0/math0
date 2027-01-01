#!/usr/bin/env python3
"""Independent exact certificate audit. Run with or without the source checkout."""

from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations
from math import comb
from pathlib import Path


class InvalidCertificate(ValueError):
    """A mathematical check or source comparison failed."""


def demand(claim, detail):
    if not claim:
        raise InvalidCertificate(detail)


def reject(test, *values):
    """A negative control counts only if a certificate condition rejects it."""
    try:
        test(*values)
    except InvalidCertificate:
        return
    raise InvalidCertificate(f"unrejected mutation in {test.__name__}")


EXCLUSIONS = """
FourRowPermanent AtomicGaussian DimensionTenPair FiniteCongruenceGraph
GaussianFiniteEntropy EuclideanRamseyNine GrothendieckElementaryExpansion
FormulaHitting ProjectionVolume EuclideanRamseySpherical SnakyCertificate
SnakyConditional SnakyTwentyOne ThreeStateTreeClauses ThreeStateSupercritical
HadamardCubeFiber HilbertCrouzeix CrouzeixHilbert DirectCrouzeix PartialPermutation
TraceIdealTransportSupport DimensionTenChannel EuclideanRamseyCircle
EuclideanRamseyQuadratic EuclideanRamseyTransitive FiniteEntropySeparation
MatchingEntropyBounds MatchingPSD MatchingAffineLift BinaryMatching
GroupRingDeterminant CauchyHorizonBranching EulerHarmonicJets EulerLocalFlows
ExactFourier EntangledGames AlgorithmicThinTrees MatrixRemoval MetricEntropyDuality
C1EntropyCounterexample TriangleFace MidpointLenses TruffetCounterexample
""".split()


def disjoint(stems):
    demand(len(EXCLUSIONS) == len(set(EXCLUSIONS)) == 43, "exclusion cardinality")
    demand(len(stems) == len(set(stems)) == 3, "three distinct targets")
    demand(set(stems).isdisjoint(EXCLUSIONS), "previously covered source")


def source_match(raw, start, quote, digest):
    expected = quote.encode("utf-8").split(b"\n")
    lines = raw.split(b"\n")
    demand(lines[start - 1:start - 1 + len(expected)] == expected,
           f"declaration at line {start}")
    demand(sha256(raw).hexdigest() == digest, "source context")


def provenance():
    stems = [row[0] for row in SOURCES]
    disjoint(stems)
    reject(disjoint, [stems[0], stems[1], stems[0]])
    for name in EXCLUSIONS:
        reject(disjoint, [stems[0], stems[1], name])
    base = Path(__file__).resolve().parent
    refs = base / "refs"
    directory = refs / "openai_math" / "lean" / "ComparatorChallenges"
    paper = base / "TITANS_W3_FULL_SOLVES.md"
    body = paper.read_bytes() if paper.exists() else None
    for stem, start, quote, digest in SOURCES:
        finish = start + quote.count("\n")
        label = f"{stem}.lean:{start}-{finish}"
        if body is not None:
            demand(label.encode() in body, "locator " + label)
            demand(body.count(b"\n" + quote.encode() + b"\n") == 1, "quotation " + label)
        if refs.exists() or refs.is_symlink():
            raw = (directory / f"{stem}.lean").read_bytes()
            source_match(raw, start, quote, digest)
            reject(source_match, raw, start + 1, quote, digest)
            reject(source_match, raw + b" ", start, quote, digest)
    print("PASS 3 distinct targets, 43 exclusions, 0 overlaps")
    if refs.exists():
        print("PASS 3 upstream declarations and complete source digests")
    else:
        print("SKIP upstream checkout absent")
    if body is not None:
        print("PASS 3 quoted declarations in the proof document")


# openai/math at a2bbc6fd79ca59f967fa6599169d1e688ca75185
SOURCES = (
    ("EgyptianFractions", 64, """theorem one_expansions_finite_and_bounded :
    (∀ k : ℕ, Set.Finite (OneExpansions k) ∧
    F k ≤ k ^ (2 ^ k - 1)) ∧
  (∀ k : ℕ, ∀ n : Fin k → ℕ, IsOneExpansion n →
    ∀ i : Fin k, n i ≤ k ^ (2 ^ i.val)) := by""",
     "e96f5967735c7f7af64fc306601a5280d20f5752799e8c9a5fcc424cd421c0f6"),
    ("SwitchChain", 163, """theorem switch_connectivity :
    ∀ (n : Nat) (d : Fin n → Nat), 4 ≤ n → (∀ v, d v ≤ n - 1) → Graphical n d → ∀ G H : GraphState n d, Relation.ReflTransGen (SwitchStep n d) G H := by""",
     "b138abf5c2f30bf7124064f3b9c1464ff9110ca4647e6a2f1117b131f636e18e"),
    ("Nagata", 174, """theorem exists_positive_degree_equation_of_homogeneous_cycle
    (cycle : Ideal TernaryPolynomial →₀ ℕ) (nonzero : cycle ≠ 0)
    (homogeneous : ∀ ideal ∈ cycle.support,
      ideal.IsPrime ∧ ideal ≠ ⊥ ∧ ideal.IsPrincipal ∧
        ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ)) :
    ∃ polynomial : TernaryPolynomial,
      polynomial ≠ 0 ∧ polynomial.IsHomogeneous polynomial.totalDegree ∧
        0 < polynomial.totalDegree ∧ equationIdealCycle polynomial = cycle := by""",
     "2b82cb8149a85456b0651d04caa37aa78411367dc17c4bd9aaf556022ef6eaea"),
)


# Solve the last two slots via (a*u-b)(a*v-b)=b*b, u<v, for a/b left.
def completions(slots, left=Q(1), prior=0):
    a, b = left.numerator, left.denominator
    if slots == 0:
        if not a:
            yield ()
    elif slots == 1:
        if a == 1 and b > prior:
            yield (b,)
    elif slots == 2:
        for small in range(1, b):
            large, rem = divmod(b * b, small)
            u, r = divmod(small + b, a)
            v, s = divmod(large + b, a)
            if not (rem or r or s) and prior < u < v:
                yield u, v
    else:
        # 1/u < left < slots/u, by positivity and strict order.
        for u in range(max(prior, b // a) + 1, (slots * b - 1) // a + 1):
            for tail in completions(slots - 1, left - Q(1, u), u):
                yield (u,) + tail


def read_box(word, bases):
    demand(len(word) == len(bases), "box arity")
    place, address = 1, 0
    for digit, base in zip(word, bases):
        demand(1 <= digit <= base, "coordinate outside product")
        address += (digit - 1) * place
        place *= base
    demand(0 <= address < place, "box index")
    rest = address
    for digit, base in zip(word, bases):
        rest, residue = divmod(rest, base)
        demand(residue + 1 == digit, "mixed radix inverse")
    demand(rest == 0, "unread index")
    return address, place


def greedy_comparison(word):
    # Partial summation with increasing weights n_i, tested at every proper cut.
    gap = back = ratio_sum = Q(0)
    ratio_prod = Q(1)
    p = q = 1
    for i, d in enumerate(word[:-1], 1):
        g = q + 1
        q *= g
        p *= d
        back += gap * (d - (word[i - 2] if i > 1 else 0))
        gap += Q(1, g) - Q(1, d)
        ratio_sum += Q(d, g)
        ratio_prod *= Q(d, g)
        demand(ratio_sum - i == d * gap - back, "partial summation")
        demand(ratio_prod == Q(p, q) and ratio_prod * i**i <= ratio_sum**i,
               "ratio product or arithmetic mean bound")
        demand(gap >= 0 and gap + Q(1, q) >= Q(1, p), "greedy prefix bound")
        if not gap:
            demand(not back and p == q and d == g, "greedy equality")
    demand(word[-1] <= q and (word[-1] == q) == (not gap), "last denominator")


def validate_expansion(word):
    k = len(word)
    demand(all(type(d) is int and d >= 1 for d in word), "positive denominators")
    demand(all(a < b for a, b in zip(word, word[1:])), "strict increase")
    tail = sum((Q(1, d) for d in word), Q(0))
    demand(tail == 1, "reciprocal sum")
    product = scaled = 1
    bounds = []
    for i, d in enumerate(word):
        demand(scaled == product * tail and scaled >= 1, "integral remainder")
        demand(d * scaled <= (k - i) * product, "tail estimate")
        ceiling = k ** (2 ** i)
        demand(product <= k ** (2 ** i - 1), "prefix estimate")
        demand(d <= k * product <= ceiling, "coordinate estimate")
        bounds.append(ceiling)
        tail -= Q(1, d)
        scaled, product = d * scaled - product, d * product
    demand(scaled == tail == 0, "terminal remainder")
    greedy_comparison(word)
    return read_box(word, bounds)


def audit_expansions():
    totals = []
    maxima = []
    for k in range(7):
        width = k ** (2 ** k - 1)
        bases = tuple(k ** (1 << j) for j in range(k))
        demand(read_box(bases, bases) == (width - 1, width), "box cardinality")
        seen = set()
        maximum = 0
        for word in completions(k):
            demand(len(word) == k, "expansion arity")
            index, size = validate_expansion(word)
            demand(size == width and index not in seen, "injection or repetition")
            seen.add(index)
            maximum = max(maximum, word[-1])
        demand(len(seen) <= width, "count bound")
        totals.append(len(seen))
        maxima.append(maximum)
    demand(totals == [0, 1, 0, 1, 6, 72, 2320], "enumeration totals")
    demand(maxima == [0, 1, 0, 6, 42, 1806, 3263442], "last coordinates")
    # Greedy examples saturate the lower bound on every proper residual.
    for k in range(3, 13):
        prefix, p = [], 1
        for _ in range(k - 1):
            prefix.append(p + 1)
            p *= p + 1
            demand(1 - sum(Q(1, n) for n in prefix) == Q(1, p), "unit remainder")
        validate_expansion(tuple(prefix) + (p,))
    for bad in [(), (0, 1), (2, 2), (3, 2, 6), (2, 3, 7), (1, 2)]:
        reject(validate_expansion, bad)
    reject(read_box, (1,), (0,))
    reject(read_box, (2, 3, 6), (3, 9, 5))
    print("PASS expansions k=0..6 counts", totals, "maxima", maxima)



def vertex_bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask -= low


def switch_check(g, h, remove, add, four, incidence):
    demand(four.bit_count() == 4 and four >> len(incidence) == 0, "four-set")
    demand(remove != add, "matching inequality")
    for part in (remove, add):
        demand(part.bit_count() == 2, "matching size")
        for v, mask in enumerate(incidence):
            demand((part & mask).bit_count() == (four >> v) & 1, "matching incidence")
    demand(remove & g == remove and add & g == 0, "switch preconditions")
    demand(((g & ~remove) | add) == h, "proposal result")


def check_differences(rows, deg, all_bits):
    # All induced residual graphs on at most six vertices occur as graphs here.
    # Enumerate even those ties not selected by a particular sorting policy.
    comparisons = 0
    for v, neighbors in enumerate(rows):
        for x in vertex_bits(all_bits ^ neighbors ^ (1 << v)):
            for y in vertex_bits(neighbors):
                if deg[x] < deg[y]:
                    continue
                others = all_bits ^ (1 << x) ^ (1 << y) ^ (1 << v)
                positive = rows[x] & ~rows[y] & others
                negative = rows[y] & ~rows[x] & others
                delta = positive.bit_count() - negative.bit_count()
                demand(delta == 1 + deg[x] - deg[y] and positive, "exchange witness")
                comparisons += 1
    return comparisons


def audit_graphs(n):
    edges = list(combinations(range(n), 2))
    count = 1 << len(edges)
    incidence = [sum(1 << j for j, edge in enumerate(edges) if v in edge)
                 for v in range(n)]
    # Generate all matchings directly from the ambient graph space by degree.
    rows = [(0,) * n]
    for u, v in edges:
        old = len(rows)
        for j in range(old):
            row = list(rows[j])
            row[u] |= 1 << v
            row[v] |= 1 << u
            rows.append(tuple(row))
    classes = {}
    matchings = {}
    tests = 0
    for g, row in enumerate(rows):
        d = tuple(bits.bit_count() for bits in row)
        classes.setdefault(d, set()).add(g)
        if sum(d) == 4 and max(d) == 1:
            four = sum(1 << v for v in range(n) if d[v])
            matchings.setdefault(four, []).append(g)
        tests += check_differences(row, d, (1 << n) - 1)
    demand(len(matchings) == comb(n, 4) and all(len(m) == 3 for m in matchings.values()),
           "matching catalogue")
    arcs = [set() for _ in rows]
    for four, options in matchings.items():
        for m, p in permutations(options, 2):
            # Only four bits are prescribed. Enumerate all submasks of the rest.
            free = (count - 1) ^ (m | p)
            sub = free
            while True:
                g, h = sub | m, sub | p
                switch_check(g, h, m, p, four, incidence)
                demand(h not in arcs[g], "repeated directed move")
                arcs[g].add(h)
                if sub == 0:
                    break
                sub = (sub - 1) & free
    steps = sum(map(len, arcs))
    demand(steps == 6 * comb(n, 4) * (1 << (len(edges) - 4)), "move count")
    # Check the actual directed closure independently of the pivot construction.
    if n == 5:
        pentagon = sum(1 << edges.index(e) for e in ((0, 1), (1, 2), (2, 3), (3, 4), (0, 4)))
        opposite = (count - 1) ^ pentagon
        demand({pentagon, opposite} <= classes[(2,) * n], "complement degrees")
    diameter = pairs = 0
    for fiber in classes.values():
        pairs += len(fiber) ** 2
        for g in fiber:
            demand(all(g in arcs[h] for h in arcs[g]), "missing reverse")
            visited = boundary = {g}
            distance = 0
            while boundary:
                new = set().union(*(arcs[h] for h in boundary)) - visited
                visited = visited | new
                boundary = new
                if new:
                    distance += 1
                    if n == 5 and g == pentagon and opposite in new:
                        demand(distance == 3, "five-cycle sharpness")
            demand(visited == fiber, "closure differs from labeled degree fiber")
            diameter = max(diameter, distance)
    bound = sum((m - 1) // 2 for m in range(4, n + 1))
    demand(diameter <= bound, "pivot length bound")
    expected = {
        4: (64, 54, 88, 24, 1, 96),
        5: (1024, 533, 3436, 1920, 3, 4800),
        6: (32768, 6944, 502112, 184320, 3, 337920),
    }
    demand((len(rows), len(classes), pairs, steps, diameter, tests) == expected[n],
           "directed graph census")
    if n in (4, 5):
        demand(diameter == bound, "sharp small diameters")
    if n == 4:
        # Matching M=01,23, N=02,13, third matching K=03,12.
        m, p, t = matchings[15]
        demand(arcs[m] == {p, t} and arcs[p] == {m, t}, "matching triangle")
        reject(switch_check, m, m, m, m, 15, incidence)
        reject(switch_check, m, p, m, p, 7, incidence)
        reject(switch_check, m, p, m, 3, 15, incidence)
        reject(switch_check, 0, p, m, p, 15, incidence)
        reject(switch_check, m | p, p, m, p, 15, incidence)
        reject(switch_check, m, t, m, p, 15, incidence)

        def graph(*edge_list):
            return sum(1 << edges.index(e) for e in edge_list)

        trap = graph((0, 2), (1, 3), (2, 3))
        a, b = rows[trap][2:4]
        demand(a.bit_count() == b.bit_count() and
               (a & 14).bit_count() < (b & 14).bit_count(), "frozen degree trap")
        chord = graph((0, 2), (1, 2), (1, 3))
        after = graph((0, 1), (1, 2), (2, 3))
        demand(after in arcs[chord] and rows[chord][1] & ~rows[chord][2] == 12,
               "adjacent pair must exclude its own endpoints")
    print(f"PASS n={n} graphs={count} fibers={len(classes)} ordered_pairs={pairs}"
          f" steps={steps} diameter={diameter} exchanges={tests}")



def frozen_example():
    edges = list(combinations(range(7), 2))
    incidence = [sum(1 << j for j, e in enumerate(edges) if i in e) for i in range(7)]

    def encode(*pairs):
        return sum(1 << edges.index(uv) for uv in pairs)

    def neighbors(g, v):
        return {u for e in edges if v in e and g & encode(e) for u in e if u != v}

    g = encode((0, 1), (1, 3), (2, 3), (4, 5), (2, 6))
    h = encode((0, 2), (1, 3), (1, 4), (3, 5), (2, 6))
    mid = encode((0, 1), (1, 3), (2, 4), (3, 5), (2, 6))
    for state in (g, mid, h):
        demand([len(neighbors(state, i)) for i in range(7)] == [1, 2, 2, 2, 1, 1, 1],
               "degree vector")
        demand(neighbors(state, 6) == {2}, "frozen row")
    demand(neighbors(g, 2) - neighbors(g, 1) == {6}, "only frozen exchange")
    demand((h ^ g).bit_count() == 6, "two moves necessary")
    for a, b, four in [(h, mid, 23), (mid, g, 60)]:
        switch_check(a, b, a & ~b, b & ~a, four, incidence)
        switch_check(b, a, b & ~a, a & ~b, four, incidence)
    reject(switch_check, h, g, h & ~g, g & ~h, 23, incidence)


def components(a, b):
    # a and b are fixed-point-free involutions. Common edges count once.
    remaining = set(range(len(a)))
    count = 0
    while remaining:
        v = remaining.pop()
        count += 1
        w = a[v]
        while w != v:
            remaining.remove(w)
            z = b[w]
            if z == v:
                break
            remaining.remove(z)
            w = a[z]
    return count


def matching_moves(state):
    pairs = [(i, j) for i, j in enumerate(state) if i < j]
    for (i, j), (u, v) in combinations(pairs, 2):
        for x, y in ((u, v), (v, u)):
            result = list(state)
            result[i], result[x], result[j], result[y] = x, i, y, j
            yield tuple(result)


def audit_matchings():
    frozen_example()
    size = 1
    for r in range(1, 6):
        size *= 2 * r - 1
        source = tuple(i ^ 1 for i in range(2 * r))
        target = tuple((i + (1 if i % 2 else -1)) % (2 * r) for i in range(2 * r))
        distances = {target: 0}
        queue = [target]
        for state in queue:
            c = components(target, state)
            demand(r - c == distances[state], "distance formula")
            for other in matching_moves(state):
                demand(abs(components(target, other) - c) <= 1, "component bound")
                if other not in distances:
                    distances[other] = distances[state] + 1
                    queue.append(other)
        demand(len(queue) == size and distances[source] == r - 1, "alternating cycle")
    # Explicitly certify the long path with the same four-set predicate.
    for r in range(2, 33):
        vertices = range(2 * r)
        index = {e: 1 << j for j, e in enumerate(combinations(vertices, 2))}
        incidence = [0] * len(vertices)
        for (a, b), bit in index.items():
            incidence[a] |= bit
            incidence[b] |= bit
        state = sum(index[i, i+1] for i in range(0, 2 * r, 2))
        target = index[0, 2*r-1] | sum(index[i, i+1] for i in range(1, 2*r-1, 2))
        for j in range(2, 2 * r, 2):
            m = index[0, j-1] | index[j, j+1]
            p = index[0, j+1] | index[j-1, j]
            other = state ^ m ^ p
            switch_check(state, other, m, p, 1 | (7 << (j-1)), incidence)
            state = other
        demand(state == target, "cycle endpoint")
    print("PASS frozen example, matching distances through 10 vertices, paths through 64")



# Sparse polynomials in X,Y,Z. Normalize by the lexicographically leading term.
ZERO_EXP = (0, 0, 0)
UNIT = {ZERO_EXP: Q(1)}
X = {(1, 0, 0): Q(1)}
Y = {(0, 1, 0): Q(1)}
Z = {(0, 0, 1): Q(1)}
LINE = {**X, **Y, **Z}
CONIC = {(1, 0, 1): Q(1), (0, 2, 0): Q(-1)}


def scale(poly, coefficient):
    return {e: c * coefficient for e, c in poly.items() if c * coefficient}


def accumulate(poly, exponent, coefficient):
    total = poly.get(exponent, 0) + coefficient
    if total:
        poly[exponent] = total
    else:
        poly.pop(exponent, None)


def times(a, b):
    result = {}
    for u, c in a.items():
        for v, d in b.items():
            accumulate(result, tuple(i + j for i, j in zip(u, v)), c * d)
    return result


def quotient(a, b):
    """Exact division by one nonzero polynomial. None denotes nondivisibility."""
    demand(b, "division by zero polynomial")
    leading = max(b)
    remainder, out = dict(a), {}
    while remainder:
        old = max(remainder)
        delta = tuple(i - j for i, j in zip(old, leading))
        if min(delta) < 0:
            return None
        factor = Q(remainder[old], b[leading])
        out[delta] = factor
        for e, c in times({delta: factor}, b).items():
            accumulate(remainder, e, -c)
        demand(not remainder or max(remainder) < old, "lexicographic descent")
    demand(times(out, b) == a, "exact division")
    return out


def homogeneous_degree(poly):
    demand(poly and all(poly.values()), "nonempty reduced support")
    degree = max(map(sum, poly))
    top = {e: c for e, c in poly.items() if sum(e) == degree}
    # A homogeneous principal ideal must contain this nonzero component.
    demand(quotient(top, poly) == UNIT and top == poly, "inhomogeneous generator")
    demand(degree > 0, "constant generator")
    return degree


def prime_class(poly):
    """Certify rational lines and nonsingular conics even over the complex field."""
    degree = homogeneous_degree(poly)
    demand(degree in (1, 2), "outside the finite prime certificate family")
    if degree == 2:
        a, b, c, d, e, f = (poly.get(u, 0) for u in (
            (2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0), (1, 0, 1), (0, 1, 1)))
        # The Hessian of a product of linear forms has rank at most two.
        determinant = 8*a*b*c + 2*d*e*f - 2*a*f*f - 2*b*e*e - 2*c*d*d
        demand(determinant != 0, "singular conic")
    return tuple(sorted(scale(poly, Q(1, poly[max(poly)])).items()))


def recover_cycle(entries, polynomial, degree):
    demand(entries, "nonzero cycle")
    weights = {}
    for generator, power in entries:
        demand(type(power) is int and power > 0, "positive support weights")
        key = prime_class(generator)
        weights[key] = weights.get(key, 0) + power
    demand(homogeneous_degree(polynomial) == degree, "equation degree")
    demand(sum(sum(key[0][0]) * m for key, m in weights.items()) == degree,
           "weighted degree")
    remaining = polynomial
    recovered = {}
    for key in weights:
        factor = dict(key)
        while (result := quotient(remaining, factor)) is not None:
            recovered[key] = recovered.get(key, 0) + 1
            remaining = result
    demand(set(remaining) == {ZERO_EXP}, "unlisted component")
    demand(weights == recovered, "wrong multiplicity")
    return len(recovered)


def multinomial_example():
    # Direct coefficient formula for X^2 (X+Y+Z)^3 (XZ-Y^2)^2.
    out = {}
    for i in range(4):
        for j in range(4 - i):
            for k in range(3):
                weight = (-1)**k * comb(2, k) * comb(3, i) * comb(3 - i, j)
                accumulate(out, (7-i-j-k, i+2*k, j+2-k), Q(weight))
    return out


def transverse_tests(poly, a, b, c, scalar):
    """Three one-variable restrictions detect orders independently of division."""
    # (t,1,1), (1,1,t-2), (1,1,t+1) meet just the respective components at t=0.
    for axis, shift, order, unit in (
            (0, 0, a, 2**b * (-1)**c), (2, -2, b, (-3)**c), (2, 1, c, 3**b)):
        terms = {}
        for exponent, coefficient in poly.items():
            d = exponent[axis]
            for i in range(d + 1):
                accumulate(terms, i, coefficient * comb(d, i) * shift ** (d - i))
        demand(terms and min(terms) == order, "transverse order")
        demand(terms[order] == scalar * unit, "transverse leading coefficient")


def audit_cycles():
    poly = multinomial_example()
    demand(len(poly) == 24 and poly[7, 0, 2] == poly[2, 7, 0] == 1, "endpoint terms")
    cycle = [(X, 2), (LINE, 3), (CONIC, 2)]
    demand(recover_cycle(cycle, poly, 9) == 3, "three components")
    aliases = [(X, 1), (scale(X, -3), 1), (scale(CONIC, Q(5, 7)), 2),
               (scale(LINE, Q(-4, 3)), 3)]
    demand(recover_cycle(aliases, scale(poly, Q(-7, 11)), 9) == 3, "associate classes")
    demand(recover_cycle([(X, 1)], X, 1) == 1, "minimum degree")
    # The basis after reducing Y^2 to XZ has Y exponent 0 or 1.
    # Images under (X,Y,Z)=(u^2,uv,v^2) have distinct exponent pairs.
    images = set()
    for i in range(10):
        for j in range(2):
            for k in range(10):
                image = 2 * i + j, 2 * k + j
                demand(image not in images, "conic normal forms collide")
                images.add(image)
    demand(sum(CONIC.values()) == 0 and
           {(2*i+j, 2*k+j) for i, j, k in CONIC} == {(2, 2)}, "conic vanishing")
    # Exercise repeated components, missing variables and cancellation.
    checked = 0
    for a in range(4):
        for b in range(4):
            for c in range(4):
                if not a + b + c:
                    continue
                parts, product = [], UNIT
                for f, m in ((X, a), (LINE, b), (CONIC, c)):
                    if m:
                        parts.append((f, m))
                        for _ in range(m):
                            product = times(product, f)
                recover_cycle(parts, product, a + b + 2 * c)
                scalar = (-3)**a * Q(1, 2)**b * Q(5, 3)**c
                transverse_tests(product, a, b, c, 1)
                transverse_tests(scale(product, scalar), a, b, c, scalar)
                checked += 1
                if (a, b, c) == (2, 3, 2):
                    demand(product == poly, "multinomial identity")
    demand(checked == 63, "nonzero multiplicity triples")
    # The other sign also gives a prime conic, but its ideal is different.
    other_conic = {(1, 0, 1): Q(1), (0, 2, 0): Q(1)}
    demand(prime_class(other_conic) != prime_class(CONIC), "distinct conic classes")
    reject(recover_cycle, [(X, 2), (LINE, 3), (other_conic, 2)], poly, 9)
    reject(transverse_tests, poly, 3, 2, 2, 1)
    reject(transverse_tests, poly, 2, 3, 2, -1)
    reject(recover_cycle, [], poly, 9)
    reject(recover_cycle, [({}, 1)], poly, 9)
    reject(recover_cycle, [(UNIT, 1)], UNIT, 0)
    reject(recover_cycle, [({**X, **UNIT}, 1)], X, 1)
    reject(recover_cycle, [(times(X, Y), 1)], times(X, Y), 2)
    reject(recover_cycle, [({**times(X, X), **times(Y, Y)}, 1)], poly, 9)
    reject(recover_cycle, [(X, 0)] + cycle, poly, 9)
    reject(recover_cycle, cycle, {}, 9)
    reject(recover_cycle, cycle, {**poly, **UNIT}, 9)
    reject(recover_cycle, cycle, poly, 8)
    reject(recover_cycle, [(X, 3), (LINE, 2), (CONIC, 2)], poly, 9)
    reject(recover_cycle, [(Z, 2), (LINE, 3), (CONIC, 2)], poly, 9)
    corrupted = dict(poly)
    accumulate(corrupted, (7, 0, 2), 1)
    reject(recover_cycle, cycle, corrupted, 9)
    print(f"PASS {checked} cycles, degree 9 witness ({len(poly)} terms),"
          " associate invariance and transverse orders")


def main():
    provenance()
    audit_expansions()
    for n in range(4, 7):
        audit_graphs(n)
    audit_matchings()
    audit_cycles()
    print("PASS independent finite checks and negative controls")


if __name__ == "__main__":
    main()
