"""Independent exact regression checks for three openai/math declarations.

Run directly with Python 3. No proof script, package, or checkout is required.
The finite tests complement the universal arguments in the audit.
"""

from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path


def insist(ok, label):
    if not ok:
        raise ValueError(label)


def reject(predicate, changed, label):
    insist(not predicate(changed), "mutation survived: " + label)


# Inclusive source ranges stop just before the upstream placeholder.
PINS = (
    ("TriangleFace", 169, 184,
     "0b6b19f837991da8842a33f72947e2feeb595ea31f912ce2d6f607f40422391b",
     "203c07ba9b18146455db7bfdab8b47abe4cfff36c775f01350ab44f5f190a810"),
    ("MidpointLenses", 328, 336,
     "c9d84a074da6e635c7e10bb4b2a1fc6a40d2c0487a53e8df16b82f9d5754edca",
     "fc347b02015fc11cf9f6a7de94459ec30e219e949c8245352af23e2cabfc135c"),
    ("TruffetCounterexample", 118, 128,
     "03fe8de8feab6eeb5144931898f079a0f900e695bf3f8c5d3de3dbc177e21169",
     "f6226e8ba68e6f902c5968a4fda4c6ed991588442b12fb3d9c144efb19e44ebb"),
)
EXCLUDED = """
FourRowPermanent AtomicGaussian DimensionTenPair FiniteCongruenceGraph
GaussianFiniteEntropy EuclideanRamseyNine GrothendieckElementaryExpansion
FormulaHitting ProjectionVolume EuclideanRamseySpherical SnakyCertificate
SnakyConditional SnakyTwentyOne ThreeStateTreeClauses ThreeStateSupercritical
HadamardCubeFiber HilbertCrouzeix CrouzeixHilbert DirectCrouzeix
PartialPermutation TraceIdealTransportSupport DimensionTenChannel
EuclideanRamseyCircle EuclideanRamseyQuadratic EuclideanRamseyTransitive
FiniteEntropySeparation MatchingEntropyBounds MatchingPSD MatchingAffineLift
BinaryMatching GroupRingDeterminant CauchyHorizonBranching EulerHarmonicJets
EulerLocalFlows ExactFourier EntangledGames AlgorithmicThinTrees MatrixRemoval
MetricEntropyDuality C1EntropyCounterexample
""".split()


def sources():
    stems = {pin[0] for pin in PINS}
    insist(len(set(EXCLUDED)) == len(EXCLUDED) == 40, "exclusion cardinality")
    insist(len(stems) == len(PINS) == 3 and stems.isdisjoint(EXCLUDED), "lock")
    refs = Path(__file__).resolve().parent / "refs"
    if not refs.exists() and not refs.is_symlink():
        print("Source checkout absent. Skipping only source comparisons.")
        return
    for stem, start, finish, full, part in PINS:
        path = refs / "openai_math" / "lean" / "ComparatorChallenges" / (stem + ".lean")
        raw = path.read_bytes()
        decl = b"".join(raw.splitlines(True)[start - 1:finish])
        insist(sha256(raw).hexdigest() == full, stem + " file")
        insist(sha256(decl).hexdigest() == part, stem + " statement")
        reject(lambda b: sha256(b).hexdigest() == part, decl.replace(b"=", b"!", 1), stem)
    print("All three source and statement digests match.")


def covers(order, edges):
    """Enumerate perfect covers by pivoting on the least uncovered vertex."""
    def visit(free):
        if not free:
            yield frozenset()
            return
        pivot = min(free)
        for j, (p, q) in enumerate(edges):
            if pivot in (p, q) and {p, q} <= free:
                for rest in visit(free - {p, q}):
                    yield rest | {j}

    return set(visit(set(range(order))))


def affine_rank(points):
    """Rank of homogeneous columns by elimination over the rationals."""
    basis = {}
    for x in points:
        v = list(x) + [1]
        for i, a in enumerate(v):
            if not a:
                continue
            if i not in basis:
                basis[i] = [Q(t, a) for t in v]
                break
            v = [s - a * t for s, t in zip(v, basis[i])]
    return len(basis)


def incidence(m, width):
    return tuple(int(i in m) for i in range(width))


def face_test(n, edges, expected):
    local = [j for j, ends in enumerate(edges) if 0 in ends]
    old = sorted(covers(n, edges), key=sorted)
    tips = (0, n, n + 1)
    size = len(edges)
    for perm in permutations(local):
        remap = dict(zip(perm, tips))
        new = [tuple(remap[i] if a == 0 else a for a in ends)
               for i, ends in enumerate(edges)]
        new.extend(tuple(x for x in tips if x != t) for t in tips)
        cut = {i for i, ends in enumerate(new) if len(set(ends) & set(tips)) == 1}
        insist(cut == set(local), "cut membership")
        expanded = covers(n + 2, new)
        tight = {m for m in expanded if len(m & cut) == 1}
        insist(all(len(m & cut) == 3 for m in expanded - tight), "odd cut")
        insist((len(old), len(tight), len(expanded - tight)) == expected, "cover counts")

        def lift(x, labels=perm):
            return x + tuple(x[j] for j in labels)

        def valid(labels):
            return {lift(incidence(m, size), labels) for m in old} == {
                incidence(m, size + 3) for m in tight}

        insist(valid(perm), "indicator bijection")
        insist(lift((Q(1, 3),) * size) == (Q(1, 3),) * (size + 3), "thirds")
        outside = tuple(Q(-1 if j % 2 else 2, j + 1) for j in range(size))
        insist(lift(outside)[:size] == outside, "unrestricted left inverse")
        if not old:
            continue
        reject(valid, perm[1:] + perm[:1], "wrong opposite edge")
        reject(valid, (perm[0],) * 3, "nonunique labels")
        for m in expanded - tight:
            point = incidence(m, size + 3)
            reject(lambda y: lift(y[:size]) == y, point, "inverse beyond tight face")
            mixed = tuple((Q(1, 3) + bit)/2 for bit in point)
            insist(sum(mixed[i] for i in cut) == 2, "halfway cut mass")
            reject(lambda y: lift(y[:size]) == y, mixed, "inverse on a loose mixture")
            insist(sorted(mixed[i] for i in range(size) if i not in cut) == [Q(1, 6)]*3,
                   "tight weights in loose mixture")
        insist(affine_rank(incidence(m, size) for m in old) == len(old), "old simplex")
        insist(affine_rank(incidence(m, size + 3) for m in expanded) == len(expanded),
               "expanded simplex")
        # In a simplex the positive support is exactly the minimal face's vertex set.
        for k in range(len(old) + 1):
            for part in combinations(old, k):
                points = [incidence(m, size) for m in part]
                images = {lift(x) for x in points}
                insist(len(images) == k and images <=
                       {incidence(m, size + 3) for m in tight}, "subface")
                if k:
                    avg = tuple(Q(sum(col), k) for col in zip(*points))
                    insist(lift(avg) == tuple(Q(sum(col), k) for col in zip(*images)),
                           "face barycenter")
                    if k == 3:
                        insist(set(lift(avg)) == {Q(1, 3)}, "whole barycenter")


def triangles():
    # i is the tip missed by internal edge i. Test every local zero-one pattern.
    good = set()
    for bits in product(range(2), repeat=6):
        ext, inner = bits[:3], bits[3:]
        if all(ext[i] + sum(inner) - inner[i] == 1 for i in range(3)):
            good.add(bits)
    insist(good == {(1, 1, 1, 0, 0, 0)} |
           {row + row for row in permutations((0, 0, 1))}, "local incidence")
    face_test(4, list(combinations(range(4), 2)), (3, 3, 1))
    face_test(2, [(0, 1), (1, 0), (0, 1)], (3, 3, 0))
    face_test(4, [(1, 0), (0, 2), (3, 0)], (0, 0, 1))
    print("Triangle: 64 patterns, 18 labeled expansions, all simplex subfaces.")


# Truffet. Sparse max-plus forms. Missing columns are bottom.
def le_entry(lhs, rhs, k):
    return k not in lhs or (k in rhs and lhs[k] <= rhs[k])


def evaluate(form, w):
    return max((a + w[j] for j, a in form.items()), default=None)


def fits(state, w):
    for left, right in state[0]:
        lval, rval = evaluate(left, w), evaluate(right, w)
        if rval is not None and (lval is None or rval > lval):
            return False
    return True


def clean_columns(state):
    rows, cost, active = state
    allowed = active | {2}
    return cost.keys() <= allowed and all(
        form.keys() <= allowed for row in rows for form in row)


def stopped(state):
    return all(le_entry(right, left, 2) for left, right in state[0])


def classification(state):
    rows, cost, active = state
    low, high = set(), set()
    for i, (l, r) in enumerate(rows):
        for j in active:
            if not le_entry(l, r, j):
                low.add((i, j))
            if not le_entry(r, l, j):
                high.add((i, j))
    lowers = {j for _, j in low}
    uppers = {j for _, j in high}
    allowed = (lowers & uppers) or lowers
    bounded = active <= (lowers | uppers)
    switch = bool(not (active & cost.keys()) and not stopped(state)
                  and active and not low and high)
    failure = not stopped(state) and (not active or not (low or high))
    return bounded, stopped(state), switch, failure, {(i, j) for i, j in low if j in allowed}


def transition(s, pivot):
    rows, cost, active = s
    i, j = pivot
    left, right = rows[i]
    rule = {k: a - left[j] for k, a in right.items() if k != j}

    def replace(f):
        # Push each monomial through the substitution, gathering by destination.
        out = {}
        for col, c in f.items():
            for k, d in (rule if col == j else {col: 0}).items():
                if k not in out or out[k] < c + d:
                    out[k] = c + d
        return out

    next_rows = []
    for l, r in rows:
        l, r = replace(l), replace(r)
        next_rows.append(({}, {}) if all(le_entry(r, l, k) for k in r) else (l, r))
    return (next_rows, replace(cost), active - {j}), rule


def forced(s, t, ij):
    return (clean_columns(s) and clean_columns(t)
            and classification(s) == (True, False, False, False, {ij})
            and bool(t[1]) and transition(s, ij)[0] == t)


def run_case(a, b):
    first = ([({0: 0, 1: 0}, {2: 0}), ({0: 0}, {1: a, 2: -b})], {0: 0}, {0, 1})
    mid = ([({}, {}), ({0: 0}, {2: a})], {0: 0}, {0})
    end = ([({}, {}), ({}, {})], {2: a}, set())
    for s, t, ij, expected in ((first, mid, (0, 1), {2: 0}), (mid, end, (1, 0), {2: a})):
        insist(forced(s, t, ij), "singleton step")
        reject(lambda ij2: forced(s, t, ij2), ij[::-1], "alternative pivot")
        reject(lambda u: forced(s, u, ij), (t[0], {}, t[2]), "erased cost")
        reject(lambda u: forced(s, u, ij), (t[0], t[1], s[2]), "stale active set")
        insist(transition(s, ij)[1] == expected, "lower form")
    insist(not end[2] and stopped(end), "termination")
    output, best = (a, 0, 0), (0, -a, 0)
    insist(fits(first, output) and fits(first, best) and output[2] == best[2] == 0,
           "normalized feasibility")
    insist(output[1] == evaluate(transition(first, (0, 1))[1], output)
           and output[0] == evaluate(transition(mid, (1, 0))[1], output), "recovery")
    value = evaluate(end[1], output)
    insist(evaluate(first[1], output) == value == a and
           value - evaluate(first[1], best) == a > 0, "strict gap")
    reject(lambda w: fits(first, w), (0, -a + Q(1, 7), 0), "false optimizer")
    reject(lambda w: evaluate(first[1], w) < value, output, "equality as strict")
    for alpha in (-1000, -17, -3, -a, -b, 0, Q(1, 7), Q(2, 3), b + 1, a+b+1, a+b+9, 1000):
        for i, r, w in ((0, 1, (alpha - b - 1, alpha - b - 1, 0)),
                        (1, 0, (alpha - b - 1, alpha - b - 1, 0)),
                        (1, 0, (alpha - 1, 0, 0)),
                        (1, 0, (0, 0, b + 1 - alpha)),
                        (0, 1, (0, 0, b + 1 - alpha))):
            lhs = evaluate(first[0][i][0], w)
            rhs = evaluate(first[0][r][1], w)
            insist(lhs + 1 <= alpha + rhs, "ordered cross-row witness")
    # The two epigraph descriptions agree even before normalizing z.
    grid = {-2 * a - b, -a, -b, 0, a, b, a + b, Q(1, 9)}
    for x, y, z in product(grid, repeat=3):
        feasible = fits(first, (x, y, z))
        insist(feasible == (x >= max(z, y + a)), "projected epigraph")
        insist((feasible and x == z) == (x == z and y <= z - a), "all minimizers")


def tropical():
    for a, b in product((1, 2, Q(1, 13), Q(7, 3), 101), repeat=2):
        run_case(a, b)
    for a, b in [(1, 2), (Q(2, 5), Q(7, 3)), (101, Q(1, 11))]:
        if a != 1:
            run_case(a, b)
        values = [0, a, -a, -Q(a, 2), -(1+b), -(1+a), 1+a]
        for x, y in product(values, repeat=2):
            direct = min(max(x, y), x-max(y+a, -b))
            insist((direct >= 0) == (x >= max(0, y+a)), "normalized optimum probes")
    print("Truffet: 27 parameter pairs, both forced steps and ordered row tests.")


# Lenses. Work with squared sums and rational intervals. Each vertex lists its
# ancestors from the vertex upward, including itself. Parents precede children.
def gate_shift(suffixes, d):
    # Radius max(B,2d)-d is no larger than sqrt(B^2+4d^2)-d.
    # B is the largest absolute subinterval sum on this suffix.
    bounds = []
    for h, bound in suffixes:
        radius = max(bound, 2 * d) - d
        bounds.append((-h - radius, -h + radius))
    lo = max(a for a, _ in bounds)
    hi = min(b for _, b in bounds)
    insist(lo <= hi, "common interval")
    return min(max(0, lo), hi)


def lens_tree(parents, alphabet=(-2, 0, 1)):
    n = len(parents)
    paths = []
    for i, p in enumerate(parents):
        paths.append((i,) + (() if p < 0 else paths[p]))
    intervals = [path[:j] for path in paths for j in range(1, len(path) + 1)]
    masks = [(sum(1 << i for i in s), s) for s in intervals]
    everything = (1 << n) - 1

    @lru_cache(None)
    def transitions(free):
        # A packing may be completed by singletons at no loss. Enumerate the
        # block containing the highest free vertex and recurse on its complement.
        tip = free.bit_length() - 1
        return [(free ^ m, s) for m, s in masks if m & free == m and tip in s]

    @lru_cache(None)
    def energy(vec, free=everything):
        if not free:
            return 0
        return max(energy(vec, rem) + sum(vec[i] for i in s) ** 2
                   for rem, s in transitions(free))

    count = 0
    for member in product((False, True), repeat=n):
        if any(member[i] and p >= 0 and not member[p] for i, p in enumerate(parents)):
            continue
        gates = [i for i, p in enumerate(parents) if not member[i] and (p < 0 or member[p])]
        for data in product(alphabet, repeat=n):
            u = tuple(a if b else 0 for a, b in zip(data, member))
            v = tuple(a - b for a, b in zip(data, u))
            head, tail = energy(u), energy(v)
            insist(head + tail <= energy(data), "coordinate projection")
            z = [0] * n
            prefix_cost = 0
            two_sided = 0
            for r in gates:
                prefixes = [sum(v[i] for i in s) for s in intervals if s[-1] == r]
                d = max(map(abs, prefixes))
                prefix_cost += d * d
                two_sided += max(0, max(prefixes)) ** 2 + min(0, min(prefixes)) ** 2
                totals = [0]
                for j in paths[r][1:]:
                    totals.append(totals[-1] + u[j])
                options = [(h, max(totals[:k+1]) - min(totals[:k+1]))
                           for k, h in enumerate(totals)]
                z[r] = gate_shift(options, d)
                for h, bound in options:
                    for t in prefixes:
                        insist((abs(h + z[r]) + abs(t)) ** 2 <=
                               bound ** 2 + 3 * d ** 2 + t ** 2, "prefix charge")
            insist(prefix_cost <= two_sided <= tail, "one winning prefix per gate")
            for sign in (-1, 1):
                shifted = tuple(x + w + sign * y for x, w, y in zip(u, z, v))
                insist(energy(shifted) <= head + 4 * tail, "shifted packing")
            count += 1
    energy.cache_clear()
    return count


def lenses():
    count = sum(lens_tree(t) for t in (
        (-1,), (-1, 0, 1, 2, 3), (-1, 0, 0, 1, 1, 2),
        (-1, -1, 0, 1, 2, 2), (-1, 0, 1, 1, 2, 3)))
    more = sum(lens_tree(t, (-1, 0, 1)) for t in (
        (-1, 0, 1), (-1, 0, 1, 1), (-1, 0, 0, 1, 2), (-1, -1, 0, 1)))
    count += more
    # For head 3 and child 1 the unique shift in the smaller intervals is -1.
    correction = gate_shift([(0, 0), (3, 3)], 1)

    def passes(z):
        return max((3 + z + s) ** 2 for s in (-1, 1)) <= 9 + 4

    insist(correction == -1 and passes(correction), "signed correction")
    reject(passes, -correction, "reversed correction")
    reject(passes, 0, "discarded correction")
    # With a zero head suffix, z = d = t = 1 requires the full 3d^2 charge.
    reject(lambda c: (1 + 1) ** 2 <= 1 + c, 2, "undercharged prefix")
    print("Lenses:", count, "ancestral splits with both signed packings.")


def quadratic_checks():
    # Every expression is quadratic. Values at 0, +/-e_i and e_i+e_j
    # recover all coefficients, including the mixed terms.
    grid = [tuple(0 for _ in range(5))]
    units = [tuple(int(i == j) for i in range(5)) for j in range(5)]
    grid.extend(units)
    grid.extend(tuple(-t for t in v) for v in units)
    grid.extend(tuple(a + b for a, b in zip(v, w)) for v, w in combinations(units, 2))
    for h, l, p, n, m in grid:
        rem = Q((h - 3 * l) ** 2, 12) + Q(4 * l * l, 3)
        bill = h*h + l*l + 2*h*h + Q((h + l) ** 2, 4)
        insist(bill + rem == Q(10, 3) * (h*h + l*l), "lens coefficient")
        # With t^2=17 and c=(9+t)/4, the residual times 4(t+4)
        # is the square (h-(t+4)l)^2. Check as a polynomial before reduction.
        for t in (-1, 0, 1):
            scaled = ((9+t)*(h*h+l*l)-4*bill)*(t+4)
            insist(scaled - (h-(t+4)*l)**2 == (t*t-17)*h*h, "scalar optimum")
        excess = 2*h*(p+n) - (p-n+m)**2 - 2*p*n
        insist(excess + (p-h+m)**2 + (n-h-m)**2 == 2*h*h + m*m,
               "pooled square completion")
    # 4 < sqrt(17) < 5 and sqrt(17) < 13/3, hence the maximizing
    # ratio l/h = sqrt(17)-4 is admissible and c < 10/3.
    insist(4**2 < 17 < 5**2 and 17*9 < 13**2, "eigenvalue ordering")
    # Test the scalar comparison at h=8, l=1.
    reject(lambda c: 4*c*65 >= 13*64 + 16 + 5, Q(13, 4), "non-PSD residual")
    insist(13+5 == 18 and 13*5-1 == 64 and 18**2-4*64 == 68, "characteristic data")
    reject(lambda c: c >= 1 + 2 + Q(1, 4), 3, "scalar bound lowered to three")


def pool(samples, h, l):
    # An atom records its weight, suffix value A, available head budget B,
    # signed prefix q and coefficient c at a gate. The pooled mean of c is zero.
    def mean(f):
        return sum(w * f(a, b, q, c) for w, a, b, q, c in samples)

    if not 0 <= l <= h or any(w <= 0 or b < a*a or abs(q) > h
                              for w, a, b, q, _ in samples):
        return False
    if mean(lambda a, b, q, c: c) or mean(lambda *row: 1) != 1:
        return False
    p = mean(lambda a, b, q, c: max(a, 0))
    n = mean(lambda a, b, q, c: max(-a, 0))
    m = mean(lambda a, b, q, c: q)
    extra = mean(lambda a, b, q, c: b - a*a)
    if extra < 2*p*n or 2*abs(m) > h+l:
        return False
    paid = mean(lambda a, b, q, c: 2*c*q - (c-a)**2 - (b-a*a))
    centered = mean(lambda a, b, q, c: (a+q-p+n-m)**2 - b)
    allowance = mean(lambda a, b, q, c: q*q) + 2*h*h + m*m
    return paid <= centered <= allowance


def crossing_payments():
    # Each arm is root, intermediate vertex, gate. At most one arm
    # includes the root in its selected segments. Retain only the best
    # energy per vector of gate sums. Adding missing singleton tests
    # cannot alter those sums because the test vanishes at every gate.
    for root, branches in ((2, (-1,)), (10, (-1,)), (3, (-1, -2))):
        budget = root**2 + sum(v*v for v in branches)
        scores = {}
        for choices in product(range(4), repeat=len(branches)):
            # 0 = separate, 1 = last pair, 2 = first pair, 3 = whole arm
            if sum(j >= 2 for j in choices) > 1:
                continue
            loss = -2*root*sum(v for j, v in zip(choices, branches) if j >= 2)
            values = tuple((v if j == 1 else root+v if j == 3 else 0)
                           for j, v in zip(choices, branches))
            scores[values] = max(scores.get(values, 0), budget-loss)
        for u, v in product(scores, repeat=2):
            debt = 2*sum(max(0, -i*j) for i, j in zip(u, v))
            available = 2*budget - scores[u] - scores[v]
            insist(debt <= available, "paired split")
            if root == 10 and u == (9,) and v == (-1,):
                insist((debt, available) == (18, 20), "sharp payment probe")
                reject(lambda f: f*debt <= available, Q(6, 5), "inflated split")


def signed_atoms():
    count = 0
    for older, newer in product((-3, -1, 0, 2, 4), repeat=2):
        # Winning subintervals on the two nested suffixes of a chain.
        big = max(older**2, newer**2, (older-newer)**2)
        for h, l in ((1, 0), (1, 1), (3, 1), (0, 0)):
            for fraction in (Q(1, 7), Q(1, 2), Q(5, 6)):
                for x, y, z in product({-l, 0, h}, repeat=3):
                    base = [(fraction/2, older, big, x),
                            ((1-fraction)/2, newer, newer**2, y),
                            (Q(1, 2), 0, 0, -z)]
                    center = sum(w*(a+q) for w, a, _, q in base)
                    atoms = [(w, a, b, q, a+q-center) for w, a, b, q in base]
                    insist(pool(atoms, h, l), "signed atom budget")
                    count += 1
    # q=(2,-1,0). Long and short crossings give opposite head sums.
    insist(big_sums((2, -1, 0)) == (1, -1, 5), "opposite signs at one gate")
    sample = [(Q(1, 2), 1, 4, 1, 2), (Q(1, 2), -1, 1, -1, -2)]
    insist(pool(sample, 1, 0), "two-sign slack")
    reject(lambda rows: pool(rows, 1, 0), [(Q(1, 2), 1, 4, 1, 2),
                                           (Q(1, 2), -1, 1, 1, -2)], "unbalanced signs")
    reject(lambda rows: pool(rows, 1, 0), [(Q(1, 2), 1, 1, 1, 2), sample[1]],
           "erased splitting slack")
    reject(lambda rows: pool(rows, 1, 0), [sample[0], (Q(1, 2), -1, 1, -1, 0)],
           "gate imbalance")
    print("Lenses:", count, "centered signed pools and quadratic identities.")


def big_sums(data):
    a, b, c = data
    return a+b+c, b+c, a*a + (b+c)**2


def table_valid(rows):
    """Reconstruct all coefficients from interval endpoints on the chain."""
    head = (2, -1, 0)
    weights = {1: 0, -1: 0}
    x, y = [0]*3, [0]*3
    energies, gate = [], []
    t2 = dt = db = 0
    eta = theta = total = mu = c = mag = 0
    for w, sign, segments in rows:
        if w <= 0 or sign not in weights:
            return False
        weights[sign] += w
        used = set()
        energy = slack = diff = b = d = t = 0
        for start, finish, a in segments:
            vertices = set(range(start, finish+1))
            if not vertices or used & vertices or not vertices <= {0, 1, 2}:
                return False
            used |= vertices
            q = sum(head[i] for i in vertices)
            for i in vertices:
                x[i] += w*a
                y[i] += sign*w*a
            energy += a*a
            slack += q*q
            diff += (a-q)**2
            if 2 in vertices:
                b, d, t = q, a-q, sign
        energies.append(energy)
        gate.append((b, d))
        t2 += w*t*t
        dt += w*d*t
        db += w*b*t
        total += w*energy
        eta += w*diff
        theta += w*(5-slack)
        mu += w*b
        mag += w*abs(b)
        c += w*t
    centered = dt+mu*c
    if not (t2 == Q(3, 4) and dt == Q(1, 4) and db == Q(3, 4) and y[2] == db+dt
            and centered**2 <= (eta-mu**2)*(t2-c**2)
            and y[2]**2 <= (1+2+c**2)*(eta+theta)):
        return False
    return (weights == {1: Q(1, 2), -1: Q(1, 2)} and tuple(x) == head and y == [-1, 2, 1]
            and energies == [1, 13, 25] and gate == [(1, 0), (-1, -1), (0, 0)]
            and eta == 3 and theta == 2 and total == 5+eta+theta == 10
            and mu == c == Q(1, 4) and mag == Q(3, 4) and mag**2 <= mu**2+2*theta)


def pooled_table():
    half, quarter = Q(1, 2), Q(1, 4)
    rows = [(half, 1, [(0, 2, 1)]), (quarter, -1, [(0, 0, 3), (1, 2, -2)]),
            (quarter, -1, [(0, 0, 3), (1, 1, -4)])]
    insist(table_valid(rows), "pooled table")
    reject(table_valid, [(half, -1, rows[0][2])] + rows[1:], "endpoint sign")
    reject(table_valid, rows[:2] + [(quarter, -1, [(0, 1, 3), (1, 1, -4)])],
           "overlap of atom segments")
    reject(table_valid, rows[:2] + [(quarter, -1, [(0, 0, 3), (1, 1, 4)])],
           "atom coefficient")


def lens_witness():
    # Root and child. Positive endpoint is a convex combination of the
    # singleton and whole-edge functional, negative endpoint a singleton pair.
    for s in (Q(1), Q(1, 2), Q(1, 3), Q(2, 3), Q(1, 7), Q(1, 32), Q(1, 100), Q(1, 1000), Q(1, 10**6)):
        radius = 1 + s*s
        up = (1+s*s, 2*s)
        down = (1-s*s, -2*s)
        insist(0 <= up[1] <= up[0] == radius and radius-up[1] == (1-s)**2,
               "positive endpoint")
        insist(sum(t*t for t in down) == radius**2 and sum(down)**2 <= radius**2,
               "negative endpoint")
        insist(tuple(Q(a+b, 2) for a, b in zip(up, down)) == (1, 0), "center")
        ratio = (2*s)**2 / (radius**2 - 1)
        insist(ratio == 4 / (2+s*s) < 2 and 2-ratio <= s*s, "exponent witness")
    reject(lambda c: 4 <= c*(2+Q(1, 1024)), Q(199, 100), "limit multiplier")
    reject(lambda c: Q(16, 9) <= c*c, 1, "constant one")


if __name__ == "__main__":
    sources()
    triangles()
    tropical()
    lenses()
    quadratic_checks()
    crossing_payments()
    signed_atoms()
    pooled_table()
    lens_witness()
    print("All exact tests passed. Negative controls rejected.")
