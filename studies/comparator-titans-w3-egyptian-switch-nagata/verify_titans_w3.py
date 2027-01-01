"""Exact finite checks for three theorems. The universal proofs are in the paper."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import prod
from pathlib import Path


class Rejected(ValueError):
    """A named certificate predicate failed."""


def need(ok, reason):
    if not ok:
        raise Rejected(reason)


def reject(reason, test, *args):
    try:
        test(*args)
    except Rejected as exc:
        need(exc.args == (reason,), "mutation failed at a different predicate")
        return 1
    raise Rejected("accepted mutation of " + reason)


HERE = Path(__file__).resolve().parent
PINS = {
    "EgyptianFractions": (64, 68, "one_expansions_finite_and_bounded",
        "e96f5967735c7f7af64fc306601a5280d20f5752799e8c9a5fcc424cd421c0f6",
        "be3fc9262db772cc540cdbb054813343e36e904dc0e523c7efcf1ad90beee101"),
    "SwitchChain": (163, 164, "switch_connectivity",
        "b138abf5c2f30bf7124064f3b9c1464ff9110ca4647e6a2f1117b131f636e18e",
        "2c7b2ee6554ea2c5d1b6dbd0e82e6b145a6bdd0a7ab8656092477f6b780a6347"),
    "Nagata": (174, 181, "exists_positive_degree_equation_of_homogeneous_cycle",
        "2b82cb8149a85456b0651d04caa37aa78411367dc17c4bd9aaf556022ef6eaea",
        "4b32e84010d817a53158b729ab769b382301e508ba154812e427c56baa35f7f6"),
}
EXCLUDED = set("""
FourRowPermanent AtomicGaussian DimensionTenPair FiniteCongruenceGraph
GaussianFiniteEntropy EuclideanRamseyNine GrothendieckElementaryExpansion FormulaHitting
ProjectionVolume EuclideanRamseySpherical SnakyCertificate SnakyConditional
SnakyTwentyOne ThreeStateTreeClauses ThreeStateSupercritical HadamardCubeFiber
HilbertCrouzeix CrouzeixHilbert DirectCrouzeix PartialPermutation
TraceIdealTransportSupport DimensionTenChannel EuclideanRamseyCircle EuclideanRamseyQuadratic
EuclideanRamseyTransitive FiniteEntropySeparation MatchingEntropyBounds MatchingPSD
MatchingAffineLift BinaryMatching GroupRingDeterminant CauchyHorizonBranching
EulerHarmonicJets EulerLocalFlows ExactFourier EntangledGames
AlgorithmicThinTrees MatrixRemoval MetricEntropyDuality C1EntropyCounterexample
TriangleFace MidpointLenses TruffetCounterexample
""".split())


def check_scope(names):
    need(len(set(names)) == 3 and not EXCLUDED.intersection(names), "scope")


def check_signature(lines, nlines, digest):
    need(sha256(b"".join(lines[:nlines])).hexdigest() == digest, "declaration")


def sources():
    need(len(EXCLUDED) == 43, "exclusion count")
    check_scope(PINS)
    neg = reject("scope", check_scope, ("Nagata", "SwitchChain", "MatchingPSD"))
    neg += reject("scope", check_scope, ("Nagata", "SwitchChain", "Nagata"))
    upstream = HERE / "refs" / "openai_math"
    base = upstream / "lean" / "ComparatorChallenges"
    paper = HERE / "TITANS_W3_FULL_SOLVES.md"
    if upstream.exists():
        need(all((base / (s + ".lean")).is_file() for s in EXCLUDED), "exclusion files")
    if paper.exists():
        doc = paper.read_bytes().splitlines(keepends=True)
    for stem, (lo, hi, name, full, digest) in PINS.items():
        length = hi - lo + 1
        neg += reject("declaration", check_signature, [b"theorem " + name.encode()], length, digest)
        if upstream.exists():
            raw = (base / (stem + ".lean")).read_bytes()
            need(sha256(raw).hexdigest() == full, "upstream file")
            check_signature(raw.splitlines(keepends=True)[lo-1:hi], length, digest)
        if paper.exists():
            locator = f"{stem}.lean:{lo}-{hi}".encode()
            need(any(locator in line for line in doc), "source location")
            pos = [j for j, line in enumerate(doc) if line.startswith(b"theorem " + name.encode())]
            need(len(pos) == 1, "unique quote")
            check_signature(doc[pos[0]:], length, digest)
    print("Scope 3/43 disjoint | upstream", "verified" if upstream.exists() else "absent, skipped",
          "| quotes", "verified" if paper.exists() else "absent, skipped")
    return neg


def expansions(r, a=1, b=1, last=0):
    """Residual a/b. The interval is open at both ends for r > 1."""
    if r == 1:
        if b % a == 0 and b // a > last:
            yield (b // a,)
    elif r > 1:
        for m in range(max(last, b // a) + 1, (r * b - 1) // a + 1):
            for tail in expansions(r - 1, a * m - b, b * m, m):
                yield (m,) + tail


def greedy(k):
    p = 1
    row = []
    for _ in range(k - 1):
        row.append(p + 1)
        p *= p + 1
    return tuple(row + [p])


def check_row(row):
    k = len(row)
    need(all(type(m) is int and m > 0 for m in row), "positive")
    need(all(a < b for a, b in zip(row, row[1:])), "strict")
    need(sum((Q(1, m) for m in row), Q()) == 1, "sum")
    residual, p, g = Q(1), 1, 1
    code = []
    for i, m in enumerate(row):
        units = p * residual
        need(units.denominator == 1 and units >= 1, "integral residual")
        need(m * units <= (k - i) * p, "tail")
        need(p <= k ** (2**i - 1) and m <= k ** (2**i), "coordinate")
        code.append(m - 1)
        residual -= Q(1, m)
        p *= m
        if i + 1 < k:
            g *= g + 1
            need(g * residual >= 1, "greedy comparison")
    need(row[-1] <= g, "sharp last")
    return tuple(code)


def egypt():
    counts = (0, 1, 0, 1, 6, 72, 2320)
    for k, expected in enumerate(counts):
        rows = list(expansions(k))
        codes = {check_row(row) for row in rows}
        size = prod(k ** (2**i) for i in range(k))
        need(size == k ** (2**k - 1), "box size")
        need(expected == len(rows) == len(codes) <= size, "count")
        if rows:
            need(max(row[-1] for row in rows) == greedy(k)[-1], "attainment")
    for k in range(3, 13):
        row = greedy(k)
        check_row(row)
        need(prod(row[:-1]) == row[-1], "unit residual")
    neg = sum(reject(tag, check_row, row) for tag, row in (
        ("positive", (0, 2, 3, 6)), ("strict", (2, 2)), ("strict", (6, 2, 3)),
        ("sum", (2, 3, 7)), ("sum", ())))
    print("Egyptian F(0..6)", counts, "| sharp endpoints k=1,3..12")
    return neg


# Each integer represents the set of neighbors of a labelled vertex.
def graph(n, edges):
    rows = [0] * n
    for a, b in edges:
        need(0 <= a < n and 0 <= b < n and a != b, "endpoints")
        rows[a] |= 1 << b
        rows[b] |= 1 << a
    return tuple(rows)


def degrees(g):
    return tuple(x.bit_count() for x in g)


def low(mask):
    need(mask > 0, "missing neighbor")
    return (mask & -mask).bit_length() - 1


def step(g, move, active):
    v, x, y, z = move
    a, b, c, d = (1 << i for i in move)
    used = a | b | c | d
    need(used.bit_count() == 4, "four distinct")
    need(used & active == used, "frozen")
    need(g[v] & b and g[y] & d, "required old edges")
    need(not (g[v] & c or g[x] & d), "required nonedges")
    h = list(g)
    h[v] ^= b | c
    h[x] ^= a | d
    h[y] ^= a | d
    h[z] ^= b | c
    result = tuple(h)
    need(degrees(g) == degrees(result), "degree invariant")
    return result


def repair(g, v, x, y, active):
    # v is adjacent to x and not y. Remove the possible mutual edge first.
    left = g[x] & active & ~(1 << y)
    right = g[y] & active & ~(1 << x)
    need(left.bit_count() <= right.bit_count() and (left & ~right) & (1 << v), "comparison")
    z = low(right & ~left)
    return step(g, (v, x, y, z), active), (v, y, x, z)


def route(g, h):
    """Construct a path, unwinding switches made on the target side."""
    need(degrees(g) == degrees(h), "fiber")
    n = len(g)
    undo = []
    length = 0
    active = (1 << n) - 1
    for v in range(n):
        while g[v] != h[v]:
            surplus, deficit = g[v] & ~h[v], h[v] & ~g[v]
            need(surplus.bit_count() == deficit.bit_count(), "balance")
            x, y = low(surplus), low(deficit)
            if (g[x] & active).bit_count() <= (g[y] & active).bit_count():
                g, _ = repair(g, v, x, y, active)
            else:
                old = h
                h, inverse = repair(h, v, y, x, active)
                undo.append((inverse, active, old))
            length += 1
            need(g[v] & ~h[v] == surplus ^ (1 << x), "pivot descent")
        active ^= 1 << v
    need(g == h, "meeting point")
    for inverse, mask, old in reversed(undo):
        g = step(g, inverse, mask)
        need(g == old, "reverse proposal")
    need(length <= sum((m-1)//2 for m in range(4, n+1)), "path bound")
    return length


def switches():
    totals = []
    for n, expected in ((4, (54, 88)), (5, (533, 3436)), (6, (6944, 32768))):
        edges = tuple(combinations(range(n), 2))
        groups = {}
        for bits in range(1 << len(edges)):
            g = graph(n, (edge for j, edge in enumerate(edges) if bits & (1 << j)))
            groups.setdefault(degrees(g), []).append(g)
        paths = 0
        for states in groups.values():
            for g, h in product(states, states if n < 6 else states[:1]):
                length = route(g, h)
                need((length == 0) == (g == h), "reflexivity")
                paths += 1
        need((len(groups), paths) == expected, "graph census")
        totals.append((len(groups), paths))
    pentagon = graph(5, ((i, (i+1) % 5) for i in range(5)))
    star = graph(5, ((i, (i+2) % 5) for i in range(5)))
    need(all(a & b == 0 for a, b in zip(pentagon, star)), "disjoint five-cycles")
    need(route(pentagon, star) == 3, "five-cycle distance")
    for r in range(2, 13):
        g = graph(2*r, ((2*i, 2*i+1) for i in range(r)))
        h = graph(2*r, ((2*i+1, (2*i+2) % (2*r)) for i in range(r)))
        need(route(g, h) == route(h, g) == r-1, "alternating cycle")
    g = graph(7, [(0, 1), (1, 3), (2, 3), (4, 5), (2, 6)])
    h = graph(7, [(0, 2), (1, 3), (1, 4), (3, 5), (2, 6)])
    active = (1 << 6) - 1
    need(degrees(g) == degrees(h) and degrees(g)[1] == degrees(g)[2], "degree tie")
    need(g[2] & ~g[1] == 1 << 6, "only frozen witness")
    mid = step(h, (0, 2, 1, 4), active)
    need(step(mid, (3, 5, 2, 4), active) == g, "two-step repair")
    neg = reject("frozen", step, g, (0, 1, 2, 6), active)
    neg += reject("comparison", repair, g, 0, 1, 2, active)
    neg += reject("required nonedges", step, g, (0, 1, 2, 3), active)
    neg += reject("four distinct", step, g, (0, 1, 2, 1), active)
    neg += reject("required old edges", step, g, (0, 2, 1, 4), active)
    neg += reject("fiber", route, g, graph(7, []))
    print("Switches (fibers, paths) n=4..6", totals, "| cycle distances r-1 for r=2..12")
    return neg


# Sparse polynomials over Q. In lex order a nondivisible leading term
# cannot be cancelled by any polynomial multiple of the divisor.
ZERO = (0, 0, 0)
ONE = {ZERO: Q(1)}
X = {(1, 0, 0): Q(1)}
L = {(1, 0, 0): Q(1), (0, 1, 0): Q(1), (0, 0, 1): Q(1)}
C = {(1, 0, 1): Q(1), (0, 2, 0): Q(-1)}
PRIMES = (X, L, C)


def scaled(p, c):
    return {u: c * a for u, a in p.items() if c * a}


def add_term(p, u, a):
    p[u] = p.get(u, Q()) + a
    if not p[u]:
        del p[u]


def mul(p, q):
    out = {}
    for (i, j, k), a in p.items():
        for (r, s, t), b in q.items():
            add_term(out, (i+r, j+s, k+t), a*b)
    return out


def div_exact(p, d):
    need(bool(d), "zero divisor")
    lead, rest, q = max(d), dict(p), {}
    while rest:
        top = max(rest)
        shift = tuple(a-b for a, b in zip(top, lead))
        if min(shift) < 0:
            return None
        c = rest[top] / d[lead]
        q[shift] = c
        for exp, a in d.items():
            add_term(rest, tuple(i+j for i, j in zip(shift, exp)), -c*a)
        need(not rest or max(rest) < top, "division order")
    return q


def normalized(p):
    need(bool(p), "zero equation")
    return scaled(p, Q(1) / p[max(p)])


def equation(exponents, factors=PRIMES):
    p = ONE
    for d, e in zip(factors, exponents, strict=True):
        for _ in range(e):
            p = mul(p, d)
    return p


def recover(p, exponents):
    need(bool(p), "zero equation")
    need(any(exponents), "empty cycle")
    need({sum(u) for u in p} == {exponents[0] + exponents[1] + 2*exponents[2]}, "degree")
    for d, expected in zip(PRIMES, exponents, strict=True):
        count = 0
        while (q := div_exact(p, d)) is not None:
            count += 1
            p = q
        need(count == expected, "multiplicity")
    need(set(p) == {ZERO}, "unlisted factor")


def cycles():
    recover(X, (1, 0, 0))
    changed = tuple(scaled(p, u) for p, u in zip(PRIMES, (Q(-3), Q(1, 2), Q(5, 3))))
    need(len({tuple(sorted(normalized(p).items())) for p in PRIMES + changed}) == 3,
         "associate classes")
    total = 0
    for e in product(range(4), repeat=3):
        if not any(e):
            continue
        p, q = equation(e), equation(e, changed)
        recover(p, e)
        recover(q, e)
        need(normalized(p) == normalized(q), "unit invariance")
        total += 1
    e = (2, 3, 2)
    p = equation(e)
    need(len(p) == 24 and {sum(u) for u in p} == {9}, "sample degree")
    need(p[(7, 0, 2)] == 1 and p[(2, 7, 0)] == 1, "sample coefficients")
    need(p[(6, 2, 1)] == -2, "conic cross term")
    neg = reject("zero equation", recover, {}, e)
    neg += reject("empty cycle", recover, ONE, (0, 0, 0))
    neg += reject("degree", recover, p | ONE, e)
    neg += reject("multiplicity", recover, p, (3, 2, 2))
    neg += reject("multiplicity", recover, p, (2, 5, 1))
    neg += reject("multiplicity", recover, mul(X, {(0, 1, 0): Q(1)}), (0, 0, 1))
    print("Cycles", total, "nonzero triples, two generator choices | degree 9, orders", e)
    return neg


def main():
    mutations = sources() + egypt() + switches() + cycles()
    need(mutations == 22, "mutation count")
    print("PASS | rejected", mutations, "mutations | integer and rational arithmetic")


if __name__ == "__main__":
    main()
