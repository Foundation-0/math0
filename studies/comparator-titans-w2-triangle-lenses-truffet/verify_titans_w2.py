"""Finite exact certificates and matched mutations for three openai/math results."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path

BASE = Path(__file__).resolve().parent
PINS = {
    "TriangleFace": (169, 184, "triangle_expansion_face",
                     "0b6b19f837991da8842a33f72947e2feeb595ea31f912ce2d6f607f40422391b"),
    "MidpointLenses": (328, 336, "midpoint_lens_main",
                       "c9d84a074da6e635c7e10bb4b2a1fc6a40d2c0487a53e8df16b82f9d5754edca"),
    "TruffetCounterexample": (118, 128, "finite_execution_not_optimal",
                              "03fe8de8feab6eeb5144931898f079a0f900e695bf3f8c5d3de3dbc177e21169"),
}
EXCLUDED = """
FourRowPermanent AtomicGaussian DimensionTenPair FiniteCongruenceGraph GaussianFiniteEntropy
EuclideanRamseyNine GrothendieckElementaryExpansion FormulaHitting ProjectionVolume
EuclideanRamseySpherical SnakyCertificate SnakyConditional SnakyTwentyOne ThreeStateTreeClauses
ThreeStateSupercritical HadamardCubeFiber HilbertCrouzeix CrouzeixHilbert DirectCrouzeix
PartialPermutation TraceIdealTransportSupport DimensionTenChannel EuclideanRamseyCircle
EuclideanRamseyQuadratic EuclideanRamseyTransitive FiniteEntropySeparation MatchingEntropyBounds
MatchingPSD MatchingAffineLift BinaryMatching GroupRingDeterminant CauchyHorizonBranching
EulerHarmonicJets EulerLocalFlows ExactFourier EntangledGames AlgorithmicThinTrees MatrixRemoval
MetricEntropyDuality C1EntropyCounterexample
""".split()


class Failure(ValueError):
    pass


def need(ok, reason):
    if not ok:
        raise Failure(reason)


def reject(reason, proc, *args):
    try:
        proc(*args)
    except Failure as exc:
        need(exc.args == (reason,), "wrong mutation failure " + repr(exc))
        return
    raise Failure("surviving mutation " + reason)


def selection(stems):
    need(len(stems) == len(set(stems)) == 3 and not set(stems).intersection(EXCLUDED), "selection")


def provenance():
    need(len(EXCLUDED) == len(set(EXCLUDED)) == 40, "exclusions")
    selection(PINS)
    reject("selection", selection, [*list(PINS)[:2], EXCLUDED[0]])
    refs = BASE / "refs"
    if not refs.exists() and not refs.is_symlink():
        print("sources SKIP (refs absent)")
        return
    directory = refs / "openai_math" / "lean" / "ComparatorChallenges"
    book = BASE / "TITANS_W2_FULL_SOLVES.md"
    for stem, (lo, hi, name, digest) in PINS.items():
        src = (directory / (stem + ".lean")).read_bytes()
        need(sha256(src).hexdigest() == digest, stem + " bytes")
        lines = src.decode().splitlines()
        quote = "\n".join(lines[lo-1:hi])
        need(quote.startswith("theorem " + name + " ") and lines[hi].strip() == "sorry", stem + " range")
        if book.is_file():
            need("\n" + quote + "\n" in book.read_text(encoding="utf-8"), stem + " quotation")
    print("sources PASS 3 full digests and ranges")


def subsets(seq):
    for k in range(len(seq)+1):
        yield from combinations(seq, k)


def matchings(n, edges):
    for indices in combinations(range(len(edges)), n // 2):
        if sorted(v for i in indices for v in edges[i]) == list(range(n)):
            yield tuple(int(i in indices) for i in range(len(edges)))


def combine(points, weights):
    need(len(points) == len(weights) and sum(weights) == 1 and min(weights) >= 0, "weights")
    return tuple(sum(a*b for a, b in zip(weights, col)) for col in zip(*points))


def triangle(n, edges, order, counts, defect=""):
    # Edge identities retain multiplicity.
    cut = tuple(i for i, e in enumerate(edges) if 0 in e)
    need(len(cut) == 3 and sorted(cut) == sorted(order), "labels")
    tips = (0, n, n+1)
    new = [tuple(tips[order.index(i)] if v == 0 else v for v in e)
           for i, e in enumerate(edges)]
    new.extend((tips[(j+1) % 3], tips[(j+2) % 3]) for j in range(3))
    actual = tuple(i for i, (a, b) in enumerate(new) if (a in tips) != (b in tips))
    need(actual == cut, "crossings")

    def lift(x):
        return x + tuple(x[i] for i in order)

    base = tuple(matchings(n, edges))
    expanded = tuple(matchings(n+2, new))
    masses = {y: sum(y[i] for i in actual) for y in expanded}
    need(set(masses.values()) <= {1, 3}, "odd cut")
    tight = {y for y, v in masses.items() if v == (3 if defect == "slice" else 1)}
    need((len(base), len(tight), len(expanded)-len(tight)) == counts, "slice")
    if defect == "opposite":
        order = order[1:] + order[:1]
    need({lift(x) for x in base} == tight, "opposite")
    need(all(lift(y[:-3]) == y for y in tight), "inverse")
    need(lift((Q(1, 3),)*len(edges)) == (Q(1, 3),)*len(new), "constant")

    # Recover simplex coordinates by private edges and the excess cut.
    def readers(points):
        out = []
        for p in points:
            if len(p) == len(new) and masses[p] == 3:
                out.append(lambda y: Q(sum(y[i] for i in cut)-1, 2))
            else:
                j = next(i for i, b in enumerate(p) if b and sum(q[i] for q in points) == 1)
                out.append(lambda y, j=j: y[j])
        need(all(read(v) == (i == j) for i, read in enumerate(out)
                 for j, v in enumerate(points)), "simplex")
        return out

    old, fresh = readers(base), readers(expanded)
    for support in subsets(tuple(range(len(base)))):
        if not support:
            continue
        denom = sum(i+1 for i in support)
        w = tuple(Q(i+1, denom) if i in support else 0 for i in range(len(base)))
        x = combine(base, w)
        y = lift(x)
        need(tuple(get(x) for get in old) == w, "old barycentrics")
        coords = tuple(get(y) for get in fresh)
        need(combine(expanded, coords) == y, "new barycentrics")
        need({p for p, t in zip(expanded, coords) if t} == {lift(base[i]) for i in support},
             "minimal face")
    if counts == (3, 3, 1):
        y = lift(combine(base, (Q(1, 3),)*3))
        loose, = set(expanded) - tight
        need(y == (Q(1, 3),)*9 and loose[:-3] not in base, "proper face")
        mixed = combine((y, loose), (Q(1, 2),)*2)
        need(sum(mixed[j] for j in cut) == 2 and lift(mixed[:-3]) != mixed, "loose mixture")


def graphs():
    k4 = tuple(combinations(range(4), 2))
    for perm in permutations((0, 1, 2)):
        triangle(4, k4, perm, (3, 3, 1))
        triangle(2, ((1, 0), (0, 1), (1, 0)), perm, (3, 3, 0))
        triangle(4, k4[:3], perm, (0, 0, 1))
    reject("labels", triangle, 4, k4, (0, 0, 2), (3, 3, 1))
    for defect in ("slice", "opposite"):
        reject(defect, triangle, 4, k4, (0, 1, 2), (3, 3, 1), defect)
    print("triangle PASS 18 labelled expansions, face supports, 3 mutations")


def intervals(parent):
    result = []
    for v in range(len(parent)):
        s = ()
        while v >= 0:
            s = (v,) + s
            result.append(s)
            v = parent[v]
    return tuple(result)


def packings(segs):
    groups = [()]
    for s in segs:
        groups += [f + (s,) for f in groups if all(set(s).isdisjoint(t) for t in f)]
    return groups


def norm2(u, families):
    return max(sum(sum(u[i] for i in s)**2 for s in f) for f in families)


def check_packings():
    count = 0
    for par in ((-1, 0, 1), (-1, 0, 1, 1), (-1, 0, 0, 1, 2), (-1, -1, 0, 1)):
        segs = intervals(par)
        fam = packings(segs)
        heads = [set(s) for s in subsets(tuple(range(len(par))))
                 if all(par[i] < 0 or par[i] in s for i in s)]
        for u in product((-1, 0, 1), repeat=len(par)):
            val = norm2(u, fam)
            for H in heads:
                count += 1
                gates = [i for i, j in enumerate(par) if i not in H and (j < 0 or j in H)]
                inside = norm2([a if i in H else 0 for i, a in enumerate(u)], fam)
                outside = norm2([0 if i in H else a for i, a in enumerate(u)], fam)
                need(inside + outside <= val, "projection")
                budget = 0
                for g in gates:
                    sums = [0] + [sum(u[i] for i in s) for s in segs if s[0] == g]
                    budget += min(sums)**2 + max(sums)**2
                need(budget <= outside, "extremal prefixes")
    return count


def crosses(parent, head, q, factor=1):
    fam = packings(intervals(parent))
    gates = [i for i, j in enumerate(parent) if i not in head and (j < 0 or j in head)]
    val = norm2(q, fam)
    data = set()
    for f in fam:
        sums = {s: sum(q[i] for i in s) for s in f}
        b = tuple(sum(w for s, w in sums.items() if g in s) for g in gates)
        data.add((b, val - sum(t*t for t in sums.values())))
    for (b, L), (c, M) in product(data, repeat=2):
        need(factor*sum(abs(i*j)-i*j for i, j in zip(b, c)) <= L+M, "crossing")


def law(rows, center=(2, -1, 0), R=5):
    # A row gives probability, sign and an atom as (segment, coefficient) pairs.
    need(sum(w for w, _, _ in rows) == 1 and all(w > 0 and abs(s) == 1 for w, s, _ in rows),
         "probability")
    need(sum(w*s for w, s, _ in rows) == 0, "pool")
    q = (2, -1, 0)
    test = (0, 0, 1)
    segs = intervals((-1, 0, 1))
    r2 = norm2(q, packings(segs))
    need(r2 == sum(i*j for i, j in zip(q, center)) == sum(i*i for i in center), "norming")
    mean = [0]*3
    disp = [0]*3
    eta = theta = energy = mu = mass = corr = err = rep = 0
    for w, sign, atom in rows:
        seen = set()
        cost = sq = loss = 0
        for path, a in atom:
            need(path in segs and seen.isdisjoint(path), "disjoint")
            seen.update(path)
            for v in path:
                mean[v] += w*a
                disp[v] += w*sign*a
            b = sum(q[i] for i in path)
            t = sign*sum(test[i] for i in path)
            cost += a*a
            sq += b*b
            loss += (a-b)**2
            err += w*(a-b)*t
            rep += w*b*t
            if 2 in path:
                mu += w*b
                mass += w*abs(b)
                corr += w*t
        need(cost <= R*R, "radius")
        energy += w*cost
        eta += w*loss
        theta += w*(r2-sq)
    need(tuple(mean) == center, "mean")
    need(eta+theta == energy-r2 <= R*R-r2 and (eta, theta) == (3, 2), "joint budget")
    need(mass**2 <= mu**2+2*theta and abs(rep) <= mass, "replacement")
    need((err+mu*corr)**2 <= (eta-mu**2)*(1-corr**2), "centering")
    need((mu, corr, mass) == (Q(1, 4), Q(1, 4), Q(3, 4)), "gate means")
    need(rep+err == disp[2] == 1 and 3*disp[2]**2 <= 10*(energy-r2), "signed law")


def cone_matrix(k):
    a, b = 4*k-13, 4*k-5
    need(min(a, b) >= 0 and a*b >= 1, "cone matrix")


def witness(s, squared):
    fam = packings(intervals((-1, 0)))
    r, b, a = 1+s*s, 2*s, 1-s*s
    need(0 <= b <= r and combine(((r, 0), (r, r)), (1-b/r, b/r)) == (r, b), "positive atom")
    need(norm2((a, -b), fam) == a*a + b*b == r*r, "negative atom")
    need(b*b == Q(4, 2+s*s)*(r*r-1), "ratio")
    need(b*b <= squared*(r*r-1), "squared constant")


def lenses():
    count = check_packings()
    crosses((-1, 0, 1), {0, 1}, (2, -1, 0))
    crosses((-1, 0, 1, 0, 3), {0, 1, 3}, (3, -1, 0, -2, 0))
    crosses((-1, 0, 1), {0, 1}, (10, -1, 0))
    reject("crossing", crosses, (-1, 0, 1), {0, 1}, (10, -1, 0), Q(6, 5))
    p = (Q(1, 2), 1, (((0, 1, 2), 1),))
    m = (Q(1, 4), -1, (((0,), 3), ((1, 2), -2)))
    n = (Q(1, 4), -1, (((0,), 3), ((1,), -4)))
    law((p, m, n))
    reject("pool", law, (p, m, (n[0], 1, n[2])))
    reject("mean", law, (p, (m[0], -1, (((0,), 3), ((1,), -2))), n))
    reject("disjoint", law, (p, m, (n[0], -1, n[2] + (((1, 2), 1),))))
    reject("radius", law, (p, m, n), (2, -1, 0), 4)
    cone_matrix(Q(10, 3))
    reject("cone matrix", cone_matrix, Q(13, 4))
    # Characteristic polynomial of 4 times the comparison matrix.
    trace, det = 13+5, 13*5-1
    need(trace == 18 and trace**2-4*det == 4*17 and 9*17 < 13**2, "radical")
    for d in (1, 2, 3, 7, 32, 1000):
        witness(Q(1, d), Q(10, 3))
    reject("squared constant", witness, Q(1, 32), Q(199, 100))
    print("lens PASS", count, "tree tests, pooled law, 6 ratios, 7 mutations")


# None represents bottom, with no numerical cutoff.
B = None
NULL = (B, B, B)
EMPTY = (NULL, NULL)


def add(x, y):
    return B if x is B or y is B else x+y


def lt(x, y):
    return y is not B and (x is B or x < y)


def join(x, y):
    return y if lt(x, y) else x


def value(form, point):
    out = B
    for c, t in zip(form, point):
        out = join(out, add(c, t))
    return out


def stop(state):
    return all(not lt(l[2], r[2]) for l, r in state[0])


def well(state):
    rows, cost, live = state
    return all(cost[j] is B and all(l[j] is B and r[j] is B for l, r in rows)
               for j in {0, 1}-live)


def advance(state, chosen, expected):
    rows, cost, live = state
    need(well(state) and well(expected), "well formed")
    lower = {(i, j) for i, (l, r) in enumerate(rows) for j in live if lt(r[j], l[j])}
    upper = {(i, j) for i, (l, r) in enumerate(rows) for j in live if lt(l[j], r[j])}
    down = {j for _, j in lower}
    up = {j for _, j in upper}
    dom = down & up
    eligible = {(i, j) for i, j in lower if not dom or j in dom}
    switch = all(cost[j] is B for j in live) and not stop(state) and live and not lower and upper
    failure = not stop(state) and (not live or (not lower and not upper))
    need(down | up == live and not stop(state) and not switch and not failure, "guards")
    need(eligible == {chosen}, "forced")
    i, j = chosen
    l, r = rows[i]
    g = tuple(B if k == j else add(r[k], -l[j]) for k in range(3))

    def sub(f):
        return tuple(B if k == j else join(f[k], add(f[j], g[k])) for k in range(3))

    def clean(l, r):
        return (l, r) if any(lt(x, y) for x, y in zip(l, r)) else EMPTY

    need(sub(cost) != NULL, "live cost")
    new = (tuple(clean(sub(x), sub(y)) for x, y in rows), sub(cost), live-{j})
    need(new == expected, "transition")
    return g


def states(a, b):
    cost = (0, B, B)
    row0 = ((0, 0, B), (B, B, 0))
    row1 = (cost, (B, a, -b))
    return (((row0, row1), cost, {0, 1}), ((EMPTY, (cost, (B, B, a))), cost, {0}),
            ((EMPTY, EMPTY), (B, B, a), set()))


def cross(rows, alpha, w):
    for i, j in ((0, 1), (1, 0)):
        need(lt(value(rows[i][0], w), add(alpha, value(rows[j][1], w))), "cross rows")


def execution(a, b, candidate):
    first, mid, last = states(a, b)
    for alpha in (-1000, -3, Q(1, 7), 0, a+b+1, 1000):
        t = alpha-b-1
        cross(first[0], alpha, (t, t, 0))
    g = advance(first, (0, 1), mid)
    h = advance(mid, (1, 0), last)
    need(not last[2] and stop(last), "terminal")
    output = (a, 0, 0)
    need(value(g, output) == output[1] and value(h, output) == output[0], "backsolve")
    for w in (output, candidate):
        need(w[2] == 0 and all(not lt(value(l, w), value(r, w)) for l, r in first[0]), "feasible")
    need(value(first[1], output) == value(last[1], output) == a, "cost")
    need(value(first[1], candidate) == 0 < a, "gap")
    for x, y in product((-b-1, -a-1, -a, -Q(a, 2), 0, a, a+1), repeat=2):
        w = (x, y, 0)
        feasible = all(not lt(value(l, w), value(r, w)) for l, r in first[0])
        need(feasible == (x >= 0 and y <= x-a), "optimum")


def tropical():
    for a, b in ((Q(1), Q(2)), (Q(2, 5), Q(7, 3)), (Q(101), Q(1, 11))):
        execution(a, b, (0, -a, 0))
    first, mid, last = states(1, 2)
    reject("forced", advance, first, (0, 0), mid)
    reject("well formed", advance, first, (0, 1), (mid[0], (0, 0, B), mid[2]))
    reject("transition", advance, mid, (1, 0), (last[0], (B, B, 0), set()))
    reject("feasible", execution, Q(1), Q(2), (0, 0, 0))
    reject("gap", execution, Q(1), Q(2), (1, 0, 0))
    reject("cross rows", cross, first[0], -10, (0, 0, 0))
    print("tropical PASS 3 exact executions, 147 feasible-region probes, 6 mutations")


if __name__ == "__main__":
    provenance()
    graphs()
    lenses()
    tropical()
    print("PASS all mathematical checks and 16 matched mathematical mutations")
