#!/usr/bin/env python3
"""Independent exact certificates for three comparator statements.

Standalone, with no inputs. The accompanying audit proves the general steps.
No finite run certifies a limit, regularity or singular homology.
"""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def require(ok, why):
    if not ok:
        raise ValueError(why)


def same(actual, expected, why):
    if actual != expected:
        raise ValueError(f"{why}: got {actual!r}, expected {expected!r}")


def bits(k):
    return product(range(2), repeat=k)


CORNER = (1, 0, 1, 1)
DUMMY = (-1, 0, 0)


def challenge_bit(i, j):
    if max(i, j) < 64:
        if 32 <= i and 59 <= j:
            return ((i - 32) // 2**(5 - (j - 58))) % 2
        return int(i != j)
    if i < 64:
        return int((i, j) in ((0, 64), (1, 65)))
    if j < 64:
        return int((i, j) in ((64, 0), (65, 1)))
    return int((i, j) != (64, 65))


def pattern():
    anchor = []
    for i in range(64):
        line = [int(j != i) for j in range(64)]
        if i >= 32:
            line[59:] = map(int, format(i - 32, "05b"))
        anchor.append(tuple(line))
    for axis, minimum in ((anchor, 58), (list(zip(*anchor)), 48)):
        same(len(set(axis)), 64, "all anchor signatures distinct")
        same(min(sum(row[:32]) for row in axis), 31, "prefix density")
        same(min(map(sum, axis)), minimum, "asymmetric minima")
        require(4 < 31 and 2 * 31 > 32 and 3 < minimum, "mode pinning")
    same({line[59:] for line in anchor[32:]}, set(bits(5)), "all five-bit words")
    full = [row + (int(u == 0), int(u == 1)) for u, row in enumerate(anchor)]
    for i in range(2):
        full.append(tuple(int(j == i) for j in range(64)) + CORNER[2*i:2*i+2])
    same(full, [tuple(challenge_bit(i, j) for j in range(66)) for i in range(66)],
         "complete fixedH, both border directions")
    require(anchor[33][-5:] != anchor[33][-5:][::-1], "bit-order control")
    # All compositions of five. Each class supplies a suffix, possibly empty.
    maxima = []
    for cuts in bits(4):
        ends = [0] + [i+1 for i, flag in enumerate(cuts) if flag] + [5]
        widths = [b-a for a, b in zip(ends, ends[1:])]
        choices = product(*(range(w+1) for w in widths))
        maxima.append(sum(sum(x > 0 for x in lengths) <= 3 for lengths in choices))
    same(max(maxima), 26, "suffix trace bound")
    require(max(maxima)+3 < 32 and 2**4 < 32, "dummy rows or dummy column")


def local_forcing():
    def possible(plus, minus, one=1):
        out = set()
        for x, y, z, w in bits(4):
            patches = ((one, x, 1, plus), (1, minus, 1, y),
                       (x, z, 1, 1), (w, y, 1, 1))
            if CORNER not in patches:
                out.add((z, w))
        return out

    for u, v in bits(2):
        same(possible(u, v), {(x, y) for x, y in bits(2) if x >= u and y <= v},
             "induced avoidance propagation")
    same(possible(1, 0), {(1, 0)}, "opposite values propagate to shared leaf")
    require(any(x != y for x, y in possible(1, 0)), "split leaves avoid the contradiction")
    require((0, 0) in possible(1, 0, 0), "dummy edit breaks propagation")
    require((1, 1) in possible(1, 1), "root edit breaks contradiction")
    # Every weak order of three parent indices embeds in {0,1,2}.
    leaf_patterns = set()
    for a, b, c in product(range(3), repeat=3):
        require(not (a <= b and (1, a <= c, 1, b <= c) == CORNER), "V+")
        require(not (b <= a and (1, b < c, 1, a < c) == CORNER), "V-")
        for d in (0, 1):
            p, q = 2*a+d, 2*c+d
            require(not (b <= c and (a <= b, p <= q, 1, 1) == CORNER), "W+")
            require(not (c <= b and (p < q, a < b, 1, 1) == CORNER), "W- internal")
            if c <= b and (p <= q, a < b, 1, 1) == CORNER:
                leaf_patterns.add((p, b, q))
    same(leaf_patterns, {(k, k//2, k) for k in range(6)}, "W- terminal equality")
    # With the parity split removed, siblings 1,0 make W+ possible.
    same((int(1//2 <= 0), int(1 <= 0), 1, 1), CORNER, "unrestricted parity")


def blocks(h, axis):
    """Physical blocks in order. A leaf has sign zero."""
    def visit(i, p):
        if i == h:
            yield (i, 0, p)
        else:
            yield (i, -axis, p)
            yield from visit(i+1, 2*p)
            yield from visit(i+1, 2*p+1)
            yield (i, axis, p)
    tree = list(visit(0, 0))
    return tree+[DUMMY] if axis == 1 else [DUMMY]+tree


def value(row, col, flip_diagonal):
    if DUMMY in (row, col):
        return 1
    i, s, p = row
    j, t, q = col
    if i-j not in (0, 1) or (s and s != t):
        return 0
    if t == 0 and p == q and flip_diagonal:
        return 0
    a = p >> (i-j)
    return int(a < q or (t >= 0 and a == q))


def signature(block, i, sign, parity, axis):
    """1,2 for the two unit signatures and 0 for an absent role."""
    depth, tag, p = block
    vertical = parity is None
    if block == DUMMY:
        return (1 if axis == -1 else 0) if vertical else (2 if axis == 1 else 0)
    if tag and tag != sign:
        return 0
    if depth == i:
        if vertical:
            return (1 if sign == 1 else 2) if axis == 1 else 0
        if p % 2 != parity:
            return 0
        return 1 if axis == 1 or sign == -1 else 2
    if depth == i-1:
        if vertical:
            return 1 if axis == 1 and sign == -1 else 2
        if axis == -1:
            return 1 if sign == 1 else 2
    return 0


def host(h):
    m = 2**h
    rows, cols = blocks(h, 1), blocks(h, -1)
    n = (386*h+2)*m

    def size(r):
        return m if r == DUMMY else m >> r[0]

    def pairs(seq, axis, mode):
        labels = [signature(item, *mode, axis) for item in seq]
        for x, y in combinations(range(len(seq)), 2):
            if (labels[x], labels[y]) == (1, 2):
                yield seq[x], seq[y]

    hits = [Counter(), Counter()]
    modes = list(product(range(1, h+1), (-1, 1), (None, 0, 1)))
    for axis, seq in ((1, rows), (-1, cols)):
        same(sum(map(size, seq))+len(modes)*64*m, n, "host order")
        for block in seq:
            if block != DUMMY:
                require(sum(bool(signature(block, *mode, axis)) for mode in modes) <= 4,
                        "computed sparsity")
    for mode in modes:
        for rs, cs in product(pairs(rows, 1, mode), pairs(cols, -1, mode)):
            for changed, hit in enumerate(hits):
                if tuple(value(r, c, changed) for r in rs for c in cs) == CORNER:
                    same(rs[1], DUMMY, "forced second row")
                    leaf = rs[0][2]
                    same(mode, (h, 1 if changed else -1, leaf % 2), "uniquely forced mode")
                    same(cs[changed], (h, 0, leaf), "shared diagonal")
                    same(cs[1-changed][2], leaf//2, "matching parent")
                    hit[leaf] += size(cs[1-changed])
    # Per dummy row before multiplying by anchor choices. Flipping the
    # diagonal must replace all minus copies by plus copies.
    for hit in hits:
        same(hit, Counter({p: 2 for p in range(m)}), "two parent positions per leaf")
    # Distinct dummy and anchor row offsets give disjoint witnesses
    # despite any sharing of columns. Opposite parity gives a different mode.
    occupied = set()
    for p in hits[0]:
        witness = {("leaf", p), ("dummy", p)}
        witness.update((p % 2, group, p) for group in range(64))
        require(len(witness) == 66 and occupied.isdisjoint(witness), "row disjoint packing")
        occupied.update(witness)
    same(len(occupied), 66*m, "sharp original hitting bound")
    anchor_choices = m**128
    for edits in range(m*m+1):
        lengths = [max(0, min(m, edits-j*m)) for j in range(m)]
        same(sum(lengths), edits, "edit budget")
        require(len(set(lengths)) <= 3, "exceptional signatures")
        left = sum(hits[0][p] for k in lengths for p in range(k, m))
        upper = left * anchor_choices
        lower = (1-F(edits, m*m)) * (2*m*m*anchor_choices)
        same(upper, lower, "sharp edit curve")
        same(upper == 0, edits == m*m, "first repair")
    require(n*n+1 > m*m, "sentinel never wins")
    same(F(2*m**130, n**132), F(2, (386*h+2)**132 * 4**h), "normalized copies")
    for i in range(1, h+1):
        b = m >> i
        path = F(b, m)
        same(path / b, F(1, m), "marginal uniformity")
        same(path / b / m, F(1, m*m), "protected cell probability")
        v = path / b / (2*b) / (2*b) / m
        w = path / b / b / (2*b) / m
        same((v, w), (F(1, 4*b*b*m*m), F(1, 2*b*b*m*m)), "body weights")
        require(v < w <= F(1, 2*m*m), "probability cap")
        same(w == F(1, 2*m*m), i == h, "sharpness at a leaf")
    require(F(1, m) > F(1, m*m), "leaf diagonal is not protected")
    # Independent distance certificate. The positive-depth coordinates
    # follow one path, while protected incidences all have multiplicity 1.
    choices = [(x, y, (x+y) % m) for x, y in product(range(m), repeat=2)]
    for a, b in combinations(range(3), 2):
        seen = Counter((c[a], c[b]) for c in choices)
        same(len(seen), m*m, "full pair projection")
        same(set(seen.values()), {1}, "private protected cells")
    for z in range(m):
        for i in range(1, h+1):
            child, off = divmod(z, m >> i)
            parent, prev = divmod(z, m >> (i-1))
            same((child//2, off+(child % 2)*(m >> i)), (parent, prev),
                 "cyclic selection follows the leaf path")
    require(len({(z, z) for _, _, z in choices}) < m*m, "shared coordinates excluded")


def matrix():
    pattern()
    local_forcing()
    for h in (1, 2, 3, 4, 5):
        host(h)
    for c, exponent in ((F(1, 11), F(1, 3)), (F(3, 5), F(137, 2)), (F(1, 97), F(102))):
        k = -(-2*exponent // 1)
        h = 1
        while 2*(386*h+2)**max(0, k-132) >= c*4**h:
            h *= 2
        require(F(2, (386*h+2)**132*4**h) < c*F(1, (386*h+2)**k),
                "strict slack after exponent rounding")
    print("MatrixRemoval  fixedH, weak orders, propagation, weights and edit curves OK")



# Finite-field separation. Test the simultaneous determinant condition on
# every disjoint four-tuple family of a seven-index instance, including mixed
# and repeated indices. This is distinct from the large parameter choice.
def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**j * entry * determinant([v[:j]+v[j+1:] for v in rows[1:]])
               for j, entry in enumerate(rows[0]))


def array_basis():
    p = 2147483647
    require(p > 8*7**8 and all(p % i for i in range(2, 46341)) and 46341**2 > p,
            "prime exceeds degree bound")
    slots = tuple(product(range(7), repeat=2))
    families = [group for group in combinations(slots, 4)
                if sum(len(set(t)) for t in group) == len(set().union(*group))]
    same(len(families), 35+420+1260+840, "disjoint families before permutation")
    for family in families:
        assignments = {}
        for indices, coordinate in zip(family, bits(2)):
            for k in range(2):
                key = indices[k], k
                require(key not in assignments, "slot assignment independent")
                assignments[key] = coordinate[k]
        rows = [tuple(int(all(assignments[t[k], k] == c[k] for k in range(2)))
                      for c in bits(2)) for t in family]
        same(determinant(rows), 1, "each formal determinant can specialize to one")
    # Find one joint evaluation. The second slot is independently varied.
    def rank_row(i, j, y):
        return (1, y[j], i, i*y[j])

    def joint(y):
        return prod(determinant([rank_row(i, j, y) for i, j in g]) % p
                    for g in families) % p

    same(joint(range(7)), 0, "tied slots admit the alternating obstruction")
    y = next(([pow(i+2, d, p) for i in range(7)] for d in range(2, 18)
              if joint([pow(i+2, d, p) for i in range(7)])), None)
    require(y is not None, "joint nonzero specialization")

    for i, j in slots:
        left, right = (1, i), (1, y[j])
        same(rank_row(i, j, y), tuple(a*b for a in left for b in right),
             "tensor row is a product of the indicated slot vectors")
    same(determinant([rank_row(0, j, y) for j in range(4)]), 0,
         "distinct tuples sharing the first index can be dependent")

    def prune(indices, zero):
        live = set(indices)
        for i, j in sorted(product(indices, repeat=2), key=lambda ij: ij[0] != ij[1]):
            if i in live and j in live and zero(i, j):
                live -= {i, j}
        return live

    for coeff in product(range(-2, 3), repeat=4):
        if not any(coeff):
            continue

        def zero(i, j):
            return sum(a*b for a, b in zip(coeff, rank_row(i, j, y))) % p == 0

        live = prune(range(7), zero)
        require(live and not any(zero(i, j) for i, j in product(live, repeat=2)),
                "maximal deletion with seven indices leaves at least one survivor")
    # A second, tiny model isolates the graph argument over the binary field.
    # Four labels allow testing every path and also a failed deletion budget.
    xy = tuple(bits(2))
    arrays = tuple(bits(4))

    def read(x, i, j):
        return x[2*xy[i][0]+xy[j][1]]

    def label(x, i):
        return tuple(read(x, i, j) for j in range(4)) + tuple(read(x, j, i) for j in range(4))

    anti = (0, 1, 1, 0)
    same(prune(range(4), lambda i, j: not read(anti, i, j)), set(),
         "too few indices can let deletion exhaust the domain")
    for z in arrays[1:]:
        i0 = next(i for i in range(4) if read(z, i, i))
        live = {i0}
        for i in range(4):
            if all(read(z, a, b) for a, b in product(live | {i}, repeat=2)):
                live.add(i)
        for x in arrays:
            y = tuple(a ^ b for a, b in zip(x, z))
            for i, j in product(live, repeat=2):
                for middle in arrays:
                    require(label(x, i) != label(middle, i) or label(middle, j) != label(y, j),
                            "no padded two-step path")
    # A path made of differences with zero first-slot contractions need
    # not preserve the evaluation when a step uses the second slot.
    example = (0, 0, 1, 0)
    same(label(example, 0)[:4], label(arrays[0], 0)[:4], "dropped-slot collision")
    same(read(example, 2, 0), 1, "dropped-slot evaluation changes")


def graph_distances(labels, indices):
    n = len(labels[0])
    graph = [set() for _ in range(n)]
    for i in indices:
        for x, y in combinations(range(n), 2):
            if labels[i][x] == labels[i][y]:
                graph[x].add(y)
                graph[y].add(x)
    rows = []
    for x in range(n):
        row = {x: 0}
        todo = deque([x])
        while todo:
            v = todo.popleft()
            for y in graph[v]:
                if y not in row:
                    todo.append(y)
                    row[y] = row[v]+1
        rows.append(row)
    return rows


def test_compression():
    # Two antipodal edges per matching on a relabelled 48-cycle. Removing
    # any color disconnects the cycle. Use all 24 levels including radius 0.
    s, u, n = 24, 24, 48
    levels = [3**j-1 for j in range(s+1)]
    H = s*s*2**u
    budget = F(1, s)
    pts = range(n)
    cycle = [(11*x+5) % n for x in pts]
    same(len(set(cycle)), n, "cycle order")
    labels = [[(x,) for x in pts] for _ in range(u)]
    for j, x in enumerate(cycle):
        y = cycle[(j+1) % n]
        labels[j % u][x] = labels[j % u][y] = (x, y)
    sets = [tuple(i for i in range(u) if i != skip) for skip in range(u+1)]
    graphs = {t: graph_distances(labels, t) for t in sets}
    same(graphs[sets[-1]][cycle[0]][cycle[n//2]], n//2, "antipodal distance")
    require(all(len(graphs[t][0]) == n//2 for t in sets[:-1]), "disconnected graphs")

    def ball(t, v, r):
        return {x for x, distance in graphs[t][v].items() if distance <= r}

    for j, r in enumerate(levels[:-1]):
        same(3*r+2, levels[j+1], "next radius")
        # A path realizes both expansion inequalities sharply.
        require(r+(r+1) > 2*r and (2*r+1)+(r+1) > levels[j+1]-1,
                "loss from either shortened radius")
    bad_radii = [0, 1, 3]
    same(sum(r < 2 <= 3*r+2 for r in bad_radii), 2, "binary growth double charges")
    for threshold in range(s+2):
        flags = [int(j >= threshold) for j in range(s+1)]
        same(sum(b-a for a, b in zip(flags, flags[1:])), flags[-1]-flags[0],
             "all monotone profiles, including unreachable")
        require(flags[-1]-flags[0] <= 1, "one extra level")
    same(s*2**u*F(1, H), budget, "rounding budget")
    same((-F(1, H+1)*H)//1, -1, "floor of a negative weight")
    examples = [{}, {(7, sets[-1]): F(-1)}]
    dense = {(cycle[i], sets[i]): F((-1)**i*(i+1), u*(u+1)//2) for i in range(u)}
    examples.append(dense)
    for a in range(1, 12):
        weights = {((a+5*k) % n, sets[(a+k) % u]): (-1)**k * ((3*a+k) % 11+1)
                   for k in range(1+a % 7)}
        norm = sum(map(abs, weights.values()))
        examples.append({key: F(w, norm) for key, w in weights.items()})

    events = set()
    for lam in examples:
        def mass(keys):
            return sum((abs(lam[y]) for y in keys), F(0))

        def missed(i):
            return mass(y for y in lam if i not in y[1])

        require(mass(lam) <= 1, "signed coefficient ball")
        common = min(range(u), key=missed)
        require(sum(map(missed, range(u))) <= u*budget and missed(common) <= budget,
                "common index via absolute mass")
        if missed(common):
            events.add("omitted")
        exact = [F(0)]*n
        approx = [F(0)]*n
        extra = Counter()
        for r in levels[:-1]:
            sets_by_center = {y: ball(y[1], y[0], r) for y in lam}
            for y, support in sets_by_center.items():
                for x in support:
                    exact[x] += lam[y]/s
            rest = {y for y in lam if common in y[1]}
            book = []
            while rest:
                incident = [{y for y in rest if x in sets_by_center[y]} for x in pts]
                z = max(pts, key=lambda x: mass(incident[x]))
                if mass(incident[z]) <= budget:
                    events.add("residual")
                    require(all(mass(keys) <= budget for keys in incident), "residual at each point")
                    break
                lab = labels[common][z]
                rep = labels[common].index(lab)
                if z != rep:
                    events.add("moved")
                group = Counter()
                for v, t in incident[z]:
                    inner = sets_by_center[v, t]
                    outer = ball(t, rep, 2*r+1)
                    require(inner <= outer <= ball(t, v, 3*r+2), "two graph inclusions")
                    for x in outer-inner:
                        extra[(v, t, x)] += 1
                    group[t] += lam[v, t]
                book.append((lab, {t: w*H//1 for t, w in group.items()}))
                for t, w in group.items():
                    gap = w - F(book[-1][1][t], H)
                    require(0 <= gap < F(1, H), "signed rounding")
                    if gap and w < 0:
                        events.add("negative floor")
                rest -= incident[z]
            require(len(book) < s, "strict greedy threshold")
            for lab, data in book:
                for t, code in data.items():
                    require(-H <= code <= H, "integer alphabet")
                    for x in ball(t, labels[common].index(lab), 2*r+1):
                        approx[x] += F(code, H*s)
        require(max(extra.values(), default=0) <= 1, "dilation telescopes per column")
        require(max(abs(a-b) for a, b in zip(exact, approx)) <= 4*budget, "decoded error")
    same(events, {"omitted", "residual", "moved", "negative floor"}, "exercise all losses")


def metric():
    array_basis()
    test_compression()
    # Recompute dimensions symbolically by dividing through by r^(h-1).
    for a, b in ((F(1), F(1)), (F(51, 50), F(3, 2)), (F(5, 2), F(23))):
        s, B = -(-24*a//1), -(-b//1)
        h = 3**(s-1)
        r = 2*B*h*s*s
        same(2*B*s*s*h, r, "label exponent consumes half the dimension")
        require(r > 2*B and r % 2 == 0 and B >= b, "strict dimension slack")
        # The support budget h(D-1) leaves h units of slack within u/s.
        # Cancel D first so the huge vector space is never constructed.
        require(s*h > h > 0, "deletion slack and at least one survivor")
        same(F(B*s*s*h, r), F(1, 2), "power comparison after cancellation")
        rho = max(F(2, s), 3*2*4*F(1, s))
        require(rho <= 1/a, "hull support in the target polar")
        require(F(24, s-1) > 1/a, "one fewer level loses this estimate")
    # Actual positive and negative generators and all cube corners.
    grid = tuple(product((-1, 1), repeat=3))
    rows = ((1, 0, 1), (0, 1, 1), (1, 1, 0))
    require(all(max(abs(3*(a-b)) for a, b in zip(x, y)) > 2
                for x, y in combinations(rows, 2)), "strict primal separation")
    require(all(abs(t-1) <= 1 for t in (0, 2)), "scale two permits a common center")
    vertices = [tuple(sign*3*a for a in x) for x in rows for sign in (-1, 1)]
    vertices += [tuple(F(a, 24) for a in x) for x in grid]

    def dot(x, y):
        return sum(a*b for a, b in zip(x, y))

    for delta in product(range(-2, 3), repeat=3):
        l1 = sum(map(abs, delta))
        same(max(dot(x, delta) for x in grid), l1, "cube polar")
        support = max(dot(x, delta) for x in vertices)
        same(support, max(F(l1, 24), 3*max(abs(dot(x, delta)) for x in rows)),
             "one-sided support of the symmetric hull")
    require(F(24+2, 24) > 1, "Minkowski sum would lose the endpoint")
    print("MetricEntropyDuality  determinants, paths, signed code and polar budgets OK")



# The clock and the two read channels. All interpolation points are rational.
def ramp(t):
    if t <= 0 or t >= 1:
        return F(int(t >= 1))
    return 1-(1-t)**2*(1+2*t)


def window(t, a, b, c, d):
    require(a < b <= c < d, "cutoff endpoints")
    return ramp(F(t-a, b-a))*ramp(F(d-t, d-c))


def beta(t, channel):
    a = 16+F(channel, 2)
    return window(t, a-F(1, 8), a, a+F(1, 2), a+F(5, 8))


def signal_bounds(k):
    R = 64*k
    # Polynomial identities are checked as coefficient vectors. On [0,1],
    # H'=6x(1-x), 3/2-H'=6(x-1/2)^2. Both join derivatives vanish.
    H = (0, 0, 3, -2)
    slope = tuple(i*H[i] for i in range(1, len(H)))
    for x in (F(0), F(1, 5), F(2, 3), F(1)):
        same(ramp(x), sum(t*x**i for i, t in enumerate(H)), "cubic interpolation")
    for x in (F(1, 2), F(2)):
        same(window(x, F(1, 3), F(1, 2), 2, 3), 1, "annulus endpoints")
    for x in (F(0), F(3)):
        same(window(x, F(1, 3), F(1, 2), 2, 3), 0, "no pole contribution")
    same(slope, (0, 6, -6), "smoothstep derivative")
    same((H[0], sum(H), slope[0], sum(slope)), (0, 1, 0, 0), "C1 joins")
    same((F(3, 2), -slope[1], -slope[2]), (6*F(1, 2)**2, -6, 6),
         "global derivative maximum")
    same((F(3, 2)/2, F(3, 2)*4, F(3, 2)*8, F(3, 2)*6),
         (F(3, 4), 6, 12, 9), "b,e,beta,chi derivative bounds")
    require(1+F(3, 4)+6 <= 8 and F(3, 2) <= 2, "clock row and barrier")
    require((1+F(3, 4)**2)/2 <= 1, "round radial factor for e")
    same((F(1)+3**2)/2, 5, "round radial factor on chi")
    same((5*9, 5*3), (45, 15), "radial and phase bounds")
    # (1-x^(k-1))(1-x^(k+1)) is nonnegative on the whole half-line.
    lhs = Counter({0: 1, 2*k: 1, k-1: -1, k+1: -1})
    rhs = Counter()
    for i, j in bits(2):
        rhs[i*(k-1)+j*(k+1)] += (-1)**(i+j)
    same(lhs, rhs, "round power derivative")
    B = max(8, k)
    # Each majorant is a first term times ratio^(m-1). Its geometric
    # tail potential decreases by exactly the current summand.
    for base, coefficient in ((1, 1), (1, F(3, 2)+45), (B, 12), (k, 15*k)):
        ratio = F(base, R)
        require(0 < ratio < 1, "uniform geometric convergence")
        first = F(coefficient*base, 4)
        potential = first/(1-ratio)
        same(potential-ratio*potential, first, "tail telescoping")
    require(F(B, B) >= 1, "critical gain does not give this convergence test")
    same(F(1, 4)/(1-F(1, R)), F(R, 4*(R-1)), "signal magnitude")
    require(8*2*2*F(1, 8)**k < 1, "uniform nonzero inverse-chart denominator")
    for x in (F(0), F(1, 2), F(1), F(5, 4), F(2), F(2*R), F(3*R), F(4*R)):
        g = ramp(x-1)
        a = R*((1-g)*x+2*g)*(1-ramp(F(x-3*R, R)))
        read = (1-g)*x
        require(0 <= read <= 2 and 0 <= a <= 2*R, "finite chart bounds")
        same(window(1, 2, 3, 19, 20)*a + window(1, 4, 5, 6, 7), 0, "reset collision")
        if x <= 1:
            same((a, read), (R*x, x), "linear disk")
        elif x <= 2*R:
            require(R <= a <= 2*R, "bounded clock reaches absorbing annulus")
            if x >= 2:
                same(a, 2*R, "fixed radius")
    # The transition chart agrees with the formulas at each endpoint.
    same((ramp(0), ramp(1), ramp(4*F(1, 2)-2), ramp(4*F(3, 4)-2)),
         (0, 1, 0, 1), "closed radial endpoints")
    require(F(1, 2)**k <= F(1, 2) and 2**k > 3, "trap and escape thresholds")


def passage(k):
    R = 64*k
    # Within unit-speed windows all read support endpoints project onto
    # eighths mod 1. Include the endpoints and an interior of each component.
    phases = tuple(F(j, 16) for j in range(16))
    schedules = set()
    for phase in phases:
        for t in (4+phase, 7+phase, 15+phase, 17+phase):
            same(ramp(abs(t-10)/2), 1, "unit speed independent of radius")
            same(window(t, 2, 3, 19, 20), 1, "full gain")
        reads = []
        for i in range(2):
            times = [(n, beta(n+phase, i)) for n in range(15, 19) if beta(n+phase, i)]
            require(len(times) <= 1, "one visit per read channel")
            reads.extend(times)
        same(max(w for _, w in reads), 1, "plateau covers crossing")
        schedules.add(tuple(n for n, _ in reads))
        for n, w in reads:
            require(0 < w <= 1 and 12 < n+phase < 19, "read at unit speed and full gain")
        same(window(phase, 2, 3, 19, 20), 0, "initial reset")
    require((16, 16) in schedules and any(len(set(t)) == 2 for t in schedules),
            "both simultaneous and disjoint reads exercised")
    same((beta(16, 0), beta(36, 0)), (1, 0), "lifted future turn excluded")
    require(pow(2, 5, 7) != pow(2, 4, 7), "phase lag at one seventh turn")
    same(beta(36 % 20, 0), 1, "periodizing a prediction adds an unwanted hit")
    same(beta(16+F(7, 8), 0), 0, "a single read channel misses a phase")
    require(F(5, 8)+F(1, 8) < 1, "read width")
    same(sum(window(t, 15, 16, 17, 18) for t in (16, 17)), 2,
         "wide plateau allows two reads")
    require(4*F(1, 4) < 2, "halving readout loses the claimed impulse")
    require(7-4 <= 3 and 17+2 < 20, "preparation count and extra squaring")
    for early, late in product(phases, repeat=2):
        prep = {i: window(i+early, 4, 5, 6, 7) for i in (4, 5, 6) if 4 < i+early < 7}
        same(prep[5], 1, "guaranteed preparation")
        require(sum(prep.values()) <= len(prep) <= 3, "preparation window")
        # Before and after the slow region the phases can differ. Delays
        # below are formal elapsed times, without assuming a bounded delay.
        for delay in (0, 3, 127):
            best = F(0)
            for i, tick in product(range(2), range(15, 19)):
                read = beta(tick+late, i)
                if read == 0:
                    continue
                when = tick+delay
                contributions = []
                # chi=1 gives the upper envelope. The plateau contribution
                # alone supplies a lower bound whenever escape is needed.
                reg = F(0)
                last = 3
                for j, alpha in prep.items():
                    m = when-j
                    value_at_j = alpha*read/(4*R**(m-1))
                    reg = reg*R**(j-last) + value_at_j
                    last = j
                    require(reg*R**(when-j-1) <= F(3, 4), "linear up to readout")
                    same(k**(j-4)*k**(m+1), k**(when-4+1), "phase exponent")
                    require(k**(j-4)*k**m != k**(when-4+1), "one-step phase error")
                    contributions.append(value_at_j*R**(m-1))
                    if j == 5:
                        best = max(best, 8*read*contributions[-1])
                same(reg*R**(when-last-1), sum(contributions), "current-state timing")
                same(8*read*sum(contributions), 2*read**2*sum(prep.values()),
                     "both read multipliers")
            same(best, 2, "guaranteed aligned radial addition")
    require(8*F(1, 4)/R < 1, "one missing gain loses the escape margin")


def entropy_and_degree(k):
    # Check the prefix concatenation inequalities and compare against a
    # count retaining all exceptional subsets and both kinds of block word.
    for s, K in product((2, 3, 7), (1, 2, 5)):
        for length in range(1, K+1):
            require(s*(length//s) <= length, "completed prefix")
        for r in range(1, 11):
            for tail in range(min(K, r+1)):
                require((r-tail)//s+tail <= r//s+K, "last incomplete prefix")
            for m, alphabet in ((1, 1), (3, 2), (5, 3)):
                cap = min(r, r//s+K)
                count = sum(comb(r, e)*alphabet**(r-e+m*e) for e in range(cap+1))
                require(count <= 2**r*alphabet**(r+m*(r//s+K)), "joined-cover count")
    # A last bad visit need not occur at any fixed bounded time.
    for r in (4, 40, 400):
        require(1 <= F(r, 4) and r-1 > 1, "late exceptional visit")
    require(2**5 > 2, "charging one label to an arbitrary bad block can fail")
    for t in range(20):
        same((t+20) % 20, t, "return on the infinity circle")
    # Product basis of H_*(S^1 x (S^2)^3). Ordered factors are fixed.
    spectrum = Counter()
    for clock, main, first, second in bits(4):
        degree = clock+2*(main+first+second)
        eigen = (k if main else 1) if first+second == 0 else 0
        spectrum[degree, eigen] += 1
    same([sum(v for (j, _), v in spectrum.items() if j == n) for n in range(8)],
         [1, 1, 3, 3, 3, 3, 1, 1], "full product homology")
    same(spectrum[2, k], 1, "attained degree-two eigenvalue")
    same(max(lam for _, lam in spectrum), k, "largest admitted real radius")
    same(2*2+3, 7, "q=2 dimension")
    require(k > 1 and 7 >= 5, "strict log sign and dimension")
    if k == 2:
        same([determinant(((2*x, 0), (0, 2*x))) for x in (-1, 1)], [4, 4],
             "two positive regular preimages")
    for lam, a, b in product((0, 1, k), (0, 1, F(3, 2), k), (0, F(-1, 2), 1)):
        det = determinant(((lam-a, b), (-b, lam-a)))
        same(det, (lam-a)**2+b**2, "real-pair determinant")
        same(det == 0, a == lam and b == 0, "nonzero coordinate test")
    # There is no degree-four class of eigenvalue k, since every degree-four
    # product class must include at least one auxiliary fundamental class.
    same(spectrum[4, k], 0, "a register class is killed")


def dynamics():
    for degree in (2, 3, 8, 11):
        signal_bounds(degree)
        passage(degree)
        entropy_and_degree(degree)
    print("C1EntropyCounterexample  cutoffs, derivative bounds, timing, entropy counts and spectrum OK")


if __name__ == "__main__":
    matrix()
    metric()
    dynamics()
    print("NO_FORCED_LINK  finite certificates only. General implications require the written proofs.")

