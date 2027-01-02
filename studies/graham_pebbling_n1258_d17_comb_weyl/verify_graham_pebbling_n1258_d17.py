#!/usr/bin/env python3
"""Independent finite certificates for the corrected Graham pebbling statements.

Run with Python 3.10+ (standard library). Writes JSON to stdout only.
Proofs for unbounded quantifiers, the scope of the claims and the separate
shorter routing argument are in the accompanying audit report.
"""

import json
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, pairwise
from math import comb, isqrt


def require(condition, message):
    if not condition:
        raise ValueError(message)


def levels_that_pass(width, maximum):
    return [l for l in range(3, maximum + 1) if (2 + (l - 1) * width) ** 2 < 1 << (l - 1)]


def baseline():
    # Count by the Dirichlet hyperbola split. For n >= 256, just the
    # first 64 rows give a strictly increasing linear lower bound on gap.
    def gap(n):
        t = isqrt(n)
        return 2 * sum(n // j for j in range(1, t + 1)) - t * t - 4 * (n + 1)

    g = {n: gap(n) for n in range(1, 256)}
    require(
        max(g[n] for n in range(1, 48)) == -2
        and g[48] == 2
        and [n for n in range(48, 256) if g[n] <= 1] == [49]
        and g[49] == 1,
        "hyperbola threshold",
    )
    slope = sum(Fraction(1, i) for i in range(1, 65)) - 4
    require(slope > 0 and 256 * slope - 68 > 1, "hyperbola tail")
    # Each digit with base 2^48 counts subsets of a given cost. There
    # are only 2^47 subsets, so polynomial multiplication cannot carry.
    base = 1 << 48
    packed = 1
    for degree, multiplicity in Counter(48 // i for i in range(1, 48)).items():
        packed *= (1 + base**degree) ** multiplicity
    count = sum((packed >> (48 * j)) % base for j in range(49))
    n = 2 + 99 * (48 + count)
    require(
        count == 5894679808950
        and levels_that_pass(48 + count, 100) == [100]
        and n == 583573301090804
        and 4 * 198 <= 2**100,
        "Theorem 1.4",
    )
    ratio = Fraction(n, 8036)
    require(
        72619873206 < ratio < 72619873207 and round(ratio) == 72619873207,
        "rounded versus integral reduction",
    )
    return dict(
        F=count, N=n, L=100, D=199, vertex_ratio=str(ratio), mask_ratio=str(Fraction(count, 292))
    )


def indices(x):
    while x:
        bit = x & -x
        yield bit.bit_length() - 1
        x -= bit


def prefix_ok(d):
    return all(sum(d[j // 2 : j]) <= 8 for j in range(1, len(d) + 1))


def profiles():
    # Dual certificates from the four disjoint prefix tails. At length
    # 16 the extra entry is bounded by the average of entries 8 to 15.
    blocks = [set(range(r // 2 + 1, r + 1)) for r in (1, 3, 7, 15)]
    require(
        set.union(*blocks) == set(range(1, 16))
        and sum(map(len, blocks)) == 15
        and len(blocks[-1]) == 8,
        "LP dual",
    )
    dyadic = tuple(8 >> (j.bit_length() - 1) for j in range(1, 16)) + (1,)
    require(prefix_ok(dyadic) and sum(dyadic[:-1]) == 32 and sum(dyadic) == 33, "LP primal")

    # Exhaust all sorted positive integral prefixes allowed by the cap.
    def visit(d):
        if len(d) == 16:
            if sum(d) > 32:
                yield d
            return
        for k in range(1, (d[-1] if d else 8) + 1):
            e = d + (k,)
            if prefix_ok(e):
                yield from visit(e)

    profiles16 = sorted(visit(()))
    expected = [
        (8, 4, 4, 2, 2, 2, 2),
        (8, 5, 3, 2, 2, 2, 2),
        (8, 5, 3, 3, 2, 2, 1),
        (8, 6, 2, 2, 2, 2, 2),
    ]
    require(profiles16 == [p + (1,) * 9 for p in expected], "profile completeness")
    return profiles16


def dyadic_masks():
    # Reconstruct via even subsets and lexicographic rank, then decode
    # bridge data. The checksum pins exactly the source witness.
    masks = [1, 6]
    for y in range(512):
        if y.bit_count() % 2 == 0:
            k = 4 - y.bit_count() // 2
            options = list(combinations(range(3, 7), k))
            r = sum(i + 7 for i in indices(y)) % len(options)
            masks.append((y << 7) + sum(1 << j for j in options[r]))
    require(len(masks) == 258, "even subset core")
    for pair in combinations(range(3, 7), 2):
        x = 2 if pair in ((3, 4), (5, 6), (3, 5)) else 4
        masks.append(x + sum(1 << i for i in pair))
    design = "0123 0456 1478 2357 2368 0158 0167 0234".split()
    for i, j in combinations("012345678", 2):
        require(any(i in b and j in b for b in design), "pair cover")
    for j, b in enumerate(design):
        masks.append((2 << (j % 2)) + sum(128 << int(i) for i in b))
    for j in range(5):
        ends = (128 << (2 * j)) + (128 << ((2 * j + 1) % 9))
        for k in range(4):
            masks.append(ends + (8 << k) + (2 << ((k + j) % 2)))
    return masks


# Complete, independently checkable refutation at the same (m,b).
# Bit i of each four-digit hexadecimal word is arm i. Add bit 16 below.
ALTERNATIVE = """
0001 0006 000a 001c 002c 0078 00b8 0138 01c2 01d8 0212 0234 03a4 03f0 0434
044c 04e8 060c 0654 0822 0838 088c 0958 0d28 0d70 0e18 1034 104c 110c 1268
17e0 1928 1ac4 1b30 1cb0 1f50 2034 2318 2524 25b0 2614 2864 2ab0 2dd0 2f60
3042 3098 3170 3224 3630 3790 3818 39e0 3d60 4034 420c 4468 4498 4514 46b0
47e0 48f0 4928 4a70 4f90 50f0 51b0 5214 5530 5b60 5c30 6054 60a8 61c4 6330
6348 6470 6930 6a84 6c84 72d0 7488 7590 7844 7950 7b20 7ec0 8038 8154 8164
8294 85c8 8730 89b0 8a28 8ee0 90a4 92b0 93d0 9414 9428 9470 9870 9d90 9e08
a00c a0f0 a270 a6e0 a8c4 ab04 ac30 ad50 b130 b4d0 ba50 bf80 c170 c2c8 c402
c4b0 c814 cb60 d028 d230 d308 d650 d6a0 da90 dd10 ddc0 e390 e5a0 ebc0 ec50
ee20 f030 f0e0 f740 f8a0
"""


def coverage(family):
    # Min-plus distance transform on the entire 17-cube, including the
    # empty set and dummy-only subset. Min_A(|S xor A|-|A|) <= 0 iff hit.
    costs = [100] * (1 << 17)
    for a in family:
        costs[a] = -a.bit_count()
    for j in range(17):
        step = 1 << j
        for base in range(0, len(costs), 2 * step):
            for x in range(base, base + step):
                y = x + step
                if costs[x] > costs[y] + 1:
                    costs[x] = costs[y] + 1
                elif costs[y] > costs[x] + 1:
                    costs[y] = costs[x] + 1
    require(max(costs) == costs[0] == 0 and max(costs[:65536]) == 0, "uncovered subset")
    require(
        all(a == b + 1 for a, b in zip(costs[:65536], costs[65536:], strict=True)),
        "actual common arm",
    )
    return [sum(c > 0 for c in costs[1:65536]), sum(c > 0 for c in costs)]


def packing(d, family):
    legal = [x for x in range(65536) if sum(d[i] for i in indices(x)) <= 8]
    domain = set(legal)
    maximal = [x for x in legal if all((x | (1 << i)) not in domain for i in indices(x ^ 65535))]
    require((len(legal), len(maximal)) == (4990, 1800), "knapsack sizes")
    critical = [1, 7] + [127 + (t << 7) for t in range(512) if not t.bit_count() % 2]
    quotas = [(s, s.bit_count() // 2 + 1) for s in critical]
    classes = Counter()
    for x in legal:
        seen = [s for s, r in quotas if (x & s).bit_count() >= r]
        require(len(seen) <= 1, "overlapping packing")
        classes.update(seen)
    require(
        len(classes) == len(critical) == 258
        and Counter(classes.values()) == {1: 12, 4: 120, 6: 126},
        "coverage class sizes",
    )
    hits = [x for x in family if (x & 511).bit_count() >= 5]
    require(
        len(hits) == 1
        and classes[511] == 4
        and max((x & 511).bit_count() for x in family if x != hits[0]) == 4,
        "deletion breaks this family, not uniqueness among legal sets",
    )
    require(
        levels_that_pass(17 + 258, 26) == [] and (2 + 25 * 275) ** 2 == 47293129,
        "all shorter dyadic cases",
    )
    return dict(
        legal=len(legal),
        maximal=len(maximal),
        packing=len(classes),
        choices_histogram=dict(Counter(classes.values())),
    )


def relation(alternative):
    # List one orientation of each edge and each diagonal once.
    if alternative:
        edges = [(0, j) for j in range(6, 14)] + [(1, j) for j in range(1, 6)]
        edges += [(2, 3), (2, 4), (3, 5), (14, 14), (15, 15)]
    else:
        edges = [
            (i, j)
            for i, j in combinations(range(16), 2)
            if (i == 0 and j >= 8) or (i in (1, 2) and 3 <= j <= 6)
        ]
        edges.append((7, 7))
    marks = sorted({p for edge in edges for p in (edge, edge[::-1])})
    require(len(marks) == 33 and all(0 <= i < 16 and 0 <= j < 16 for i, j in marks), "marked sites")
    return marks


def graph_certificate(family, marks, level, order, edge_count, direct):
    """Implicit level cliques plus explicit rising edges of Definition 2.1."""
    f = len(family)
    arms = [1 << i for i in range(17)]
    layers = [[0]] + [arms] * (level - 1) + [family] * (level - 1) + [[(1 << 17) - 1]]
    diameter = len(layers) - 1
    price = 1 << diameter
    T, H = 1 << level, 1 << (level - 1)
    require(
        sum(map(len, layers)) == order == 2 + (level - 1) * (17 + f)
        and diameter == 2 * level - 1
        and price == T * H
        and level >= 3,
        "layer sizes",
    )
    require((order**2 < H) == direct and 4 * len(marks) <= T, "lift conditions")
    # Each vertex carries its level and eligible set B(u) as bits.
    vertices = []
    rows = []
    for depth, labels in enumerate(layers):
        start = len(vertices)
        rows.append(range(start, start + len(labels)))
        vertices.extend((depth, label) for label in labels)
    up = [set() for _ in vertices]
    down = [set() for _ in vertices]
    for depth, (low, high) in enumerate(pairwise(rows)):
        for i in low:
            a = vertices[i][1]
            for j in high:
                b = vertices[j][1]
                if depth in (0, diameter - 1) or (bool(a & b) if depth == level - 1 else a == b):
                    require(a & ~b == 0, "rising eligibility")
                    up[i].add(j)
                    down[j].add(i)
    require(
        all(up[:-1])
        and all(down[1:])
        and not down[0]
        and not up[-1]
        and down[-1] == set(rows[-2])
        and up[0] == set(rows[1]),
        "geodesics",
    )
    degrees = []
    for i, (d, _) in enumerate(vertices):
        require(
            i not in up[i] | down[i]
            and all(i in down[j] and vertices[j][0] == d + 1 for j in up[i]),
            "simple undirected edges",
        )
        degrees.append(len(rows[d]) - 1 + len(up[i]) + len(down[i]))
    edges = sum(comb(len(row), 2) for row in rows) + sum(map(len, up))
    require(
        edges == edge_count
        and 2 * edges == sum(degrees)
        and min(degrees) == 17
        and max(degrees) == f + 17
        and len(rows[1]) >= 3,
        "order, edges, degree, triangle",
    )
    require(
        all((1 << k) + (1 << (diameter - k)) - 2 < price - order for k in range(1, diameter)),
        "every interior target",
    )
    # Retain each B at its smallest level, the hardest local credit test.
    first = {}
    for d, a in vertices:
        first.setdefault(a, d)
    require(len(first) == 19 + f, "label classes")

    def permissions(a, coordinate):
        return sum(1 << j for j, p in enumerate(marks) if a & (1 << p[coordinate]))

    r = {a: permissions(a, 0) for a in first}
    c = {a: permissions(a, 1) for a in first}
    for a, da in first.items():
        for b, db in first.items():
            require(4 * (r[a] & c[b]).bit_count() <= 1 << (da + db), "local credit")
    for z in down[-1]:
        d, a = vertices[z]
        require(
            2 * (1 << (d + diameter)) == price**2 and r[a].bit_count() == c[a].bit_count() == 8,
            "last step",
        )
    pile = price**2 - len(marks)
    require(
        pile >= 0
        and pile + 4 * 8 == price**2 - 1
        and len({(rows[1][i], rows[1][j]) for i, j in marks}) == 33,
        "disjoint helpers and strict last-step contradiction",
    )
    record = dict(
        L=level,
        D=diameter,
        N=order,
        edges=edges,
        girth=3,
        degrees=[min(degrees), max(degrees)],
        price=price,
        original_size_test=direct,
        N_squared=order**2,
        threshold=H,
        predecessor_count=2 * f,
        P0=pile,
        square_lower_bound=price**2 + 1,
    )
    record["routing"] = short_routing(level, f, order)
    if direct:
        require(levels_that_pass(17 + f, level) == [level], "first level for fixed family")
    return record


def short_routing(l, f, n):
    """Constants for the independent proof. Does not use N squared."""
    T, H = 2**l, 2 ** (l - 1)
    margin = min(2**d - 1 - ((l - 1) * 16 + (d - l + 1) * (f - 1)) for d in range(l, 2 * l - 1))
    slots = 17 * (l - 1)
    slack = T * H - 17 * n - slots * T
    require(margin >= 0 and slack >= 0 and slots <= H, "forward delivery budget")

    def push(pile, helpers, length):
        for d in range(1, length + 1):
            pile = pile // 2 + helpers.count(d)
        return pile

    for i, j in combinations_with_replacement(range(1, l), 2):
        first = 2**j - 2**i
        last = T - 2**j
        require(
            push(first, [i, j], j) == 2
            and push(last, [j], l) == 1
            and push(first + last, [i, j], l) >= 1
            and T - first - last >= 2,
            "pair at junction or interior",
        )
    for i in range(1, l):
        require(push(T - 2**i, [i], l) == 1 and 2**i >= 2, "odd singleton")
    # From s the far-side paths are indexed by 17 arms. If there are
    # < H complete packets, there are < H+f packets including remainders.
    far = 17 * ((n - 1) // (T - 1))
    require(far <= H - f and H > f and T == 2 * H, "reverse delivery slack")
    require((H - f) * T >= 2 * H * far, "far-side compensation")
    return dict(
        forward_margin=margin, pile_slack=slack, reverse_far_cap=far, reverse_allowance=H - f
    )


def profile_bounds(ps):
    # The first seven costs >=2 and final nine ones suffice to force
    # the even-unit packing. Check these hypotheses for three profiles.
    from itertools import product
    from math import prod

    for d in ps:
        if d[6] == 1:
            continue
        require(
            d[7:] == (1,) * 9 and d[0] == 8 and sum(d[1:3]) == 8 and min(d[:7]) == 2,
            "packing extension",
        )
    # Remaining profile. Count target orbits and the largest number of
    # members hit by any mask, grouped by counts at each distinct weight.
    sizes = (1, 1, 2, 2, 10)
    weights = (8, 5, 3, 2, 1)
    require(
        ps[2] == tuple(w for w, n in zip(weights, sizes, strict=True) for _ in range(n)),
        "ten units",
    )
    types = [
        t
        for t in product(*(range(n + 1) for n in sizes))
        if sum(x * y for x, y in zip(t, weights, strict=True)) <= 8
    ]
    targets = [(1, 1, 2, 2, 5), (1, 1, 2, 1, 2), (1, 1, 2, 2, 1)]

    def size(t):
        return prod(comb(n, x) for n, x in zip(sizes, t, strict=True))

    def hits(t, mask):
        ways = Counter({0: 1})
        for n, k, b in zip(sizes, t, mask, strict=True):
            new = Counter()
            for j in range(min(k, b) + 1):
                coef = comb(b, j) * comb(n - b, k - j)
                for r, v in ways.items():
                    new[r + j] += v * coef
            ways = new
        require(sum(ways.values()) == size(t), "intersection totals")
        return sum(v for r, v in ways.items() if r * 2 >= sum(t))

    matrix = [[hits(t, m) for t in targets] for m in types]
    require(all(sum(v > 0 for v in row) <= 1 for row in matrix), "disjoint ten-unit demands")
    caps = list(map(max, zip(*matrix, strict=True)))
    require(caps == [6, 3, 1] and list(map(size, targets)) == [252, 90, 10], "orbit capacities")
    lb = sum((size(t) + k - 1) // k for t, k in zip(targets, caps, strict=True))
    require((isqrt(2**23 - 1) - 2) // 23 - 17 == 108, "L=24 threshold")
    require(lb == 82 and levels_that_pass(17 + lb, 23) == [], "small L exclusion")
    return {"ten_unit_lower_bound": lb, "possible_minimum_L_under_1_1": [24, 25]}


def audit_graph():
    ps = profiles()
    out = {
        "profile_bounds": profile_bounds(ps),
        "baseline": baseline(),
        "positive_gap_profiles": ps,
    }
    for alt in (False, True):
        if alt:
            words = [int(word, 16) for word in ALTERNATIVE.split()]
            digest = "36466a95c8704cc37c8582d710d52cb32c609c3ef5bdd94518e9668917fa7eeb"
            f, d = 140, ps[2]
            params = [(25, 3770, 241477, True), (9, 1258, 81109, False)]
        else:
            words = dyadic_masks()
            digest = "2bb99129832f1d56e21b13692249d0e91bf955e7221221504524875f3fb9851c"
            f, d = 292, ps[0]
            params = [(27, 8036, 1118239, True), (10, 2783, 388412, False)]
            out["dyadic_packing"] = packing(d, words)
        require(
            len(set(words)) == len(words) == f
            and min(words) > 0
            and max(words) < 65536
            and sha256(b"".join(i.to_bytes(2, "big") for i in sorted(words))).hexdigest() == digest,
            "family integrity",
        )
        family = sorted(x + 65536 for x in words)
        marks = relation(alt)
        for coordinate in (0, 1):
            counts = Counter(p[coordinate] for p in marks)
            require(
                tuple(counts[i] for i in range(17)) == d + (0,)
                and all(sum(counts[i] for i in indices(a)) == 8 for a in family),
                "full cap and common arm",
            )
        require(
            2 * 8 < sum(d) == 33 and all((j, i) in marks for i, j in marks),
            "weighted half-cover obstruction and symmetry",
        )
        out["alternative" if alt else "dyadic"] = dict(
            F=f,
            mask_sha256=digest,
            marked=len(marks),
            b=8,
            excess=len(marks) - 32,
            uncovered_active_and_full=coverage(family),
            graphs=[graph_certificate(family, marks, *p) for p in params],
        )
    return out


def small_obstructions():
    """Dynamic programming by decreasing mass, including ordered move stages."""
    from functools import cache

    @cache
    def cost(stock, demand, rule="C"):
        if all(a >= b for a, b in zip(stock, demand, strict=True)):
            return 0
        best = 100
        if not rule:
            return best
        if rule != "C":
            best = cost(stock, demand, rule[1:])
        n = len(stock)
        for i, v in enumerate(stock):
            if v < 2:
                continue
            if rule == "C":
                destinations = [(i + 1) % n, (i - 1) % n]
            else:
                destinations = [i ^ (1 if rule[0] == "H" else 2)]
            for j in destinations:
                new = tuple(x - 2 * (k == i) + (k == j) for k, x in enumerate(stock))
                best = min(best, 1 + cost(new, demand, rule))
        return best

    goal = (1, 0, 0, 0, 0, 0, 0)
    require(
        cost((0, 0, 0, 5, 5, 0, 0), goal) == 100
        and cost((0, 0, 0, 6, 5, 0, 0), goal) == 9
        and Fraction(10, 2**3) == Fraction(5, 4),
        "seven-cycle",
    )
    # Stars and bars, all boards of mass 11, root 0 by rotation.
    boards = 0
    for bars in combinations(range(17), 6):
        cuts = (-1,) + bars + (17,)
        stock = tuple(b - a - 1 for a, b in pairwise(cuts))
        require(cost(stock, goal) < 100, "mass eleven counterexample")
        boards += 1
    require(boards == comb(17, 6), "mass enumeration")
    # Paper Q charged-set formula, both simple paths in C7.
    scores = []
    for v in range(1, 7):
        for s in range(128):
            if s & (1 | (1 << v)):
                continue
            k = 1 + min((s & ((1 << v) - 1)).bit_count(), (s >> v).bit_count())
            scores.append(2**k + 5 - s.bit_count())
    require(max(scores) == 9, "charged set relaxation")
    savings = [
        4 - next(a for a in range(5) if cost((0, 0, a, i, j), goal[:5]) < 100)
        for i, j in [(0, 0), (1, 0), (0, 1), (1, 1)]
    ]
    require(savings == [0, 0, 0, 2], "non-submodularity")
    red, target = (0, 2, 0, 1), (0, 0, 1, 0)
    require(
        cost((0, 2, 0, 2), (0, 0, 1, 1), "HV") == 2
        and cost(red, target, "HV") == 100
        and cost(red, target, "VH") == 2,
        "Paper U actual staged example",
    )
    require(
        cost(red, goal[:4], "HV") == 1
        and cost((0, 0, 0, 2), goal[:4], "HV") == 100
        and cost((0, 0, 0, 2), goal[:4], "VH") == 100,
        "changed root example",
    )
    # C08. Diagonalize J-P on the constant, pair-symmetric zero-sum
    # and pair-antisymmetric subspaces. Test every basis vector.
    p = Fraction(256, 257) ** 255
    require(round(10**6 * p) == 370037, "collision arithmetic")
    for k in range(1, 9):
        basis = [([1] * (2 * k), 2 * k - 1)]
        for i in range(k):
            e = [int(j == i) for j in range(k)]
            basis.append((e + [-x for x in e], 1))
            if i:
                e[0] = -1
                basis.append((e + e, -1))
        require(
            len(basis) == 2 * k
            and sum(t == 2 * k - 1 for v, t in basis) == 1 + (k == 1)
            and all(
                sum(v) - v[(i + k) % (2 * k)] == t * x for v, t in basis for i, x in enumerate(v)
            ),
            "spectrum of J-P",
        )
    return dict(
        C7_mass11_checked=boards,
        C7_price=11,
        C7_charged=max(scores),
        C5_savings=savings,
        reduced_HV=False,
        reduced_VH=True,
        clean_probability_millionths=round(10**6 * p),
    )


def audit_comb():
    """Test a continuous aligned comb, its integer variant and the plotted data."""
    from fractions import Fraction as Q
    from math import gcd, lcm

    def concordance(s, t):
        return Q(1, 2) + Q(gcd(s, t) ** 2, 2 * s * t)

    def compare(w, s, t):
        # For continuous positions, condition on the first fractional part
        # being smaller. Exchange symmetry removes the other half. Each
        # pair of integer cells now contributes one fixed comparison.
        agree = common = distinct = 0
        for i in range(w):
            for j in range(w):
                x, y = i % s - j % s, i % t - j % t
                agree += (x > 0) == (y > 0)
                distinct += x != 0
                common += x * y > 0
        if w % s == w % t == 0 and s > 1:
            integer = (2 * concordance(s, t) - Q(1, s) - Q(1, t)) / (2 - Q(2, s))
            require(Q(common, distinct) == integer, "integer comb with ties")
        return Q(agree, w * w)

    cases = {(lcm(s, t), s, t) for s in range(1, 16) for t in range(1, 16)}
    cases.update((w, s, t) for w, s in [(24, 6), (36, 12)] for t in range(1, w + 1) if not w % t)
    for w, s, t in sorted(cases):
        require(compare(w, s, t) == concordance(s, t), "continuous comb")
    require(compare(3, 3, 2) == Q(2, 3) != concordance(3, 2), "partial period")
    S = 10000
    W = 2048 * S
    R = 8 * W
    require(
        R == 163840000 == 2**18 * 5**4
        and Q(2**32, R) == Q(16384, 625)
        and Q(5 * R, 2**32) == Q(3125, 16384)
        and 2 ** (43 - 32) == 2048,
        "chunk sizes and zero-bit proxy",
    )
    trials = {2**i * 5**j for i in range(16) for j in range(5)}
    probs = {t: concordance(S, t) for t in sorted(trials)}
    require(len(probs) == 80 and all(W % t == 0 for t in trials), "wave divisors")
    require(
        [t for t in probs if probs[t] == 1] == [S]
        and max(v for t, v in probs.items() if t != S) == Q(3, 4)
        and [t for t in probs if probs[t] == Q(3, 4)] == [5000, 20000]
        and probs[2500] == probs[40000] == Q(5, 8)
        and probs[8000] == Q(21, 40)
        and probs[16000] == Q(41, 80)
        and probs[1000] == Q(11, 20)
        and probs[2000] == Q(3, 5)
        and min(probs.values()) == Q(1280001, 2560000)
        and [t for t in probs if probs[t] == min(probs.values())] == [32768],
        "full divisor sweep",
    )

    # For a block gap d, the survival triangle has area (1-d*theta/7)^2/2.
    # Evaluate both coefficients from moments, without fitting sampled values.
    gaps = {d: 2 * (8 - d) for d in range(1, 8)}
    require(8 + sum(gaps.values()) == 64, "block pairs")
    first, second = [sum(Q(n, 64) * Q(d, 7) ** k for d, n in gaps.items()) for k in (1, 2)]
    require((first, second / 2) == (Q(3, 8), Q(3, 28)), "skew coefficients")
    theta = Q(113, 500)
    skew = first * theta - second * theta**2 / 2
    red = Q(1, 2) - skew
    require(skew == Q(554943, 7000000) and 50 * red == Q(2945057, 140000), "ideal model means")
    # Integer steps, both step and finish comparisons strict.
    finite = Q(
        sum(
            n
            * sum(S - h for h in range(1, S) if 7 * h * theta.denominator < d * S * theta.numerator)
            for d, n in gaps.items()
        ),
        64 * S * S,
    )
    require(finite == Q(126759277, 1600000000) != skew, "integer skew")
    ratio = Q(4, 5) ** 19 * Q(76, 75) ** 381
    require(224051 < 100000 * ratio < 224052, "ideal independent pair likelihood")

    # Hanke v1 source, figures/pairs-scatter.tex (all red pairs, units 1/100000)
    # and figures/pairs-step.tex (all 51 pairs in steps, blue then red).
    red10 = [
        (91804, 89723),
        (80203, 78831),
        (97504, 95690),
        (28341, 25622),
        (95044, 94371),
        (51275, 50530),
        (53101, 51820),
        (31867, 29250),
        (84253, 79351),
        (4449, 557),
        (17774, 16611),
        (77857, 75960),
        (62120, 52984),
        (44820, 42874),
        (74106, 68291),
        (80678, 76286),
        (19324, 12985),
        (91011, 88663),
        (73954, 69323),
    ]
    steps = [
        (3694, 2328),
        (4074, 4826),
        (3802, 4400),
        (2956, 9378),
        (7469, 9753),
        (5999, 6408),
        (8507, 9040),
        (3759, 8213),
        (6887, 5237),
        (212, 6344),
        (5340, 9945),
        (1064, 6082),
        (3961, 3002),
        (8453, 9787),
        (6565, 9666),
        (2285, 3278),
        (2974, 7297),
        (1358, 3967),
        (2684, 3629),
        (1995, 4233),
        (7355, 9537),
        (4081, 5159),
        (5657, 5804),
        (6517, 8569),
        (6188, 9997),
        (5051, 6198),
        (2029, 6935),
        (9613, 7353),
        (1241, 5661),
        (3082, 5759),
        (382, 4755),
        (7722, 9930),
        (3073, 3189),
        (4978, 7330),
        (759, 9353),
        (4288, 9679),
        (388, 8021),
        (337, 9825),
        (889, 2222),
        (962, 4662),
        (803, 8976),
        (755, 2594),
        (2246, 6500),
        (1668, 2963),
        (8645, 9856),
        (4519, 5648),
        (5493, 9200),
        (4335, 7843),
        (1091, 4640),
        (3437, 5810),
        (6863, 9048),
    ]
    unit = 100000

    def tile(x, n):
        lo, hi = (x - 1) * n // unit, (x + 1) * n // unit
        require(lo == hi, "plot precision insufficient")
        return lo

    off = {n: sum(tile(x, n) != tile(y, n) for x, y in red10) for n in (*range(1, 11), 16)}
    require(
        off[16] == 6
        and [n for n in off if off[n] == 0 and R % n == 0] == [1, 2, 4, 8]
        and 11 * max(x - y - 2 for x, y in red10) > unit,
        "Figure 10 support and exclusion for all n >= 11",
    )
    require(
        len(red10) == len(steps[32:]) == 19
        and all(x < y for x, y in steps[32:])
        and sum(x < y for x, y in steps[:32]) == 28
        and [x - y for x, y in steps[:32] if x > y] == [1366, 1650, 959, 2260],
        "Figure 11 quadrants",
    )

    # A red point with step gap 116 limits the same theta from above.
    # Match within one final printed unit, without assuming common row order.
    def compatible(coordinate, residue):
        mod = unit * S
        r = (R * coordinate - unit * residue) % mod
        return min(r, mod - r) <= R

    require(
        all(
            compatible(x, u) and compatible(y, v)
            for (x, y), (u, v) in zip(red10, steps[32:], strict=True)
        ),
        "cross-figure consistency",
    )
    u, v = min(steps[32:], key=lambda p: p[1] - p[0])
    matches = [(x, y) for x, y in red10 if compatible(x, u) and compatible(y, v)]
    require(
        (u, v) == (3073, 3189)
        and matches == [(91804, 89723), (44820, 42874)]
        and all(tile(x, 64) - tile(y, 64) == 1 for x, y in matches),
        "red gap and block separation",
    )
    lower = Q(max(x - y for x, y in steps[:32]), S)
    upper = Q(7 * (v - u), S)
    require(
        lower == theta and upper == Q(203, 2500) < lower,
        "no constant linear block offset fits the points",
    )
    return {
        "aligned_integrals": len(cases),
        "divisors": len(probs),
        "minimum": [32768, str(probs[32768])],
        "blue_below_coefficients": [str(first), str(-second / 2)],
        "ideal_expected_51": [str(51 * p) for p in (Q(1, 2), skew, red, 0)],
        "ideal_red_400": str(50 * red),
        "integer_strict_inversion": str(finite),
        "red_off_grid": {str(n): off[n] for n in off},
        "incompatible_theta_bounds": [str(lower), str(upper)],
    }


def audit_hints():
    """Shi, Pan & Dokmanic, (2)-(5), (S6). N=7, k=1, beta=(7/4) ln 2."""
    from fractions import Fraction as Q
    from itertools import combinations, product
    from math import gcd

    # Paper order. A state or memory is the set of its negative sites.
    # In lexicographic + then - order, the first 2**(7-L) rows obey the
    # hint. Even rows have the correct answer at site 7.
    spins = list(product((1, -1), repeat=7))
    sites = [frozenset(i for i, s in enumerate(t, 1) if s < 0) for t in spins]
    sizes = [1 << (7 - length) for length in range(7)]
    teacher = frozenset()
    rivals = (frozenset((1, 5, 6, 7)), frozenset((2, 5, 6, 7)))
    # At Hamming distance d, (dot^2-1)/8 = 6-d(7-d)/2.
    factor = [1 << (6 - d * (7 - d) // 2) for d in range(8)]
    tables = {u: [factor[len(t ^ u)] for t in sites] for u in sites}

    def curve(w):
        return [Q(sum(w[:n:2]), sum(w[:n])) for n in sizes]

    def verify(patterns, field=0):
        # Reconstruct log weights directly from the 21 pair couplings.
        # field=1 sets h=2/7, giving one extra factor 2 per positive site.
        edges = [
            (i, j, sum(1 if (i + 1 in u) == (j + 1 in u) else -1 for u in patterns))
            for i, j in combinations(range(7), 2)
        ]
        weights, interaction = [], []
        for t, neg in zip(spins, sites, strict=True):
            pair = sum(c * t[i] * t[j] for i, j, c in edges)
            power, rem = divmod(3 * len(patterns) + pair, 4)
            require(rem == 0 and power >= 0, "invalid Hebbian energy")
            interaction.append(power)
            w = 1 << (power + field * t.count(1))
            by_distance = 1 << (field * (7 - len(neg)))
            for u in patterns:
                by_distance *= factor[len(neg ^ u)]
            require(w == by_distance, "pair energy and distance disagree")
            weights.append(w)
        require(
            gcd(*(v - interaction[0] for v in interaction)) == 1,
            "interaction energy spacing was not eight",
        )
        p = curve(weights)
        for length, n in enumerate(sizes[:-1]):
            # The restriction matches coefficient by coefficient for each
            # singleton S, hence for every S with positive conditioning mass.
            cells = [[0, 0], [0, 0]]
            for r, neg in enumerate(sites):
                eligible = all(i > length for i in neg)
                right = 7 not in neg
                hint = length + 1 not in neg
                require(
                    (r < n, r % 2 == 0, r < n // 2) == (eligible, right, eligible and hint),
                    "prefix restriction",
                )
                if eligible:
                    cells[right][hint] += weights[r]
            (a, b), (c, d) = cells
            z = a + b + c + d
            covariance = Q(a * d - b * c, z * z)
            require(
                min(a, b, c, d) > 0 and covariance == (p[length + 1] - p[length]) * Q(b + d, z),
                "hint covariance determinant",
            )
        return p

    matched = verify((teacher,) + rivals)
    mismatch = verify((frozenset((3, 4)),) + rivals)
    single = verify((teacher,))
    biased = verify((teacher,) + rivals, 1)
    require(
        matched == list(map(Q, "1/2 523/859 299/411 125/221 1/2 9/11 8/9".split())), "matched dip"
    )
    require(
        mismatch == list(map(Q, "1/2 2684/3341 2122/2217 9/38 8/145 3/8 2/3".split())),
        "mismatched dip",
    )
    require(
        single == list(map(Q, "1/2 141/197 113/141 95/113 82/95 36/41 8/9".split())),
        "aligned single memory",
    )
    require(biased[2:5] == [Q(2261, 2560), Q(729, 865), Q(37, 45)], "positive-field dip")
    for p in (matched, mismatch, biased):
        require(p[0] < p[1] < p[2] > p[3] > p[4] < p[5] < p[6], "dip signs")
    require(verify((frozenset((1,)),))[1] == Q(56, 197), "P=1 needs alignment")
    monotone = verify((teacher, frozenset((1, 2, 3, 4, 5, 7)), frozenset((1, 2, 3, 4, 6, 7))))
    require(all(x < y for x, y in pairwise(monotone)), "P=3 control")

    # Independent uniform rivals, sampled with replacement. A whole-pattern
    # sign reversal leaves its energy unchanged. Choose site 7 negative.
    reps = [tables[u] for u in sites if 7 in u]
    totals = [Q(0)] * 7
    any_drop = same_signs = 0
    for x, y in product(reps, repeat=2):
        p = curve([a * b * c for a, b, c in zip(tables[teacher], x, y, strict=True)])
        totals = [a + b for a, b in zip(totals, p, strict=True)]
        any_drop += any(a > b for a, b in pairwise(p))
        same_signs += p[0] < p[1] < p[2] > p[3] > p[4] < p[5] < p[6]
    require(
        (len(reps) ** 2, any_drop, same_signs) == (4096, 3367, 81)
        and all(a < b for a, b in pairwise(totals)),
        "disorder average",
    )
    return {
        "matched": list(map(str, matched)),
        "two_mismatches": list(map(str, mismatch)),
        "aligned_P1": list(map(str, single)),
        "matched_h=2/7": list(map(str, biased)),
        "uniform_rival_pairs": len(reps) ** 2,
        "any_drop": any_drop,
        "signs_++--++": same_signs,
        "mean_strictly_increasing": True,
    }


def audit_weyl():
    """Orbit evaluations and a rational upper bound on each invariant dimension."""
    from fractions import Fraction as Q
    from itertools import combinations_with_replacement
    from math import prod

    def dot(x, y):
        return sum(a * b for a, b in zip(x, y, strict=True))

    # Twice the simple roots, with the standard branching node numbered 4.
    h = (1, -1, -1, -1, -1, -1, -1, 1)
    simple = [h, (2, 2, 0, 0, 0, 0, 0, 0)]
    for j in range(1, 7):
        simple.append(tuple(2 * ((i == j) - (i == j - 1)) for i in range(8)))
    edges = {(0, 2), (1, 3)} | {(j, j + 1) for j in range(2, 7)}
    for j, v in enumerate(simple):
        for i in range(j + 1):
            require(
                dot(simple[i], v) == (8 if i == j else -4 * ((i, j) in edges)),
                "exceptional Cartan diagram",
            )

    # Orbit points are six times the actual vectors. Reflections generate
    # the entire orbit, with set membership eliminating all duplicates.
    def orbit(rank, seed, size):
        pending = [seed]
        seen = {seed}
        while pending:
            x = pending.pop()
            for a in simple[:rank]:
                num = dot(x, a)
                require(num % 4 == 0, "nonintegral reflection")
                y = tuple(u - (num // 4) * v for u, v in zip(x, a, strict=True))
                if y not in seen:
                    pending.append(y)
                    seen.add(y)
                    require(len(seen) <= size, "oversized orbit")
        require(len(seen) == size, "incomplete orbit")
        return seen

    def dimension_bound(rank, degree):
        # In the root span write v=(x_1,...,x_m,t,...,t,-t), m=rank-1.
        # Simple generators other than h act as D_m. Its invariants are
        # polynomials in t, elementary symmetric functions of x_i^2,
        # and prod(x_i), the latter of exponent at most one by reduction.
        m = rank - 1
        basis = []
        for parity in range(2):
            left = degree - m * parity
            for b in range(left // 2 + 1):
                for indices in combinations_with_replacement(range(1, min(m, left // 2) + 1), b):
                    a = left - 2 * sum(indices)
                    if a >= 0:
                        basis.append((a, parity, indices))

        def evaluate(v):
            e = [1] + [0] * (degree // 2)
            for x in v[:m]:
                for j in range(len(e) - 1, 0, -1):
                    e[j] += x * x * e[j - 1]
            p = prod(v[:m])
            return [(-v[-1]) ** a * p**s * prod(e[j] for j in indices) for a, s, indices in basis]

        # Any globally invariant polynomial satisfies every row. Independent
        # rows over Q bound its dimension from above, regardless of sampling.
        pivots = {}
        for xs in combinations_with_replacement(range(4), m):
            for t in range(3):
                v = xs + (t,) * (7 - m) + (-t,)
                hv = dot(h, v)
                image = tuple(4 * u - hv * w for u, w in zip(v, h, strict=True))
                row = [
                    Q(i - 4**degree * j) for i, j in zip(evaluate(image), evaluate(v), strict=True)
                ]
                for k in range(len(row)):
                    c = row[k]
                    if c == 0:
                        continue
                    if k not in pivots:
                        pivots[k] = [u / c for u in row]
                        break
                    row = [u - c * w for u, w in zip(row, pivots[k], strict=True)]
        return len(basis) - len(pivots)

    result = {}
    for rank, count, target in [
        (6, 72, [0, 1, 0, 1, 1, 2]),
        (7, 126, [0, 1, 0, 1, 0, 2]),
        (8, 240, [0, 1, 0, 1, 0, 1, 0, 2]),
    ]:
        roots = orbit(rank, tuple(3 * c for c in h), count)
        require({dot(r, r) for r in roots} == {72}, "root length")
        if rank == 8:
            summands = roots
        else:
            seed = (0, 0, 0, 0, 0, -4, -4, 4) if rank == 6 else (0, 0, 0, 0, 0, 6, -3, 3)
            require(
                [dot(seed, a) for a in simple[:rank]]
                == ([12, 0, 0, 0, 0, 0] if rank == 6 else [0, 0, 0, 0, 0, 0, 12]),
                "fundamental weight",
            )
            summands = orbit(rank, seed, 27 if rank == 6 else 56)
            require({dot(x, x) for x in summands} == {48 if rank == 6 else 54}, "weight length")
            require(
                {dot(x, r) for x in summands for r in roots} == {-36, 0, 36}, "minuscule criterion"
            )

        def ratios(x, summands=summands, rank=rank):
            entries = [dot(x, w) for w in summands]
            return tuple(
                Q(sum(y ** (2 * k) for y in entries), (36 * dot(x, x)) ** k)
                for k in range(1, 5 if rank == 8 else 4)
            )

        rr = {ratios(x) for x in roots}
        root_data = {6: (6, 3, Q(3, 2)), 7: (12, 6, 3), 8: (60, 36, 30, 39)}
        require(rr == {root_data[rank]}, "root moments")
        record = {"roots": count, "root_ratios": list(map(str, next(iter(rr))))}
        if rank < 8:
            mm = {ratios(x) for x in summands}
            weight_data = (6, 3, Q(11, 4)) if rank == 6 else (12, 6, 7)
            require(mm == {weight_data}, "minuscule moments")
            a, b = (11, 4) if rank == 6 else (7, 1)

            def sextic(x, a=a, b=b, summands=summands):
                return Q(a * dot(x, x) ** 3, 36**3) - Q(
                    b * sum(dot(x, w) ** 6 for w in summands), 36**6
                )

            require({sextic(x) for x in summands} == {0}, "sextic on weights")
            on_roots = {sextic(x) for x in roots}
            require(on_roots == {40 if rank == 6 else 32}, "sextic on roots")
            record.update(
                weights=len(summands),
                min_ratios=list(map(str, next(iter(mm)))),
                sextic_on_min_and_roots=[0, int(next(iter(on_roots)))],
            )
            if rank == 6:
                fifth = Q(sum(dot(seed, w) ** 5 for w in summands), 36**5)
                require(fifth == Q(80, 27), "E6 also has an odd degree-five invariant")
                record["S5_at_weight"] = str(fifth)
        else:
            samples = [
                tuple(range(1, 9)),
                (3, -1, 2, 0, 5, -2, 1, 4),
                tuple(2**i for i in range(8)),
            ]
            require(
                any(dot(samples[0], r) == 0 for r in roots)
                and all(dot(samples[-1], r) != 0 for r in roots),
                "regularity test",
            )
            extra = [ratios(x) for x in samples]
            require(
                all(u[:3] == (60, 36, 30) for u in extra)
                and extra[0][3] == Q(5110417, 167042)
                and extra[1][3] == Q(1481, 50)
                and len({u[3] for u in extra} | {39}) == 4,
                "octic separation",
            )
            record["extra_octic_ratios"] = [str(u[3]) for u in extra]
        # Matching lower bounds: powers of q, S5 for E6, and S6 or S8
        # independent of the radial power by the distinct ratios above.
        dims = [dimension_bound(rank, d) for d in range(1, len(target) + 1)]
        require(dims == target, "invariant dimension certificate")
        record["dimensions_from_degree_one"] = dims
        result["E" + str(rank)] = record
    pairs = [(n, d) for n in range(6, 10) for d in (6, 7, 8) if n - 1 <= d]
    limits = [max(n for n in range(2, 10) if 2 * (n - 1) <= d) for d in (6, 8)]
    require(len(pairs) == 9 and limits == [4, 5], "conditional dimension bounds")
    result.update(real_cases=pairs, isotropic_n_limits=limits)
    return result


def main():
    result = {
        "paper_B": audit_graph(),
        "auxiliary": small_obstructions(),
        "comb": audit_comb(),
        "hints": audit_hints(),
        "weyl": audit_weyl(),
    }
    print(json.dumps(result, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
