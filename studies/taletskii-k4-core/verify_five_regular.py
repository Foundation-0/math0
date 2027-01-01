"""Exact finite certificate for the connected 5-regular case. Python 3.10+."""

from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import comb


# Quadratic coefficients in q = 4*x - r on quarter r, scaled by SCALE.
# State order is absent free, absent blocked, isolated, paired inside, paired outside.
SCALE = 1_000_000
BOUND = ((315755, -167399, 60415), (205325, -65399, 16452), (155951, -35391, 8830), (129131, -20529, 2339))
FLOW = {
    (0, 0, 1): ((-894410, -1000000, -1000000), (-966023, -1000000, -959885), (-1000000, -941005, -1000000), (-970832, -1000000, -990064)),
    (0, 0, 2): ((-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000)),
    (0, 0, 4): ((144345, 151320, -42599), (163964, 121481, -61191), (193577, -310311, 119005), (2117, -22144, -29188)),
    (0, 1, 2): ((-1000000, -921984, -956183), (-1000000, -909748, -1000000), (-993732, -1000000, -976483), (-1000000, -996537, -1000000)),
    (0, 1, 4): ((-655211, 1000000, -698419), (-220934, 70392, -294), (-145514, 90758, -21181), (-75944, 37237, -9193)),
    (1, 0, 1): ((80925, -600392, 347837), (-238242, -147244, 197293), (-199539, 192624, 19412), (75281, -714267, 656946)),
    (1, 0, 2): ((-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000)),
    (1, 0, 3): ((-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000)),
    (1, 0, 4): ((-436014, -261349, 979872), (-38990, 261604, -109056), (56223, -16006, -63119), (6788, -264115, 282584)),
    (1, 1, 2): ((56259, -1000000, 854977), (-305341, -67864, 173001), (-226001, 211407, 2351), (102252, -1000000, 948826)),
    (1, 1, 3): ((-1000000, -995867, 1000000), (-1000000, 459204, 163615), (-424103, 553454, -160255), (-2053, -600230, 557580)),
    (1, 1, 4): ((-221121, 44876, -131949), (-234740, 56002, 303), (-163857, 73671, -2767), (-97123, 94663, -62779)),
    (2, 0, 1): ((96618, -511703, 287664), (-6131, -7, 3834), (27247, -30838, 28185), (552, -66928, 71373)),
    (2, 0, 2): ((-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000)),
    (2, 0, 3): ((-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000)),
    (2, 0, 4): ((377630, -1000000, 554074), (58566, 75950, -209126), (-38688, 31127, -39541), (-75786, 65110, -106285)),
    (2, 1, 2): ((184265, -880482, 587226), (-21537, 53103, -72657), (19878, -25795, 28348), (-44783, -127154, 221302)),
    (2, 1, 3): ((-1000000, -450809, 674153), (-148051, 152394, -68839), (-9137, -53366, 46070), (-33950, -61134, 21266)),
    (2, 1, 4): ((-691058, 634475, -228245), (-358550, 116818, 52587), (-200137, 83165, 10591), (-106149, 33128, 13579)),
    (3, 0, 1): ((83161, -401587, 247092), (-27711, -29503, 53684), (-17474, 4907, 15246), (-4494, -19906, 38567)),
    (3, 0, 2): ((-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000)),
    (3, 0, 3): ((-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000)),
    (3, 0, 4): ((76416, 1000000, -940223), (-3249, -61566, -43472), (-113385, 15392, 6973), (-92699, 203755, -220924)),
    (3, 1, 2): ((194962, -321900, 149014), (78793, -75480, 67296), (43365, -21052, 45592), (64777, -44193, 37951)),
    (3, 1, 3): ((-1000000, -257606, 756599), (-374997, 227739, 15546), (-163354, 87384, -12380), (-104389, 31512, 28596)),
    (3, 1, 4): ((-1000000, -299885, 1000000), (-258775, 150385, -48279), (-134896, 73531, -51993), (-97639, 49744, -12544)),
    (4, 0, 2): ((-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000)),
    (4, 0, 3): ((-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000), (-1000000, -1000000, -1000000)),
}

ROOT = 5
NEIGHBORS = 31  # bits 0 through 4
PAIRS = tuple(combinations(range(5), 2))


def neighborhoods():
    """All five-vertex graphs except K5, up to permutation."""
    seen = set()
    for mask in range(2**10 - 1):
        edges = [(a, b) for i, (a, b) in enumerate(PAIRS) if mask >> i & 1]
        if frozenset(edges) in seen:
            continue
        for perm in permutations(range(5)):
            seen.add(frozenset(tuple(sorted((perm[a], perm[b]))) for a, b in edges))
        yield edges
    if len(seen) != 1023:
        raise ValueError("Missing neighborhood")


def patches(edges):
    """At K5 minus an edge, also expose the remaining neighbors of its endpoints."""
    base = edges + [(ROOT, i) for i in range(5)]
    graphs = [(6, base)]
    if len(edges) == 9:
        (a, b), = set(PAIRS).difference(edges)
        distinct = base + [(a, 6), (b, 7)]
        graphs = [
            (7, base + [(a, 6), (b, 6)]),
            (8, distinct),
            (8, distinct + [(6, 7)]),
        ]
    for size, full_edges in graphs:
        adj = [0] * size
        for a, b in full_edges:
            adj[a] |= 1 << b
            adj[b] |= 1 << a
        yield adj


def partitions(mask):
    """Partition possible crossing vertices by the identity of their outside mate."""
    if not mask:
        yield ()
        return
    bit = mask & -mask
    for parts in partitions(mask ^ bit):
        yield (bit,) + parts
        for i, group in enumerate(parts):
            yield parts[:i] + (group | bit,) + parts[i + 1:]


def boundaries(adj):
    boundary = [i for i, a in enumerate(adj) if a.bit_count() < 5]
    for colors in product(range(3), repeat=len(boundary)):
        # Free (zero), blocked (one), or can pair with an outside singleton (two).
        blocked = sum(1 << i for i, c in zip(boundary, colors) if c == 1)
        can_pair = sum(1 << i for i, c in zip(boundary, colors) if c == 2)
        for groups in partitions(can_pair):
            yield blocked, can_pair, groups


def induced_sets(adj):
    for chosen in range(1 << len(adj)):
        paired = 0
        for v, a in enumerate(adj):
            if chosen >> v & 1:
                degree = (a & chosen).bit_count()
                if degree > 1:
                    break
                if degree:
                    paired |= 1 << v
        else:
            yield chosen, paired


def state(vertex, other, adj, chosen, paired, exterior):
    # Occupied neighbors outside the closed neighborhood of the other endpoint.
    exclusive = bool((adj[vertex] & chosen & ~adj[other] & ~(1 << other))
                     or (exterior >> vertex & 1))
    if not chosen >> vertex & 1:
        return int(exclusive)
    if not paired >> vertex & 1:
        return 2
    return 4 if exclusive else 3


def terms(adj, sets, blocked, can_pair, groups):
    exterior = blocked | can_pair
    for chosen, internal in sets:
        if chosen & blocked or internal & can_pair:
            continue
        if any((chosen & group).bit_count() > 1 for group in groups):
            continue
        crossing = chosen & can_pair
        power = internal.bit_count() // 2 + crossing.bit_count()
        paired = internal | crossing
        entries = []
        for i in range(5):
            c = (adj[i] & NEIGHBORS).bit_count()
            a = state(ROOT, i, adj, chosen, paired, exterior)
            b = state(i, ROOT, adj, chosen, paired, exterior)
            if a != b:
                entries.append((c, a, b))
        yield power, bool(paired >> ROOT & 1), tuple(sorted(entries))


def transform(poly, k):
    """Coefficients of 8^7(1+t)^7 poly((k+(k+1)t)/(8(1+t)))."""
    result = [0] * 8
    for i, coefficient in enumerate(poly):
        for j in range(i + 1):
            val = coefficient * 8**(7 - i) * comb(i, j) * k**(i-j) * (k+1)**j
            for l in range(8 - i):
                result[j+l] += val * comb(7-i, l)
    return result


@cache
def contribution(power, root_paired, entries):
    if power > 5 or (root_paired and not power):
        raise ValueError("Unexpected exponent")
    result = []
    for r, (a, b, c) in enumerate(BOUND):
        for count, src, dst in entries:
            sign = 1 if src < dst else -1
            u, v, w = FLOW[count, min(src, dst), max(src, dst)][r]
            a, b, c = a + sign*u, b + sign*v, c + sign*w
        # x^power times a + b*(4x-r) + c*(4x-r)^2.
        poly = [0] * power + [a - r*b + r*r*c, 4*b - 8*r*c, 16*c]
        if root_paired:
            poly[power-1] -= SCALE // 2
        for k in (2*r, 2*r+1):
            result.extend(transform(poly, k))
    return tuple(result)


def verify():
    if SCALE % 2 or len(BOUND) != 4:
        raise ValueError("Unexpected scale or number of quarters")
    integral = sum(Fraction(6*a + 3*b + 2*c, 24*SCALE) for a, b, c in BOUND)
    lower = sum(Fraction(1, 2*i+1) * Fraction(1, 3)**(2*i+1) for i in range(3)) / 2
    if integral >= lower:
        raise ValueError("Integrated bound too large")
    shapes = cases = completions = 0
    for edges in neighborhoods():
        for adj in patches(edges):
            shapes += 1
            sets = list(induced_sets(adj))
            for boundary in boundaries(adj):
                cases += 1
                vectors = [contribution(*t) for t in terms(adj, sets, *boundary)]
                completions += len(vectors)
                if not vectors or min(map(sum, zip(*vectors, strict=True))) < 0:
                    raise ValueError(f"Local inequality failed at {adj}, {boundary}")
    print(f"{shapes} patches, {cases} boundary cases, {completions} completions")
    print(f"Integrated bound {integral} < {lower} < log(2)/4")


if __name__ == "__main__":
    verify()
