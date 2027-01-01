"""Exact interpolation certificate for degree-five vertices with arbitrary leaves."""

from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import comb


SCALE = 1_000_000
BOUND = ((311785, -154183, 52413), (206402, -68973, 18445), (155537, -34769, 8741), (129037, -20250, 2029))
LEAF = ((15774, 124322, -34400), (117047, 79389, -21135), (174784, 33717, -2618), (208477, 25941, 20335))
FLOW = {
    (0, 0, 1): ((-1870588, -1658667, -1100261), (-2000000, -2000000, -1754572), (-912452, -527837, -1568569), (-2000000, -2000000, -2000000)),
    (0, 0, 2): ((-1905455, -2000000, -1969504), (-1985909, -2000000, -1930138), (-2000000, -1914808, -2000000), (-1971237, -1990108, -2000000)),
    (0, 0, 3): ((-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000)),
    (0, 0, 5): ((-2000000, -2000000, -1242163), (2000000, -2000000, 542783), (-2000000, -2000000, 42923), (2000000, 2000000, 23488)),
    (0, 1, 2): ((8717, -440915, -489878), (-442084, -961434, -502025), (-921874, -1522881, -483819), (-1442623, -2000000, -484700)),
    (0, 1, 3): ((-2000000, -2000000, -2000000), (-1601659, -1971234, -2000000), (-2000000, -2000000, -2000000), (-531533, 49167, -1481783)),
    (0, 1, 5): ((-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000)),
    (0, 2, 3): ((-2000000, -1909346, -2000000), (-2000000, -1916053, -2000000), (-1976811, -2000000, -1969756), (-2000000, -2000000, -1996936)),
    (0, 2, 5): ((-2000000, -2000000, 131031), (-2000000, -2000000, 46113), (-2000000, -2000000, 21852), (-2000000, -1980313, 5074)),
    (1, 0, 1): ((27001, -252324, -172943), (-491397, 127377, 234366), (-190289, 153338, -106864), (-167851, 665868, -462508)),
    (1, 0, 2): ((27299, -219763, 339139), (-158508, 242261, 30334), (2992, -114505, 35648), (-86011, 97683, -16294)),
    (1, 0, 3): ((-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000)),
    (1, 0, 4): ((-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000)),
    (1, 0, 5): ((-2000000, -2000000, -1320853), (-2000000, -2000000, -1660676), (-2000000, -2000000, -239448), (-2000000, -2000000, -1094213)),
    (1, 1, 2): ((2600, -473575, 489741), (-72018, -59177, 76842), (-55764, 61185, -9812), (-10351, -20319, 22538)),
    (1, 1, 3): ((-75411, -379831, -1323313), (-1067779, -596742, -1290076), (-1225996, -1362286, -731612), (-1699011, -1275016, -2000000)),
    (1, 1, 4): ((-2000000, 2000000, -1734994), (-1840417, 2000000, -456151), (-421884, 526006, -339142), (-234936, 967310, -800163)),
    (1, 1, 5): ((-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000)),
    (1, 2, 3): ((-67246, -131260, 311620), (-169190, 302955, 3854), (25909, -226916, 111810), (-99464, 71475, 62707)),
    (1, 2, 4): ((-1485611, 2000000, 57573), (-1089535, 1813335, -665700), (-119671, 11044, -65782), (-178138, 183561, -118819)),
    (1, 2, 5): ((-2000000, 1660328, 177666), (-449668, 39751, 147194), (-277799, 238804, -48946), (-101458, 40747, -7409)),
    (2, 0, 1): ((25615, -358923, 232015), (-76158, 487549, -324762), (90723, -146366, 30625), (-12375, -41970, 58973)),
    (2, 0, 2): ((22888, -85649, -12282), (53939, 6003, -91483), (-27433, -5843, -31155), (-58761, -5540, 16598)),
    (2, 0, 3): ((-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000)),
    (2, 0, 4): ((-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000)),
    (2, 0, 5): ((-2000000, -2000000, -1102498), (-2000000, -2000000, -918318), (-2000000, -2000000, 55078), (-2000000, -1911875, 52584)),
    (2, 1, 2): ((-5455, -273520, 268277), (-71188, 15545, 31573), (-16410, -34040, 63528), (-1270, -49882, 54671)),
    (2, 1, 3): ((-52567, -489087, -834245), (-595301, -271127, -1513853), (-930080, -1652605, -427252), (-1536311, -2000000, -300797)),
    (2, 1, 4): ((-2000000, 2000000, -644743), (-415050, 1775680, -1196800), (172106, -356214, 113265), (-29477, -30209, 34220)),
    (2, 1, 5): ((-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000)),
    (2, 2, 3): ((-71658, 723, -37443), (43257, 64702, -115240), (-4244, -20164, -31718), (-44690, 76227, -129472)),
    (2, 2, 4): ((-760288, 789711, -525482), (175073, -401887, 40424), (-176500, 53506, -65018), (-187761, -25275, 129194)),
    (2, 2, 5): ((-1132455, 140546, 577709), (-687245, 648660, -221117), (-237407, 81382, 67760), (-103222, -2400, 32917)),
    (3, 0, 1): ((57345, -525589, 430827), (-10249, -73159, 71240), (-20116, 16292, 36585), (1903, -886, -19043)),
    (3, 0, 2): ((22461, -294311, 182049), (-74230, -22126, 58027), (-52718, 24922, -7023), (-39880, -16821, 57872)),
    (3, 0, 3): ((-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000)),
    (3, 0, 4): ((-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000)),
    (3, 0, 5): ((-2000000, -2000000, -379333), (-2000000, -2000000, -172474), (-2000000, -2000000, 363974), (-2000000, -1859038, -241660)),
    (3, 1, 2): ((-74406, 14662, 79303), (-27591, 5037, 8918), (-9758, 33903, 7950), (23377, 5793, -20204)),
    (3, 1, 3): ((126437, -963806, -232187), (-444262, -1119315, -445554), (-954906, -1476677, -253703), (-1476662, -2000000, -564310)),
    (3, 1, 4): ((-2000000, 1418750, 225403), (-212413, -117131, 203477), (-145814, 128118, 52469), (-35748, 12927, -45705)),
    (3, 1, 5): ((-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000)),
    (3, 2, 3): ((17568, -292992, 190809), (-64015, -1424, 53441), (-26722, 26057, 2135), (-8041, -65751, 59546)),
    (3, 2, 4): ((-1198671, 118298, 529661), (-523974, 401640, -81318), (-237460, 124666, -50708), (-171546, 6572, 128297)),
    (3, 2, 5): ((-300822, 641022, -259560), (-226404, -546902, 624011), (-204550, 291499, -119280), (-23146, 109102, -136914)),
    (4, 0, 3): ((-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000)),
    (4, 0, 4): ((-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000), (-2000000, -2000000, -2000000)),
}

def neighborhoods(d):
    """All neighbor graphs up to permutation, except K5."""
    pairs = tuple(combinations(range(d), 2))
    seen = set()
    for mask in range((1 << len(pairs)) - (d == 5)):
        edges = frozenset(pair for i, pair in enumerate(pairs) if mask >> i & 1)
        if edges in seen:
            continue
        sym = []
        for perm in permutations(range(d)):
            image = frozenset(tuple(sorted((perm[u], perm[v]))) for u, v in edges)
            seen.add(image)
            if image == edges:
                sym.append(perm)
        yield edges, sym
    if len(seen) != (1 << len(pairs)) - (d == 5):
        raise ValueError("incomplete coverage")


def patches(d, edges, sym):
    base = list(edges) + [(u, d) for u in range(d)]
    if d == 5 and len(edges) == 9:
        (a, b), = set(combinations(range(5), 2)) - edges
        two = [(a, 6), (b, 7)]
        # Remaining slots at a,b. Either a leaf or a vertex in the core.
        cases = [
            (6, [], (a, b)),
            (7, [(a, 6)], (b,)),
            (7, [(a, 6), (b, 6)], ()),
            (8, two, ()),
            (8, two + [(6, 7)], ()),
        ]
        sym = None
    else:
        # Repeated indices give one independent trial per missing edge.
        cases = [(d+1, [], (d,)*(5-d))]
    for size, extra, trials in cases:
        adj = [0]*size
        for u, v in base + extra:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        yield adj, trials, sym


def boundaries(d, adj, sym):
    if sym:
        vertices = list(range(d))
    else:
        vertices = list(range(6, len(adj)))
    choices = [range(1 if adj[i].bit_count() == 5 else 3) for i in vertices]
    seen = set()
    for colors in product(*choices):
        if colors in seen:
            continue
        if sym:
            seen.update(tuple(colors[i] for i in perm) for perm in sym)
        blocked = sum(1 << i for i, c in zip(vertices, colors) if c == 1)
        eligible = sum(1 << i for i, c in zip(vertices, colors) if c == 2)
        for groups in partitions(eligible):
            yield blocked, eligible, groups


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


def state(i, j, adj, chosen, paired, blocked, eligible, used):
    """Exclusive occupied neighbors, including eligible exterior singletons."""
    exclusive = adj[i] & chosen & ~adj[j] & ~(1 << j)
    if chosen >> i & 1:
        if not paired >> i & 1:
            return 3
        return 5 if exclusive or (eligible >> i & 1) else 4
    if (blocked | used) >> i & 1 or exclusive & paired:
        return 2
    return min(2, exclusive.bit_count() + ((eligible >> i) & 1))


def terms(d, adj, trials, sets, blocked, eligible, groups):
    for flags in range(1 << len(trials)):
        unavailable = blocked
        for k, v in enumerate(trials):
            if flags >> k & 1:
                unavailable |= 1 << v
        for chosen, internal in sets:
            if chosen & unavailable or internal & eligible:
                continue
            if any((chosen & g).bit_count() > 1 for g in groups):
                continue
            used = sum(g for g in groups if chosen & g)
            crossing = chosen & eligible
            power = internal.bit_count() // 2 + crossing.bit_count()
            paired = internal | crossing
            entries = []
            for i in range(d):
                c = (adj[i] & adj[d]).bit_count()
                a = state(d, i, adj, chosen, paired, unavailable, eligible, used)
                b = state(i, d, adj, chosen, paired, unavailable, eligible, used)
                if a != b:
                    entries.append((c, a, b))
            yield (5-d, len(trials), flags.bit_count(), power, (chosen >> d) & 1,
                   (paired >> d) & 1, tuple(sorted(entries)))


def linear(poly, sign):
    """Multiply by 1 + sign * x."""
    return [a + sign*b for a, b in zip(poly+[0], [0]+poly)]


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
def contribution(ell, trials, failures, power, occupied, paired, entries):
    if power + trials > 5 or (paired and not power):
        raise ValueError("unexpected exponent")
    result = []
    for r, row in enumerate(BOUND):
        a, b, c = (u + ell*v for u, v in zip(row, LEAF[r], strict=True))
        for count, src, dst in entries:
            sign = 1 if src < dst else -1
            u, v, w = FLOW[count, min(src, dst), max(src, dst)][r]
            a, b, c = a + sign*u, b + sign*v, c + sign*w
        poly = [0] * power + [a-r*b+r*r*c, 4*b-8*r*c, 16*c]
        if paired:
            poly[power-1] -= SCALE // 2
        successes = trials - failures
        if occupied and ell:
            if successes < ell:
                raise ValueError("occupied but flagged")
            poly = linear(poly, 1)
            poly[power] -= ell*SCALE
            successes -= 1
        for _ in range(successes):
            poly = linear(poly, 1)
        for _ in range(failures):
            poly = linear(poly, -1)
        for k in (2*r, 2*r+1):
            result.extend(transform(poly, k))
    return tuple(result)


def verify():
    if SCALE % 2 or len(BOUND) != 4 or len(LEAF) != 4:
        raise ValueError("scale or number of quarters")
    lower = sum(Fraction(1, 2*i+1) * Fraction(1, 3)**(2*i+1) for i in range(3)) / 2
    for name, table in [("Vertex", BOUND), ("Leaf", LEAF)]:
        integral = sum(Fraction(6*a+3*b+2*c, 24*SCALE) for a, b, c in table)
        print(f"{name} integral {integral}, lower bound on log(2)/4 is {lower}")
        if integral >= lower:
            raise ValueError("integral")
    shapes = cases = completions = 0
    for d in range(6):
        for edges, sym in neighborhoods(d):
            for adj, trials, group in patches(d, edges, sym):
                shapes += 1
                sets = list(induced_sets(adj))
                for boundary in boundaries(d, adj, group):
                    cases += 1
                    vectors = [contribution(*term)
                               for term in terms(d, adj, trials, sets, *boundary)]
                    completions += len(vectors)
                    if not vectors or min(map(sum, zip(*vectors, strict=True))) < 0:
                        raise ValueError(f"Local inequality failed at {adj}, {boundary}")
    print(f"{shapes} patches, {cases} boundary cases, {completions} completions")


if __name__ == "__main__":
    verify()
