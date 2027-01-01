"""Independent exact checks. Run with Python 3.10+ from any directory."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent


class Mismatch(ValueError):
    """A failed invariant, including the name of the check that failed."""


def demand(ok, label):
    if not ok:
        raise Mismatch(label)


def reject(label, operation):
    try:
        operation()
    except Mismatch as error:
        demand(error.args == (label,), f"mutation failed for wrong reason: {error}")
        return
    raise Mismatch(f"undetected mutation: {label}")


def subsets(points, size):
    return tuple(map(frozenset, combinations(sorted(points), size)))


def bit_indices(bits):
    while bits:
        lowest = bits & -bits
        yield lowest.bit_length() - 1
        bits ^= lowest


def boundary_cases():
    # The volume inequality is strict even at this forbidden pair boundary.
    half = F(1, 2)
    demand(2 * half**3 == F(1, 4) < 1 and not 2 * half < 1, "packing boundary")
    # C3 is K3. Inspect both colors on each triple for every graph on up
    # to six vertices, including order zero since the threshold is an infimum.
    avoiding = []
    for n in range(7):
        bits = {edge: 1 << i for i, edge in enumerate(combinations(range(n), 2))}
        tests = [sum(bits[e] for e in combinations(t, 2))
                 for t in combinations(range(n), 3)]
        avoiding.append(sum(all(0 < graph & mask < mask for mask in tests)
                            for graph in range(1 << len(bits))))
    demand(avoiding == [1, 1, 2, 6, 18, 12, 0], "three by three Ramsey boundary")
    demand(avoiding.index(0) != (3 - 1)**2 + 1, "exception is necessary")


def six_check(vertices, system):
    demand(len(system) == 10 and all(t < vertices and len(t) == 3 for t in system),
           "six-label shape")
    demand(all(vertices - t not in system for t in system), "complementary triples")
    counts = Counter(e for t in system for e in subsets(t, 2))
    demand(all(counts[p] == 2 for p in subsets(vertices, 2)), "pair multiplicity")


def six_systems():
    # At label 0 the selected triples give a graph of degree 2 on five vertices.
    # Its five edges force all ten remaining decisions by complementation.
    v = frozenset(range(6))
    edges = subsets(v - {0}, 2)
    systems = []
    for link in combinations(edges, 5):
        if any(sum(i in e for e in link) != 2 for i in v - {0}):
            continue
        law = frozenset(e | {0} if e in link else v - e - {0} for e in edges)
        six_check(v, law)
        systems.append(law)
    demand(len(set(systems)) == len(systems) == 12, "labeled systems")
    # The formal hypothesis only assumes lower pair counts. Each selected
    # triple contributes three, and no opposite pair contributes two triples.
    # Encode the 15 pair counts as base-eight digits (each count is at most 4).
    shifts = {p: 3*i for i, p in enumerate(subsets(v, 2))}
    def mask(t):
        return sum(1 << shifts[p] for p in subsets(t, 2))

    options = [(0, mask(e | {0}), mask(v - e - {0})) for e in edges]
    feasible = Counter()
    for choices in product(*options):
        counts = sum(choices)
        if all(((counts >> offset) & 7) >= 2 for offset in shifts.values()):
            feasible[counts] += 1
    demand(feasible == {sum(2 << j for j in shifts.values()): 12},
           "lower pair counts")
    for missing in v:
        restrictions = {frozenset(t for t in law if missing not in t) for law in systems}
        demand(len(restrictions) == 12, "five-label uniqueness")
    for law in systems:
        for block in subsets(v, 4):
            demand(sum(t <= block for t in law) == 2, "four-label counts")
        for p in subsets(v, 2):
            a, b = sorted(p)
            for r in subsets(v - p, 3):
                demand(any(((e | {a}) in law) != ((e | {b}) in law)
                           for e in subsets(r, 2)), "indistinguishable links")
    first = systems[0]
    t = min(first, key=sorted)
    other = min(first - {t}, key=sorted)
    reject("pair multiplicity", lambda: six_check(v, (first - {t}) | {v - t}))
    reject("complementary triples", lambda: six_check(v, (first - {other}) | {v - t}))
    return systems


def incidence_search(systems):
    """Refute ten-label systems by branch and bound on incidence rows.

    Row = one tetrahedron and a choice on the six other vertices.
    A selected row demands 14 triangles and bans 10. Each demanded
    triangle must be a face of two selected, distinct tetrahedra.
    """
    labels = frozenset(range(10))
    triples = subsets(labels, 3)
    index = {t: i for i, t in enumerate(triples)}
    owners = [0] * len(triples)
    needs = [0] * len(triples)
    bans = [0] * len(triples)
    rows = []

    def encode(triangles):
        return sum(1 << index[t] for t in triangles)

    for tetra in subsets(labels, 4):
        rest = sorted(labels - tetra)
        faces = encode(subsets(tetra, 3))
        domain = encode(subsets(rest, 3))
        for pattern in systems:
            inside = encode(frozenset(rest[j] for j in t) for t in pattern)
            need, ban = inside | faces, domain ^ inside
            token = 1 << len(rows)
            rows.append((need, ban, faces))
            for i in bit_indices(need):
                needs[i] |= token
            for i in bit_indices(ban):
                bans[i] |= token
            for i in bit_indices(faces):
                owners[i] |= token
    demand(len(rows) == 2520 and all(mask.bit_count() == 84 for mask in owners),
           "incidence dimensions")
    conflicts = []
    for k, (need, ban, faces) in enumerate(rows):
        exclusion = 1 << k
        for i in bit_indices(need):
            exclusion |= bans[i]
        for i in bit_indices(ban):
            exclusion |= needs[i]
        # Different patterns on a fixed tetrahedron contradict each other.
        group = (1 << 12) - 1
        demand((exclusion >> (12 * (k // 12))) & group == group, "duplicate tetrahedron")
        conflicts.append(exclusion)

    def visit(row, available, wanted, once, twice):
        need, _, sides = rows[row]
        available &= ~conflicts[row]
        twice |= sides & once
        once |= sides
        wanted |= need
        missing = wanted & ~twice
        if not missing:
            return True
        size = len(rows) + 1
        for i in bit_indices(missing):
            choices = owners[i] & available
            count = choices.bit_count()
            if count < (1 if once & (1 << i) else 2):
                return False
            if count < size:
                size, best = count, choices
        # Partition completions by the first surviving owner of the chosen triple.
        for candidate in bit_indices(best):
            available &= ~(1 << candidate)
            if visit(candidate, available, wanted, once, twice):
                return True
        return False

    all_rows = (1 << len(rows)) - 1
    for k in range(12):
        # Relax all obligations except a single face of the first row.
        # A compatible adjacent facet must still be found by genuine search.
        face = rows[k][2] & -rows[k][2]
        other = ((1 << len(triples)) - 1) ^ face
        demand(visit(k, all_rows, 0, 0, other), "relaxed incidence")
        demand(not visit(k, (1 << 12) - 1, 0, 0, other), "missing second facet")
        demand(not visit(k, all_rows, 0, 0, 0), "ten-label obstruction")
    return len(rows)


def partners(patterns):
    # Count ordered assignments by multiplicity vector. Check that at least one
    # triangle has too few extensions even if repeated partners are permitted.
    freq = Counter(tuple(word.count(i) for i in range(6))
                   for word in product(range(6), repeat=4))
    demand(len(freq) == 126 and sum(freq.values()) == 1296, "partner profiles")
    histogram = Counter()
    for design in patterns:
        for mult, weight in freq.items():
            score = {t: sum(mult[i] for i in t) for t in design}
            demand(sum(score.values()) == 20, "total partner count")
            for i in range(6):
                demand(sum(load for t, load in score.items() if i in t) == 8 + 3 * mult[i],
                       "partner restriction")
            histogram[min(score.values())] += weight
    demand(histogram == {0: 6912, 1: 8640},
           "partner deficits")
    return tuple(histogram[i] for i in range(2))


def projectors():
    # Encode a unit line using a nonzero integral representative. Store each
    # matrix as an integral numerator and a common squared length denominator.
    def entry(u):
        norm = sum(x*x for x in u)
        demand(norm > 0 and len(u) == 4, "representative")
        p = tuple(x*y for x in u for y in u)
        demand(sum(p[::5]) == norm and all(p[4*i+j] == p[4*j+i]
               for i in range(4) for j in range(4)), "trace and symmetry")
        return u, norm, p

    def distance(a, b, coefficient=2):
        x, m, p = a
        y, n, q = b
        dot = sum(i*j for i, j in zip(x, y))
        numerator = sum((n*i - m*j)**2 for i, j in zip(p, q))
        demand(numerator == (2*m*n - coefficient*dot*dot)*m*n, "projector distance")
        demand(0 <= numerator <= 2*(m*n)**2, "diameter upper bound")
        demand((numerator == 2*(m*n)**2) == (dot == 0), "orthogonality")
        return F(numerator, (m*n)**2)

    lines = [entry(v) for v in product(range(-1, 2), repeat=4) if any(v)]
    lines.extend(entry(v) for v in ((3, 4, 0, 0), (-4, 3, 0, 0), (1, -2, 2, 4), (1, -2, 3, 4)))
    observed = {distance(a, b) for a, b in product(lines, repeat=2)}
    demand({0, F(32, 25), F(18, 25), 2} <= observed, "line examples")
    # Squared diameters are rational. Work with the square of the gap
    # threshold on inner products, including classes of diameter zero.
    for d2 in observed:
        gap = (2 - d2) / 2
        demand((gap > 0) == (d2 < 2), "strict diameter")
        demand(all((x <= d2) == (1 - x / 2 >= gap) for x in observed),
               "uniform gap")
    reject("representative", lambda: entry((0, 0, 0, 0)))
    reject("projector distance", lambda: distance(lines[0], lines[0], 1))
    # Units of sqrt(2). The open sets in the formal proof have twice the
    # written radius. Test diameters near both ends of the half-open range.
    def open_bound(d, scale, closed):
        radius = scale*(1-d)
        demand(radius > 0, "open radius")
        demand(d + 2*radius <= 1 and (not closed or d + 2*radius < 1),
               "diameter argument")
        for i in range(10):
            demand(d + 2*radius*F(i, 10) < 1, "interior distance")

    for i in range(101):
        d = F(i, 101)
        open_bound(d, F(1, 4), True)
        open_bound(d, F(1, 2), False)
    for remaining in range(1, 33):
        d = 1 - F(remaining, 32)
        open_bound(d, F(1, 2), False)
        radius = F(remaining, 64)
        demand(d + 2*radius == 1 and d + 2*(radius + F(1, 128)) == F(65, 64),
               "sharp triangle bound")
    reject("open radius", lambda: open_bound(1, F(1, 2), False))
    reject("diameter argument", lambda: open_bound(F(1, 3), F(1, 2), True))
    reject("diameter argument", lambda: open_bound(F(1, 3), F(3, 5), False))
    return len(lines)


def graph_checks():
    def neighborhoods(edges):
        return [frozenset(i for i in range(4) if tuple(sorted((i, j))) in edges)
                for j in range(4)]

    def independent_number(adj):
        return max(len(group) for k in range(5) for group in subsets(range(4), k)
                   if all(not adj[v] & group for v in group))

    e = set(combinations(range(4), 2)) - {(2, 3)}
    graph = neighborhoods(e)
    weights = (1, 2, 3, 4)
    vertices = range(4)

    def mass(group):
        return sum(weights[v] for v in group)

    def edge_mass(group):
        return sum(weights[i]*weights[j] for i, j in e if {i, j} <= group)

    def cost(group):
        return mass(group) + edge_mass(group)

    def faces(size):
        return [s for s in subsets(vertices, size) if all(s - {v} <= graph[v] for v in s)]

    triangles = faces(3)
    demand(not faces(4) and len(triangles) == 2 and independent_number(graph) == 2,
           "diamond combinatorics")
    tri = sum(weights[i]*weights[j]*weights[k] for i, j, k in triangles)
    whole = frozenset(vertices)
    edges = edge_mass(whole)
    demand((edges, tri) == (23, 14) and cost(whole) == 33, "diamond weights")
    common = [[mass(graph[i] & graph[j]) if j in graph[i] else 0
               for j in vertices] for i in vertices]
    demand(sum(weights[i]*weights[j]*common[i][j] for i, j in e) == 3*tri, "edge counting")
    degree = tuple(mass(graph[v]) for v in vertices)
    demand(degree == (9, 8, 3, 3) and sum(weights[i]*degree[i] for i in vertices)
           == 2*edges, "weighted degrees")
    pivots = tuple(cost(graph[v] | {v}) for v in vertices)
    total = sum(weights[v]*pivots[v] for v in vertices)
    demand(pivots == (33, 33, 17, 21) and
           total == sum(weights[i]**2 * (1 + degree[i]) for i in vertices)
           + 2*edges + 3*tri == 234, "closed neighborhood cost")
    flow = [[weights[i]*weights[j]*common[i][j] for j in vertices] for i in vertices]
    marginal = [sum(row) for row in flow]
    demand(sum(marginal) == 6*tri == 84, "rooted triangles")
    walk = [[F(item, marginal[i]) for item in row] for i, row in enumerate(flow)]

    def detailed_balance(p):
        demand(all(sum(row) == 1 and min(row) >= 0 for row in p), "transition law")
        demand(all(marginal[i]*p[i][j] == marginal[j]*p[j][i]
                   for i, j in product(vertices, repeat=2)), "reversibility")

    detailed_balance(walk)
    for _ in range(4):
        walk = [[(walk[i][j] + sum(walk[i][k]*F(flow[k][j], marginal[k])
                 for k in vertices))/2 for j in vertices] for i in vertices]
        detailed_balance(walk)
    changed = [row[:] for row in walk]
    changed[0][1], changed[0][2] = changed[0][2], changed[0][1]
    reject("reversibility", lambda: detailed_balance(changed))
    square = neighborhoods({(0, 1), (1, 2), (2, 3), (0, 3)})

    def cutoff(adj, strict):
        d = F(sum(map(len, adj)), len(adj))
        demand((d > 2 if strict else d >= 2), "average boundary")
        keep = {i for i, links in enumerate(adj) if len(links) <= 2*d}
        demand(2*len(keep) >= len(adj), "degree cutoff")
        return d

    demand(cutoff(square, False) == 2 and independent_number(square) == 2, "cycle")
    demand(cutoff(graph, False) == F(5, 2), "diamond average")
    reject("average boundary", lambda: cutoff(square, True))
    reject("average boundary", lambda: cutoff(neighborhoods(set()), False))
    demand(tuple(marginal[i] // weights[i] for i in vertices) == (28, 14, 4, 4),
           "diamond neighborhood counts")
    return edges, tri, total


def all_graphs(order):
    # Extend a smaller adjacency matrix by every possible final column.
    if not order:
        yield ()
        return
    position = order - 1
    for base in all_graphs(position):
        for column in range(1 << position):
            prefix = tuple(row | (((column >> i) & 1) << position)
                           for i, row in enumerate(base))
            yield prefix + (column,)


def small_graphs():
    # Clear the common denominator of vertex weights i/(n+1).
    # Recover edge mass from directed internal degrees, and triangle mass
    # separately from ordered closed walks of length three and sorted triples.
    def test(adj, nums, den, coefficient):
        n = len(adj)
        deg = [mask.bit_count() for mask in adj]
        survivors = sum(1 << i for i, v in enumerate(deg) if v*n <= 2*sum(deg))
        demand(2*survivors.bit_count() >= n, "graph degree filter")
        demand(all(n*(adj[i] & survivors).bit_count() <= 2*sum(deg)
                   for i in bit_indices(survivors)), "induced degree bound")
        all_bits = (1 << n) - 1
        independent = [mask for mask in range(1 << n)
                       if all(not adj[i] & mask for i in bit_indices(mask))]
        maximum = max(map(int.bit_count, independent))
        for v in range(n):
            # Deleting the open neighborhood alone would leave the center.
            taken = adj[v] | (1 << v)
            remains = max(a.bit_count() for a in independent if not a & taken)
            demand(remains + 1 <= maximum, "closed deletion")
        sums = [sum(nums[v] for v in bit_indices(mask)) for mask in range(1 << n)]

        def directed(mask):
            return sum(nums[v]*sums[adj[v] & mask] for v in bit_indices(mask))

        edges_twice = directed(all_bits)
        tri = sum(nums[a]*nums[b]*nums[c] for a in range(n)
                  for b in bit_indices(adj[a]) if b > a
                  for c in bit_indices(adj[a] & adj[b]) if c > b)
        demand(sum(nums[i]*directed(adj[i]) for i in range(n)) == 6*tri,
               "oriented triangles")
        charge = 0
        for v in range(n):
            group = adj[v] | (1 << v)
            charge += nums[v]*(2*den*sums[group] + directed(group))
        single = sum(w*w*(den + sums[adj[i]]) for i, w in enumerate(nums))
        demand(charge == 2*(single + den*edges_twice + coefficient*tri),
               "triangle coefficient")
        return edges_twice, tri

    def variation_scaled(adj, nums, den, sign=1):
        # Clear denominators by multiplying all energies by 14*(3*den)^2.
        # Use oriented adjacency sums, counting each undirected edge twice.
        d = 3*den
        w = [3*v for v in nums]
        q = [den*(k*k - 1) for k in range(1, len(adj)+1)]
        delta = [v-u for u, v in zip(w, q)]
        log_term = sum(v * (2*i - 3) for i, v in enumerate(q))

        def pairing(x, y):
            return sum(x[i]*y[j] for i, row in enumerate(adj) for j in bit_indices(row))

        base = 14*d*sum(w) + 7*pairing(w, w)
        changed = 14*d*sum(q) + 14*pairing(q, w) - 2*d*log_term - 7*pairing(q, q)
        entropy = 2*d*(log_term - 7*sum(delta))
        demand(base - changed - entropy == sign*7*pairing(delta, delta),
               "oriented variation")

    count = 0
    for n in range(1, 6):
        for adj in all_graphs(n):
            test(adj, range(1, n+1), n+1, 3)
            variation_scaled(adj, range(1, n+1), n+1)
            count += 1
    demand(count == 1099, "graph count")
    demand(test((10, 5, 10, 5), (1,)*4, 1, 3) == (8, 0), "cycle mass")
    reject("triangle coefficient", lambda: test((6, 5, 3), (1, 1, 1), 1, 2))
    diamond = (14, 13, 3, 3)
    variation_scaled(diamond, range(1, 5), 1)
    reject("oriented variation", lambda: variation_scaled(diamond, range(1, 5), 1, -1))
    for x in (128, 130, 256):
        demand(3**(x//2)*x**10 < 8**(x//2), "exponential cap")
        demand(x**8 >= 2*x**4 and x*x > 4*(x+13*(x-1)), "growth margin")
        rest = F(1, x)
        for step in range(12):
            rest -= F(1, x << (step+1))
            demand(rest == F(1, x << (step+1)), "dyadic remainder")
        demand(F(1, x)-rest == F(4095, 4096*x), "twelve reductions")
    return count


def split_checks():
    # Use directed arcs. Clones are pairs of an old vertex and a local class.
    # Count closed walks directly on the new adjacency relation, separately
    # from scoring the three local disagreements on any old triangle.
    def check_split(adj, weights, group, factor=3, duplicate=False):
        arcs = {(i, j) for i, row in enumerate(adj) for j in bit_indices(row)}
        lifted = {((i, group[i][j]), (j, group[j][i])) for i, j in arcs}
        if duplicate:
            lifted.update({((0, -1), (1, -1)), ((1, -1), (0, -1))})
        images = Counter((a[0], b[0]) for a, b in lifted)
        demand(images == Counter(arcs), "arc projection")
        demand(all((b, a) in lifted for a, b in lifted), "symmetric lift")
        demand(sum(weights[i]*weights[j] for i, j in arcs) ==
               sum(weights[a[0]]*weights[b[0]] for a, b in lifted), "edge conservation")
        # Projection of each row is one-to-one, with all images in one class.
        out = {}
        for a, b in lifted:
            out.setdefault(a, set()).add(b)
        for (v, color), row in out.items():
            demand(len(row) == len({x for x, _ in row}) and
                   all(group[v][x] == color for x, _ in row), "split neighborhood")
        new = sum(weights[a[0]]*weights[b[0]]*weights[c[0]]
                  for a, b in lifted for c in out[a] & out[b])
        old = local = survive = 0
        for i, j in arcs:
            for k in bit_indices(adj[i] & adj[j]):
                weight = weights[i]*weights[j]*weights[k]
                old += weight
                separated = (group[i][j] != group[i][k],
                             group[j][k] != group[j][i],
                             group[k][i] != group[k][j])
                local += weight * separated[0]
                if not any(separated):
                    survive += weight
        demand(survive == new, "lifted triangle count")
        demand(local <= old - new <= factor*local, "three centers")
        return old, new, local

    def residues(n):
        return tuple(tuple((i+1)*j % 3 for j in range(n)) for i in range(n))

    for n in range(1, 6):
        for adj in all_graphs(n):
            # Common weight denominator n+1 cancels in both identities.
            check_split(adj, range(1, n+1), residues(n))
    # The weighted splitting definition permits loops, even though input
    # graphs for the main theorem are simple. Include every diagonal as well.
    for n in range(4):
        for adj in all_graphs(n):
            for diagonal in range(1 << n):
                rows = tuple(adj[i] | (diagonal & (1 << i)) for i in range(n))
                check_split(rows, range(1, n+1), residues(n))

    # Five partitions of a three-vertex neighborhood. Test each choice at
    # all four centers independently, including completely unsplit K4.
    profiles = ((0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2))
    observed = set()
    for colors in product(profiles, repeat=4):
        rows = [p[:i] + (-1,) + p[i:] for i, p in enumerate(colors)]
        _, new, _ = check_split((14, 13, 11, 7), (1,)*4, rows)
        observed.add(new)
    demand(observed == {0, 6, 12, 24}, "surviving K4 triangles")
    # Split only center zero, separating label three from labels one and two.
    # Exactly one center detects the loss of the weight-eight triangle.
    diamond = (14, 13, 3, 3)
    weights = (1, 2, 3, 4)
    colors = ((0, 0, 0, 1),) + ((0,)*4,)*3
    demand(check_split(diamond, weights, colors) == (84, 36, 16), "one cut")
    reject("three centers", lambda: check_split(diamond, weights, colors, factor=2))
    reject("arc projection", lambda: check_split(diamond, weights, colors, duplicate=True))


def growth_seed():
    # At the floor, the volume of the seed can be arbitrarily close to
    # 1/x^3. The strict failure of a singleton cut is essential.
    def test(x, excess, floor=True):
        # The graph consists of the center u, adjacent to v and z, with
        # the additional edge vz. The neighborhood of u is {v,z}.
        a, b = F(1, x**4), F(1, x**2) + excess
        penalty = F(1, x) if floor else 0
        cut = a*b
        vol_v = a*max(b, penalty)
        vol_z = b*max(a, penalty)
        demand(x*cut > vol_v, "singleton expansion")
        demand(x**3*vol_z > 1, "seed floor")
        demand(vol_v + vol_z <= 2*cut + (a+b)/x, "volume budget")

    for x in (128, 130, 256):
        tiny = F(1, x**8)
        test(x, tiny)
        reject("singleton expansion", lambda: test(x, 0))
        reject("seed floor", lambda: test(x, tiny, False))

    # The dyadic rate is linear in exp(128) and the reserve. Check their
    # coefficients separately, without replacing the exponential by a
    # numerical approximation. A smaller slope fails the step inequality.
    def slope_test(base, reserve, slope):
        top = 2*(base + reserve)
        def rate(x):
            return top - F(slope*top + reserve, x)
        demand(rate(128) >= base, "initial rate")
        for j in range(1, 13):
            x = 128 << j
            margin = (x-6)*rate(x) - x*rate(x//2) - reserve
            demand(margin >= 0, "dyadic margin")
            demand(margin == F(6*(6*top + reserve), x), "dyadic identity")

    slope_test(1, 0, 6)
    slope_test(0, 1, 6)
    reject("dyadic margin", lambda: slope_test(1, 0, 5))
    # In the polynomial identity the ceiling can be a formal scalar.
    for r in range(4, 12):
        reserve = 9 + 300*(4*r + 10)**2
        for top in (F(1), F(25, 3), F(10**12)):
            q = 6*top + reserve
            for x in (128, 130, 256):
                larger = top - q/x
                smaller = top - q/(x//2)
                demand((x-6)*larger == x*smaller + reserve + 6*q/x, "rate samples")


def fraction_order():
    # Distinct formal generators, inverses encoded by negative integers.
    # Reduction in the free group distinguishes word order without choosing
    # a representation. The two correction rules are coordinatewise.
    def reduce_word(*terms):
        stack = []
        for word in terms:
            for g in word:
                if stack and stack[-1] == -g:
                    stack.pop()
                else:
                    stack.append(g)
        return tuple(stack)

    def inv(g):
        return tuple(-k for k in reversed(g))

    u, v, g, b, d, t = ((k,) for k in range(1, 7))

    def single(reverse=False, omit_conjugation=False):
        a = reduce_word(g if omit_conjugation else inv(v)+g+v, b)
        denom = b+v if reverse else v+b
        demand(reduce_word(u, a, inv(denom)) == reduce_word(u, inv(v), g),
               "single correction")

    single()
    reject("single correction", lambda: single(reverse=True))
    reject("single correction", lambda: single(omit_conjugation=True))

    def pair(reverse=False, unrestricted=False):
        for z, tail in ((g, t if unrestricted else ()), ((), t)):
            # On the support the new denominator tail is trivial. Outside,
            # the correction is trivial but the tail need not commute with d.
            extension = reduce_word(inv(v), tail)
            c = reduce_word(z, d)
            denom = d+tail if reverse else tail+d
            demand(reduce_word(u, extension, c, inv(denom)) ==
                   reduce_word(u, inv(v), z), "pair correction")

    pair()
    reject("pair correction", lambda: pair(reverse=True))
    reject("pair correction", lambda: pair(unrestricted=True))
    demand(reduce_word(u, v, inv(b+d)) ==
           reduce_word(u, v, inv(d), inv(u), u, inv(b)), "product difference")


    # Build a binary tree of commutators. Each leaf controls only the
    # center i and one other position. Deliberately keep all uncontrolled
    # tails nontrivial, to detect using the same omission twice.
    def isolate(s, i, wrong=False):
        names = iter(range(1, 2*s*2**(s-2)+1))

        def step(others):
            if len(others) == 1:
                return tuple(() if j == others[0] else (next(names), -next(names))
                             for j in range(s))
            left = step(others[1:])
            right = step(others[1:] if wrong else others[:-1])
            return tuple(reduce_word(a, b, inv(a), inv(b)) for a, b in zip(left, right))

        result = step(tuple(j for j in range(s) if j != i))
        demand([j for j in range(s) if result[j]] == [i], "commutator support")
        demand(len(result[i]) == 2 * 4**(s-2), "commutator length")
        demand(sum(1 if k > 0 else -1 for k in result[i]) == 0, "exponent kernel")

    for s in range(2, 8):
        for i in range(s):
            isolate(s, i)
    reject("commutator support", lambda: isolate(3, 1, True))

    # At two labels a path of short steps and shared inverses gives a
    # concrete pair of equal endpoints. Generator j+1 denotes j/m.
    def chain(n, missing=False):
        m = n+1
        rows = [(), ()]
        cost = F(0)
        for j in range(m):
            if j and not (missing and j == 1):
                rows = [reduce_word(row, (-(j+1),)) for row in rows]
            rows = [reduce_word(row, (j+k+1,)) for k, row in enumerate(rows)]
            cost += (F(j+1, m) - F(j, m))**2
        demand(rows == [(1,), (m+1,)], "common inverse")
        demand(0 < cost == F(1, m) < F(1, n), "chain cost")

        # Ignore shared factors and append the other list at row zero.
        # Equal endpoints give a common signed histogram discrepancy.
        high = [[k] for k in (0, m)]
        low = [list(range(k, k+m)) for k in range(2)]
        for i in range(2):
            demand(Counter(high[i]+low[0]) == Counter(low[i]+high[0]), "balanced words")
        demand(Counter(high[1]+low[1]) != Counter(low[1]+high[0]), "reference dependence")

    for n in range(1, 20):
        chain(n)
    reject("common inverse", lambda: chain(1, True))


def square_action_checks():
    # A square symmetry sends j to a+(-1)^b*j modulo 4. Entries carry
    # an additional integer charge. Use reflection length plus |charge|.
    identity = (0, 0, 0)
    square = tuple(product(range(4), range(2), (0,)))

    def mul(g, h):
        a, b, n = g
        c, d, m = h
        return ((a + (-1)**b*c) % 4, b ^ d, n+m)

    def inv(g):
        a, b, n = g
        return ((-(-1)**b*a) % 4, b, -n)

    def cost(g):
        a, b, n = g
        return abs(n) + (1 if b else 2*int(a != 0))

    def diff(g, h):
        return mul(g, inv(h))

    def spread(row):
        return max(cost(diff(x, y)) for x in row.values() for y in row.values())

    def avg(row, cancel=True):
        out = {}
        for shift in row:
            entry = identity
            for h in row:
                entry = mul(entry, row[mul(h, shift)])
            out[shift] = diff(entry, row[identity]) if cancel else entry
        return out

    def bound(row, cancel=True, save=1):
        n = len(row)
        limit = max(map(cost, row.values()))
        out = avg(row, cancel)
        demand(F(max(map(cost, out.values())), n) <= F(n-save, n)*limit, "orbit saving")
        demand(spread(out) <= n*spread(row), "other orbit")
        # The commutator subgroup consists of even rotations of charge zero.
        for g in out.values():
            a, b, z = diff(g, out[identity])
            demand((a % 2, b, z) == (0, 0, 0), "derived subgroup")
        return out

    samples = [(a,b,n) for a,b,_ in square for n in (-2,0,3)]
    for g, h in product(samples, repeat=2):
        demand(cost(g) == cost(inv(g)) == cost(mul(mul(h,g),inv(h))), "invariant cost")
        demand(cost(mul(g,h)) <= cost(g)+cost(h), "cost triangle")

    def permute(g, x, inverse=True):
        a,b,_ = inv(g) if inverse else g
        return tuple(x[(a + (-1)**b*j) % 4] for j in range(4))

    def action(g, h, inverse=True):
        x = (0,1,2,3)
        demand(permute(mul(g,h), x, inverse) ==
               permute(g, permute(h,x,inverse),inverse), "left action")

    for g, h in product(square, repeat=2):
        action(g, h)
    reject("left action", lambda: action((1,0,0), (0,1,0), False))

    half = (identity, (2,0,0))
    for group in ((identity,), half, square[::2], square):
        # The constant row of charge one attains the bound at every order.
        charged = dict.fromkeys(group, (0,0,1))
        demand(max(map(cost, bound(charged).values())) == len(group)-1, "sharp saving")
        reject("orbit saving", lambda: bound(charged, False))
        reject("orbit saving", lambda: bound(charged, save=2))
        for k in range(24):
            row = {g: samples[(k + j*j + k*j) % len(samples)] for j,g in enumerate(group)}
            start = max(map(cost, row.values()))
            for r in range(1, 5):
                row = bound(row)
                demand(max(map(cost,row.values())) <= (len(group)-1)**r*start,
                       "iteration rate")
    # Two reflections lie in a coset of the abelian rotation subgroup.
    # Without normalization their two orders can give different products.
    def rotations(normalize):
        x, y = (0,1,0), (1,1,0)
        row = dict(zip(half, (x,y)))
        if normalize:
            row = {h: diff(v,x) for h,v in row.items()}
        demand(len(set(avg(row, False).values())) == 1, "coset normalization")

    rotations(True)
    reject("coset normalization", lambda: rotations(False))


def spectral_checks():
    # The four columns of H/2 are orthonormal. No floating approximation
    # enters the spectral split. Basis caps need not cover the sphere.
    h = ((1,1,1,1), (1,-1,1,-1), (1,1,-1,-1), (1,-1,-1,1))
    indices = range(4)
    def matrix(d):
        return [[F(sum(h[i][k]*d[k]*h[j][k] for k in indices),4)
                 for j in indices] for i in indices]

    def test(d, weak=False, flip=False):
        p = tuple(max(0,a) for a in d)
        n = tuple(max(0,-a) for a in d)
        plus, minus, full = map(matrix, (p,n,d))
        for i,j in product(indices, repeat=2):
            demand(plus[i][j] + (1 if flip else -1)*minus[i][j] == full[i][j],
                   "spectral difference")
            demand(sum(plus[i][k]*minus[k][j] for k in indices) == 0, "range orthogonality")
        # A cap with center v detects a range precisely if twice its
        # squared projection exceeds the squared norm of v. Use the
        # eigenbasis followed by the standard basis, clearing denominators.
        seen = []
        for i in indices:
            for d2 in (tuple(4*int(i == j) for j in indices), tuple(x*x for x in h[i])):
                def hit(values):
                    m = sum(y for x,y in zip(values,d2) if x)
                    return 2*m >= 4 if weak else 2*m > 4
                a,b = hit(p), hit(n)
                demand(not (a and b), "cap separation")
                seen.append(int(a)-int(b))
        demand(seen[::2] == [(x > 0)-(x < 0) for x in d], "kernel labels")
        demand(any(seen) == any(d), "nonzero detector")
        return seen

    for d in product((-2,0,1), repeat=4):
        demand(test(d) == [-x for x in test(tuple(-x for x in d))], "oddness")
    reject("cap separation", lambda: test((1,1,-1,-1), weak=True))
    reject("spectral difference", lambda: test((0,-1,1,0), flip=True))


def completion_checks():
    # On a signed cube, use two pairs of opposite rows for each axis,
    # with coefficients +/-1/2. Replacing those by constants leaves
    # every row histogram unchanged. Add one common gradient on both sides.
    def test(d, v, divisor=2, wrong=False):
        tau = sum(t*t for t in v)
        points = list(product((-1,1), repeat=d))
        def dot(x,y):
            return sum(a*b for a,b in zip(x,y))
        def entries(x):
            return [F(k*u, 2) for u in x for k in (1,-1,1,-1)] + [dot(v,x)]
        low = [F(k,2) for _ in range(d) for k in (1,-1,1,-1)]
        for x in points:
            demand(sorted(entries(x)) == sorted(low+[dot(v,x)]), "cube entries")
        for x,y in combinations(points,2):
            z = [a-b for a,b in zip(x,y)]
            square = dot(z,z)
            lowcost = dot(v,z)**2
            highcost = sum((a-b)**2 for a,b in zip(entries(x),entries(y)))
            demand(highcost-lowcost == square, "signed Gram")
            extra = sum(F((a*t-b*u)**2, divisor) for a,u in zip(v,z) for b,t in zip(v,z))
            demand(lowcost+extra == tau*square, "ordered minors")
            denom = (1+tau)**(2 if wrong else 1)
            demand((highcost+extra)/denom == square, "normalizing factor")
            demand((lowcost+extra)/denom == F(tau,1+tau)*square, "small copy")

    for d in range(1,5):
        for k in (0,F(1,37),F(1,3),1):
            test(d, tuple(k*i for i in range(1,d+1)))
    reject("ordered minors", lambda: test(2, (1,2), 1))
    reject("normalizing factor", lambda: test(2, (1,2), wrong=True))


    # Reverse normalization: the two spatial Gram matrices are I and qI.
    # Divide the difference by 1-q. The strict threshold for q is sharp.
    def trace(d, eps, q):
        demand(0 <= q < 1, "positive normalization")
        demand(F(1,1-q) - F(q,1-q) == 1, "reverse Gram")
        demand(F(d*q,1-q) < eps, "strict trace")

    for d in range(1,6):
        for eps in (F(1,73), F(1), F(25,3)):
            threshold = eps/(d+eps)
            trace(d, eps, F(0))
            trace(d, eps, threshold*F(99,100))
            reject("strict trace", lambda: trace(d, eps, threshold))
    reject("positive normalization", lambda: trace(1, F(1), F(1)))

    def budget(s, n, m, wrong=False):
        epsilon = F(1, 2*n)
        delta = epsilon/(1 if wrong else s+1)
        q = epsilon*F(127,128)
        for portion in (0, F(1,2), 1):
            t = portion*s*delta*m
            r = s*delta*m-t
            demand(0 <= (q*m+r)/(m+t) < F(1,n), "scaled path budget")

    for s,n,m in product((2,3,7,10), (1,2,11), (1,5,12)):
        budget(s,n,m)
    reject("scaled path budget", lambda: budget(3,1,5,True))


def diagonal_caps():
    # Work with squares of diagonal entries and squared input coordinates.
    # Equal squared inputs cover all sign choices. The largest value is
    # attained on an axis. At a zero image the extension vanishes.
    def maximum(block):
        best = [F(0)]*4
        for mask in range(1,16):
            pieces = [v*((mask >> i) & 1) for i,v in enumerate(block)]
            total = sum(pieces)
            if total:
                for i,p in enumerate(pieces):
                    rest = total-p
                    val = F((p-rest)**2, total*mask.bit_count()) if p>rest else 0
                    demand(val <= F(p,mask.bit_count()) <= block[i], "axis bound")
                    best[i] = max(val,best[i])
        demand(best == list(block), "axis maximum")
        return best

    for lam in product((-2,0,3),repeat=4):
        high = maximum([t*t if t>0 else 0 for t in lam])
        low = maximum([t*t if t<0 else 0 for t in lam])
        demand(all(a-b == t*abs(t) for a,b,t in zip(high,low,lam)), "diagonal detector")


def minor_sweep():
    def dot(u,v):
        return sum(a*b for a,b in zip(u,v))

    def area(u,v):
        return sum((u[i]*v[j]-u[j]*v[i])**2 for i,j in combinations(range(len(u)),2))

    count = 0
    for d in range(1,5):
        vec = list(product(range(-1,2),repeat=d))
        for u,z in product(vec,repeat=2):
            demand(area(u,z) == dot(u,u)*dot(z,z)-dot(u,z)**2, "minor sweep")
            count += 1
        basis = [tuple(int(j==i) for j in range(d)) for i in range(d)]
        for n in (1,2,10**4):
            # All squared energies below share denominator 2*n^2.
            large = [tuple(k*x for x in e) for e in basis for k in (-n,n)]
            common = [tuple(k*x for x in e) for e in basis for k in (-1,1)]
            constants = sorted([-n,n]*d)
            for x in product((-1,1),repeat=d):
                demand(sorted(dot(u,x) for u in large) == constants, "box constants")
            for z in vec:
                high = sum(dot(u,z)**2 for u in large+common)
                low = sum(dot(u,z)**2 for u in common)
                minors = sum(area(u,z) for u in common)
                total = 2*n*n+sum(dot(u,u) for u in common)
                demand(high+minors == total*dot(z,z), "large box")
                demand(low+minors == 2*d*dot(z,z), "small box")
                demand(F(2*d,total) < F(d,n*n), "box bound")
    demand(count == 7380, "minor count")


def six_translations():
    # Model a permutation of three points by j -> a + b*j mod 3.
    # Keep each word reduced, cancelling only across a concatenation seam.
    group = sorted(product(range(3), (1,-1)), key=lambda g:
                   tuple((g[0]+g[1]*i)%3 for i in range(3)))
    unit = (0,1)

    def join(x,y):
        k = 0
        while k < min(len(x),len(y)) and x[-1-k] == -y[k]:
            k += 1
        return x[:len(x)-k] + y[k:]

    def fold(xs):
        out = ()
        for x in reversed(xs):
            out = join(x,out)
        return out

    def invert(w):
        return tuple(-v for v in w[::-1])

    rows = {g:(i,) for i,g in enumerate(group,1)}
    bills = dict.fromkeys(group,1)
    for k in range(1,5):
        fresh, costs = {}, {}
        for x,y in group:
            order = [((a+b*x)%3,b*y) for a,b in group]
            demand(set(order)==set(group), "six translates")
            at = order.index(unit)
            words = [rows[g] for g in order]
            start = fold(words[:at])
            end = fold(words[at+1:])
            tail = invert(rows[unit])
            conjugate = join(join(rows[unit],end),tail)
            value = join(fold(words),tail)
            demand(value == join(start,conjugate), "six conjugation")
            demand(value != join(fold(words),rows[unit]), "terminal inverse")
            fresh[x,y] = value
            costs[x,y] = sum(bills.values())-bills[unit]
            demand(F(costs[x,y],6**k) == F(5,6)**k, "six budgets")
        rows,bills = fresh,costs


def fit_checks():
    # Extend a prescribed pair by reflection in a rational hyperplane.
    # The source spans the first three axes. Targets can use distant
    # coordinates and can coincide. No square root has to be rounded.
    sites = ((0,0,0), (1,0,0), (0,1,0), (0,0,1), (1,-2,3))
    points = [p + (0,)*6 for p in sites]
    base = (2,0,1,0,0,0,0,0,F(-1,3))

    def diff(a, b):
        return tuple(x-y for x, y in zip(a, b))

    def dot(a, b):
        return sum(x*y for x, y in zip(a, b))

    def sq(a, b):
        z = diff(a, b)
        return dot(z, z)

    def test(i, j, scale, shift, multiplier=2, exponent=2):
        def scaled(p):
            return tuple(scale*x for x in diff(p, points[i]))

        source = scaled(points[j])
        target = source[shift:] + source[:shift]
        normal = diff(source, target)
        denom = dot(normal, normal)

        def reflect(p):
            z = scaled(p)
            factor = F(multiplier*dot(z, normal), denom) if denom else 0
            return tuple(b + x - factor*y for b, x, y in zip(base, z, normal))

        lifted = [reflect(p) for p in points]
        demand(lifted[i] == base and diff(lifted[j], base) == target, "reflection fit")
        demand(all(sq(x, y) == scale**exponent * sq(points[k], points[l])
                   for k, x in enumerate(lifted) for l, y in enumerate(lifted)),
               "squared scale")

    for i, j in product(range(len(points)), repeat=2):
        if i != j:
            for scale in (0, 1, F(2,3), F(7,5)):
                for shift in (0, 1, 3, 6):
                    test(i, j, scale, shift)
    reject("reflection fit", lambda: test(1, 2, 1, 1, multiplier=1))
    reject("squared scale", lambda: test(0, 1, F(2,3), 6, exponent=1))


def degree_extremes():
    # A star with a further edge between two leaves has average two.
    # The center meets the cutoff at order five and exceeds it thereafter.
    def retained(degrees, numerator=2, strict=False):
        n = len(degrees)
        rhs = numerator * sum(degrees)
        low = {i for i, k in enumerate(degrees)
               if (n*k < rhs if strict else n*k <= rhs)}
        demand(2 * len(low) >= n, "retained half")
        return low

    for n in range(5, 40):
        deg = Counter(i for edge in [(0, j) for j in range(1, n)] + [(1, 2)] for i in edge)
        deg = [deg[i] for i in range(n)]
        demand(sum(deg) == 2*n, "threshold mean")
        demand(retained(deg) == set(range(int(n > 5), n)), "star cutoff")
    # A triangle with one isolated vertex has three degrees above the mean.
    reject("retained half", lambda: retained([2, 2, 2, 0], 1))
    demand(0 not in retained([4, 2, 2, 1, 1], strict=True), "center equality")
    # A larger imbalance is possible with the required average at least two.
    reject("retained half", lambda: retained([3, 3, 3, 3, 0, 0], 1))
    # Take K(k,k) together with 2k+1 isolated vertices. The nonisolated
    # vertices exceed twice the mean. For k >= 5 the mean is at least two.
    for k in range(5, 15):
        n = 4*k + 1
        degree = [0]*n
        for x in range(k):
            for y in range(k, 2*k):
                degree[x] += 1
                degree[y] += 1
        demand(2*n <= sum(degree) and len(retained(degree)) == 2*k + 1,
               "near half")


def perturbations():
    # Test the algebra after replacing log w by minus the weighted degree.
    # These are formal substitutions, not a claim of rational maximizers.
    edges = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3))
    w = tuple(F(i, 5) for i in range(1, 5))
    s = [sum(w[j] if i == k else w[i] for i, j in edges if k in (i, j))
         for k in range(4)]

    def quadratic(x):
        return sum(x[i]*x[j] for i, j in edges)

    def vary(q, sign=1):
        # The logarithms of q occur on both sides with equal coefficients.
        # Compare their constant terms separately, including zero masses.
        delta = [x-y for x, y in zip(q, w)]
        linear = sum(a*b for a, b in zip(delta, s))
        demand(quadratic(q) - quadratic(w) == linear + sign*quadratic(delta),
               "signed remainder")
        initial = sum(w) + sum(a*b for a, b in zip(w, s)) - quadratic(w)
        entropy = sum(x*degree - x + y for x, y, degree in zip(q, w, s))
        demand(initial - sum(q) + quadratic(q) == entropy + quadratic(delta),
               "variation identity")
        if all(x == 0 or x == y for x, y in zip(q, w)):
            lost = [-x for x in delta]
            after = sum(x*(1+degree) for x, degree in zip(q, s)) - quadratic(q)
            demand(initial - after == sum(lost) + quadratic(lost), "subset deletion")

    for factors in product((0, 1, 2, 5), repeat=4):
        vary([a*x for a, x in zip(factors, w)])
    reject("signed remainder", lambda: vary((0, 0, 0, 0), -1))


def line_obstructions():
    # Weighted sums of squared norms of any congruent copy of three
    # distinct points on a line have a nonzero translation-invariant value.
    def test(nodes, sign=1):
        a, b, c = nodes
        coeff = (b-c, sign*(c-a), a-b)
        demand(sum(coeff) == sum(w*x for w, x in zip(coeff, nodes)) == 0, "translation")
        scalar = sum(w*x*x for w, x in zip(coeff, nodes))
        demand(scalar == (a-b)*(b-c)*(a-c) != 0, "Vandermonde")
        # Isometric embedding along (3,4,0)/5 with a nonzero translation.
        def norm_sq(x):
            return x*x + F(26, 5)*x + 62
        scores = [w * norm_sq(x) / scalar for w, x in zip(coeff, nodes)]
        demand(sum(scores) == 1, "line obstruction")
        # Seven half-open bins per residue, with reference point a.
        base = [w * norm_sq(a) / scalar for w in coeff]
        differences = [x % 2 - y % 2 for x, y in zip(scores, base)]
        demand(sum(differences) % 2 == 1 and max(map(abs, differences)) >= F(1, 3),
               "odd residue")
        demand(any((x % 2)*7//2 != (y % 2)*7//2 for x, y in zip(scores, base)), "color")

    nodes = tuple(F(i, 3) for i in range(-5, 6))
    count = 0
    for triple in product(nodes, repeat=3):
        if len(set(triple)) == 3:
            test(triple)
            count += 1
    demand(count == 990, "line count")
    reject("translation", lambda: test(nodes[:3], -1))
    reject("Vandermonde", lambda: test((nodes[0], nodes[1], nodes[0])))
    return count


def signed_stencil():
    # Recover the signed lattice measure from the endpoint pairs. The
    # common rows cancel, leaving four masses, each of magnitude 1/32.
    mu = {(a, b): F(sign, 32) for x in (-4, 4)
          for a, b, sign in ((0, x, 1), (x, 0, -1))}

    def moments(weights, total):
        for x in (-1, 1):
            hist = Counter()
            for (a, b), mass in weights.items():
                hist[a + b*x] += mass
            demand(all(y == 0 for y in hist.values()), "coset sum")
        demand(sum(weights.values()) == 0, "zeroth moment")
        demand(all(sum(y[i]*m for y, m in weights.items()) == 0 for i in range(2)),
               "first moment")
        mat = [sum(y[i]*y[j]*m for y, m in weights.items())
               for i, j in product(range(2), repeat=2)]
        demand(mat == [-total, 0, 0, total], "second moment")

    moments(mu, 1)
    d = {(0, 0): F(1), (4, 4): F(1, 3), (-2, 5): F(3, 7)}
    result = Counter()
    for (a, b), m in mu.items():
        for (u, v), scale in d.items():
            result[a+u, b+v] += m*scale
    moments(result, sum(d.values()))
    reject("second moment", lambda: moments(mu, 2))
    reject("coset sum", lambda: moments({**mu, (0, 0): 1}, 1))


def affine_rows():
    # Two orthonormal rational columns in three dimensions. A fourth
    # source point is dependent, so consistency includes that relation.
    rows = ((3, 3, -4), (-1, 4, 3), (2, 0, 0))
    sites = ((0, 0), (1, 0), (0, 1), (-2, 7))

    def evaluate(A):
        return [tuple(t + F(a*x + b*y, 5) for t, a, b in A) for x, y in sites]

    def d2(x, y):
        return sum((a-b)**2 for a, b in zip(x, y))

    def audit(A):
        images = evaluate(A)
        demand(all(d2(images[i], images[j]) == d2(sites[i], sites[j])
                   for i, j in product(range(4), repeat=2)), "affine distances")
        gradients = [tuple(u-v for u, v in zip(image, images[0]))
                     for image in images[1:3]]
        demand(all(sum(a*b for a, b in zip(x, y)) == int(i == j)
                   for i, x in enumerate(gradients) for j, y in enumerate(gradients)),
               "column Gram matrix")
        demand(all(-4*a - 2*b + 7*c == z for a, b, c, z in zip(*images)), "affine relation")

    audit(rows)
    reject("affine distances", lambda: audit((rows[0], (-1, 4, -3), rows[2])))


def scale_checks():
    # Work with the actual endpoint columns. Their differences recover
    # four times the gradient energy without choosing any square roots.
    target = (-4, -3, 3, 4)

    def energy(left, right):
        demand(tuple(sorted(left)) == tuple(sorted(right)) == target, "row histogram")
        return F(sum((v-u)**2 for u, v in zip(left, right)), 4)

    high = energy((-4, 4, -3, 3), (4, -4, 3, -3))
    low = energy((4, -4, -3, 3), (4, -4, 3, -3))
    demand((high, low, low/high) == (50, 18, F(9, 25)), "Gram ratio")
    reject("row histogram", lambda: energy((5, -4, -3, 3), (5, -4, 3, -3)))
    for linear in range(-5, 6):
        for constant in range(-5, 6):
            sample = [x*(x + linear) + constant for x in (-1, 0, 1)]
            demand(sum(sample) - 3*sample[1] == 2 and any(sample), "second difference")

    def interpolate(n, t, alpha):
        demand(0 < alpha <= 1 and t*(2*n*alpha + 1-alpha) == 2*n, "word length")

    cases = 0
    for n in range(1, 20):
        for t in range(n, 0, -1):
            interpolate(n, t, F(2*n-t, t*(2*n-1)))
            cases += 1
    reject("word length", lambda: interpolate(2, 2, F(1)))
    demand(cases == 190, "switch count")

    def synchronize(n, rho, wrong=False):
        def offset(t):
            return (F(1, t) - rho)/(1-rho)
        demand(0 <= rho < F(1, n), "scale ratio")
        paths = [F(0)]
        for m in range(1, n):
            gap = offset(m) - offset(m+1)
            demand(gap > 0, "interval order")
            last = paths[-1] + gap*(1 if wrong else rho)
            paths = [w+gap for w in paths] + [last]
            demand(all(w == F(1, j) - offset(m+1) for j, w in enumerate(paths, 1)),
                   "synchronized prefix")
        demand(all(j*(w + offset(n)) == 1 for j, w in enumerate(paths, 1)),
               "synchronized endpoint")

    for n in range(1, 20):
        for rho in (F(0), F(1, 2*n), F(1, n) - F(1, 100*n*n)):
            synchronize(n, rho)
    reject("scale ratio", lambda: synchronize(2, F(1, 2)))
    reject("synchronized prefix", lambda: synchronize(2, F(1, 4), True))
    return cases


def tensor_checks():
    # K = Q[t]/(t^2-2). Evaluate K tensor K in two copies of K via
    # t_left -> t, t_right -> +/-t. A + B*t_right maps to A +/- B*t,
    # so these two evaluations together are injective.
    zero, one, t = (0, 0), (1, 0), (0, 1)

    def times(u, v):
        a, b = u
        c, d = v
        return a*c + 2*b*d, b*c + a*d

    def add(u, v):
        return u[0] + v[0], u[1] + v[1]

    def conjugate(u):
        return u[0], -u[1]

    def maps(u, v):
        return times(u, v), times(u, conjugate(v))

    def check_pair(point, gradient, cross):
        # P00=P10=0, P11=gradient, P01=cross, points 0 and point.
        demand(gradient[0] == one, "multiplication block")
        for x in (zero, point):
            for side, right in enumerate((x, conjugate(x))):
                value = times(add(times(x, gradient[side]), cross[side]), right)
                demand(value == zero, "tensor evaluation")

    ident = maps(one, one)
    left, right = maps(t, one), maps(one, t)
    # Descending from the quadratic field to the rationals uses the
    # constant part of a product. It differs from multiplying constant parts.
    elements = tuple(product(range(-2, 3), repeat=2))
    for x, y, z in product(elements, repeat=3):
        demand(times(add(x, y), z)[0] == times(x, z)[0] + times(y, z)[0],
               "left additivity")
        demand(times(z, add(x, y))[0] == times(z, x)[0] + times(z, y)[0],
               "right additivity")

    def descend(project):
        mass = F(project(t, t), 2)
        demand(mass == 1, "descending identity block")
        demand(all(mass*x*x - mass == 0 for x in (-1, 1)), "descending evaluations")

    descend(lambda x, y: times(x, y)[0])
    reject("descending identity block", lambda: descend(lambda x, y: x[0]*y[0]))
    # Over K = Q(sqrt(2)), take the quadratic extension with u^2 = 3.
    # Expanding the second argument in 1,u gives a tensor with both
    # channels, whose product is the constant component of xy over K.
    def projection(x, y, square=3):
        a, b = x
        c, d = y
        return tuple(add(p, times((square, 0), q)) for p, q in zip(maps(a, c), maps(b, d)))

    def scale(k, x):
        return tuple(times(k, term) for term in x)

    roots = (zero, one, t, (F(-1, 2), 2))
    ext = tuple(product(roots, repeat=2))
    def projected_product(x, y, square):
        p = projection(x, y, square)
        demand(p[0] == add(times(x[0], y[0]), times(x[1], times((3, 0), y[1]))),
               "quadratic product")
        return p

    reject("quadratic product", lambda: projected_product((zero, one), (zero, one), 2))
    for x, y in product(ext, repeat=2):
        p = projected_product(x, y, 3)
        for c, e in product(roots, repeat=2):
            q = projection(scale(c, x), scale(e, y))
            demand(q == tuple(times(factor, value) for factor, value in zip(maps(c, e), p)),
                   "two-sided scalar law")
    demand(left[0] == right[0] and left[1] != right[1], "nonzero kernel")
    demand(maps(t, t) == ((2, 0), (-2, 0)), "tensor square")

    def symmetric_constant(perturbed):
        for side in range(2):
            value = maps(t, (0, -1))[side]
            if perturbed:
                value = add(value, add(left[side], maps(one, (0, -1))[side]))
            for endpoint in (t, (0, -1)):
                demand(add(value, maps(endpoint, endpoint)[side]) == zero,
                       "multiplication channel" if side == 0 else "conjugate channel")

    symmetric_constant(False)
    reject("conjugate channel", lambda: symmetric_constant(True))
    check_pair(t, ident, maps((0, -1), one))
    reject("tensor evaluation", lambda: check_pair(t, ident, maps(one, (0, -1))))
    reject("multiplication block", lambda: check_pair(t, maps(zero, one), maps(zero, one)))

    # Rational coordinates reduce the field test to a monic quadratic in
    # dimension one. Solve its remaining two coefficients from two rows.
    def interpolate(xs):
        x, y = xs[:2]
        demand(x != y, "distinct interpolation nodes")
        b = F(y*y - x*x, x - y)
        c = -x*x - b*x
        demand(all(z*z + b*z + c == 0 for z in xs), "rational field criterion")
        return b, c

    demand(interpolate((-1, 1)) == (0, -1), "two-point field witness")
    reject("rational field criterion", lambda: interpolate((-1, 0, 1)))
    reject("distinct interpolation nodes", lambda: interpolate((1, 1)))

    # A regular simplex on r+1 points of side two forces two equal colors.
    # Use coordinates in pairs, to avoid irrational scaling of the simplex.
    for r in range(2, 10):
        sites = [frozenset({2*i, 2*i + 1}) for i in range(r + 1)]
        demand(all(len(a ^ b) == 4 for a, b in combinations(sites, 2)), "congruence")
        demand(len(sites) > r, "palette")
    for n in range(1, 20):
        for s in (2, 5, 11):
            q = F(1, 4*n+1)
            delta = F(1, 4*n*s)
            demand(q + s*delta < F(1, 2*n) < F(1, n), "correction budget")
    return len(range(2, 10))


UPSTREAM = {
    "BorsukNine": "c097288178f7b71023274b9cc3e5b600fad2e9b4c85bd635b7bf06c307fc631c",
    "BallPacking": "d41c4adfa2551c169f61eccb913cfa48a4dacfbc4dbd43c3ba1ee2de96940f71",
    "BallPackingNecessity": "c314a3954d5a6f13baec9fe907ac2d560435275766f959d78acbe14e472bb412",
    "CycleCliqueRamsey": "8d02ae7cb616ad7160ca20eea880ef879857e398e8316299a07a5c985001dabd",
    "CliqueFreeLog": "f2da8879eb520c1fcc7812d3d476f528b54dd7405c00a8f4c0488e212379c2d2",
    "EuclideanRamsey": "cb2ede9a1f7b6c2784acfcace10de725268779be904e8b81771e79044233ac0c",
    "ErdosReciprocal": "0df84b7d562a557f7bfc540d4c117f66c5352c564bf8e3b5f5f6d0d504ffbc3f",
    "HadwigerCounterexample": "83f9f9c49f49d4abc35c8d1b7247ccab5de9c9ef909c45acabc16875e306b898",
    "ListHadwiger": "af5a6517ed544f190fc759e7c618d56013476e08f2fe8a18025fe7b2563b78ed",
}


def compare_refs():
    directory = ROOT / "refs" / "upstream_math" / "lean" / "ComparatorChallenges"
    if not (ROOT / "refs").exists():
        return "skipped (no reference directory)"
    demand(directory.is_dir(), "incomplete reference tree")
    for stem, expected in UPSTREAM.items():
        data = (directory / f"{stem}.lean").read_bytes()
        demand(sha256(data).hexdigest() == expected, f"reference drift in {stem}")
    # Match whole lines including indentation for both definitions and
    # quoted statements. These tests are independent of local source pins.
    review = (ROOT / "FAMOUS_CONJECTURES_SOLVES.md").read_text(encoding="utf-8")
    scopes = (
        ("BorsukNine", 7, 23, 25, 29, "BorsukProjectors"),
        ("CliqueFreeLog", 7, 9, 11, 16, "CliqueFreeReduction"),
        ("EuclideanRamsey", 9, 40, 42, 45, "EuclideanPairs"),
    )
    for target, first, last, start, end, local in scopes:
        lines = (directory / f"{target}.lean").read_text(encoding="utf-8").splitlines()
        definitions = "\n".join(lines[first-1:last])
        statement = "\n".join(lines[start-1:end])
        body = (ROOT / f"{local}.lean").read_text(encoding="utf-8")
        demand(body.count("\n" + definitions + "\n") == 1, f"definitions for {target}")
        demand(review.count("\n" + statement + "\n") == 1, f"statement for {target}")
        if target == "CliqueFreeLog":
            proof = (ROOT / "CliqueFreeLog.lean").read_text(encoding="utf-8")
            demand(proof.count("\n" + statement + "\n") == 1, "graph signature")
    return f"{len(UPSTREAM)} source fingerprints"


# Conservative source checks. Reject forbidden tokens even in comments.
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|axiom|axioms|sorryAx|native_decide|ofReduceBool|ofReduceNat|"
    r"implemented_by|unsafe|extern|opaque|run_cmd|run_tac|initialize|elab|syntax|"
    r"macro|postulate|set_option|trace_state|partial_fixpoint)\b|\b(?:exact|apply)\?"
)
PINS = {
    "BorsukExtension.lean": "9468ef0a1c6c51a31664371b316fc88e07bb5aa99b2c1c9b61898ea8d290e928",
    "RamseyAverage.lean": "a23a985f37fb75dfa04434cf065fcf34dc6ae589aebdcbc8be916a9cf7077ca0",
    "RamseyBudget.lean": "d52153c2950ce18123e5a69a06a2445b1704bb2e5d37d0bb2747340f49aba984",
    "RamseyCompletion.lean": "322adaf3e62e814f9568161fc30a36b72963bd00e29e66328af2a0e85202aa06",
    "RamseyCorrection.lean": "7795bb3b92100c627901d888f6c404a379c423f8c483ea180b2816f16a1eaf07",
    "RamseyFit.lean": "cc29bc89d9cfed00fea87bd85f5e1ae83058a060ecf4a2ee70e2203e7d69525a",
    "RamseyFractions.lean": "b9bdebb5f3fa6ec2926eccddc4c908ca44a212b2f20530c55847f6d1de0b6a07",
    "RamseyPermutations.lean": "832d3586049e5466e995c1d009bced5ba29db832b9e8db758b6a3477bd8a6259",
    "BorsukIncidence.lean": "25f4a323f7d853812a02eec695bf746ad8c83562e94a5b697803fda2b72ab6c5",
    "BorsukLabeling.lean": "6c6e96eee726cc97cd45a1bcc8377227cb3e8a6759ec29b4d769847d3d8ce90a",
    "BorsukPartners.lean": "4d0f2d8a1a55c40d14fbbad228f8fe8e996eb02c0359a59318d0853e752aa430",
    "BorsukProjectors.lean": "e49d27e6279bf0f665ebecbacc97a43637198dc0d3786f8ae6b50ecc3ba6ecc6",
    "BorsukRigidity.lean": "a21886bd236686e82646e65dbe5bb3c1d22939d84715b3efc34110deb43d6670",
    "CliqueDyadic.lean": "68034f99955feb07dcc45d4b0766fd98d0d5d5b18d8d10f5fa3996f0e9461fd2",
    "CliqueFreeCuts.lean": "0ddf4c79473f9d5390c3ee9c2ff1744811e6f2da1618a66e13a96727addda92b",
    "CliqueFreeLog.lean": "2c54e34b6e2a6628db7a036701022774e61117f1dabfd413825ec1c3706498fd",
    "CliqueFreeReduction.lean": "c60553aa494e8417c54482e0c5614b41369e975b6e181fdae4ab5634fc76bba3",
    "CliqueFreeStationary.lean": "032c243410f765b00e8cb49a333298abd4cf475ba1e42b7aac67badbe291617e",
    "CliqueGroups.lean": "15118dfaf0c60abfba0edee418d84f960a3077f1316fb25d48d0d03d527d8dbd",
    "CliqueGrowth.lean": "1b31c696e07a38a17194d52388300d3c4d35002bf1e86743bb3c9ae057836d5e",
    "CliquePerturb.lean": "b77280208250332041dd1c99f66e3c65fa05b4b74dca806a4696fec1f9783130",
    "CliqueSplit.lean": "e30b43f9fe55b7e46896f4b3758ac712f15bc212692a00b229c2342a6f7048d0",
    "CliqueWeights.lean": "9d8b0204c2bdffd1f882120e8b1715f191ac755d5fb5ad8ae502a0d28495737d",
    "EuclideanPairs.lean": "9005d5abe57487ae58b4058cc843367b2a85e20736585a5f62e1b2c02654df45",
    "LineColor.lean": "c0d931535c0c91b2b3966e573b734a551eb5ae16036313d398bc00b1c5cb6081",
    "RamseyCompact.lean": "df2e909f53b6652570d8551210f9d9ec2cc4a57238844481d94ddf0fd5e5e4ea",
    "RamseyEndpoints.lean": "76db9e4f5643bc9d42495c37f3c12cd71671938b6eb9477e5eaf61d53eafbe75",
    "RamseyGeometry.lean": "eae050c4752d14e87f3c515381351b0998dab5e6d7c43782bfbca92f06038d33",
    "RamseyNecessity.lean": "7c03805313aba64365d16fda529886981e4e509b0d3ea68de6ba15503c77a73a",
    "RamseyScales.lean": "6c9e85ba711e405c0e6dc13f3e3f7d259f46aca543126061ca3f409257e28715",
    "RamseyWords.lean": "17c77d8869f6d0917aa00bd1fbb41f5c012d93d1135231e6e718b634d0faad7d",
    "TensorProjection.lean": "a6551872b7c8049f79663148484235d30f4b1d9b29844d640b63db1322ab0bcc",
}


IMPORTS = {
    "BorsukIncidence": ("Mathlib",),
    "BorsukProjectors": ("Mathlib",),
    "CliqueFreeCuts": ("Mathlib",),
    "CliqueFreeReduction": ("Mathlib",),
    "CliqueWeights": ("Mathlib",),
    "EuclideanPairs": ("Mathlib",),
    "RamseyWords": ("Mathlib",),
    "BorsukPartners": ("BorsukIncidence",),
    "CliqueFreeStationary": ("CliqueFreeReduction",),
    "CliqueGroups": ("CliqueWeights", "CliqueFreeCuts"),
    "CliqueGrowth": ("CliqueWeights",),
    "CliqueSplit": ("CliqueWeights",),
    "LineColor": ("EuclideanPairs",),
    "RamseyCompact": ("RamseyWords", "EuclideanPairs"),
    "RamseyEndpoints": ("RamseyWords",),
    "RamseyGeometry": ("EuclideanPairs",),
    "TensorProjection": ("EuclideanPairs",),
    "BorsukLabeling": ("BorsukPartners", "BorsukProjectors"),
    "CliqueDyadic": ("CliqueGroups", "CliqueGrowth", "CliqueSplit"),
    "CliquePerturb": ("CliqueWeights", "CliqueFreeStationary"),
    "RamseyNecessity": ("RamseyGeometry", "TensorProjection", "LineColor"),
    "RamseyScales": ("RamseyCompact", "RamseyEndpoints"),
    "BorsukRigidity": ("BorsukLabeling",),
    "CliqueFreeLog": ("CliquePerturb", "CliqueDyadic"),
    "RamseyFit": ("RamseyScales",),
    "RamseyCorrection": ("Mathlib",),
    "RamseyAverage": ("RamseyCorrection",),
    "RamseyBudget": ("RamseyAverage",),
    "RamseyCompletion": ("RamseyFit",),
    "RamseyFractions": ("RamseyFit", "RamseyBudget"),
    "RamseyPermutations": ("RamseyFractions", "RamseyCompletion"),
    "BorsukExtension": ("BorsukLabeling",),
}


def source_checks(s, allowed=("Mathlib",), definitions_only=False):
    demand(not FORBIDDEN.search(s), "forbidden declaration or escape")
    lines = re.findall(r"(?m)^import[ \t]+(\w+)[ \t]*$", s)
    demand(tuple(lines) == allowed and len(re.findall(r"\bimport\b", s)) == len(lines),
           "import restriction")
    if definitions_only:
        demand(re.findall(r"(?m)^(?:inductive|def) +(\w+)", s) ==
               ["WeightedWord", "WeightedPath", "Endpoints"], "word definitions")
    else:
        demand(bool(re.search(r"(?m)^(?:private )?(?:theorem|lemma) +\S+", s)),
               "missing proof declaration")
    demand(not re.search(r"[\u200b-\u200f\u202a-\u202e\u2066-\u2069\ufeff]", s),
           "hidden source character")


def audit_modules():
    files = {f.relative_to(ROOT).as_posix(): f for f in ROOT.rglob("*.lean")
             if f.relative_to(ROOT).parts[0] not in ("refs", ".lake", ".git")}
    demand({"BorsukIncidence.lean", "BorsukProjectors.lean"} <= files.keys(),
           "missing Borsuk module")
    demand(files.keys() == PINS.keys(), "module inventory")
    verified = {"Mathlib"}
    for module, deps in IMPORTS.items():
        demand(deps and set(deps) <= verified, "module dependencies")
        verified.add(module)
    demand({p.stem for p in files.values()} == IMPORTS.keys(), "unreviewed import rules")

    def verify_pinned(name, raw):
        demand(sha256(raw).hexdigest() == PINS[name], "changed theorem")

    for name, path in files.items():
        demand(path.is_file() and not path.is_symlink(), "irregular module")
        data = path.read_bytes()
        source_checks(data.decode("utf-8"), IMPORTS[path.stem], name == "RamseyWords.lean")
        verify_pinned(name, data)
    text = files["BorsukIncidence.lean"].read_text(encoding="utf-8")
    demand("theorem Twofold.obstruction" in text and "2 ≤ hits p t" in text,
           "incidence conclusion")
    for injection in ("theorem bad : False := by sorry", "axiom bad : False",
                      "example : True := by admit", "example : True := by native_decide",
                      "example : True := by exact?", "example : True := by apply?"):
        reject("forbidden declaration or escape", lambda: source_checks(text + "\n" + injection))
    reject("import restriction", lambda: source_checks("import Extra\n" + text))
    reject("import restriction", lambda: source_checks(text, ("BorsukIncidence",)))
    reject("hidden source character", lambda: source_checks(text + "\u202e"))
    reject("forbidden declaration or escape", lambda: source_checks(text + "\nunsafe def hidden := 1"))
    name = "BorsukIncidence.lean"
    replacement = files[name].read_bytes().replace("2 ≤ hits p t".encode(), "1 ≤ hits p t".encode(), 1)
    reject("changed theorem", lambda: verify_pinned(name, replacement))
    for m, before, after in (
            ("RamseyCompletion.lean", "< ε", "≤ ε"),
            ("RamseyPermutations.lean", "h : BalancedRows a", "h : Ramsey a"),
            ("RamseyBudget.lean", "L.length - (1 : ℝ)", "L.length - (2 : ℝ)"),
            ("BorsukExtension.lean", "0 < rangeWeight hf A i", "0 ≤ rangeWeight hf A i")):
        raw = files[m].read_bytes()
        changed = raw.replace(before.encode(), after.encode(), 1)
        demand(raw != changed, "mutation site")
        reject("changed theorem", lambda: verify_pinned(m, changed))
    graph = "CliqueFreeLog.lean"
    weakened = files[graph].read_bytes().replace("2 ≤ averageDegree G".encode(),
                                               "2 < averageDegree G".encode(), 1)
    reject("changed theorem", lambda: verify_pinned(graph, weakened))
    words = files["RamseyWords.lean"].read_text(encoding="utf-8")
    reject("word definitions", lambda: source_checks(words.replace("def Endpoints", "def Other"),
                                                     definitions_only=True))
    reject("missing proof declaration", lambda: source_checks("import Mathlib\ndef X := 0"))
    return len(files)


def main():
    print("Reference checks:", compare_refs())
    boundary_cases()
    designs = six_systems()
    print("Projector representatives:", projectors())
    print("Six-label systems:", len(designs))
    print("Partner minima 0 and 1:", partners(designs))
    print("Incidence rows:", incidence_search(designs), "completions: 0")
    print("Diamond edge, triangle and deletion sums:", graph_checks())
    print("Labeled graphs:", small_graphs())
    split_checks()
    growth_seed()
    fraction_order()
    diagonal_caps()
    minor_sweep()
    six_translations()
    spectral_checks()
    completion_checks()
    fit_checks()
    square_action_checks()
    degree_extremes()
    perturbations()
    signed_stencil()
    affine_rows()
    print("Ordered rational triples:", line_obstructions())
    print("Switch cases:", scale_checks())
    print("Field checks passed, simplex palettes tested:", tensor_checks())
    print("Spectral split, affine rows, group corrections and orbit costs passed.")
    print("Lean sources (static):", audit_modules())
    print("Finite invariants and rejection controls passed.")


if __name__ == "__main__":
    main()
