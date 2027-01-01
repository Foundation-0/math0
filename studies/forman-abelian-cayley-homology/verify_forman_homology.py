#!/usr/bin/env python3
"""Check triangle homology for all connected Cayley graphs in the sweep.

Count each inverse-closed generating set once per group, before taking graph
isomorphisms. Compute both ranks even below the curvature bound. Python 3.10+.
"""

from collections import Counter
from itertools import combinations, permutations, product


def check(condition, data):
    if not condition:
        raise ValueError(data)


def factors(limit, previous=1):
    """Invariant factors 1 < d1 | d2 | ... with product at most limit."""
    for d in range(max(2, previous), limit + 1, previous):
        yield (d,)
        for tail in factors(limit // d, d):
            yield (d,) + tail


def abelian(ds):
    elements = list(product(*(range(d) for d in ds)))
    index = {x: i for i, x in enumerate(elements)}
    return [[index[tuple((a + b) % d for a, b, d in zip(x, y, ds))]
             for y in elements] for x in elements]


def dihedral(m):
    """Encode a rotation r^i followed by s^e as i + m*e."""
    return [[(i + (-j if i >= m else j)) % m + m * ((i // m) ^ (j // m))
             for j in range(2 * m)] for i in range(2 * m)]


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def graphs(table):
    """Each orbit under inversion contributes one independent bit."""
    n = len(table)
    orbits = []
    for x in range(1, n):
        y = table[x].index(0)
        check(table[y][x] == 0, (x, y))
        if x <= y:
            orbits.append([(1 << row[x]) | (1 << row[y]) for row in table])

    # In reflected Gray order the bit that changes is the lowest bit of i.
    rows = [0] * n
    for i in range(1, 1 << len(orbits)):
        delta = orbits[(i & -i).bit_length() - 1]
        rows = [a ^ b for a, b in zip(rows, delta)]
        yield rows


def connected(rows):
    # A vertex is seen when queued. Remove it from todo only on expansion.
    seen = todo = 1
    while todo:
        low = todo & -todo
        fresh = rows[low.bit_length() - 1] & ~seen
        seen |= fresh
        todo = (todo ^ low) | fresh
    return seen == (1 << len(rows)) - 1


def triangles(rows):
    # Mask off indices up to each endpoint to enumerate i < j < k once.
    for i, row in enumerate(rows):
        for j in bits(row & (-1 << (i + 1))):
            for k in bits(row & rows[j] & (-1 << (j + 1))):
                yield i, j, k


def rank_binary(boundaries):
    """One bit per edge. Addition in F2 is exclusive or."""
    pivots = {}
    for a, b, c in boundaries:
        v = (1 << a) | (1 << b) | (1 << c)
        while v:
            p = v.bit_length() - 1
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return len(pivots)


def rank_rational(boundaries):
    """Integer elimination. Scaling by any nonzero pivot preserves Q-rank."""
    pivots = {}
    for a, b, c in boundaries:
        v = {a: 1, b: -1, c: 1}
        while v:
            p = max(v)
            if p not in pivots:
                pivots[p] = v
                break
            u = pivots[p]
            scale, factor = u[p], v[p]
            if scale != 1:
                v = {j: scale * x for j, x in v.items()}
            for j, x in u.items():
                value = v.get(j, 0) - factor * x
                if value:
                    v[j] = value
                else:
                    del v[j]
    return len(pivots)


def betti(n, edges, faces):
    # The input is connected. Each pair i < j has edge coordinate n*i + j.
    # The signed boundary of [ijk] is [ij] - [ik] + [jk].
    columns = [(n*i + j, n*i + k, n*j + k) for i, j, k in faces]
    cycles = edges - n + 1
    return cycles - rank_rational(columns), cycles - rank_binary(columns)


def check_cuboctahedron(cube):
    """Identify the Cayley graph of A4 with the line graph of the cube."""
    def compose(g, s):
        return tuple(g[i] for i in s)

    group = [g for g in permutations(range(4))
             if sum(i > j for i, j in combinations(g, 2)) % 2 == 0]
    index = {g: i for i, g in enumerate(group)}
    # Right multiplication by (123), (124) and their inverses, indexed from 0.
    a, b = (1, 2, 0, 3), (1, 3, 2, 0)
    check(compose(a, b) != compose(b, a), "noncommuting generators")
    steps = (a, b, compose(a, a), compose(b, b))
    rows = [sum(1 << index[compose(g, s)] for s in steps) for g in group]
    n = len(rows)
    check(n == 12 and connected(rows), "A4 connectivity")

    # The two cycles fix the fourth and third letters respectively. Their
    # images under g select an even cube vertex and an odd one by complement.
    even = (0, 3, 5, 6)
    labels = [frozenset((even[g[3]], 7 ^ even[g[2]])) for g in group]
    cube_edges = {frozenset((i, j)) for i, row in enumerate(cube) for j in bits(row)}
    check(len(cube_edges) == n and set(labels) == cube_edges, "cube edge bijection")
    line = [sum(1 << j for j, f in enumerate(labels) if e != f and e & f)
            for e in labels]
    check(rows == line, "cuboctahedron adjacency")

    edges = sum(row.bit_count() for row in rows) // 2
    faces = list(triangles(rows))
    check((edges, len(faces)) == (24, 8), "A4 edges and triangles")
    check(all(4 - 2*row.bit_count() + 3*(row & rows[j]).bit_count() == -1
              for row in rows for j in bits(row)), "A4 curvature")
    bq, b2 = betti(n, edges, faces)
    check((bq, b2) == (5, 5), "A4 homology")
    print(f"A4 cuboctahedron V={n} E={edges} T={len(faces)} F=-1 "
          f"beta1(Q)={bq} beta1(F2)={b2}")


def identify(rows, faces):
    """Recognise each family from adjacency alone on a connected graph."""
    n = len(rows)
    closed = [mask | (1 << i) for i, mask in enumerate(rows)]
    twins = Counter(closed)
    t = twins[closed[0]]
    # Equal closed neighbourhoods give cliques with uniform adjacency
    # between them. A connected simple quotient of degree two is a cycle.
    if (len(twins) >= 4 and all(count == t and mask.bit_count() == 3*t
                                for mask, count in twins.items())):
        return "blowup", t

    if n >= 7 and rows[0].bit_count() == 4:
        # Recover the underlying cycle from the edges in two triangles.
        cycle = [sum(1 << j for j in bits(row)
                     if (row & rows[j]).bit_count() == 2) for row in rows]
        if all(row.bit_count() == 2 for row in cycle) and connected(cycle):
            for i, row in enumerate(cycle):
                a, b = bits(row)
                if row | cycle[a] | cycle[b] != closed[i]:
                    break
            else:
                return "square", 1

        if n == 9 and len(faces) == 6:
            # The rows and columns of a 3 by 3 board are six triangles.
            # Each pair of opposite families meets in one cell per pair.
            lines = [set(face) for face in faces]
            horiz = [line for line in lines if line == lines[0] or not line & lines[0]]
            vert = [line for line in lines if line not in horiz]
            if (len(horiz) == 3 and len(set.union(*horiz)) == 9
                    and len(set.union(*vert)) == 9
                    and all(len(a & b) == 1 for a in horiz for b in vert)):
                return "rook", 1
    return "zero", 0


def verify_graph(rows, case, counts):
    n, d = len(rows), rows[0].bit_count()
    faces = list(triangles(rows))
    bq, b2 = betti(n, n * d // 2, faces)
    check(0 <= bq <= b2, (case, bq, b2))
    counts["connected"] += 1
    counts["different"] += bq != b2

    # Left translations carry every edge to one incident at the identity.
    curv = [4 - 2*d + 3*(rows[0] & rows[j]).bit_count() for j in bits(rows[0])]
    q = d + 1
    p = (q + 1) // 3
    for j, value in zip(bits(rows[0]), curv):
        overlap = ((rows[0] | 1) & (rows[j] | (1 << j))).bit_count()
        check((value >= -1) == (overlap >= q - p), (case, j, value, overlap))

    if min(curv) < -1:
        return
    counts["bound"] += 1
    name, t = identify(rows, faces)
    expected = {"blowup": 1, "square": 1, "rook": 4, "zero": 0}[name]
    check(bq == b2 == expected, (case, name, bq, b2, expected))
    counts[name] += 1
    if name != "zero":
        profile = {"blowup": {0: 2*t, 3*t: t - 1},
                   "square": {2: 2, -1: 2}, "rook": {-1: 4}}[name]
        check(Counter(curv) == Counter(profile), (case, name, curv))


def sweep(family, groups):
    counts = Counter()
    for label, table in groups:
        counts["groups"] += 1
        for rows in graphs(table):
            counts["masks"] += 1
            if connected(rows):
                verify_graph(rows, (family, label, rows[0]), counts)
    print(family, *(f"{key}={counts[key]}" for key in
                    ("groups", "masks", "connected", "different", "bound",
                     "zero", "blowup", "square", "rook")))
    return counts


def main():
    # In C4[K2] the first neighbour has the same closed neighbourhood as
    # the origin. The other queued vertices must still be explored.
    twins = [sum(1 << (x ^ e) for e in (1, 2, 3, 4, 5)) for x in range(8)]
    check(connected(twins), "search with equal closed neighbourhoods")

    # A triangulation of the real projective plane distinguishes the ranks.
    plane = [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5),
             (1, 2, 4), (2, 3, 5), (1, 3, 4), (2, 4, 5), (1, 3, 5)]
    check(betti(6, 15, plane) == (0, 1), "rank calibration")

    cube = [sum(1 << (x ^ e) for e in (1, 2, 4)) for x in range(8)]
    check(connected(cube) and not list(triangles(cube)), "cube adjacency")
    check(all(4 - 2*row.bit_count() + 3*(row & cube[j]).bit_count() == -2
              for row in cube for j in bits(row)), "cube curvature")
    edges = sum(row.bit_count() for row in cube) // 2
    check(betti(8, edges, triangles(cube)) == (5, 5), "cube homology")
    print("cube F=-2 beta1(Q)=5 beta1(F2)=5")
    check_cuboctahedron(cube)

    a = sweep("abelian", ((ds, abelian(ds)) for ds in factors(20)))
    b = sweep("dihedral", ((2*m, dihedral(m)) for m in range(3, 11)))
    check(a == Counter(groups=30, masks=41750, connected=39522, different=51,
                       bound=3354, zero=3008, blowup=282, square=58, rook=6), a)
    check(b == Counter(groups=8, masks=46792, connected=46213, different=545,
                       bound=3619, zero=3258, blowup=257, square=104, rook=0), b)
    print("PASS")


if __name__ == "__main__":
    main()
