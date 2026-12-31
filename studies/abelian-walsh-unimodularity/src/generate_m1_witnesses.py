"""Generate the M1 witness files. Exact integer and GF(2) arithmetic only.

This producer shares no code with verify_m1_abelian_walsh.py. Where a second method exists it uses it: regularity by
Tutte's excluded minors (the verifier signs and counts), family membership by rule reductions (the verifier builds a
totally unimodular certificate), connectivity of the hubs by an element-level search with direct GF(2) rank.
The files it writes are witnesses. The verifier recomputes every claim in them.

Every search here runs through its cases in a fixed lexicographic order. There is no random or pseudo-random step.
Grading is the job of the verifier alone, so this program writes raw witnesses only."""
import itertools
import json
import sys
from pathlib import Path

PROTECTED = ("m1_lean_receipt.json", "m1_tandem_provenance.json", "m1_ant_router_log.json")
OUTPUTS = ("m1_excluded_minors.json", "m1_abelian_2groups.json", "m1_steiner_hubs.json")
GROUP_NAMES = ("1", "2", "11", "3", "21", "111", "4", "31", "22", "211", "1111")


def need(cond, what):
    if not cond:
        raise RuntimeError(what)


def ones(mask):
    out = []
    i = 0
    while mask >> i:
        if mask >> i & 1:
            out.append(i)
        i += 1
    return out


def bitset(points):
    out = 0
    for p in points:
        out |= 1 << p
    return out


def odd(v):
    return v.bit_count() & 1


def gcd2(a, b):
    a, b = abs(a), abs(b)
    while a:
        a, b = b - (b // a) * a, a
    return b


def echelon(vectors):
    pivot = {}
    for v in vectors:
        while v:
            h = v.bit_length() - 1
            if h not in pivot:
                pivot[h] = v
                break
            v ^= pivot[h]
    order = sorted(pivot, reverse=True)
    for h in order:
        for g in order:
            if g != h and pivot[g] >> h & 1:
                pivot[g] ^= pivot[h]
    return tuple(pivot[h] for h in order)


def rank2(vectors):
    return len(echelon(vectors))


# ----------------------------------------------------------------------------- Walsh side


def walsh(k, points):
    return [[-1 if odd(s & x) else 1 for x in range(1 << k)] for s in points]


def reduce_at(rows, order):
    """Integer Gauss-Jordan with exact division: basis columns, their determinant up to sign, and d times the result."""
    mat = [row[:] for row in rows]
    basis = []
    last = 1
    for col in order:
        level = len(basis)
        if level == len(mat):
            break
        for r in range(level, len(mat)):
            if mat[r][col]:
                mat[level], mat[r] = mat[r], mat[level]
                break
        else:
            continue
        piv = mat[level][col]
        for r in range(len(mat)):
            if r != level:
                factor = mat[r][col]
                mat[r] = [(piv * u - factor * v) // last for u, v in zip(mat[r], mat[level])]
        last = piv
        basis.append(col)
    return basis, last, mat


def small_det(m):
    a = [row[:] for row in m]
    n = len(a)
    last = 1
    sign = 1
    for i in range(n - 1):
        if not a[i][i]:
            for r in range(i + 1, n):
                if a[r][i]:
                    a[i], a[r] = a[r], a[i]
                    sign = -sign
                    break
            else:
                return 0
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                a[r][c] = (a[r][c] * a[i][i] - a[r][i] * a[i][c]) // last
        last = a[i][i]
    return sign * a[n - 1][n - 1]


def walk(rows, start, goal):
    """Exchange start into goal one column at a time and stop where |det| first changes."""
    basis, d, mat = reduce_at(rows, sorted(start))
    for _ in range(len(basis)):
        move = None
        for i, b in enumerate(basis):
            if b in goal:
                continue
            for x in goal:
                if x not in basis and mat[i][x]:
                    move = (i, x)
                    break
            if move:
                break
        need(move is not None, "exchange walk stalled")
        i, x = move
        swapped = basis[:i] + [x] + basis[i + 1:]
        if abs(mat[i][x]) != abs(d):
            g = 0
            for v in mat[i]:
                g = gcd2(g, v)
            sign = 1 if d > 0 else -1
            return {
                "cols_a": sorted(basis), "cols_b": sorted(swapped), "det_a": abs(d), "det_b": abs(mat[i][x]),
                "circuit": [sign * v // g for v in mat[i]],
            }
        basis, d, mat = reduce_at(rows, sorted(swapped))
    raise RuntimeError("determinant never changed")


def large_minor(unit):
    """Rows and columns of a square submatrix with |det| > 1 in a 0, 1, -1 matrix, or None.

    It goes through all square submatrices with even row and column sums, by size and then in lexicographic order. If the
    matrix is not totally unimodular, a smallest square submatrix with |det| > 1 has even sums (Camion), so it is met."""
    width = len(unit[0])
    support = [bitset([j for j in range(width) if row[j]]) for row in unit]
    for size in range(2, min(len(unit), width) + 1):
        for I in itertools.combinations(range(len(unit)), size):
            columns = [j for j in range(width) if not odd(bitset([i for i in I if support[i] >> j & 1]))]
            for J in itertools.combinations(columns, size):
                chosen = bitset(J)
                if not any(odd(support[i] & chosen) for i in I):
                    if abs(small_det([[unit[i][j] for j in J] for i in I])) > 1:
                        return I, J
    return None


def unequal_minors(k, mask):
    """Two bases with different |det|. The columns of the first basis turn H_S into a fundamental matrix. Either one of
    its entries is not 0, 1 or -1, or one of its even minors has absolute value at least two."""
    N = 1 << k
    rows = walsh(k, ones(mask))
    basis, d, mat = reduce_at(rows, range(N))
    for i, line in enumerate(mat):
        for x in range(N):
            if line[x] and abs(line[x]) != abs(d):
                return walk(rows, basis, basis[:i] + [x] + basis[i + 1:])
    free = [x for x in range(N) if x not in basis]
    unit = [[line[x] // d for x in free] for line in mat]
    found = large_minor(unit)
    need(found is not None, "no unequal minors found")
    I, J = found
    return walk(rows, basis, [b for i, b in enumerate(basis) if i not in I] + [free[j] for j in J])


def squeeze(v, h):
    return (v & ((1 << h) - 1)) | ((v >> (h + 1)) << h)


def member(k, s, memo):
    """Membership in the five-rule family by reductions: supporting hyperplane, period, complementary axes."""
    N = 1 << k
    full = (1 << N) - 1
    if s == 0 or s == full or k < 2:
        return True
    if (k, s) in memo:
        return memo[(k, s)]
    memo[(k, s)] = member_step(k, s, memo)
    return memo[(k, s)]


def member_step(k, s, memo):
    N = 1 << k
    full = (1 << N) - 1
    for a in (s, full ^ s):
        pts = ones(a)
        for u in range(1, N):
            if len({odd(u & x) for x in pts}) == 1:
                h = u.bit_length() - 1
                return member(k - 1, bitset([squeeze(x ^ pts[0], h) for x in pts]), memo)
    pts = ones(s)
    for t in range(1, N):
        if all(s >> (x ^ t) & 1 for x in pts):
            h = (t & -t).bit_length() - 1
            return member(k - 1, bitset([squeeze(x ^ t if x >> h & 1 else x, h) for x in pts]), memo)
    for a in (s, full ^ s):
        pts = ones(a)
        for c in pts:
            v = {x ^ c for x in pts}
            d = min(v - {0}, default=0)
            left = {y for y in v if y ^ d in v}
            right = (v - left) | {0}
            if len(left) > 1 and len(right) > 1 and len(left) * len(right) == N:
                if all(x ^ y in part for part in (left, right) for x in part for y in part):
                    if rank2(list(left | right)) == k:
                        return True
    return False


def byte_maps(images):
    out = []
    for base in range(0, len(images), 8):
        table = [0]
        for x in range(base, min(base + 8, len(images))):
            table += [t | (1 << images[x]) for t in table]
        out.append(table)
    return out


def act(maps, mask):
    out = 0
    for table in maps:
        out |= table[mask & 255]
        mask >>= 8
    return out


def closure_orbits(masks, maps):
    left = set(masks)
    out = []
    for start in sorted(masks):
        if start not in left:
            continue
        left.discard(start)
        queue = [start]
        for m in queue:
            for t in maps:
                y = act(t, m)
                if y in left:
                    left.discard(y)
                    queue.append(y)
        out.append((start, len(queue)))
    return out


def matches(C, D):
    n = len(C)
    seen = {}
    for c in C:
        seen[c] = seen.get(c, 0) + 1
    order = sorted(range(n), key=lambda x: seen[C[x]])
    origin = order[0]
    span = [origin]
    wants = []
    for b in order:
        if b not in span:
            add = [x ^ origin ^ b for x in span]
            wants.append([C[x] for x in add])
            span += add
    where = {}
    for x, c in enumerate(D):
        where.setdefault(c, []).append(x)

    def grow(i, image):
        if i == len(wants):
            return True
        for y in where.get(wants[i][0], []):
            if y not in image:
                add = [x ^ y ^ image[0] for x in image]
                if [D[x] for x in add] == wants[i] and grow(i + 1, image + add):
                    return True
        return False

    return any(grow(0, [x]) for x in where.get(C[origin], []))


def colours_of(k, s, planes):
    N = 1 << k
    r = s.bit_count()
    acc = [0] * N
    for h in planes:
        a = (s & h).bit_count()
        yes, no = 1 << (k * a), 1 << (k * (r - a))
        for x in range(N):
            acc[x] += yes if h >> x & 1 else no
    return [2 * w + (s >> x & 1) for x, w in enumerate(acc)]


def orbit_list(k):
    """Affine orbits of subsets of F_2^k with sizes, grown one point at a time and complemented."""
    N = 1 << k
    full = (1 << N) - 1
    planes = [bitset([x for x in range(N) if not odd(x & t)]) for t in range(1, N)]
    level = [(0, 1)]
    layers = [level]
    choose = 1
    for r in range(1, N // 2 + 1):
        buckets = {}
        for s, w in level:
            for x in ones(full ^ s):
                child = s | (1 << x)
                col = colours_of(k, child, planes)
                bucket = buckets.setdefault(tuple(sorted(col)), [])
                for entry in bucket:
                    if matches(col, entry[1]):
                        entry[2] += w
                        break
                else:
                    bucket.append([child, col, w])
        level = [(e[0], e[2] // r) for bucket in buckets.values() for e in bucket]
        choose = choose * (N - r + 1) // r
        need(sum(w for _, w in level) == choose, "orbit mass")
        layers.append(level)
    out = [pair for layer in layers for pair in layer]
    out += [(full ^ s, w) for layer in layers[:-1] for s, w in layer]
    need(sum(w for _, w in out) == 1 << N, "total orbit mass")
    return out


# ----------------------------------------------------------------------------- binary matroid side


def add_table(name):
    widths = [int(c) for c in name]
    orders = [1 << w for w in widths]
    elems = [()]
    for order in orders:
        elems = [e + (v,) for v in range(order) for e in elems]
    index = {e: i for i, e in enumerate(elems)}
    table = []
    for a in elems:
        row = []
        for b in elems:
            row.append(index[tuple(u + v - o if u + v >= o else u + v for u, v, o in zip(a, b, orders))])
        table.append(tuple(row))
    return tuple(table)


def all_subgroups(G):
    found = {frozenset([0])}
    frontier = [frozenset([0])]
    for H in frontier:
        for x in range(len(G)):
            if x not in H:
                K = set(H)
                queue = list(K)
                for y in queue:
                    z = G[y][x]
                    if z not in K:
                        K.add(z)
                        queue.append(z)
                for y in list(K):
                    for h in H:
                        K.add(G[y][h])
                K = frozenset(K)
                if K not in found:
                    found.add(K)
                    frontier.append(K)
    return sorted(found, key=lambda H: (len(H), sorted(H)))


def classes_of(G, H):
    out = []
    done = set()
    for x in range(len(G)):
        if x not in done:
            C = sorted(G[x][h] for h in H)
            done.update(C)
            out.append(C)
    return out


def sub_table(G, members):
    pos = {x: i for i, x in enumerate(members)}
    return tuple(tuple(pos[G[x][y]] for y in members) for x in members)


def quo_table(G, classes):
    pos = {x: i for i, C in enumerate(classes) for x in C}
    return tuple(tuple(pos[G[A[0]][B[0]]] for B in classes) for A in classes)


def family_of(G, memo):
    """The generalized family as subsets of the group."""
    n = len(G)
    full = (1 << n) - 1
    if n == 1:
        return {0, 1}
    if G in memo:
        return memo[G]
    out = set()
    subs = all_subgroups(G)
    for H in subs:
        if 2 * len(H) == n:
            members = sorted(H)
            for b in family_of(sub_table(G, members), memo):
                for C in classes_of(G, H):
                    out.add(bitset([G[C[0]][members[i]] for i in ones(b)]))
        if len(H) == 2:
            classes = classes_of(G, H)
            for b in family_of(quo_table(G, classes), memo):
                out.add(bitset([x for i in ones(b) for x in classes[i]]))
    for A, B in itertools.combinations(subs, 2):
        if len(A) >= 4 and len(B) >= 4 and len(A) * len(B) == n and A & B == {0}:
            out.update(bitset([G[t][x] for x in A | B]) for t in range(n))
    out |= {full ^ s for s in out}
    memo[G] = out
    return out


def group_autos(G, name):
    """A few automorphisms that generate a large group: images of one generator changed, or two generators swapped."""
    n = len(G)
    widths = [int(c) for c in name]
    gens = [1 << sum(widths[:i]) for i in range(len(widths))]
    out = []
    group = {tuple(range(n))}
    trials = [gens[:i] + [x] + gens[i + 1:] for i in range(len(gens)) for x in range(1, n)]
    for i, j in itertools.combinations(range(len(gens)), 2):
        swapped = list(gens)
        swapped[i], swapped[j] = swapped[j], swapped[i]
        trials.append(swapped)
    for images in trials:
        perm = [0]
        for w, g in zip(widths, images):
            multiples = [0]
            for _ in range((1 << w) - 1):
                multiples.append(G[multiples[-1]][g])
            if G[multiples[-1]][g]:
                break
            perm = [G[v][s] for s in multiples for v in perm]
        if len(perm) != n or len(set(perm)) != n or tuple(perm) in group:
            continue
        out.append(perm)
        queue = list(group)
        for q in queue:
            for p in out:
                r = tuple(p[v] for v in q)
                if r not in group:
                    group.add(r)
                    queue.append(r)
    return out


def has_fano(basis, n):
    """Tutte side: a binary matroid has an F7 minor iff contracting some flat of corank 3 leaves all 7 nonzero points."""
    r = len(basis)
    if r < 3:
        return False
    cols = [bitset([i for i, row in enumerate(basis) if row >> j & 1]) for j in range(n)]
    distinct = sorted({c for c in cols if c})
    flats = set()
    for chosen in itertools.combinations(distinct, r - 3):
        base = echelon(chosen)
        if len(base) != r - 3 or base in flats:
            continue
        flats.add(base)
        images = set()
        for c in distinct:
            for b in base:
                if c >> (b.bit_length() - 1) & 1:
                    c ^= b
            if c:
                images.add(c)
        if len(images) == 7:
            return True
    return False


def orthogonal(n, basis):
    pivots = {b.bit_length() - 1: b for b in basis}
    return echelon([
        (1 << j) | bitset([h for h, b in pivots.items() if b >> j & 1]) for j in range(n) if j not in pivots
    ])


def tutte_regular(basis, n):
    """Binary and no F7 and no F7 dual minor (Tutte 1958)."""
    return not has_fano(basis, n) and not has_fano(orthogonal(n, basis), n)


def grown_spaces(G, name, marker, top):
    """Translation-invariant binary spaces, one automorphism orbit at a time: (representative, members)."""
    size = len(G)
    n = size + marker
    widths = [int(c) for c in name]
    fixed = list(range(size, n))
    shifts = [byte_maps([G[1 << sum(widths[:i])][x] for x in range(size)] + fixed) for i in range(len(widths))]
    autos = [byte_maps(p + fixed) for p in group_autos(G, name)]
    out = [((), [()])]
    reps = [()]
    for _ in range(top):
        seen = set()
        fresh = []
        for base in reps:
            span = echelon(base)
            heads = {b.bit_length() - 1: b for b in span}

            def rest(v):
                for h, b in heads.items():
                    if v >> h & 1:
                        v ^= b
                return v

            table = {}
            kernel = []
            for x in range(n):
                if x in heads:
                    continue
                v = 1 << x
                img = 0
                for i, maps in enumerate(shifts):
                    img |= rest(v ^ act(maps, v)) << (i * n)
                while img:
                    h = img.bit_length() - 1
                    if h not in table:
                        table[h] = (img, v)
                        break
                    img, v = img ^ table[h][0], v ^ table[h][1]
                if not img:
                    kernel.append(v)
            for pattern in range(1, 1 << len(kernel)):
                v = 0
                for i, w in enumerate(kernel):
                    if pattern >> i & 1:
                        v ^= w
                child = echelon(list(span) + [v])
                if child in seen:
                    continue
                seen.add(child)
                members = [child]
                for space in members:
                    for maps in autos:
                        image = echelon([act(maps, w) for w in space])
                        if image not in seen:
                            seen.add(image)
                            members.append(image)
                out.append((child, members))
                fresh.append(child)
        reps = fresh
    return out


def theorem2(name, memo):
    G = add_table(name)
    n = len(G)
    total = regular = 0
    for rep, members in grown_spaces(G, name, 0, n):
        total += len(members)
        if tutte_regular(rep, n):
            regular += len(members)
    sets = family_of(G, memo)
    classes = {min(bitset([G[t][x] for x in ones(s)]) for t in range(n)) for s in sets}
    need(len(classes) == regular, "translation classes of the family differ from the regular spaces")
    return total, regular


def half_counts(m, marker):
    name = "1" * m
    G = add_table(name)
    size = 1 << m
    n = size + marker
    total = regular = essential = bad = 0
    for rep, members in grown_spaces(G, name, marker, n // 2):
        total += len(members)
        if not tutte_regular(rep, n):
            continue
        regular += len(members)
        if not marker:
            continue
        dual = orthogonal(n, rep)
        if not all(any(row >> size & 1 for row in space) for space in (rep, dual)):
            continue
        essential += len(members)
        pair = any(
            any(row & 1 for row in space) and all((row & 1) == (row >> a & 1) for row in space)
            for space in (rep, dual) for a in range(1, size)
        )
        bad += 0 if pair else len(members)
    return total, regular, essential, bad


def theorem4(name, memo):
    G = add_table(name)
    n = len(G)
    full = (1 << n) - 1
    family = family_of(G, memo)
    probes = []
    for H in all_subgroups(G):
        if len(H) == 2:
            classes = classes_of(G, H)
            image = [0] * n
            for i, C in enumerate(classes):
                for x in C:
                    image[x] = i
            probes.append((byte_maps(image), family_of(quo_table(G, classes), memo)))
    bad = []
    for s in range(full + 1):
        if s not in family and all(act(t, s) in small and act(t, full ^ s) in small for t, small in probes):
            bad.append(s)
    maps = [byte_maps([G[t][x] for x in range(n)]) for t in range(1, n)] + [byte_maps(p) for p in group_autos(G, name)]
    return len(family), bad, closure_orbits(bad, maps)


# ----------------------------------------------------------------------------- Steiner hubs


FANO = [[0, 1, 3], [1, 2, 4], [2, 3, 5], [3, 4, 6], [4, 5, 0], [5, 6, 1], [6, 0, 2]]
AG23 = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [0, 3, 6], [1, 4, 7], [2, 5, 8],
        [0, 4, 8], [1, 5, 6], [2, 3, 7], [0, 5, 7], [1, 3, 8], [2, 4, 6]]


def build_hub(n, lines):
    width = n + 2 * len(lines)
    labels = []
    columns = []
    for l, (a, b, c) in enumerate(lines):
        for j, (tail, head, private) in enumerate(((a, b, (1, 0)), (b, c, (0, 1)), (c, a, (-1, -1)))):
            for kind in ("x", "y"):
                col = [0] * width
                col[n + 2 * l], col[n + 2 * l + 1] = private
                if kind == "y":
                    col[tail] += 1
                    col[head] -= 1
                labels.append([l, j, kind])
                columns.append(col)
    return labels, columns


def mod2(columns):
    return [bitset([i for i, v in enumerate(c) if v & 1]) for c in columns]


def split_search(binary, order):
    """Assign elements one at a time to two sides with direct GF(2) rank. The connectivity of a restriction is a lower
    bound for the whole, so a branch with value 2 is closed. Returns (nodes, separations found)."""
    nodes = 0
    found = []

    def insert(basis, v):
        for h, b in basis:
            if v >> h & 1:
                v ^= b
        return (basis + [(v.bit_length() - 1, v)], True) if v else (basis, False)

    states = [([], [], [], 0, 0, 0)]
    for e in order:
        v = binary[e]
        fresh = {}
        for left, right, both, rank_both, nl, nr in states:
            both2, up = insert(both, v)
            for side in (0, 1):
                l2, r2 = left, right
                if side == 0:
                    l2 = insert(left, v)[0]
                else:
                    r2 = insert(right, v)[0]
                if len(l2) + len(r2) - (rank_both + up) > 1:
                    continue
                key = (echelon([b for _, b in l2]), echelon([b for _, b in r2]),
                       min(2, nl + (side == 0)), min(2, nr + (side == 1)))
                fresh[key] = (l2, r2, both2, rank_both + up, key[2], key[3])
                nodes += 1
        states = list(fresh.values())
    for left, right, both, rank_both, nl, nr in states:
        lam = len(left) + len(right) - rank_both
        if (nl and nr and lam == 0) or (nl > 1 and nr > 1 and lam == 1):
            found.append(lam)
    return nodes, len(found)


def line_perms(n, lines):
    keep = {frozenset(l) for l in lines}
    partial = [[]]
    for depth in range(n):
        closing = [l for l in lines if max(l) == depth]
        partial = [p + [v] for p in partial for v in range(n) if v not in p
                   and all(frozenset((p + [v])[i] for i in l) in keep for l in closing)]
    return partial


def element_map(lines, labels, sigma):
    edge = {}
    for l, (a, b, c) in enumerate(lines):
        for j, pair in enumerate(((a, b), (b, c), (c, a))):
            edge[frozenset(pair)] = (l, j)
    pos = {(l, j, kind): i for i, (l, j, kind) in enumerate(labels)}
    out = []
    for l, j, kind in labels:
        a, b, c = lines[l]
        tail, head = ((a, b), (b, c), (c, a))[j]
        l2, j2 = edge[frozenset((sigma[tail], sigma[head]))]
        out.append(pos[(l2, j2, kind)])
    return out


def quotient(binary, contract, keep):
    base = echelon([binary[e] for e in contract])
    out = []
    for e in keep:
        v = binary[e]
        for b in base:
            if v >> (b.bit_length() - 1) & 1:
                v ^= b
        out.append(v)
    return out


def as_rows(columns):
    width = max(c.bit_length() for c in columns)
    return echelon([bitset([i for i, c in enumerate(columns) if c >> j & 1]) for j in range(width)])


def hub_record(name, n, lines):
    labels, columns = build_hub(n, lines)
    binary = mod2(columns)
    size = len(columns)
    pos = {(l, j, kind): i for i, (l, j, kind) in enumerate(labels)}
    perms = line_perms(n, lines)
    maps = [element_map(lines, labels, s) for s in perms]
    maps += [[e ^ 1 if labels[e][0] == l else e for e in range(size)] for l in range(len(lines))]
    base = as_rows(binary)
    for p in maps:
        need(as_rows([binary[p[e]] for e in range(size)]) == base, "not an automorphism")
    orbit = [0]
    for e in orbit:
        for p in maps:
            if p[e] not in orbit:
                orbit.append(p[e])
    need(len(orbit) == size, "hub is not element transitive")
    nodes, separations = split_search(binary, list(range(size)))
    need(separations == 0, "hub has a low-order separation")
    xs = [i for i, lab in enumerate(labels) if lab[2] == "x"]
    ys = [i for i, lab in enumerate(labels) if lab[2] == "y"]
    a, b, c = lines[0]
    edge = {}
    for l, (p, q, r) in enumerate(lines):
        for j, pair in enumerate(((p, q), (q, r), (r, p))):
            edge[frozenset(pair)] = (l, j)
    rest = [v for v in range(n) if v not in lines[0]]
    want = as_rows([1, 2, 3, 4, 8, 12, 5, 10, 15])
    minor = None
    for d, e, f in itertools.permutations(rest, 3):
        P = [edge[frozenset(q)] for q in ((a, d), (b, e), (c, f))]
        Q = [edge[frozenset(q)] for q in ((d, e), (e, f), (f, d))]
        contract = sorted([pos[(l, j, "x")] for (l, j) in edge.values() if l != 0] + [pos[(l, j, "y")] for l, j in P])
        keep = [pos[(l, j, "y")] for l, j in Q] + [pos[(0, j, "x")] for j in range(3)] + [pos[(0, j, "y")] for j in range(3)]
        if not set(contract) & set(keep) and as_rows(quotient(binary, contract, keep)) == want:
            minor = {"contract": contract, "keep": keep}
            break
    need(minor is not None, "no M*(K33) minor")
    return {
        "name": name, "n": n, "lines": lines, "elements": size, "rank": rank2(binary),
        "columns": columns,
        "regularity_certificate": "block pivot: private rows are block local, pivot pairs are unimodular, residuals are signed edges",
        "point_automorphisms": perms, "swap_lines": list(range(len(lines))), "orbit_size": len(orbit),
        "three_connectivity": {"method": "exhaustive two-sided assignment with restriction bound", "separations": separations},
        "clique_minor": {"contract": xs, "keep": ys},
        "mstar_k33_minor": minor,
    }


# ----------------------------------------------------------------------------- documents


def type_O(j):
    h = 1 << (j - 1)
    return bitset(list(range(1, h)) + [h])


SPORADIC = [
    ("six_point", 4, [1, 2, 4, 6, 8, 9]),
    ("ten_point", 4, [0, 3, 5, 7, 10, 11, 12, 13, 14, 15]),
    ("eight_point", 4, [0, 1, 2, 3, 4, 6, 8, 9]),
    ("fifteen_point", 5, [0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17, 18]),
    ("seventeen_point", 5, [3, 7, 11, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]),
]


def excluded_minor_document():
    memo = {}
    orbit_rows = []
    reps5 = []
    for k in range(1, 6):
        orbits = orbit_list(k)
        safe = [member(k, s, memo) for s, _ in orbits]
        orbit_rows.append({
            "k": k, "orbits": len(orbits), "safe_orbits": sum(1 for v in safe if v),
            "safe_sets": sum(w for (_, w), v in zip(orbits, safe) if v),
        })
        if k == 5:
            reps5 = sorted([s, w, 1 if v else 0] for (s, w), v in zip(orbits, safe))
    ideals = []
    for k in range(1, 5):
        total, regular, _, _ = half_counts(k, 0)
        ideals.append({"k": k, "invariant_half": total, "regular_half": regular})
    return {
        "schema": "m1.excluded_minors.v1",
        "ok_types": [{"k": j, "points": ones(type_O(j)), "witness": unequal_minors(j, type_O(j))} for j in range(3, 7)],
        "sporadic_types": [
            {"name": name, "k": k, "points": pts, "witness": unequal_minors(k, bitset(pts))} for name, k, pts in SPORADIC
        ],
        "ideals": ideals,
        "orbits": orbit_rows,
        "k5_orbit_reps": reps5,
    }


def abelian_document():
    memo = {}
    groups = []
    reps = []
    cyclic = []
    total = 0
    for name in GROUP_NAMES:
        invariant, regular = theorem2(name, memo)
        family, bad, orbits = theorem4(name, memo)
        total += regular
        groups.append({"partition": name, "invariant": invariant, "regular": regular, "family_sets": family,
                       "excluded": len(bad), "excluded_orbits": len(orbits)})
        reps += [[name, s, w] for s, w in orbits]
        if len(name) == 1:
            cyclic.append({"order": 1 << int(name), "family": family, "good": family + len(bad),
                           "excluded": len(bad), "excluded_orbits": len(orbits)})
    pointed = []
    for m in (2, 3, 4):
        invariant, regular, essential, bad = half_counts(m, 1)
        pointed.append({"m": m, "invariant": invariant, "regular": regular, "essential_regular": essential,
                        "counterexamples": bad})
    return {
        "schema": "m1.abelian_2groups.v1", "groups": groups, "total_regular": total, "pointed": pointed,
        "cyclic": cyclic, "excluded_orbit_reps": reps,
    }


def hub_document():
    return {"schema": "m1.steiner_hubs.v1",
            "hubs": [hub_record("K7_fano", 7, FANO), hub_record("K9_affine", 9, AG23)]}


def lean_receipt_document(values):
    """The receipt text for values taken from a real Lean replay."""
    record = {"schema": "m1.lean_receipt.v1"}
    record.update(values)
    return json.dumps(record, indent=2) + "\n"


def write_output(data_dir, name, text):
    need(name in OUTPUTS and name not in PROTECTED, "refusing to write " + name)
    data_dir.joinpath(name).write_text(text, encoding="utf-8")


def write_lean_receipt(data_dir, values):
    """Writes a receipt only when none exists. main() calls it for the placeholder only."""
    target = data_dir.joinpath("m1_lean_receipt.json")
    need(not target.exists(), "a Lean receipt already exists")
    target.write_text(lean_receipt_document(values), encoding="utf-8")


def compact(document):
    """One line per record keeps the files readable without floats or unstable ordering."""
    parts = []
    for key, value in document.items():
        if isinstance(value, list) and value:
            body = ",\n".join("    " + json.dumps(v, separators=(",", ":")) for v in value)
            parts.append("  " + json.dumps(key) + ": [\n" + body + "\n  ]")
        else:
            parts.append("  " + json.dumps(key) + ": " + json.dumps(value))
    return "{\n" + ",\n".join(parts) + "\n}\n"


def main():
    args = sys.argv[1:]
    need(all(a == "--placeholder-receipt" for a in args), "usage: generate_m1_witnesses.py [--placeholder-receipt]")
    data_dir = Path(__file__).resolve().parent.parent.joinpath("data")
    excluded = excluded_minor_document()
    print("excluded minors done")
    abelian = abelian_document()
    print("abelian groups done")
    hubs = hub_document()
    print("hubs done")
    write_output(data_dir, "m1_excluded_minors.json", compact(excluded))
    write_output(data_dir, "m1_abelian_2groups.json", compact(abelian))
    write_output(data_dir, "m1_steiner_hubs.json", compact(hubs))
    if args and not data_dir.joinpath("m1_lean_receipt.json").exists():
        write_lean_receipt(data_dir, {"status": "PLACEHOLDER"})
    print("wrote " + " ".join(OUTPUTS))


if __name__ == "__main__":
    main()
