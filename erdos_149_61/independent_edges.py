"""Rebuild the hosts and optimise directly on compatible pairs of edges."""

from itertools import combinations_with_replacement, pairwise


def _host(codes, c, d, e, extra=()):
    # Number vertices along the deleted walks, then complete consecutive parts.
    parts = [[], []]
    holes = set()
    start = 0
    for code in codes:
        size = 2 * (code - 100) if code > 100 else abs(code)
        walk = range(start, start + size)
        for offset, vertex in enumerate(walk):
            parts[(offset + (code < 0)) % 2].append(vertex)
        holes.update(pairwise(walk))
        if code > 100:
            holes.add((walk[0], walk[-1]))
        start += size
    for size in (c, d, e):
        parts.append(range(start, start + size))
        start += size
    offset = len(parts[0]) + len(parts[1])
    for length in extra:
        for k in range(length):
            holes.add((offset + k, offset + c + k))
            holes.add((offset + k, offset + c + (k + 1) % length))
        offset += length
    edges = []
    stars = [0] * start
    for left, right in pairwise(parts + parts[:1]):
        for u in left:
            for v in right:
                if (min(u, v), max(u, v)) in holes:
                    continue
                bit = 1 << len(edges)
                edges.append((u, v))
                stars[u] |= bit
                stars[v] |= bit

    # A site is forbidden if either endpoint is on, or next to, our edge.
    forbidden = stars.copy()
    for u, v in edges:
        forbidden[u] |= stars[v]
        forbidden[v] |= stars[u]
    full = (1 << len(edges)) - 1
    graph = [full & ~(forbidden[u] | forbidden[v]) for u, v in edges]
    return graph, max(star.bit_count() for star in stars)


def _indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _components(graph):
    unseen = (1 << len(graph)) - 1
    while unseen:
        todo = unseen & -unseen
        found = 0
        while todo:
            bit = todo & -todo
            found |= bit
            todo = (todo | graph[bit.bit_length() - 1]) & ~found
        unseen ^= found
        yield found


def _double_matching(graph, block):
    """Maximum matching of the bipartite double cover, by augmenting paths."""
    owner = {}
    free = block

    def insert(u):
        nonlocal seen, free
        available = graph[u] & free
        if available:
            v = next(_indices(available))
            owner[v] = u
            free ^= 1 << v
            return True
        for v in _indices(graph[u]):
            if (1 << v) & seen:
                continue
            seen |= 1 << v
            if insert(owner[v]):
                owner[v] = u
                return True
        return False

    for u in _indices(block):
        seen = 0
        insert(u)

    # Verify optimality with a vertex cover of the same size.
    left = block
    for v, u in owner.items():
        if not (graph[u] & (1 << v)) or not (left & (1 << u)):
            raise ValueError("invalid double cover matching")
        left ^= 1 << u
    right = 0
    while True:
        before = left
        for u in _indices(left):
            right |= graph[u]
        for v in _indices(right):
            if v not in owner:
                raise ValueError("uncovered augmenting path")
            left |= 1 << owner[v]
        if before == left:
            break
    if (block ^ left).bit_count() + right.bit_count() != len(owner):
        raise ValueError("matching and cover disagree")
    return len(owner)


def _find_pairs(graph, available, target):
    """Can disjoint compatible pairs realise this many savings?"""
    if not target:
        return True
    if available.bit_count() < 2 * target:
        return False

    def degree(u):
        return (graph[u] & available).bit_count()

    u = min(_indices(available), key=degree)
    rest = available ^ (1 << u)
    for v in sorted(_indices(graph[u] & rest), key=degree):
        if _find_pairs(graph, rest ^ (1 << v), target - 1):
            return True
    return _find_pairs(graph, rest, target)


def _bipartite(graph, block):
    red = block & -block
    blue = 0
    queue = red
    while queue:
        layer = 0
        for v in _indices(queue):
            layer |= graph[v]
        if layer & red:
            return False
        queue = layer & ~blue
        red, blue = blue | queue, red
    return True


def _costs(graph):
    integral = len(graph)
    doubled = 2 * integral
    for block in _components(graph):
        if block.bit_count() == 1:
            continue
        triangle = any(
            graph[u] & graph[v] for u in _indices(block) for v in _indices(graph[u])
        )
        if triangle:
            if block.bit_count() != 3:
                raise ValueError("unexpected component containing a triple")
            integral -= 2
            doubled -= 4
            continue
        # A fractional colouring can trim excess coverage to equality.
        # Its savings then equal fractional matching. Splitting a matching
        # of the double cover in half attains the optimum, since any fractional
        # matching can also be copied in both directions against the cover.
        optimum = _double_matching(graph, block)
        doubled -= optimum
        # For bipartite components the double cover splits into two copies.
        if _bipartite(graph, block):
            if optimum % 2:
                raise ArithmeticError("odd bipartite double matching")
        elif not _find_pairs(graph, block, optimum // 2):
            raise ValueError("failed to realise rounded matching bound")
        integral -= optimum // 2
    return integral, doubled


def compute():
    """Return the independent finite table in certificate order."""
    cases = [[k] for k in range(2, 15)] + [[k] for k in range(102, 112)]
    choices = [1, -1, 2, 3, -3, 4, 5, -5, 6, 102, 103, 104, 105]
    cases.extend(
        [i, j] for i, j in combinations_with_replacement(choices, 2) if i != j or abs(i) != 1
    )
    cases.extend(
        [[105, 105, 105], [1, -1, 5, -7, 105], [103, 103, 103, 104], [105, 107, 109]]
    )
    rows = []
    for codes in cases:
        for c, d, e in ((1, 2, 3), (3, 1, 1), (2, 3, 2)):
            graph, delta = _host(codes, c, d, e)
            rows.append([codes, c, d, e, len(graph), delta, *_costs(graph)])
    return rows


def _exterior_savings(allowed, c, e):
    """Match the individual exterior edges, one alternating path at a time."""
    mate = {}

    def augment(x):
        for b_vertex in allowed[x // e]:
            for y in range(c * b_vertex, c * (b_vertex + 1)):
                if y in visited:
                    continue
                visited.add(y)
                if y not in mate or augment(mate[y]):
                    mate[y] = x
                    return True
        return False

    for x in range(len(allowed) * e):
        visited = set()
        augment(x)
    return len(mate)


def _links(rows, cols):
    """For each labelled link, record its holes, degrees and full rectangles."""
    all_cols = (1 << cols) - 1
    for pattern in range(1 << (rows * cols)):
        masks = [(pattern >> (x * cols)) & all_cols for x in range(rows)]
        holes = [tuple(_indices(mask ^ all_cols)) for mask in masks]
        max_row = max(mask.bit_count() for mask in masks)
        max_col = max(sum((mask >> y) & 1 for mask in masks) for y in range(cols))
        widths = [0] * (rows + 1)
        for subset in range(1, 1 << rows):
            common = all_cols
            for x in _indices(subset):
                common &= masks[x]
            k = subset.bit_count()
            widths[k] = max(widths[k], common.bit_count())
        yield pattern.bit_count(), holes, max_row, max_col, widths


def _has_extremiser(left, right, e, delta):
    """Test each rotation of the usual extremal pentagon in the given parts."""
    half = delta // 2
    larger = delta - half
    classic = [larger, larger, half, half, half]
    for shift in range(5):
        x, y, z, u, v = classic[shift:] + classic[:shift]
        if y < len(left) and z < len(right) and v <= e and left[y] >= x and right[z] >= u:
            return True
    return False


def independent_exterior():
    """Exhaust unrestricted patterns on small links, counting each labelling."""
    trace = bytearray()
    rows = []
    for a in range(1, 5):
        for b in range(1, 5):
            if a * b > 12:
                continue
            total = equalities = palette_sum = degree_sum = 0
            for p, holes, max_a, max_b, widths in _links(a, b):
                # Transpose the pentagon so that the first link runs B to A,
                # and its other variable link is the complete E to D link.
                for c in range(1, 4):
                    for e in range(1, 4):
                        cost = p + a * e + b * c
                        cost -= _exterior_savings(holes, c, e)
                        for d in range(1, 4):
                            delta = max(max_a + e, max_b + c, b + d, c + e, a + d)
                            palette = cost + d * (c + e)
                            bound = delta**2 + (delta // 2) ** 2
                            tight = _has_extremiser(widths, [d] * (e + 1), c, delta)
                            if palette > bound or (palette == bound) != tight:
                                raise ValueError((a, b, c, d, e, holes, palette, delta))
                            trace.extend([delta, palette])
                            total += 1
                            equalities += int(tight)
                            palette_sum += palette
                            degree_sum += delta
            rows.append([a, b, total, equalities, palette_sum, degree_sum])
    return rows, bytes(trace)


def independent_two_links():
    """Match BC sites into EA and DE sites, checking the sharp cases as well."""
    links = {(i, j): list(_links(i, j)) for i in range(1, 4) for j in range(1, 4)}
    trace = bytearray()
    rows = []
    for a in range(1, 4):
        for b in range(1, 4):
            for c in range(1, 4):
                for d in range(1, 4):
                    if a * b + c * d > 11:
                        continue
                    count = tight_count = cost_sum = degree_sum = 0
                    for p, ba_holes, ba, ab, left in links[b, a]:
                        for q, cd_holes, cd, dc, right in links[c, d]:
                            allowed = [
                                u + tuple(a + i for i in v)
                                for u in ba_holes
                                for v in cd_holes
                            ]
                            for e in range(1, 4):
                                delta = max(ab + e, ba + c, cd + b, dc + e, a + d)
                                cost = p + q + b * c + (a + d) * e
                                cost -= _exterior_savings(allowed, e, 1)
                                bound = delta**2 + (delta // 2) ** 2
                                tight = _has_extremiser(left, right, e, delta)
                                if cost > bound or (cost == bound) != tight:
                                    raise ValueError(
                                        (
                                            a,
                                            b,
                                            c,
                                            d,
                                            e,
                                            ba_holes,
                                            cd_holes,
                                            cost,
                                            bound,
                                            tight,
                                        )
                                    )
                                trace.extend([delta, cost])
                                count += 1
                                tight_count += int(tight)
                                cost_sum += cost
                                degree_sum += delta
                    rows.append([a, b, c, d, count, tight_count, cost_sum, degree_sum])
    return rows, bytes(trace)


def balanced():
    rows = []
    families = [[3], [5], [6], [3, 5], [5, 5]]
    for first in families:
        for second in families:
            a, c = sum(first), sum(second)
            cut = (a * c) // (a + c)
            for e in [cut, cut + 1, min(a, c) + 2, min(a, c) + 6]:
                graph, delta = _host([100 + m for m in first], c, c, e, second)
                rows.append([first, second, e, delta, *_costs(graph)])
    return rows
