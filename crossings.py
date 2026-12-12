"""Bit-parallel breadth-first search, direct edge flips and integer identities."""

from fractions import Fraction
from hashlib import sha256
from math import comb


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def lattice(n):
    """Unwired grid and the perpendicular dual edge at each midpoint.

    A dual vertex (x, y) sits at (x + 1/2, y - 1/2) in primal coordinates.
    Enumerate in geometric order, then sort by the configuration bit index.
    """
    pairs = {}
    width = 2 * n - 1
    for y in range(n):
        for x in range(n):
            pairs[x * width + y] = (
                ((x, y), (x + 1, y)),
                ((x, y), (x, y + 1)),
            )
    for y in range(n - 1):
        for x in range(1, n):
            pairs[(x - 1) * width + n + y] = (
                ((x, y), (x, y + 1)),
                ((x - 1, y + 1), (x, y + 1)),
            )
    m = n**2 + (n - 1)**2
    primal, dual = zip(*(pairs[i] for i in range(m)))
    reflected = [((a[1], a[0]), (b[1], b[0])) for a, b in dual]
    require(set(reflected) == set(primal), "dual geometry")
    return primal, dual, [primal.index(e) for e in reflected]


def planes(bits):
    """Construct one bit per assignment, partitioned by Hamming weight."""
    variables = []
    ranks = [1]
    for i in range(bits):
        offset = 1 << i
        variables = [v | (v << offset) for v in variables]
        variables.append(((1 << offset) - 1) << offset)
        ranks = [u | (v << offset) for u, v in zip(ranks + [0], [0] + ranks)]
    full = (1 << (1 << bits)) - 1
    require(sum(ranks) == full and
            [r.bit_count() for r in ranks] == [comb(bits, i) for i in range(bits + 1)],
            "rank masks")
    return full, variables, ranks


def bfs(edges, states, sources, targets, full):
    """Synchronous BFS. The bits reaching v for the first time at distance d
    are its frontier. A single integer operation advances many assignments.
    """
    adj = {}
    for (u, v), mask in zip(edges, states, strict=True):
        if mask:
            adj.setdefault(u, []).append((v, mask))
            adj.setdefault(v, []).append((u, mask))
    seen = dict.fromkeys(sources, full)
    frontier = seen.copy()
    while frontier:
        following = {}
        for u, active in frontier.items():
            for v, mask in adj.get(u, ()):
                reach = active & mask
                if reach:
                    old = seen.get(v, 0)
                    new = reach & (full ^ old)
                    if new:
                        following[v] = following.get(v, 0) | new
                        seen[v] = old | new
        frontier = following
    crossed = 0
    for target in targets:
        crossed |= seen.get(target, 0)
    return crossed


def compare(primal, dual, reference, full):
    require(primal == reference, "BFS and union-find disagree")
    require(primal ^ dual == full, "crossing alternative failed")


def exhaustive(n, union_table):
    primal, dual, transpose = lattice(n)
    m = len(primal)
    bits = min(16, m)
    full, variables, ranks = planes(bits)
    block_size = 1 << bits
    require(0 <= union_table < 1 << (1 << m), "union-find table size")
    raw = union_table.to_bytes(((1 << m) + 7) // 8, "little")
    stride = (block_size + 7) // 8
    lr = [(x, y) for x in (0, n) for y in range(n)]
    tb = [(x, y) for y in (0, n) for x in range(n)]
    counts = [0] * (m + 1)
    closed_counts = [0] * (m + 1)
    blocks = []
    for high in range(1 << (m - bits)):
        states = variables + [full if high >> j & 1 else 0 for j in range(m - bits)]
        opened = bfs(primal, states, lr[:n], lr[n:], full)
        closed = bfs(dual, [full ^ v for v in states], tb[:n], tb[n:], full)
        pos = high * stride
        compare(opened, closed, int.from_bytes(raw[pos:pos + stride], "little"), full)
        blocks.append(opened)
        for k, rank in enumerate(ranks, high.bit_count()):
            counts[k] += (opened & rank).bit_count()
            closed_counts[m - k] += (closed & rank).bit_count()
    require(closed_counts == counts, "dual rank histogram")

    # Compare both endpoints of each edge of the Boolean cube once. We
    # index pivotality by the number of open bonds OTHER than that edge.
    pivots = [[0] * m for _ in range(m)]
    examined = 0
    for high, block in enumerate(blocks):
        for e in range(m):
            if e < bits:
                absent = full ^ variables[e]
                low = block & absent
                raised = (block >> (1 << e)) & absent
                examined += block_size // 2
            else:
                toggle = 1 << (e - bits)
                if high & toggle:
                    continue
                low, raised = block, blocks[high | toggle]
                examined += block_size
            changed = raised ^ low
            require(not (low & changed), "non-increasing edge flip")
            if changed:
                for k, rank in enumerate(ranks, high.bit_count()):
                    hits = (rank & changed).bit_count()
                    if hits:
                        pivots[e][k] += hits
    require(examined == m * (1 << (m - 1)), "missing edge flips")
    for i, j in enumerate(transpose):
        require(pivots[i] == pivots[j][::-1], "dual pivotal counts")
    return counts, pivots, examined, sha256(raw).hexdigest()


def power(counts):
    """Expand sum counts[k] p^k (1-p)^(m-k) in ascending powers."""
    m = len(counts) - 1
    return [sum((-1)**(j-k) * comb(m-k, j-k) * counts[k] for k in range(j + 1))
            for j in range(m + 1)]


def certify(n, counts, pivots):
    m = n*n + (n-1)**2
    require(len(counts) == m + 1 and all(0 <= c <= comb(m, k)
            for k, c in enumerate(counts)), "rank bounds")
    require(not any(counts[:n]) and counts[n] == n, "shortest paths")
    require(all(counts[k] + counts[m-k] == comb(m, k)
                for k in range(m + 1)), "duality coefficients")
    poly = power(counts)
    mirror = power(counts[::-1])
    require([a+b for a, b in zip(poly, mirror)] == [1] + [0]*m, "duality in Z[p]")
    half = Fraction(sum(counts), 1 << m)
    require(half == Fraction(1, 2), "crossing probability at half")
    require(len(pivots) == m and all(len(row) == m and sum(row) > 0 and
            all(0 <= x <= comb(m - 1, j) for j, x in enumerate(row))
            for row in pivots), "pivotal bounds")
    totals = [sum(column) for column in zip(*pivots)]
    derivative = [(j+1) * poly[j+1] for j in range(m)]
    require(derivative == power(totals), "Russo in Z[p]")
    require(totals == [(k+1)*counts[k+1] - (m-k)*counts[k] for k in range(m)],
            "Russo in homogeneous basis")
    slope = Fraction(sum(totals), 1 << (m-1))
    require(slope == 1 if n == 1 else slope > 1, "slope at half")
    return dict(power=poly, probability_half=str(half), slope_half=str(slope),
                pivotal_by_rank=totals, derivative=derivative)


def records(enumerate_strip):
    rows = []
    for n in range(1, 5):
        truth, expected = enumerate_strip(n)
        counts, pivots, examined, digest = exhaustive(n, truth)
        require(tuple(counts) == expected, "union-find rank histogram")
        result = certify(n, counts, pivots)
        if rows:
            require(Fraction(result["slope_half"]) > Fraction(rows[-1]["slope_half"]),
                    "slopes must increase over the four sizes")
        rows.append(dict(kind="crossing", n=n, bonds=len(pivots), counts=counts,
                         configurations=1 << len(pivots), table_sha256=digest,
                         pivotal_by_edge=pivots, flips=examined, **result))
    return rows


def mutations(enumerate_strip):
    table, _ = enumerate_strip(2)
    full = (1 << 32) - 1
    counts, pivots, _, _ = exhaustive(2, table)
    bad_counts = counts.copy()
    bad_counts[3] -= 1
    bad_pivots = [row.copy() for row in pivots]
    bad_pivots[0][1] += 1
    trials = [
        (compare, (table ^ 1, full ^ table, table, full), "BFS"),
        (compare, (table, full ^ table ^ 1, table, full), "crossing"),
        (compare, (table, full ^ table ^ (1 << 31), table, full), "crossing"),
        (exhaustive, (2, table ^ 1), "BFS"),
        (certify, (2, bad_counts, pivots), "duality"),
        (certify, (2, counts, bad_pivots), "Russo"),
    ]
    for function, args, reason in trials:
        try:
            function(*args)
        except ValueError as error:
            if not str(error).startswith(reason):
                raise
        else:
            raise RuntimeError(f"undetected {reason} mutation")
    return len(trials)
