"""Exact graph and assignment certificates. All public indices start at zero."""

from fractions import Fraction
from math import gcd, lcm

from .io import rational, require

_ZERO = Fraction(0)


def _karp(n, arcs):
    """Return maximum mean and a subeigenvector, or (None, None) for a DAG.

    F[k][i] is the best k-step walk from i with a free endpoint. At the
    true mean μ, subtract kμ. Removing a cycle from an n-step walk never
    decreases that normalized weight. Thus the maximum over k < n is a
    feasible potential p, and each finite row's minimum slope is at most μ.
    Every edge of a maximizing cycle is tight by summation. Pick any vertex
    there and any length k attaining p there. Prepend n-k steps on that
    cycle. The resulting walk attains p at its start, proving equality in
    the maximum over starts. This argument also covers reducible graphs.
    """
    walks = [[_ZERO] * n]
    for _ in range(n):
        row = [None] * n
        for i, j, w in arcs:
            tail = walks[-1][j]
            if tail is not None:
                value = w + tail
                if row[i] is None or value > row[i]:
                    row[i] = value
        walks.append(row)
    means = [
        min((last - walks[k][i]) / (n - k) for k in range(n))
        for i, last in enumerate(walks[n]) if last is not None
    ]
    if not means:
        return None, None
    mean = max(means)
    potential = [
        max(row[i] - k * mean for k, row in enumerate(walks[:-1])
            if row[i] is not None)
        for i in range(n)
    ]
    return mean, potential


def _adjacency(n, edges):
    out = [[] for _ in range(n)]
    for i, j in edges:
        out[i].append(j)
    return out


def _components(out):
    """Kosaraju decomposition in linear time."""
    seen = set()
    order = []

    def visit(i):
        if i not in seen:
            seen.add(i)
            for j in out[i]:
                visit(j)
            order.append(i)

    for i in range(len(out)):
        visit(i)
    rev = _adjacency(len(out), ((j, i) for i, row in enumerate(out) for j in row))
    part = {}

    def assign(i, root):
        if i not in part:
            part[i] = root
            for j in rev[i]:
                assign(j, root)

    for root in reversed(order):
        assign(root, root)
    return part


def _critical(n, tight):
    """A tight arc is critical precisely when a tight return path exists."""
    out = _adjacency(n, tight)
    part = _components(out)
    edges = [(i, j) for i, j in tight if part[i] == part[j]]
    lengths = {}
    periods = {}
    for root in set(part.values()):
        lengths[root] = 0
        pending = [root]
        period = 0
        while pending:
            i = pending.pop()
            for j in out[i]:
                if part[j] != root:
                    continue
                if j not in lengths:
                    lengths[j] = lengths[i] + 1
                    pending.append(j)
                # These differences telescope around every directed cycle.
                # Closing both root-to-j walks by the same return path proves
                # that every difference is divisible by the true period.
                period = gcd(period, lengths[i] + 1 - lengths[j])
        if period:
            periods[root] = period
    return edges, lcm(*periods.values()) if periods else 0


def _cycle(n, critical):
    out = _adjacency(n, critical)
    order = {}
    i = critical[0][0]
    while i not in order:
        order[i] = len(order)
        i = out[i][0]
    return list(order)[order[i]:]


def _closure(n, arcs):
    """Max-plus Floyd–Warshall for graphs without a positive cycle."""
    dist = [[None] * n for _ in range(n)]
    for i in range(n):
        dist[i][i] = _ZERO
    for i, j, w in arcs:
        if dist[i][j] is None or w > dist[i][j]:
            dist[i][j] = w
    for k in range(n):
        for row in dist:
            if row[k] is None:
                continue
            for j, tail in enumerate(dist[k]):
                if tail is None:
                    continue
                candidate = row[k] + tail
                if row[j] is None or row[j] < candidate:
                    row[j] = candidate
    return dist


def _topological(n, arcs):
    out = _adjacency(n, ((i, j) for i, j, _ in arcs))
    degree = [0] * n
    for _, j, _ in arcs:
        degree[j] += 1
    pending = [i for i, d in enumerate(degree) if d == 0]
    ranks = [None] * n
    for rank in range(n):
        i = pending.pop()
        ranks[i] = rank
        for j in out[i]:
            degree[j] -= 1
            if degree[j] == 0:
                pending.append(j)
    return ranks


def _sign(mode):
    require(mode in ("min", "max"), "expected min or max")
    return 1 if mode == "max" else -1


def _vertex(n, i):
    require(type(i) is int and 0 <= i < n, "invalid vertex")
    return i


def _graph(n, edges):
    require(type(n) is int and 1 <= n <= 64, "invalid graph size")
    graph = {}
    for i, j, weight in edges:
        pair = (_vertex(n, i), _vertex(n, j))
        require(pair not in graph, "repeated arc")
        graph[pair] = rational(weight)
    return graph


def spectral(n, edges, mode="max"):
    """Certify an extremal cycle mean and the closure, or its divergence.

    Each arc is a triple (i, j, weight). Omit absent arcs. A DAG has no
    finite cycle mean; a strict topological ranking certifies that case.
    """
    sign = _sign(mode)
    graph = _graph(n, edges)
    tokens = ["GRAPH", mode, n, len(graph)]
    arcs = []
    for (i, j), w in sorted(graph.items()):
        tokens.extend((i, j, w))
        arcs.append((i, j, w * sign))
    mean, potential = _karp(n, arcs)
    if mean is None:
        cycle, critical, period = [], [], 0
        witness = _topological(n, arcs)
    else:
        tight = [(i, j) for i, j, w in arcs
                 if w + potential[j] == mean + potential[i]]
        critical, period = _critical(n, tight)
        cycle = _cycle(n, critical)
        witness = [sign * p for p in potential]
    tokens.extend(("MEAN", "X" if mean is None else mean * sign,
                   "CYCLE", len(cycle), *cycle, "POT", *witness,
                   "CRITICAL", len(critical)))
    for pair in critical:
        tokens.extend(pair)
    tokens.extend(("PERIOD", period))
    if mean is not None and mean > 0:
        tokens.append("DIVERGES")
    else:
        tokens.append("STAR")
        for row in _closure(n, arcs):
            tokens.extend("X" if v is None else sign * v for v in row)
    return tokens


def _bounds(graph, sign, mean, cycle, potential):
    require(cycle and len(set(cycle)) == len(cycle), "expected simple cycle")
    total = _ZERO
    for k, j in enumerate(cycle):
        edge = (cycle[k - 1], j)
        require(edge in graph, "absent cycle edge")
        total += graph[edge]
    require(total == len(cycle) * mean, "cycle mean mismatch")
    tight = []
    for (i, j), w in graph.items():
        slack = sign * (mean + potential[i] - w - potential[j])
        require(slack >= 0, "infeasible graph potential")
        if not slack:
            tight.append((i, j))
    return tight


def verify_bound(n, edges, mode, mean, cycle, potential):
    """Check a finite extremum by a cycle and all edge inequalities in O(n+m).

    Return True or raise ValueError. No graph optimization is invoked.
    """
    graph = _graph(n, edges)
    cycle = [_vertex(n, i) for i in cycle]
    potential = [rational(x) for x in potential]
    require(len(potential) == n, "potential length")
    _bounds(graph, _sign(mode), rational(mean), cycle, potential)
    return True


def _verify_star(r, n, graph, sign):
    """Upper bounds for all walks plus tight paths realizing finite entries.

    Tight reachability from i rules out spurious values supported only
    by a disconnected zero cycle. An absent entry needs no path witness.
    """
    r.expect("STAR")
    for source in range(n):
        row = [r.optional_q() for _ in range(n)]
        require(row[source] == 0, "incorrect empty walk value")
        tight = [[] for _ in range(n)]
        for (i, j), w in graph.items():
            if row[i] is not None:
                require(row[j] is not None, "missing reachable entry")
                slack = sign * (row[j] - row[i] - w)
                require(slack >= 0, "infeasible star entry")
                if not slack:
                    tight[i].append(j)
        seen = {source}
        pending = [source]
        while pending:
            for j in tight[pending.pop()]:
                if j not in seen:
                    pending.append(j)
                    seen.add(j)
        require(len(seen) == sum(x is not None for x in row), "unattained entry")


def verify_spectral(r):
    """Verify a GRAPH record, with the leading tag already consumed."""
    sign = _sign(r.token())
    n = r.integer(1, 64)
    m = r.integer(0, n * n)
    graph = {}
    previous = (-1, -1)
    for _ in range(m):
        edge = r.integer(0, n - 1), r.integer(0, n - 1)
        require(previous < edge, "expected strictly ordered arcs")
        graph[edge] = r.q()
        previous = edge
    r.expect("MEAN")
    mean = r.optional_q()
    r.expect("CYCLE")
    cycle = [r.integer(0, n - 1) for _ in range(r.integer(0, n))]
    r.expect("POT")
    if mean is None:
        require(not cycle, "cycle present for acyclic graph")
        rank = [r.integer(0, n - 1) for _ in range(n)]
        require(all(rank[i] < rank[j] for i, j in graph), "invalid topological order")
        critical, period = [], 0
    else:
        tight = _bounds(graph, sign, mean, cycle, [r.q() for _ in range(n)])
        critical, period = _critical(n, tight)
    r.expect("CRITICAL")
    r.integer(len(critical), len(critical))
    for i, j in critical:
        r.integer(i, i)
        r.integer(j, j)
    r.expect("PERIOD")
    r.integer(period, period)
    if mean is not None and sign * mean > 0:
        r.expect("DIVERGES")
    else:
        _verify_star(r, n, graph, sign)


def _hungarian(matrix, banned=None):
    """Maximum-weight Hungarian algorithm with an optional missing edge."""
    n = len(matrix)
    u = [max(row) for row in matrix]
    v = [_ZERO] * n
    # owner[n] is a dummy column whose row roots each alternating tree.
    owner = [None] * (n + 1)
    for start in range(n):
        owner[n] = start
        parent = [None] * n
        slack = [None] * n
        used = [False] * (n + 1)
        col = n
        while owner[col] is not None:
            used[col] = True
            row = owner[col]
            for j in range(n):
                if used[j] or (row, j) == banned:
                    continue
                cost = u[row] + v[j] - matrix[row][j]
                if slack[j] is None or cost < slack[j]:
                    slack[j] = cost
                    parent[j] = col
            # Cross a cheapest edge out of the tree. Previously stored
            # slack may win even when the new row cannot use that column.
            delta, col = min((s, j) for j, s in enumerate(slack)
                             if not used[j] and s is not None)
            u[start] -= delta
            for j in range(n):
                if used[j]:
                    u[owner[j]] -= delta
                    v[j] += delta
                elif slack[j] is not None:
                    slack[j] -= delta
        while col != n:
            owner[col] = owner[parent[col]]
            col = parent[col]
    perm = [None] * n
    for j, i in enumerate(owner[:-1]):
        perm[i] = j
    return sum(u) + sum(v), perm, u, v


def assignment(matrix):
    """Certify the maximum permanent and a second, distinct permutation.

    Every rival avoids at least one chosen edge. Upper bounds for all n
    single-edge deletions therefore bound the entire runner-up class.
    """
    n = len(matrix)
    require(1 <= n <= 32 and all(len(row) == n for row in matrix),
            "expected a nonempty square matrix of order at most 32")
    matrix = [[rational(x) for x in row] for row in matrix]
    best, perm, u, v = _hungarian(matrix)
    tokens = ["ASSIGN", n, *(x for row in matrix for x in row),
              "BEST", best, *perm, *u, *v]
    if n == 1:
        return [*tokens, "SINGLE"]
    bounds = []
    second = None
    for i, j in enumerate(perm):
        value, rival, rows, cols = _hungarian(matrix, (i, j))
        if value == best:
            return [*tokens, "TIE", *rival]
        if second is None or value > second:
            second, alternative = value, rival
        bounds.extend(("BAN", value, *rows, *cols))
    return [*tokens, "GAP", best - second, *alternative, *bounds]


def _permutation(r, matrix, value):
    n = len(matrix)
    perm = [r.integer(0, n - 1) for _ in range(n)]
    require(len(set(perm)) == n, "expected permutation")
    require(sum(matrix[i][j] for i, j in enumerate(perm)) == value,
            "permutation weight mismatch")
    return perm


def _dual(r, matrix, value, chosen=None, banned=None):
    u = [r.q() for _ in matrix]
    v = [r.q() for _ in matrix]
    require(sum(u) + sum(v) == value, "assignment dual value mismatch")
    for i, row in enumerate(matrix):
        for j, weight in enumerate(row):
            if (i, j) == banned:
                continue
            bound = u[i] + v[j]
            require(bound >= weight, "infeasible assignment dual")
            if chosen is not None and chosen[i] == j:
                require(bound == weight, "chosen edge has slack")


def verify_assignment(r):
    """Verify an ASSIGN record by summation and weak duality only."""
    n = r.integer(1, 32)
    matrix = [[r.q() for _ in range(n)] for _ in range(n)]
    r.expect("BEST")
    best = r.q()
    perm = _permutation(r, matrix, best)
    _dual(r, matrix, best, chosen=perm)
    if n == 1:
        r.expect("SINGLE")
        return
    kind = r.token()
    if kind == "TIE":
        require(_permutation(r, matrix, best) != perm, "repeated optimum")
        return
    require(kind == "GAP", "expected TIE or GAP")
    gap = r.q()
    require(gap > 0, "gap must be positive")
    second = best - gap
    require(_permutation(r, matrix, second) != perm, "repeated permutation")
    for i, j in enumerate(perm):
        r.expect("BAN")
        value = r.q()
        require(value <= second, "insufficient gap proof")
        _dual(r, matrix, value, banned=(i, j))
