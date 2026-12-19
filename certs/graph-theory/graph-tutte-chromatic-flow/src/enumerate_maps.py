"""Exhaustive graph maps with labelled colours and oriented edges."""

from itertools import product


def colourings(n, edges, k):
    """Count proper vertex colourings and keep one in vertex-index order."""
    if k < 1:
        raise ValueError("the palette must be nonempty")
    neighbours = [set() for _ in range(n)]
    for u, v in edges:
        if u == v:
            return 0, None
        neighbours[u].add(v)
        neighbours[v].add(u)

    # Put vertices with many already assigned neighbours first for pruning.
    pending = set(range(n))
    order = []
    while pending:
        v = max(pending, key=lambda u: (len(neighbours[u] - pending), len(neighbours[u]), -u))
        order.append((v, sorted(neighbours[v] - pending)))
        pending.remove(v)

    palette = (1 << k) - 1
    colours = [0] * n
    count, first = 0, None

    def visit(depth):
        nonlocal count, first
        if depth == n:
            count += 1
            if first is None:
                first = colours.copy()
            return
        v, earlier = order[depth]
        available = palette
        for u in earlier:
            available &= ~(1 << colours[u])
        while available:
            bit = available & -available
            available ^= bit
            colours[v] = bit.bit_length() - 1
            visit(depth + 1)

    visit(0)
    return count, first


def edge_colourings(n, edges, k):
    """Count labelled proper edge colourings by colouring the line graph."""
    incident = [[] for _ in range(n)]
    conflicts = []
    for i, (u, v) in enumerate(edges):
        if u == v:
            return 0
        for vertex in (u, v):
            conflicts.extend((j, i) for j in incident[vertex])
            incident[vertex].append(i)
    return colourings(len(edges), conflicts, k)[0]


def all_flows(n, edges, k):
    """Yield each nowhere-zero flow on the supplied directed edges once."""
    if k < 1:
        raise ValueError("the modulus must be positive")
    adjacency = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adjacency[u].append((v, i))
        adjacency[v].append((u, i))

    # Each discovered vertex has one parent edge. Loops are always free.
    seen = set()
    forest = []
    for root in range(n):
        if root in seen:
            continue
        seen.add(root)
        stack = [root]
        while stack:
            u = stack.pop()
            for v, i in adjacency[u]:
                if v not in seen:
                    seen.add(v)
                    forest.append((v, i))
                    stack.append(v)
    fixed = {i for _, i in forest}
    free = [i for i in range(len(edges)) if i not in fixed]

    for labels in product(range(1, k), repeat=len(free)):
        net = [0] * n
        values = [0] * len(edges)
        for i, label in zip(free, labels):
            u, v = edges[i]
            values[i] = label
            net[u] += label
            net[v] -= label

        # In reverse order, the parent edge is the child's last unknown.
        # Its coefficient is +1 or -1, invertible for every modulus.
        for child, i in reversed(forest):
            u, v = edges[i]
            label = (-net[child] if u == child else net[child]) % k
            if label == 0:
                break
            values[i] = label
            net[u] += label
            net[v] -= label
        else:
            if any(balance % k for balance in net):
                raise ArithmeticError("forest completion violated flow conservation")
            yield values


def flows(n, edges, k):
    """Count nowhere-zero flows and keep the first witness in edge order."""
    count, first = 0, None
    for witness in all_flows(n, edges, k):
        count += 1
        if first is None:
            first = witness
    return count, first
