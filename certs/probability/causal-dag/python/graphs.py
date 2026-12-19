"""Ancestral moralization, Bayes ball, and independently checkable trails."""

from common import Reader, require


def _vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _mask(nodes):
    return sum(1 << v for v in nodes)


def _topological(parents):
    """Produce an order, rejecting a remaining induced subgraph with no source."""
    seen = 0
    order = []
    while len(order) < len(parents):
        for i, pa in enumerate(parents):
            if not (seen >> i) & 1 and not pa & ~seen:
                seen |= 1 << i
                order.append(i)
                break
        else:
            raise ValueError("graph is cyclic")
    return order


def _moral(parents, x, y, z):
    # Form families only inside the ancestral graph. Marrying all parents
    # before restricting to ancestors would activate unobserved colliders.
    todo = list(x | y | z)
    family_graph = [set() for _ in parents]
    visited = set()
    while todo:
        v = todo.pop()
        if v in visited:
            continue
        visited.add(v)
        todo.extend(parents[v] - visited)
        family = parents[v] | {v}
        for u in family:
            family_graph[u].update(family - {u})

    reached = set(x)
    todo = list(x)
    while todo:
        new = family_graph[todo.pop()] - z - reached
        reached.update(new)
        todo.extend(new)
    return reached


def _bayes_ball(parents, x, z):
    # Keep arrival direction. An observed descendant can reflect a ball
    # back to a collider, from which it travels up to the other parent.
    children = [set() for _ in parents]
    for child, pa in enumerate(parents):
        for p in pa:
            children[p].add(child)

    up, down = set(), set()
    pending = [(v, True) for v in x]
    while pending:
        v, from_child = pending.pop()
        visited = up if from_child else down
        if v in visited:
            continue
        visited.add(v)
        if v not in z:
            pending.extend((u, False) for u in children[v])
        if (from_child and v not in z) or (not from_child and v in z):
            pending.extend((u, True) for u in parents[v])
    return up, down


def _exhaust(parents, x, y, z):
    n = len(parents)
    require(1 <= n <= 16, "graph size")
    require(all(0 <= m < (1 << n) for m in (*parents, x, y, z)), "vertex mask")
    require(x and y and not (x & y or x & z or y & z), "d-separation query")
    _topological(parents)
    pa = [set(_vertices(row)) for row in parents]
    left, right, given = map(lambda m: set(_vertices(m)), (x, y, z))
    moral = _moral(pa, left, right, given)
    up, down = _bayes_ball(pa, left, given)
    require(moral.isdisjoint(right) == (up | down).isdisjoint(right),
            "moralization and Bayes ball disagree")
    return _mask(moral), _mask(up), _mask(down)


def separated(parents, x, y, z):
    """Test a disjoint set query, using integer node masks."""
    moral, _, _ = _exhaust(parents, x, y, z)
    return not moral & y


def _cut(parents, incoming=0, outgoing=0):
    return tuple(0 if incoming & (1 << i) else mask & ~outgoing
                 for i, mask in enumerate(parents))


# Each label fixes the graph and statement, leaving the proof to the prover.
_SIMPSON = (0, 1, 3)
_MBIAS = (0, 0, 1, 3, 6)
_FRONT = (0, 1, 2, 5)
_NAPKIN = (0, 0, 3, 4, 9, 18)
_SETS = (128, 5, 0, 20, 256, 2, 8, 0, 0, 32)
_CYCLES = {
    "cycle_loop": ((1,), (0,)),
    "cycle_triangle": ((4, 1, 2), (0, 1, 2)),
}
# Parents, source, target, conditioning set, claimed status.
_QUERIES = {
    "chain_open": ((0, 1, 2), 1, 4, 0, "OPEN"),
    "chain_blocked": ((0, 1, 2), 1, 4, 2, "SEP"),
    "fork_open": ((0, 1, 1), 2, 4, 0, "OPEN"),
    "fork_blocked": ((0, 1, 1), 2, 4, 1, "SEP"),
    "collider_closed": ((0, 0, 3), 1, 2, 0, "SEP"),
    "collider_open": ((0, 0, 3), 1, 2, 4, "OPEN"),
    "collider_descendant": ((0, 0, 3, 4), 1, 2, 8, "OPEN"),
    "simpson_crude": (_cut(_SIMPSON, outgoing=2), 2, 4, 0, "OPEN"),
    "simpson_adjusted": (_cut(_SIMPSON, outgoing=2), 2, 4, 1, "SEP"),
    "mbias_empty": (_cut(_MBIAS, outgoing=4), 4, 16, 0, "SEP"),
    "mbias_adjusted": (_cut(_MBIAS, outgoing=4), 4, 16, 8, "OPEN"),
    "front_confounding": (_cut(_FRONT, outgoing=2), 2, 8, 0, "OPEN"),
    "front_r1": (_cut(_FRONT, incoming=2), 8, 2, 4, "SEP"),
    "front_r2_x": (_cut(_FRONT, outgoing=2), 4, 2, 0, "SEP"),
    "front_r2_xm": (_cut(_FRONT, incoming=2, outgoing=4), 8, 4, 2, "SEP"),
    "front_r3_x": (_cut(_FRONT, incoming=6), 8, 2, 4, "SEP"),
    "front_r3_m": (_cut(_FRONT, incoming=4), 2, 4, 0, "SEP"),
    "front_r2_m": (_cut(_FRONT, outgoing=4), 8, 4, 2, "SEP"),
    "napkin_adjust": (_cut(_NAPKIN, outgoing=8), 48, 8, 4, "SEP"),
    "napkin_exchange": (_cut(_NAPKIN, incoming=8, outgoing=16), 32, 16, 8, "SEP"),
    "napkin_delete": (_cut(_NAPKIN, incoming=24), 32, 8, 16, "SEP"),
    "sets_closed": (_SETS, 129, 272, 512, "SEP"),
    "sets_open": (_SETS, 129, 272, 576, "OPEN"),
}
# First the active path, then directed paths from its colliders to observations.
_TRAILS = {
    "chain_open": [(0, 1, 2)],
    "fork_open": [(1, 0, 2)],
    "collider_open": [(0, 2, 1), (2,)],
    "collider_descendant": [(0, 2, 1), (2, 3)],
    "simpson_crude": [(1, 0, 2)],
    "mbias_adjusted": [(2, 0, 3, 1, 4), (3,)],
    "front_confounding": [(1, 0, 3)],
    "sets_open": [(0, 1, 2, 3, 4), (1, 5, 9), (3, 6)],
}


def graph_records():
    for name, (parents, cycle) in _CYCLES.items():
        fields = ["GRAPH", name, len(parents), *parents, "CYCLE", len(cycle), *cycle]
        yield " ".join(map(str, fields))
    for name, (parents, x, y, z, claim) in _QUERIES.items():
        fields = ["GRAPH", name, len(parents), *parents, "DAG",
                  *_topological(parents), x, y, z, claim]
        if claim == "SEP":
            fields.extend(_exhaust(parents, x, y, z))
        else:
            for path in _TRAILS[name]:
                fields.extend((len(path), *path))
        yield " ".join(map(str, fields))


def _path(r, n):
    path = [r.number(n - 1) for _ in range(r.number(n))]
    require(path and len(set(path)) == len(path), "expected a nonempty simple path")
    return path


def _directed(parents, path):
    for src, dst in zip(path, path[1:]):
        require(parents[dst] & (1 << src), "missing directed edge")


def _active(r, parents, x, y, z):
    path = _path(r, len(parents))
    require(x & (1 << path[0]) and y & (1 << path[-1]), "trail endpoints")
    for a, b in zip(path, path[1:]):
        require(parents[b] & (1 << a) or parents[a] & (1 << b), "missing trail edge")
    for a, v, b in zip(path, path[1:], path[2:]):
        if parents[v] & (1 << a) and parents[v] & (1 << b):
            proof = _path(r, len(parents))
            require(proof[0] == v and z & (1 << proof[-1]), "collider path endpoints")
            _directed(parents, proof)
        else:
            require(not z & (1 << v), "conditioned noncollider")


def verify_graph(name: str, r: Reader):
    n = r.number(16)
    require(n > 0, "empty graph")
    limit = (1 << n) - 1
    parents = tuple(r.number(limit) for _ in range(n))
    if name in _CYCLES:
        require(parents == _CYCLES[name][0] and r.take() == "CYCLE", "cycle statement")
        cycle = _path(r, n)
        _directed(parents, cycle + cycle[:1])
        return

    require(name in _QUERIES and r.take() == "DAG", "DAG statement")
    seen = 0
    for _ in range(n):
        v = r.number(n - 1)
        require(not seen & (1 << v), "duplicate topological vertex")
        require(not parents[v] & ~seen, "parent out of order")
        seen |= 1 << v
    x, y, z = (r.number(limit) for _ in range(3))
    claim = r.take()
    require((parents, x, y, z, claim) == _QUERIES[name], "unexpected graph query")
    reach = _exhaust(parents, x, y, z)
    if claim == "SEP":
        require(not reach[0] & y, "target is reachable")
        require(tuple(r.number(limit) for _ in range(3)) == reach, "bad exhaustion")
    else:
        require(reach[0] & y, "unreachable target")
        _active(r, parents, x, y, z)
