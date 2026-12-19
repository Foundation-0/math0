"""A Conway mutation and an exact, nonabelian meridian count."""
from functools import lru_cache
from itertools import combinations, permutations

from .diagram import inspect, require

CONWAY_WORD = (-1, -1, 2, -1, 2, -1, 3, -2, -2, 3, 3)
CONWAY_DT = (4, 8, 12, 2, -16, -18, 6, -20, -22, -14, -10)
KT_DT = (4, 8, 12, 2, -18, -20, 6, -10, -22, -14, -16)


def _check_dt(pd, expected):
    """Match a named Dowker code up to base point, direction and mirror."""
    words = inspect(pd)["gauss"]
    require(len(words) == 1 and len(pd) == len(expected), "mutation knot size")
    for seq in (words[0], words[0][::-1]):
        for i in range(len(seq)):
            w = seq[i:] + seq[:i]
            dt = tuple((1 if x*w[0] > 0 else -1)*(w.index(-x)+1) for x in w[::2])
            if dt == expected:
                return
    raise ValueError("mutation DT mismatch")


def _boundary(pd):
    """Walk the external face of the first six crossings between cut ports."""
    seen = {}
    twin = {}
    for i, row in enumerate(pd):
        for j, e in enumerate(row[1:]):
            if e in seen:
                h = seen[e]
                twin[h], twin[i, j] = (i, j), h
            else:
                seen[e] = i, j
    inside = set(range(6))
    for side in (inside, set(range(6, 11))):
        reached = {min(side)}
        for _ in range(len(side)):
            reached |= {twin[i, j][0] for i in reached for j in range(4)} & side
        require(reached == side, "disconnected mutation side")
    cut = {d for d, h in twin.items() if d[0] in inside and h[0] not in inside}
    require(len(cut) == 4, "mutation cut")
    d = min(cut)
    order = []
    for _ in range(4):
        order.append(d)
        for _ in range(24):
            i, j = d
            d = i, (j+1) % 4
            if d in cut:
                break
            d = twin[d]
    require(set(order) == cut and d == order[0], "mutation disk")
    return order


def mutate(pd):
    """Rotate the six-crossing tangle in its plane and restore orientations."""
    _check_dt(pd, CONWAY_DT)
    order = _boundary(pd)
    edges = [pd[i][1+j] for i, j in order]
    swaps = dict(zip(edges, edges[2:] + edges[:2]))
    result = []
    for i, (s, *ports) in enumerate(pd):
        if i < 6:
            ports = [swaps.get(e, e) for e in ports]
        else:
            ports = ports[2:] + ports[:2]
        result.append((s, *ports))
    result = tuple(result)
    _check_dt(result, KT_DT)
    return result


@lru_cache(maxsize=1)
def _tables():
    """Index each six-cycle by its orbit beginning at zero."""
    orbit = [(0, *p) for p in permutations(range(1, 6))]
    index = {p: i for i, p in enumerate(orbit)}
    forward, backward = [], []
    for p in orbit:
        g = dict(zip(p, p[1:] + p[:1]))
        row, inv = [], [None] * len(orbit)
        for j, q in enumerate(orbit):
            r = tuple(g[k] for k in q)
            z = r.index(0)
            image = index[r[z:] + r[:z]]
            row.append(image)
            inv[image] = j
        require(None not in inv, "conjugation permutation")
        forward.append(row)
        backward.append(inv)
    return {1: forward, -1: backward}


def _schedule(pd, first, second):
    """Derive an evaluation order from the Wirtinger equations."""
    arcs = {r[1]: i for i, r in enumerate(pd)}
    for _ in range(len(pd)):
        for s, _, b, _, d in pd:
            if s < 0:
                b, d = d, b
            if d in arcs:
                arcs[b] = arcs[d]
    require(len(arcs) == 2*len(pd), "unassigned arc")
    todo = [(s, arcs[b], arcs[a], arcs[c]) for s, a, b, c, _ in pd]
    assigned = {0, first, second}
    steps = []
    while todo:
        for rel in todo:
            s, g, x, y = rel
            if g in assigned and (x in assigned or y in assigned):
                todo.remove(rel)
                if x not in assigned:
                    s, x, y = -s, y, x
                steps.append((s, g, x, y, y in assigned))
                assigned.add(y)
                break
        else:
            return None
    require(len(assigned) == len(pd), "incomplete generation")
    return steps


def count(pd):
    """Count S6 colorings with a fixed six-cycle at the first meridian."""
    require(len(pd) in (8, 10, 11) and len(inspect(pd)["gauss"]) == 1, "coloring input")
    for first, second in combinations(range(1, len(pd)), 2):
        schedule = _schedule(pd, first, second)
        if schedule is not None:
            break
    else:
        raise ValueError("no generating triple found")
    tables = _tables()
    ops = [(tables[s], g, x, y, check) for s, g, x, y, check in schedule]
    total = 0
    colors = [0]*len(pd)
    for colors[first] in range(120):
        for colors[second] in range(120):
            for table, g, x, y, check in ops:
                value = table[colors[g]][colors[x]]
                if check and colors[y] != value:
                    break
                colors[y] = value
            else:
                total += 1
    return total
