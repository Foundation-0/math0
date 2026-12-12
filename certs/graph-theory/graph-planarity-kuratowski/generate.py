"""Construct the certificates. No verification code or external graph library."""

import argparse
from hashlib import sha256
from itertools import combinations, product
import json
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def ring(n, offset=0, stride=1):
    return [(i + offset, (i + stride) % n + offset) for i in range(n)]


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def polygons(adj, length):
    """Enumerate the shortest cycles of a regular polyhedron once each."""
    def extend(path):
        if len(path) == length:
            if path[0] in adj[path[-1]] and path[1] < path[-1]:
                yield path
            return
        for v in sorted(adj[path[-1]]):
            if v > path[0] and v not in path:
                yield from extend(path + [v])

    for vertex in range(len(adj)):
        yield from extend([vertex])


def orient(n, faces):
    """Glue unoriented polygons across shared edges with opposite directions."""
    undone = list(faces)
    successors = [{} for _ in range(n)]
    while undone:
        for i, face in enumerate(undone):
            sides = list(zip(face, face[1:] + face[:1]))
            if not any(successors) or any(b in successors[a] for a, b in sides):
                break
            if any(a in successors[b] for a, b in sides):
                face = face[::-1]
                break
        else:
            raise ValueError("disconnected face system")
        undone.pop(i)
        for j, u in enumerate(face):
            successors[u][face[j - 1]] = face[(j + 1) % len(face)]
    rotations = []
    for nxt in successors:
        order = [min(nxt)]
        for _ in range(len(nxt) - 1):
            order.append(nxt[order[-1]])
        rotations.append(order)
    return rotations


def poly(n, edges, length=3):
    return orient(n, polygons(graph(n, edges), length))


def prism(n, stride):
    return ring(n) + ring(n, n, stride) + [(i, i + n) for i in range(n)]


def cube(d):
    return [(x, x + (1 << j)) for x in range(1 << d)
            for j in range(d) if not x & (1 << j)]


def atlas():
    yield "tetrahedron", poly(4, combinations(range(4), 2))
    yield "cube", poly(8, cube(3), 4)
    yield "dodecahedron", poly(20, prism(10, 2), 5)
    belt = [(i, (i + 1) % 5 + 5) for i in range(5)]
    caps = [(i, 10 + i // 5) for i in range(10)]
    yield "icosahedron", poly(12, prism(5, 1) + belt + caps)
    apices = [(i + 6, j + k) for i in range(3)
              for j in (i, (i + 1) % 3) for k in (0, 3)]
    yield "Fritsch", poly(9, prism(3, 1) + apices)
    for r in range(4, 13):
        edges = ring(r) + list(product(range(r), (r, r + 1)))
        yield "octahedron" if r == 4 else f"bipyramid{r}", poly(r + 2, edges)
    # Split the terminal triangle at each step of a stacked triangulation.
    faces = [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]]
    for v in range(4, 13):
        a, b, c = faces.pop()
        faces.extend([[a, b, v], [a, c, v], [b, c, v]])
        if v >= 5:
            yield f"stack{v + 1}", orient(v + 1, faces)
    for h, w in [(3, 4), (4, 4), (5, 7), (8, 8)]:
        rows = [[x * w + y for x, y in [(i, j + 1), (i + 1, j),
                                         (i, j - 1), (i - 1, j)]
                 if 0 <= x < h and 0 <= y < w]
                for i, j in product(range(h), range(w))]
        yield f"grid{h}x{w}", rows
    for r in (3, 5, 8):
        side = list(range(2, r + 2))
        yield f"K2,{r}", [side, side[::-1]] + [[0, 1] for _ in side]
    yield "K5", [[(v + d) % 5 for d in (1, 2, -1, -2)] for v in range(5)]
    yield "K3,3", [[3, 4, 5]] * 3 + [[0, 1, 2]] * 3
    yield "K7", [[(v + d) % 7 for d in (1, 3, 2, -1, -3, -2)] for v in range(7)]


def cycles(p):
    unseen = set(range(len(p)))
    while unseen:
        orbit = []
        v = min(unseen)
        while v in unseen:
            unseen.remove(v)
            orbit.append(v)
            v = p[v]
        yield orbit


def triple(sigma, alpha):
    phi = [sigma[j] for j in alpha]
    v, e, f = (sum(1 for _ in cycles(p)) for p in (sigma, alpha, phi))
    chi = v - e + f
    return dict(sigma=sigma, alpha=alpha, phi=phi, V=v, E=e, F=f,
                chi=chi, g=1 - chi // 2, euler_genus=2 - chi)


def encode(order):
    darts = [(i, j) for i, row in enumerate(order) for j in sorted(row)]
    index = {arc: d for d, arc in enumerate(darts)}
    sigma = [index[i, order[i][(order[i].index(j) + 1) % len(order[i])]]
             for i, j in darts]
    return triple(sigma, [index[j, i] for i, j in darts])


def dual(m):
    p = m["phi"]
    inverse = [0] * len(p)
    for i, j in enumerate(p):
        inverse[j] = i
    return triple(inverse, [p[m["alpha"][i]] for i in inverse])


def vertex_orders(m):
    stars = list(cycles(m["sigma"]))
    tail = {d: i for i, star in enumerate(stars) for d in star}
    return [[tail[m["alpha"][d]] for d in star] for star in stars]


def two_color(adj):
    colors = [0] * len(adj)
    colors[0] = 1
    stack = [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if colors[u] == colors[v]:
                return None
            if not colors[v]:
                colors[v] = 3 - colors[u]
                stack.append(v)
    return colors


def four_color(adj):
    colors = [0] * len(adj)

    def solve(left):
        if not left:
            return True
        forbidden = {v: {colors[w] for w in adj[v]} - {0} for v in left}
        u = max(left, key=lambda v: (len(forbidden[v]), len(adj[v]), -v))
        for col in range(1, 5):
            if col not in forbidden[u]:
                colors[u] = col
                if solve(left - {u}):
                    return True
        colors[u] = 0
        return False

    if not solve(set(range(len(adj)))):
        raise ValueError("no four-coloring")
    return colors


def chain(adj, colors, seed, other):
    pair = [colors[seed], other]
    found = {seed}
    pending = [seed]
    while pending:
        for v in adj[pending.pop()]:
            if v not in found and colors[v] in pair:
                pending.append(v)
                found.add(v)
    return dict(seed=seed, pair=pair, component=sorted(found))


def switch(colors, move):
    new = colors.copy()
    for v in move["component"]:
        new[v] = sum(move["pair"]) - colors[v]
    return new


def five_color(order, prescribed=None, preferred=None):
    adj = list(map(set, order))
    remaining = set(range(len(adj)))
    deletion = []
    while remaining:
        u = min(remaining, key=lambda v: (len(remaining & adj[v]), v))
        deletion.append(u)
        remaining.remove(u)
    colors = [0] * len(adj)
    steps = []
    for u in prescribed or reversed(deletion):
        rim = list(dict.fromkeys(v for v in order[u] if colors[v]))
        free = set(range(1, 6)) - {colors[v] for v in rim}
        move = None
        if free:
            choice = preferred[u] if preferred else min(free)
        else:
            for i in (0, 1):
                x, y = rim[i], rim[i + 2]
                move = chain(adj, colors, x, colors[y])
                if y not in move["component"]:
                    choice = colors[x]
                    colors = switch(colors, move)
                    break
            else:
                raise ValueError("interleaving chains")
        colors[u] = choice
        steps.append(dict(vertex=u, swap=move, color=choice))
    return dict(four=four_color(adj), steps=steps, five=colors)


def fritsch(order):
    initial = [0, 4, 3, 2, 3, 4, 1, 2, 1]
    a = chain(order, initial, 6, 3)
    b = chain(order, initial, 8, 4)
    after_a = switch(initial, a)
    after_b = switch(initial, b)
    repaired = initial
    moves = []
    for u, color in [(3, 1), (1, 1)]:
        moves.append(chain(order, repaired, u, color))
        repaired = switch(repaired, moves[-1])
    repaired[0] = 4
    return dict(initial=initial, uncolored=0, greedy=[3, 7, 6, 8, 2, 4, 1, 5],
                palette=[2, 1, 3, 4], blockers=[[3, 4, 7, 2], [3, 5, 7, 1]],
                naive=[a, b], simultaneous=switch(after_a, b), conflict=[4, 5],
                recomputed=[chain(order, after_a, 8, 4), chain(order, after_b, 6, 3)],
                repair=moves, final=repaired)


def target_edges(name):
    if name == "K5":
        return list(combinations(range(5), 2))
    return list(product(range(3), range(3, 6)))


def subdivision(target, vertices, exceptions):
    long = {(p[0], p[-1]): p for p in exceptions}
    paths = []
    bags = [[v] for v in vertices]
    for i, j in target_edges(target):
        a, b = vertices[i], vertices[j]
        path = long.get((a, b), [a, b])
        paths.append(path)
        bags[i].extend(path[1:-1])
    return (dict(target=target, branches=vertices, paths=paths),
            dict(target=target, bags=bags))


def obstructions():
    for name, n, edges, sub in [
        ("K5", 5, target_edges("K5"), subdivision("K5", list(range(5)), [])),
        ("K3,3", 6, target_edges("K3,3"), subdivision("K3,3", list(range(6)), [])),
        ("split-K5", 7, target_edges("K5")[1:] + [(0, 5), (5, 6), (6, 1)],
         subdivision("K5", list(range(5)), [[0, 5, 6, 1]])),
        ("Petersen", 10, prism(5, 2),
         subdivision("K3,3", [0, 2, 8, 1, 3, 5], [[0, 4, 3], [2, 7, 5], [8, 6, 1]])),
        ("M8", 8, ring(8) + [(v, v + 4) for v in range(4)],
         subdivision("K3,3", [0, 2, 5, 1, 4, 6], [[0, 7, 6], [2, 3, 4]])),
        ("Q4", 16, cube(4),
         subdivision("K3,3", [0, 1, 6, 2, 4, 8],
                     [[1, 3, 2], [1, 5, 4], [1, 9, 8], [6, 14, 10, 8]])),
    ]:
        adj = graph(n, edges)
        two = two_color(adj)
        limit = 2 * n - 4 if two else 3 * n - 6
        model, minor = sub
        edge_list = sorted(tuple(sorted(edge)) for edge in edges)
        cert = dict(name=name, V=n, E=len(edges), edges=edge_list, two=two, planar_limit=limit,
                    excess=len(edges) - limit, subdivision=model, minors=[minor])
        if name == "Petersen":
            cert["minors"].append(dict(target="K5", bags=[[v, v + 5] for v in range(5)]))
            cert["excluded_K5"] = dict(degrees=list(map(len, adj)), rejected=comb(n, 5))
        yield cert


def crossings():
    for n, bip in ((6, False), (7, False), (8, True), (10, False)):
        edges = list(product(range(4), range(4, 8)) if bip else combinations(range(n), 2))
        m = len(edges)
        # Weight each induced subgraph by the numerator of its probability.
        weights = []
        for size in range(n + 1):
            total = 0
            for sample in combinations(range(n), size):
                count = sum(u in sample and v in sample for u, v in edges)
                limit = (2 * size - 4 if bip else 3 * size - 6) if size >= 3 else count
                total += max(0, count - limit)
            weights.append(total * 3 ** size)
        divisor = 3 ** 4 * 4 ** (n - 4)
        yield dict(name="K4,4" if bip else f"K{n}", V=n, E=m, linear=m - 3 * n + 6,
                   weights=weights, divisor=divisor, lower=(sum(weights) + divisor - 1) // divisor,
                   cubic=[m ** 3, 64 * n ** 2], dense=m >= 4 * n,
                   dense_sample=[4 * n, m] if m >= 4 * n else [])


def certificates():
    maps, colors, tangle = [], [], []
    for name, rotation in atlas():
        primal = encode(rotation)
        record = dict(name=name, primal=primal, two=two_color(rotation))
        if primal["g"] == 0:
            other = dual(primal)
            reverse = vertex_orders(other)
            record.update(dual=other, dual_two=two_color(reverse))
            prescribed = preferred = None
            if name == "Fritsch":
                tangle.append(fritsch(rotation))
                prescribed = [3, 4, 5, 6, 7, 1, 8, 2, 0]
            if name == "icosahedron":
                # Exercise the fallback when opposite rim vertices are connected.
                prescribed = [*range(1, 12), 0]
                preferred = [0, 1, 3, 1, 3, 4, 5, 2, 4, 2, 2, 1]
            coloring = five_color(vertex_orders(primal), prescribed, preferred)
            colors.append(dict(name=name, primal=coloring,
                               dual=five_color(reverse)))
        maps.append(record)
    return dict(maps=maps, colors=colors, fritsch=tangle, obstructions=obstructions(),
                crossings=crossings())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace data and SHA256SUMS")
    args = parser.parse_args()
    output = {}
    for name, rows in sorted(certificates().items()):
        text = "".join(json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n"
                       for row in rows)
        output[f"data/{name}.jsonl"] = text.encode("ascii")
    output["SHA256SUMS"] = "".join(f"{sha256(data).hexdigest()}  {path}\n"
                                    for path, data in output.items()).encode("ascii")
    for relative, data in output.items():
        path = ROOT / relative
        if args.write:
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(data)
        elif path.read_bytes() != data:
            raise SystemExit(f"non-reproducible file: {relative}")
    print("Certificates written" if args.write else "Deterministic regeneration PASS")


if __name__ == "__main__":
    main()
