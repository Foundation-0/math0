"""Planarity certificates via explicit orientable rotation systems."""


class VerificationError(Exception):
    """Raised when an exact verification check fails."""

from collections import deque


def girth(rows, n):
    adj = [[] for _ in range(n + len(rows))]
    for i, row in enumerate(rows, n):
        for q in row:
            adj[i].append(q)
            adj[q].append(i)
    best = len(adj) + 1
    connected = None
    for root in range(len(adj)):
        dist = {root: 0}
        parent = {root: -1}
        queue = deque([root])
        while queue:
            v = queue.popleft()
            for u in adj[v]:
                if u not in dist:
                    dist[u] = dist[v] + 1
                    parent[u] = v
                    queue.append(u)
                elif parent[v] != u:
                    best = min(best, dist[v] + dist[u] + 1)
        if root == 0:
            connected = len(dist) == len(adj)
        if best == 4:
            break
    return (best if best <= len(adj) else None), connected


def layers(a):
    count = max(map(max, a["layers"])) + 1
    edges = [[] for _ in range(count)]
    for i, (r, c) in enumerate(zip(a["X"] + a["Z"], a["layers"]), a["n"]):
        for q, j in zip(r, c):
            edges[j].append((i, q))
    return edges


def check_rotation(edges, rotation):
    # Verify all directed incidences and count face walks in each component.
    expected = {(u, v) for i, j in edges for u, v in ((i, j), (j, i))}
    turns = {}
    for u, r in enumerate(rotation):
        for i, v in enumerate(r):
            if not ((u, v) not in turns): raise VerificationError("geometry.py:49: (u, v) not in turns")
            turns[u, v] = r[(i + 1) % len(r)]
    if not (set(turns) == expected): raise VerificationError("geometry.py:51: set(turns) == expected")
    vertices = {u for u, v in expected}
    comps = faces = 0
    while vertices:
        root = min(vertices)
        comp = {root}
        todo = [root]
        while todo:
            for v in rotation[todo.pop()]:
                if v not in comp:
                    comp.add(v)
                    todo.append(v)
        vertices -= comp
        darts = {(u, v) for u in comp for v in rotation[u]}
        e = len(darts) // 2
        f = 0
        while darts:
            u, v = next(iter(darts))
            while (u, v) in darts:
                darts.remove((u, v))
                u, v = v, turns[v, u]
            f += 1
        if not (len(comp) - e + f == 2): raise VerificationError("geometry.py:73: len(comp) - e + f == 2")
        comps += 1
        faces += f
    return dict(edges=len(edges), nontrivial_components=comps, faces_summed=faces)


def metrics(a, rotations):
    n = a["n"]
    j = a["X"] + a["Z"]
    full, conn = girth(j, n)
    if not (conn): raise VerificationError("geometry.py:83: conn")
    parts = layers(a)
    if not (len(parts) == len(rotations)):
        raise VerificationError("geometry.py:85: len(parts) == len(rotations)")
    info = [check_rotation(e, r) for e, r in zip(parts, rotations)]
    bound = 2 if sum(map(len, j)) > 2 * (n + len(j)) - 4 else 1
    return dict(
        girth=full,
        girth_X=girth(a["X"], n)[0],
        girth_Z=girth(a["Z"], n)[0],
        thickness=[bound, len(parts)],
        embedding=info,
    )


def build_rotations(a):
    # Optional. Replay of the shipped certificates uses only Python.
    import networkx as nx

    out = []
    for part in layers(a):
        ok, emb = nx.check_planarity(nx.Graph(part))
        if not (ok): raise VerificationError("geometry.py:104: ok")
        out.append(
            [
                list(emb.neighbors_cw_order(i)) if i in emb else []
                for i in range(a["n"] + len(a["X"]) + len(a["Z"]))
            ]
        )
    return out
