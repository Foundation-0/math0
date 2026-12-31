"""Independent integer-only verifier for orientable combinatorial embeddings."""
from copy import deepcopy


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _layer(rot, vcount, allowed):
    _require(type(rot) is list and len(rot) == vcount, 'vertex list')
    turns = {}
    for u, row in enumerate(rot):
        _require(type(row) is list, 'rotation list')
        for i, v in enumerate(row):
            _require(type(v) is int and (u, v) in allowed, 'invalid dart')
            _require((u, v) not in turns, 'repeated dart')
            turns[u, v] = u, row[i - 1]
    for u, v in turns:
        _require((v, u) in turns, 'missing reverse dart')

    unseen = set(range(vcount))
    edges = faces = parts = 0
    while unseen:
        queue = [unseen.pop()]
        for u in queue:
            for w in rot[u]:
                if w in unseen:
                    unseen.remove(w)
                    queue.append(w)
        darts = {(u, w) for u in queue for w in rot[u]}
        ec = len(darts) // 2
        fc = int(ec == 0)
        while darts:
            first = cur = next(iter(darts))
            while cur in darts:
                darts.remove(cur)
                u, w = cur
                cur = turns[w, u]
            _require(cur == first, 'open boundary walk')
            fc += 1
        _require(len(queue) - ec + fc == 2, 'positive genus')
        edges += ec
        faces += fc
        parts += 1
    _require(vcount - edges + faces == 2 * parts, 'Euler mismatch')
    return set(turns), (edges, faces, parts)


def _cyclic_obstruction(hx, hz):
    """Premises of the restricted two-layer impossibility proof in PLANAR.md."""
    rows = hx + hz
    _require(len(hx) == len(hz) == 60, 'check orbits')
    _require(all(len(t) == 8 and len({q // 15 for q in t}) == 8 for t in rows),
             'quotient simplicity')
    _require(all(sum(q in r for r in rows) in (6, 7) for q in range(150)), 'data degrees')
    for i, row in enumerate(rows):
        nxt = i + 1 if i % 15 != 14 else i - 14
        _require({q + 1 if q % 15 != 14 else q - 14 for q in row} == set(rows[nxt]),
                 'translation')
        for j, other in enumerate(rows[:i]):
            _require(len(set(row).intersection(other)) <= (1 if i // 60 == j // 60 else 2),
                     'square intersections')


def verify_planar(n, hx, hz, cert):
    """Vertex order is data, then X rows, then Z rows. Faces count one per isolate."""
    if n == 150:
        _cyclic_obstruction(hx, hz)
    vcount = n + len(hx) + len(hz)
    edge_set = {(q, c) for c, row in enumerate(hx + hz, n) for q in row}
    # The simple bipartite planar edge bound applies separately to any layer.
    _require(vcount >= 3 and all(0 <= q < n for q, _ in edge_set), 'bipartition')
    cap = 2 * vcount - 4
    lb = (len(edge_set) + cap - 1) // cap
    _require(lb >= 2, 'single layer obstruction absent')
    allowed = edge_set | {(c, q) for q, c in edge_set}
    _require(type(cert) is dict and type(cert.get('layers')) is list, 'certificate')
    for layer in cert['layers']:
        _require(type(layer) is dict, 'layer')
        seen, stats = _layer(layer.get('rotation'), vcount, allowed)
        _require(bool(seen), 'empty layer')
        for k, v in zip(('edges', 'faces', 'components'), stats):
            _require(type(layer.get(k)) is int and layer[k] == v, 'layer counts')
        allowed.difference_update(seen)
    _require(not allowed, 'missing edge')
    ub = len(cert['layers'])
    _require(lb <= ub <= 3, 'layer count')
    result = lb if lb == ub else [lb, ub]
    theta = cert.get('theta')
    _require(type(theta) is type(result) and theta == result and
             (type(theta) is int or all(type(x) is int for x in theta)), 'thickness')
    return result


def corrupt_planar(cert):
    """Return a reordered rotation with intact incidence and positive genus."""
    candidate = deepcopy(cert)
    for layer in candidate['layers']:
        rot = layer['rotation']
        allowed = {(u, w) for u, row in enumerate(rot) for w in row}
        for row in rot:
            if len(row) < 3:
                continue
            for j in range(1, len(row)):
                row[0], row[j] = row[j], row[0]
                try:
                    _layer(rot, len(rot), allowed)
                except ValueError as error:
                    if str(error) == 'positive genus':
                        return candidate
                    raise
                row[0], row[j] = row[j], row[0]
    raise ValueError('no mutation found')
