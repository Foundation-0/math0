"""Translate JSON witnesses into decimal native input. No solver imports."""

from collections import Counter
import json
from pathlib import Path


def records(family):
    path = Path(__file__).parent / 'data' / (family + '.jsonl')
    with path.open(encoding='utf-8') as stream:
        for line in stream:
            yield json.loads(line)


def mask(vertices):
    return sum(1 << i for i in vertices)


def network(n, value, side, edges, flow):
    if len(edges) != len(flow):
        raise ValueError('edge count mismatch')
    return n, len(edges), value, mask(side), [(*e, f) for e, f in zip(edges, flow)]


def menger(row, split):
    proof = row['vertex' if split else 'edge']
    n = row['n']
    arcs = [(u, v) for u, v in row['edges']]
    if not row['directed']:
        arcs += [(v, u) for u, v in row['edges']]
    # Use the displayed paths, so a native primal check is independent
    # of any circulation left over during blocking-flow extraction.
    count = Counter((a, b) for p in proof['paths'] for a, b in zip(p, p[1:]))
    flow = [count[e] for e in arcs]
    if split:
        entry = [0] + [2*v-1 for v in range(1, n)]
        exit_node = [2*v for v in range(n-1)] + [2*n-3]
        edges = [(exit_node[u], entry[v], n) for u, v in arcs]
        visits = Counter(v for p in proof['paths'] for v in p[1:-1])
        for v in range(1, n-1):
            edges.append((entry[v], exit_node[v], 1))
            flow.append(visits[v])
        n = 2*n - 2
    else:
        edges = [(u, v, 1) for u, v in arcs]
    return network(n, len(proof['paths']), proof['source'], edges, flow)


def bipartite(row):
    nl = row['nl']
    adj, matched = [0] * nl, [0] * nl
    for u, v in row['edges']:
        adj[u] |= 1 << v
    for u, v in row['matching']:
        matched[u] |= 1 << v
    return (nl, row['nr'], mask(row['cover_left']), mask(row['cover_right']),
            mask(row['hall']), row['deficit'], list(zip(adj, matched)))


def main():
    networks = []
    overlapping = {}
    for r in records('flow'):
        networks.append(network(r['n'], r['value'], r['S'], r['edges'], r['flow']))
        if r['name'].startswith('unit-'):
            overlapping[tuple((u, v) for u, v, _ in r['edges'])] = r['value']
    for r in records('menger'):
        if r['directed'] and r['n'] == 4:
            value = overlapping.pop(tuple(map(tuple, r['edges'])))
            if value != len(r['edge']['paths']):
                raise ValueError('unit-flow and directed connectivity disagree')
        networks.append(menger(r, False))
        if r['vertex'] is not None:
            networks.append(menger(r, True))
    if overlapping:
        raise ValueError('missing connectivity cases')
    boards = [bipartite(r) for r in records('matching') if r['kind'] == 'bipartite']

    # Group similar dimensions so a SIMD packet needs little padding.
    print(len(networks), len(boards))
    for group in (networks, boards):
        for *header, body in sorted(group, key=lambda r: r[:2]):
            print(*header)
            for entry in body:
                print(*entry)


if __name__ == '__main__':
    main()
