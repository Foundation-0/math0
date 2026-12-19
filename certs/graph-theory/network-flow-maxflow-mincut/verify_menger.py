"""Verify Menger certificates by path incidence and deletion in the original graph."""

from copy import deepcopy
import json
from pathlib import Path


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def distinct_object(entries):
    obj = dict(entries)
    require(len(entries) == len(obj), 'duplicate JSON key')
    return obj


def vertices(seq, n):
    require(type(seq) is list and all(type(i) is int and 0 <= i < n for i in seq),
            'vertex domain')
    require(len(set(seq)) == len(seq), 'repeated vertex')
    return set(seq)


def pairs(seq, n):
    require(type(seq) is list, 'edge list')
    result = set()
    for pair in seq:
        require(len(vertices(pair, n)) == 2, 'bad edge')
        result.add(tuple(pair))
    require(len(result) == len(seq), 'duplicate edge')
    return result


def disconnected(arcs, t):
    found = {0}
    while True:
        added = {v for u, v in arcs if u in found} - found
        if not added:
            return t not in found
        found.update(added)


def check(row):
    require(type(row) is dict and set(row) == {'name', 'directed', 'n', 'edges',
                                               'edge', 'vertex'}, 'graph fields')
    n, directed = row['n'], row['directed']
    require(type(n) is int and 2 <= n <= 30 and type(directed) is bool
            and type(row['name']) is str, 'graph parameters')
    t = n - 1
    arcs = pairs(row['edges'], n)
    if not directed:
        require(all(u < v for u, v in arcs), 'undirected orientation')
        arcs |= {(v, u) for u, v in arcs}
    require((row['vertex'] is None) == ((0, t) in arcs), 'separator applicability')
    for kind in ('edge', 'vertex'):
        cert = row[kind]
        if kind == 'vertex' and cert is None:
            continue
        require(type(cert) is dict and set(cert) == {'cut', 'source', 'paths'}
                and type(cert['paths']) is list, 'witness fields')
        used = set()
        for path in cert['paths']:
            nodes = vertices(path, n)
            require(len(nodes) >= 2 and path[0] == 0 and path[-1] == t, 'terminals')
            steps = set(zip(path, path[1:]))
            require(steps <= arcs, 'missing arc')
            if kind == 'vertex':
                resources = nodes - {0, t}
            elif directed:
                resources = steps
            else:
                resources = {frozenset(step) for step in steps}
            require(used.isdisjoint(resources), 'path overlap')
            used.update(resources)

        if kind == 'edge':
            cut = pairs(cert['cut'], n)
            side = vertices(cert['source'], n)
            require(0 in side and t not in side, 'edge partition')
            require(cut == {(u, v) for u, v in arcs if u in side and v not in side},
                    'crossing arcs')
            remaining = arcs - cut
            if not directed:
                remaining -= {(v, u) for u, v in cut}
        else:
            cut = vertices(cert['cut'], n)
            require(cut.isdisjoint({0, t}), 'terminal in separator')
            remaining = {(u, v) for u, v in arcs if u not in cut and v not in cut}
            # Interpret the source side as membership for each entry and exit.
            side = vertices(cert['source'], 2*n - 2)
            require(0 in side and 2*n - 3 not in side, 'split partition')
            entry = [True] + [i in side for i in range(1, 2*t - 1, 2)] + [False]
            leave = [True] + [i in side for i in range(2, 2*t, 2)] + [False]
            require(all(not leave[u] or entry[v] for u, v in arcs), 'transport cut')
            require(cut == {i for i in range(n) if entry[i] and not leave[i]},
                    'split cut')
        require(disconnected(remaining, t), 'unblocked path')
        require(len(cut) == len(cert['paths']), 'packing vs separator')


def exhaustive_minima(row):
    """Independently price every partition and test every internal deletion set."""
    n = row['n']
    graph = [set() for _ in range(n)]
    for u, v in row['edges']:
        graph[u].add(v)
        if not row['directed']:
            graph[v].add(u)
    edge_min = vertex_min = n
    for mask in range(1 << (n - 2)):
        subset = {i for i in range(1, n - 1) if mask & (1 << (i - 1))}
        side = subset | {0}
        edge_min = min(edge_min, sum(len(graph[u] - side) for u in side))
        if row['vertex'] is not None:
            visited, stack = {0}, [0]
            while stack:
                new = graph[stack.pop()] - subset - visited
                visited.update(new)
                stack.extend(new)
            if n - 1 not in visited:
                vertex_min = min(vertex_min, len(subset))
    require(edge_min == len(row['edge']['paths']), 'enumerated edge cut')
    if row['vertex'] is not None:
        require(vertex_min == len(row['vertex']['paths']), 'enumerated separator')


def reject(row, reason):
    try:
        check(row)
    except ValueError as exc:
        if str(exc) != reason:
            raise
        return 1
    raise RuntimeError(f'accepted corruption of {reason}')


def damage_packing(row, kind):
    proof = row[kind]
    if proof['paths']:
        paths, reason = proof['paths'][1:], 'packing vs separator'
    else:
        paths, reason = [[0, row['n'] - 1]], 'missing arc'
    return reject(row | {kind: proof | {'paths': paths}}, reason)


def mutations(example):
    count = 0
    for kind in ('edge', 'vertex'):
        for key, bad, reason in (
            ('paths', [], 'packing vs separator'),
            ('paths', [[0, 1, 4, 5]] * 2, 'path overlap'),
            ('paths', [[0, 2, 4, 5]], 'missing arc'),
            ('paths', [[1, 4, 5]], 'terminals'),
            ('paths', [[0, 1, 1, 5]], 'repeated vertex'),
            ('paths', [[0, True, 4, 5]], 'vertex domain'),
            ('paths', [[0, 6, 5]], 'vertex domain'),
            ('source', [0, 0], 'repeated vertex'),
            ('source', [], 'edge partition' if kind == 'edge' else 'split partition'),
            ('cut', [], 'crossing arcs' if kind == 'edge' else 'split cut'),
        ):
            row = deepcopy(example['reroute'])
            row[kind][key] = bad
            count += reject(row, reason)

    for key, bad, reason in (
        ('source', [0], 'transport cut'), ('cut', [0, 1], 'terminal in separator')
    ):
        row = deepcopy(example['reroute'])
        row['vertex'][key] = bad
        count += reject(row, reason)
    row = deepcopy(example['funnel-u'])
    row['vertex']['paths'] = row['edge']['paths']
    count += reject(row, 'path overlap')
    row = deepcopy(example['reroute'])
    row['vertex'] = None
    count += reject(row, 'separator applicability')
    row = deepcopy(example['reroute'])
    row['edges'].append([1, 3])
    count += reject(row, 'duplicate edge')

    # Two simple routes use the same undirected link in opposite directions.
    row = dict(name='opposite', n=4, directed=False,
               edges=[[0, 1], [0, 2], [1, 2], [1, 3], [2, 3]],
               edge=dict(source=[0], cut=[[0, 1], [0, 2]],
                         paths=[[0, 1, 2, 3], [0, 2, 1, 3]]),
               vertex=dict(source=[0, 1, 3], cut=[1, 2], paths=[[0, 1, 3], [0, 2, 3]]))
    count += reject(row, 'path overlap')
    row['directed'] = True
    row['edges'].append([2, 1])
    check(row)  # Opposite directed arcs are distinct resources.
    return count


def main():
    expected = {'funnel-u': (False, 17, 7, 1), 'funnel-d': (True, 17, 7, 1),
                'reroute': (True, 6, 2, 2), 'wide': (False, 30, 28, 28),
                'dense': (True, 18, 16, 16)}
    examples = {}
    names = set()
    edge_paths = vertex_paths = splits = rejected = 0
    with (Path(__file__).parent / 'data' / 'menger.jsonl').open(encoding='utf-8') as stream:
        for line in stream:
            row = json.loads(line, object_pairs_hook=distinct_object)
            check(row)
            name, n, directed = row['name'], row['n'], row['directed']
            require(name not in names, 'repeated graph')
            names.add(name)
            edge_count = len(row['edge']['paths'])
            edge_paths += edge_count
            rejected += damage_packing(row, 'edge')
            if row['vertex'] is not None:
                splits += 1
                rejected += damage_packing(row, 'vertex')
                vertex_paths += len(row['vertex']['paths'])
            if name in expected:
                require((directed, n, edge_count, len(row['vertex']['paths'])) ==
                        expected[name], 'named instance')
                examples[name] = row
            else:
                require(n == (4 if directed else 5), 'enumeration order')
                exhaustive_minima(row)
                board = [(i, j) for i in range(n) for j in range(n)
                         if i < j or (directed and j < i)]
                code = sum(1 << board.index(tuple(e)) for e in row['edges'])
                require(name == ('D' if directed else 'U') + str(code), 'instance index')
    require(len(names) == 4096 + 1024 + len(expected) and examples.keys() == expected.keys()
            and splits == 2048 + 512 + len(expected), 'incomplete Menger suite')
    rejected += mutations(examples)
    print(f'Menger edge={len(names)} vertex={splits} edge_paths={edge_paths} '
          f'vertex_paths={vertex_paths} mutations={rejected} PASS')


if __name__ == '__main__':
    main()
