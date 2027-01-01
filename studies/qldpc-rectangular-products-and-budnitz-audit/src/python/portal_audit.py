"""Independent exact checks on four public witness collections. Standard library only."""
from collections import Counter, deque
from itertools import combinations
import json
from math import comb
from pathlib import Path

DATA = Path(__file__).resolve().parents[2] / 'data' / 'portal'


def require(p, clue):
    if not p:
        raise ValueError(clue)


def cayley(row):
    a, b, r, n, d, D = (row[x] for x in ('a', 'b', 'r', 'N', 'd', 'k'))
    S = set(row['S'])
    require(len(S) == d == len(row['S']) and n == a*b and 0 < min(S) <= max(S) < n, 'Cayley degree')
    require(1 != r % a and pow(r, b, a) == 1, 'invalid action')
    powers = [pow(r, i, a) for i in range(b)]

    def mul(u, v):
        return (u//b + powers[u % b]*(v//b)) % a*b + (u+v) % b

    require(mul(1, b) != mul(b, 1), 'abelian')
    require(all(any(mul(u, v) == mul(v, u) == 0 for v in S) for u in S), 'inverse closure')
    # By left translation the origin has the same eccentricity and local girth as every vertex.
    dist = {0: 0}
    parent = {0: None}
    queue = deque([0])
    shortest = n+1
    while queue:
        u = queue.popleft()
        for s in S:
            v = mul(u, s)
            if v not in dist:
                dist[v] = dist[u]+1
                parent[v] = u
                queue.append(v)
            elif parent[u] != v and parent[v] != u:
                shortest = min(shortest, dist[u]+dist[v]+1)
    require(len(dist) == n and max(dist.values()) == D and shortest == row['girth'], 'Cayley metric')
    return [n, d, D, shortest, sorted(Counter(dist.values()).values())]


def graph6(s):
    # Small-order graph6 uses column-major upper triangle, most significant bit first.
    n = ord(s[0])-63
    raw = ''.join(format(ord(c)-63, '06b') for c in s[1:])
    require(0 < n <= 62 and len(raw) == 6*((comb(n, 2)+5)//6)
            and not raw[comb(n, 2):].strip('0'), 'graph6 length')
    adj = [0]*n
    for j in range(n):
        for i in range(j):
            if raw[comb(j, 2)+i] == '1':
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def layers():
    # Reconstruct the 44-point graph from the three published difference sets.
    A, C, B = {7, 15, 10, 12, 11}, {4, 18, 5, 17, 11}, {0, 1, 3, 9}
    adj = [0]*44
    for i, j in combinations(range(44), 2):
        T = C if i >= 22 else A if j < 22 else B
        if (j-i) % 22 in T:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    require(all(x.bit_count() == 9 for x in adj), 'degree 9')
    return adj


def saturated(adj, target):
    n = len(adj)
    all_vertices = (1 << n)-1

    # Intersect complement neighbourhoods. Any independent k-set has a first
    # chosen bit in the current ordering, hence one of these recursive branches.
    def independent(pool, k):
        if k == 0:
            return True
        while pool.bit_count() >= k:
            bit = pool & -pool
            pool ^= bit
            if independent(pool & ~adj[bit.bit_length()-1], k-1):
                return True
        return False

    require(not independent(all_vertices, target), 'independence upper bound')
    edges = 0
    for i, j in combinations(range(n), 2):
        if adj[i] >> j & 1:
            edges += 1
            require(not adj[i] & adj[j], 'triangle')
            pool = all_vertices & ~(adj[i] | adj[j])
            require(independent(pool, target-2), 'removable edge')
        else:
            require(adj[i] & adj[j], 'unsaturated nonedge')
    require(0 < edges < comb(n, 2), 'vacuous saturation')
    return [n, target-1, edges, comb(n, 2)-edges]


def ramsey():
    signatures = {21: set(), 22: set()}
    rows = []
    for s in (DATA/'ramsey.g6').read_text().splitlines():
        adj = graph6(s)
        n = len(adj)
        k, l = {21: (2, 6), 22: (1, 4)}[n]
        invariant = sum(sum((u & v).bit_count() == k for v in adj) == l for u in adj)
        rows.append(saturated(adj, 7)+[invariant])
        signatures[n].add(invariant)
    require(len(rows) == 11 and len(signatures[21]) == 7 and len(signatures[22]) == 4, 'isomorphism test')
    return rows, saturated(layers(), 12)


def covering_array(record):
    N, t, k, v, data = record
    require(2 <= t <= k and 1 < v <= 9 and N >= v**t and len(data) == N*k
            and set(data) == set('012345678'[:v]), 'array dimensions or alphabet')
    # Each mask encodes the rows with symbol x in column j.
    columns = [[0]*v for _ in range(k)]
    for i in range(N):
        for j, c in enumerate(data[i*k:(i+1)*k]):
            columns[j][ord(c)-48] |= 1 << i

    def visit(start, left, rows):
        if left == 1:
            for col in columns[start:]:
                for subset in col:
                    if not rows & subset:
                        raise ValueError('uncovered tuple')
            return
        for j in range(start, k-left+1):
            for subset in columns[j]:
                visit(j+1, left-1, rows & subset)

    visit(0, t, (1 << N)-1)
    return [N, t, k, v, comb(k, t)*v**t]


def reject_mutations(groups):
    bad = dict(groups[0], S=[0]+groups[0]['S'][1:])
    g = layers()
    g[0] |= 1 << 1
    g[1] |= 1
    for f, arg in [(cayley, bad), (lambda h: saturated(h, 12), g), (covering_array, [4, 2, 2, 2, '00011010'])]:
        try:
            f(arg)
        except ValueError:
            continue
        raise AssertionError('mutation accepted')


def main():
    groups = json.loads((DATA/'cayley.json').read_text())
    reject_mutations(groups)
    graphs = [cayley(row) for row in groups]
    small, large = ramsey()
    arrays = [covering_array(a) for a in json.loads((DATA/'arrays.json').read_text())]
    require(len(graphs) == 17 and len(arrays) == 26, 'missing cases')
    print(json.dumps(dict(cayley_n_degree_diameter_girth_sorted_layer_sizes=graphs,
                          ramsey_n_alpha_edges_missing_invariant=small,
                          ramsey_n_alpha_edges_missing=large,
                          covering_N_t_k_v_tuples=arrays, tuples=sum(x[-1] for x in arrays),
                          mutations_rejected=3), indent=1))


if __name__ == '__main__':
    main()
