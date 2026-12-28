"""R(3,6) at n=17: (i) exhaust all 2^8 circulants on Z17 (= all abelian Cayley = all vertex-transitive
graphs of prime order, Turner 1967); (ii) search the 1-apex + Z4^4-orbit ansatz for a (3,6)-graph;
(iii) exact independent verification of the witness by plain enumeration of all 3- and 6-subsets."""
import itertools, json, random, sys

def nbr_masks(n, edges):
    m = [0]*n
    for u, v in edges:
        m[u] |= 1 << v; m[v] |= 1 << u
    return m

def has_clique(masks, k, cand):
    if k == 0: return True
    while cand:
        if bin(cand).count('1') < k: return False
        v = cand.bit_length() - 1
        cand &= ~(1 << v)
        if has_clique(masks, k-1, cand & masks[v]): return True
    return False

def comp(masks, n):
    full = (1 << n) - 1
    return [(~masks[v] & full) & ~(1 << v) for v in range(n)]

def is_36(masks, n):
    return not has_clique(masks, 3, (1 << n)-1) and not has_clique(comp(masks, n), 6, (1 << n)-1)

def brute_check(n, edges, s, t):
    """plain enumeration of ALL s-subsets and t-subsets (no pruning)"""
    E = set(map(frozenset, edges))
    cl = sum(1 for S in itertools.combinations(range(n), s) if all(frozenset(p) in E for p in itertools.combinations(S, 2)))
    ind = sum(1 for S in itertools.combinations(range(n), t) if not any(frozenset(p) in E for p in itertools.combinations(S, 2)))
    return cl, ind

out = {}
# (i) circulants
n = 17
feasible = []
fail_reason = {'triangle': 0, 'indep6': 0}
for bits in range(256):
    S = {d for d in range(1, 9) if bits >> (d-1) & 1}
    S |= {n - d for d in S}
    edges = [(u, v) for u in range(n) for v in range(u+1, n) if (v - u) % n in S]
    m = nbr_masks(n, edges)
    if has_clique(m, 3, (1 << n)-1): fail_reason['triangle'] += 1
    elif has_clique(comp(m, n), 6, (1 << n)-1): fail_reason['indep6'] += 1
    else: feasible.append(sorted(S))
out['circulant_Z17'] = {'colorings': 256, 'feasible': len(feasible), 'fail_triangle': fail_reason['triangle'], 'fail_indep6': fail_reason['indep6']}
# degree-4 circulants only (forced by parity + Ramsey degree window)
cnt4 = sum(1 for c in itertools.combinations(range(1, 9), 2))
out['circulant_Z17_degree4_sets'] = cnt4
# (ii) apex + Z4 x {0..3} ansatz; vertex (a, x) -> 4a+x, apex = 16; group Z4 acting x -> x+1
def build(vars_):
    edges = []
    idx = 0
    for a in range(4):
        if vars_['in1'][a]:
            for x in range(4): edges.append((4*a+x, 4*a+(x+1) % 4))
        if vars_['in2'][a]:
            for x in range(2): edges.append((4*a+x, 4*a+x+2))
    for a, b in itertools.combinations(range(4), 2):
        for d in range(4):
            if vars_['bt'][(a, b)][d]:
                for x in range(4): edges.append((4*a+x, 4*b+(x+d) % 4))
    for a in range(4):
        if vars_['ap'][a]:
            for x in range(4): edges.append((16, 4*a+x))
    return sorted({tuple(sorted(e)) for e in edges})

keys = [('in1', a) for a in range(4)] + [('in2', a) for a in range(4)] + \
       [('bt', (a, b), d) for a, b in itertools.combinations(range(4), 2) for d in range(4)] + [('ap', a) for a in range(4)]
def decode(bitv):
    v = {'in1': [0]*4, 'in2': [0]*4, 'bt': {p: [0]*4 for p in itertools.combinations(range(4), 2)}, 'ap': [0]*4}
    for key, b in zip(keys, bitv):
        if key[0] == 'bt': v['bt'][key[1]][key[2]] = b
        else: v[key[0]][key[1]] = b
    return v

def count_bad(m, n):
    # number of triangles + number of independent 6-sets (exact, for objective)
    tri = 0
    for u in range(n):
        for v in range(u+1, n):
            if m[u] >> v & 1: tri += bin(m[u] & m[v] & ~((1 << (v+1))-1)).count('1')
    c = comp(m, n)
    def cnt(k, cand):
        if k == 0: return 1
        s = 0
        while cand:
            v = cand.bit_length()-1; cand &= ~(1 << v)
            s += cnt(k-1, cand & c[v])
        return s
    return tri + cnt(6, (1 << n)-1)

rng = random.Random(20261227)
found = None
for restart in range(400):
    bv = [rng.random() < 0.3 for _ in keys]
    cur = count_bad(nbr_masks(17, build(decode(bv))), 17)
    for step in range(400):
        if cur == 0: break
        i = rng.randrange(len(keys)); bv[i] ^= 1
        new = count_bad(nbr_masks(17, build(decode(bv))), 17)
        if new <= cur or rng.random() < 0.05: cur = new
        else: bv[i] ^= 1
    if cur == 0:
        E = build(decode(bv))
        if len(E) == 42: found = E; break
        if found is None or len(E) > len(found): found = E
out['ansatz_restarts_used'] = restart + 1
E = found
m = nbr_masks(17, E)
deg = sorted((bin(x).count('1') for x in m), reverse=True)
tri, ind6 = brute_check(17, E, 3, 6)
_, ind5 = brute_check(17, E, 3, 5)
out['witness'] = {'n': 17, 'edges': E, 'num_edges': len(E), 'degree_sequence': deg,
                  'triangles_bruteforce_all_C(17,3)': tri, 'independent6_bruteforce_all_C(17,6)': ind6,
                  'independent5_count': ind5, 'is_(3,6)_graph': tri == 0 and ind6 == 0}
with open('r36_n17_result.json', 'w') as fh:
    json.dump(out, fh, indent=1)
print(json.dumps({k: v for k, v in out.items() if k != 'witness'}), json.dumps({k: v for k, v in out['witness'].items() if k != 'edges'}))
