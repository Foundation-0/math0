"""Independent re-verification of the Cayley exhaustion (no shared code with cayley.cpp).
Walks the complete binary decision tree over inverse classes; every pruned branch must be
justified by an EXPLICIT monochromatic clique (vertex list incl. identity) that is re-checked
pairwise against the group table: for all x != y in the clique, x^-1 y lies in the colour set.
Every complete leaf is re-checked by plain exhaustive clique search. Reports leaves covered."""
import json, sys, itertools
sys.setrecursionlimit(10000)
with open('groups.json') as fh:
    d = json.load(fh)
key, s, t = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
G = d[key]; n = G['n']; T = G['table']
inv = [next(y for y in range(n) if T[x][y] == 0) for x in range(n)]
classes = []
seen = set()
for x in range(1, n):
    if x not in seen:
        seen |= {x, inv[x]}; classes.append(sorted({x, inv[x]}))

def find_clique(X, k):
    """clique of size k in Cay(G,X) through identity 0: returns list or None (simple DFS)"""
    Xs = sorted(X)
    def ext(cl, cands):
        if len(cl) == k: return cl
        for i, y in enumerate(cands):
            if all(T[inv[z]][y] in X for z in cl if z != 0):
                r = ext(cl + [y], cands[i+1:])
                if r: return r
        return None
    return ext([0], Xs)

def check_clique(cl, X, k):
    if not (len(cl) == k and len(set(cl)) == k and 0 in cl):
        raise SystemExit('check failed: len(cl) == k and len(set(cl)) == k and 0 in cl')
    for a, b in itertools.permutations(cl, 2):
        if not (T[inv[a]][b] in X):
            raise SystemExit('bad clique witness')
    return True

pruned_leaves = 0; feasible = 0; prunes = 0
def rec(i, I, O):
    global pruned_leaves, feasible, prunes
    if i == len(classes):
        # complete: must be (s,t)-free -> counted as feasible
        if not (find_clique(I, s) is None and find_clique(O, t) is None):
            raise SystemExit('check failed: find_clique(I, s) is None and find_clique(O, t) is None')
        feasible += 1; return
    c = set(classes[i])
    for side in (0, 1):
        I2, O2 = (I | c, O) if side == 0 else (I, O | c)
        X, k = (I2, s) if side == 0 else (O2, t)
        cl = find_clique(X, k)
        if cl is not None:
            check_clique(cl, X, k); prunes += 1
            pruned_leaves += 2 ** (len(classes) - i - 1)
        else:
            rec(i + 1, I2, O2)
rec(0, frozenset(), frozenset())
total = 2 ** len(classes)
print(f'{key} (s,t)=({s},{t}) classes={len(classes)} prunes(with explicit clique)={prunes} '
      f'leaves_covered={pruned_leaves + feasible}/{total} feasible={feasible}')
if not (pruned_leaves + feasible == total):
    raise SystemExit('check failed: pruned_leaves + feasible == total')
