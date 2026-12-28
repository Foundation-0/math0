"""Exact multiplication tables for all groups used in the Cayley exhaustion (orders 17,35,39,42,43).
Each group is built from an explicit model, checked for the group axioms, and the groups of one
order are distinguished by their element-order statistics (an isomorphism invariant)."""
import itertools, json, sys
from collections import Counter

def cyclic(n):
    return [(k,) for k in range(n)], lambda x, y: ((x[0] + y[0]) % n,)

def affine(p, mults):
    # x -> a x + b over Z_p, a in mults (subgroup of Z_p^*): element (a,b); (a,b)*(c,d) = x -> a(cx+d)+b
    els = [(a, b) for a in mults for b in range(p)]
    return els, lambda x, y: ((x[0] * y[0]) % p, (x[0] * y[1] + x[1]) % p)

def dihedral(m):  # order 2m: (r, s) = rotation r, s in {0,1}; (r1,s1)(r2,s2) = (r1 + (-1)^s1 r2, s1+s2)
    els = [(r, s) for s in range(2) for r in range(m)]
    return els, lambda x, y: ((x[0] + (y[0] if x[1] == 0 else -y[0])) % m, (x[1] + y[1]) % 2)

def direct(G, H):
    (eg, mg), (eh, mh) = G, H
    els = [(a, b) for a in eg for b in eh]
    return els, lambda x, y: (mg(x[0], y[0]), mh(x[1], y[1]))

def table(G):
    els, mul = G
    idx = {e: i for i, e in enumerate(els)}
    n = len(els)
    T = [[idx[mul(x, y)] for y in els] for x in els]
    # identity, inverses, associativity (exhaustive)
    ident = [i for i in range(n) if all(T[i][j] == j and T[j][i] == j for j in range(n))]
    if not (len(ident) == 1):
        raise SystemExit('check failed: len(ident) == 1')
    e = ident[0]
    inv = [next(j for j in range(n) if T[i][j] == e) for i in range(n)]
    if not (all(T[inv[i]][i] == e for i in range(n))):
        raise SystemExit('check failed: all(T[inv[i]][i] == e for i in range(n))')
    if not (all(T[T[a][b]][c] == T[a][T[b][c]] for a in range(n) for b in range(n) for c in range(n))):
        raise SystemExit('check failed: all(T[T[a][b]][c] == T[a][T[b][c]] for a in range(n) for b in rang')
    # relabel so identity is 0
    perm = [e] + [i for i in range(n) if i != e]
    pos = {v: k for k, v in enumerate(perm)}
    T2 = [[pos[T[perm[a]][perm[b]]] for b in range(n)] for a in range(n)]
    return T2

def order_stats(T):
    n = len(T); st = Counter()
    for x in range(n):
        y, k = x, 1
        while y != 0: y = T[y][x]; k += 1
        st[k] += 1
    return dict(sorted(st.items()))

groups = {
    13: {'Z13': cyclic(13)},
    17: {'Z17': cyclic(17)},
    41: {'Z41': cyclic(41)},
    35: {'Z35': cyclic(35)},
    39: {'Z39': cyclic(39), 'Z13:Z3 (Frobenius F39)': affine(13, [1, 3, 9])},
    42: {'Z42': cyclic(42), 'D21 (dihedral, order 42)': dihedral(21),
         'Z7:Z6 = AGL(1,7) (F42)': affine(7, [1, 2, 3, 4, 5, 6]),
         'Z2 x F21': direct(cyclic(2), affine(7, [1, 2, 4])),
         'Z3 x D7': direct(cyclic(3), dihedral(7)), 'Z7 x S3': direct(cyclic(7), dihedral(3))},
    43: {'Z43': cyclic(43)},
}
out = {}
for n, gs in groups.items():
    sigs = []
    for name, G in gs.items():
        T = table(G); st = order_stats(T)
        abelian = all(T[a][b] == T[b][a] for a in range(n) for b in range(n))
        sigs.append(json.dumps(st))
        out[f'{n}:{name}'] = {'n': n, 'abelian': abelian, 'order_stats': st, 'table': T}
        print(n, name, 'abelian' if abelian else 'nonabelian', st)
    if not (len(set(sigs)) == len(sigs)):
        raise SystemExit(f'order statistics do not separate groups of order {n}')
with open('groups.json', 'w') as fh:
    json.dump(out, fh)
