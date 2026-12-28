"""Exact probe of the affine Ramsey quotient step: does a monochromatic good
triangle (i<j<k, same cross-pair matching on all three edges) force
A_j^* A_j = 0? Exact arithmetic over the scalar-affine group
{x -> a x + b}, a,b in Q."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from collections import Counter

def mul(g, h):
    return (g[0] * h[0], g[1] + g[0] * h[1])

def inv(g):
    return (1 / g[0], -g[1] / g[0])

def star_prod_zero(A, B):
    c = Counter(mul(inv(a), b) for a in A for b in B)
    return all(v % 2 == 0 for v in c.values())

def joint_classes_even(A, B, C):
    m = len(A)
    key = {}
    for s in range(m):
        for t in range(m):
            k = (mul(inv(A[s]), B[t]), mul(inv(A[s]), C[t]), mul(inv(B[s]), C[t]))
            key[k] = key.get(k, 0) + 1
    return all(v % 2 == 0 for v in key.values())

def run(slopes, trans, m):
    pool = [(F(a), F(b)) for a in slopes for b in trans]
    sets = list(combinations(pool, m))
    good = {}
    for i, A in enumerate(sets):
        for j in range(i + 1, len(sets)):
            if star_prod_zero(A, sets[j]):
                good.setdefault(i, set()).add(j); good.setdefault(j, set()).add(i)
    found = []
    for jb, B in enumerate(sets):
        if star_prod_zero(B, B):
            continue
        nb = sorted(good.get(jb, ()))
        for ia, kc in combinations(nb, 2):
            if kc not in good.get(ia, ()):
                continue
            A, C = sets[ia], sets[kc]
            for sb in permutations(B):
                for sc in permutations(C):
                    if joint_classes_even(A, sb, sc):
                        found.append((A, sb, sc)); break
                if found and found[-1][1] == sb:
                    break
            if found:
                return found, len(sets)
    return found, len(sets)

if __name__ == "__main__":
    import sys
    pools = [((1, -1), range(5), 4)]
    if "--full" in sys.argv:  # second pool takes about 2 minutes
        pools.append(((1, -1, 2, -2), range(4), 4))
    for slopes, trans, m in pools:
        found, ns = run(slopes, trans, m)
        print("pool slopes", slopes, "trans", list(trans), "m", m, "sets", ns,
              "counterexample" if found else "none")
        for A, B, C in found[:1]:
            fmt = lambda S: [(str(a), str(b)) for a, b in S]
            print(" A_i =", fmt(A)); print(" A_j =", fmt(B)); print(" A_k =", fmt(C))
            c = Counter(mul(inv(x), y) for x in B for y in B)
            print(" odd classes of A_j^*A_j:", sorted((str(k[0]), str(k[1])) for k, v in c.items() if v % 2))
