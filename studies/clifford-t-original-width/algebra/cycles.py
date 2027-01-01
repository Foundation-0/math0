"""Rediscover the two longer CCZ identities by sampling independent exterior products."""

import os

os.environ["CUDA_VISIBLE_DEVICES"] = ""
import random
import itertools
from functools import reduce
import operator

random.seed(3200)


def build(n=7):
    labels = [
        sum(1 << i for i in t)
        for d in (1, 2, 3)
        for t in itertools.combinations(range(n), d)
    ]
    fl = {}

    def poly(a, b, c):
        ans = 0
        for i, j, k in itertools.product(*(bits[y] for y in (a, b, c))):
            ans ^= pick[i | j | k]
        return ans

    bits = {y: [1 << i for i in range(n) if y >> i & 1] for y in range(1 << n)}
    pick = {x: 1 << i for i, x in enumerate(labels)}

    def add(T):
        a, b, c = T
        col = poly(a, b, c) >> (n * (n + 1) // 2)
        E = [0, a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c]
        fl[col] = (set(E[1:]), E)

    for i, j, k in itertools.combinations(range(n), 3):
        m = sum(1 << t for t in (i, j, k))

        def choices(t):
            return ((1 << t) | q for q in range(1 << t) if not q & m)

        for t in itertools.product(*(choices(t) for t in (i, j, k))):
            add(t)
    print("flat count", len(fl), flush=True)

    def reducevec(a, b, site):
        while a and a.bit_length() in site:
            u, v = site[a.bit_length()]
            a ^= u
            b ^= v
        return a, b

    # A 3-space admits seven nonzero evaluation patterns. Its cubic part
    # is unchanged. Solve for quadratic corrections, sample the residual
    # choices and accept only when the full ANF vanishes.
    def lift(cols):
        alternatives = []
        for c in cols:
            E = fl[c][1]
            terms = []
            for d in range(1, 8):
                x, y, z = list(i for i in range(1, 8) if (d & i).bit_count() & 1)[:3]
                terms.append((poly(E[x], E[y], E[z]), [E[x], E[y], E[z]]))
            alternatives.append(terms)
        origin = reduce(operator.xor, (T[6][0] for T in alternatives))
        basis = {}
        null = []
        for h, T in enumerate(alternatives):
            for j in range(3):
                x = (T[6][0] ^ T[6 - (1 << j)][0]) >> n
                r, v = reducevec(x, 1 << (h * 3 + j), basis)
                if r:
                    basis[r.bit_length()] = (r, v)
                else:
                    null.append(v)
        r, v = reducevec(origin >> n, 0, basis)
        if r:
            return
        for _ in range(100000):
            Y = v ^ reduce(operator.xor, (t for t in null if random.getrandbits(1)), 0)
            if any((Y >> 3 * i) & 7 == 7 for i in range(len(cols))):
                continue
            sel = [T[6 - ((Y >> 3 * i) & 7)] for i, T in enumerate(alternatives)]
            if not reduce(operator.xor, (a for a, b in sel)):
                return [b for a, b in sel]

    desired = {19, 23}
    allcols = list(fl.keys())
    # A dependent next column gives a unique relation with a subset of
    # a sampled independent family. Reject every mergeable pair.
    for trial in range(100):
        basis = {}
        chosen = []
        avail = random.sample(allcols, 200)
        for c in avail:
            if any(len(fl[c][0] & fl[d][0]) > 1 for d in chosen):
                continue
            u, v = reducevec(c, 1 << len(chosen), basis)
            if u:
                chosen.append(c)
                basis[u.bit_length()] = (u, v)
                if len(basis) >= 34:
                    break
        for c in allcols:
            u, v = reducevec(c, 0, basis)
            num = v.bit_count() + 1
            if u or num not in desired:
                continue
            picks = [d for i, d in enumerate(chosen) if (v >> i) & 1]
            if any(len(fl[c][0] & fl[d][0]) > 1 for d in picks):
                continue
            terms = lift(picks + [c])
            if terms is not None:
                print("cycle", num, terms, flush=True)
                desired.remove(num)
                if not desired:
                    return


build()
