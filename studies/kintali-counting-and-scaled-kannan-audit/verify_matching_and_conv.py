"""Exhaustive finite tests for NEXP.tex 1422-1983, using only Python integers."""
import os
os.environ["CUDA_VISIBLE_DEVICES"] = ""
from functools import lru_cache, reduce
from itertools import combinations, combinations_with_replacement, product
from math import prod
from operator import xor


def require(ok, *args):
    if not ok:
        raise ValueError(args)


def subs(u):
    v = u
    while True:
        yield v
        if not v:
            return
        v = (v-1) & u


def indices(mask):
    while mask:
        yield (mask & -mask).bit_length()-1
        mask &= mask-1


def bitxor(values):
    return reduce(xor, values, 0)


def deleted(face):
    for i in range(len(face)):
        yield face[:i]+face[i+1:]


def columns(faces, rows):
    ids = {f: i for i, f in enumerate(rows)}
    return [sum(1 << ids[g] for g in deleted(f)) for f in faces]


def solve(cols, target=None):
    """Rank only, or recover a preimage by column elimination."""
    piv = {}
    for i, x in enumerate(cols):
        hist = 0 if target is None else 1 << i
        while x:
            k = x.bit_length()-1
            if k not in piv:
                piv[k] = x, hist
                break
            v, u = piv[k]
            x, hist = x ^ v, hist ^ u
    if target is None:
        return len(piv)
    wanted = target
    hist = 0
    while target:
        k = target.bit_length()-1
        require(k in piv, "inconsistent system", k)
        v, u = piv[k]
        target, hist = target ^ v, hist ^ u
    require(wanted == sum_target(cols, hist), "parity")
    return hist


def sum_target(cols, hist):
    out = 0
    for j in indices(hist):
        out ^= cols[j]
    return out


def homology(levels, s):
    # levels[0] contains the empty face. Test d*d and exactness on whole spaces.
    previous, rank = [0], 0
    for q in range(-1, s+1):
        cols = columns(levels[q+2], levels[q+1])
        require(all(bitxor(previous[i] for i in indices(c)) == 0 for c in cols), "d*d")
        nxt = solve(cols)
        if rank+nxt != len(levels[q+1]):
            return False
        previous, rank = cols, nxt
    return True


def union_test():
    all_faces = list(subs(7))
    complexes = [frozenset(i for i in all_faces if k >> i & 1) for k in range(1, 256, 2)]
    complexes = [c for c in complexes if all(set(subs(i)) <= c for i in c)]

    @lru_cache(None)
    def fills(c, t):
        return homology([[tuple(indices(v)) for v in c if v.bit_count() == i]
                         for i in range(t+3)], t)
    tested = good = 0
    for m in range(1, 5):
        for fam in combinations_with_replacement(complexes, m):
            for t in range(-1, 3):
                tested += 1
                if all(fills(frozenset.intersection(*part), t+1-b)
                       for b in range(1, min(m, t+2)+1) for part in combinations(fam, b)):
                    require(fills(frozenset.union(*fam), t), "union", fam, t)
                    good += 1
    require(len(complexes) == 19 and good > 0, "universe")
    return good, tested


def slots(r, n):
    return [sum(1 << j for j in c) for c in combinations(range(n), r)]


def levels_of(r, n, j, top):
    layers = [[()]]
    options = slots(r, n)
    for _ in range(top):
        layers.append([face+((i, v),) for face in layers[-1]
                       for i in range(face[-1][0]+1 if face else 0, j)
                       for v in options if not v & sum(u for _, u in face)])
    return layers


def colored_test():
    cases = 0
    for r, last in ((1, 4), (2, 3), (3, 2), (4, 2)):
        for j in range(1, last+1):
            for s in range(-1, j-1):
                for n in range(r*j+s+1, r*j+s+3):
                    levels = levels_of(r, n, j, s+2)
                    require(homology(levels, s), "filling", r, j, n, s)
                    cases += 1
    require(not homology(levels_of(1, 2, 2, 2), 0), "sharp edge case")
    return cases


def weights(r, size):
    n = r*size+size-1
    weights_prev = {()}
    for j in range(1, size+1):
        levels = levels_of(r, n, j, j)
        lower, upper = levels[-2:]
        target = sum(1 << i for i, f in enumerate(lower)
                     if tuple(v for _, v in f) in weights_prev)
        if j > 1:
            require(sum_target(columns(lower, levels[-3]), target) == 0, "not cycle", r, j)
        cols = columns(upper, lower)
        hist = solve(cols, target)
        require(sum_target(cols, hist) == target, "boundary")
        ordered = {tuple(v for _, v in upper[i]) for i in indices(hist)}
        for i in range(j):
            parity = set()
            for f in ordered:
                parity ^= {f[:i]+f[i+1:]}
            require(parity == weights_prev, "deletion", r, j, i)
        weights_prev = ordered
    g = set()
    for f in weights_prev:
        g ^= {tuple(sorted(f))}
    # Every coefficient, including zero constraints, in the translated polynomial.
    residual = set()
    for f in g:
        for j in range(size):
            residual ^= set(combinations(f, j))
    require(residual == {()}, "proper incidence", r, size, residual)
    return g


def matching_test():
    cases = 0
    for r, m in ((1, 1), (1, 2), (1, 4), (2, 2), (3, 2), (4, 2)):
        n = r*m+m-1
        g = weights(r, m)
        options = slots(r, n)
        if n+len(options) <= 16:
            # One bit per assignment to z. Check both sigma values.
            full = (1 << (1 << len(options)))-1
            z = {u: sum(1 << x for x in range(1 << len(options)) if x >> i & 1)
                 for i, u in enumerate(options)}
            for alpha in range(1 << n):
                def evaluate(sigma):
                    return bitxor(reduce(int.__and__,
                                          (z[u] ^ (full if sigma and not u & ~alpha else 0)
                                           for u in f))
                                  for f in g if (sum(f) | alpha) == (1 << n)-1)
                for sigma in (0, 1):
                    require(evaluate(sigma) ^ evaluate(0) ==
                            (full if sigma and alpha == (1 << n)-1 else 0), "translation")
                    cases += 1 << len(options)
        if r == 4 and m == 2:
            # Test the signed transport of SELECTORS on every disjoint pair
            # under each adjacent transposition. Multiplying on support g
            # kills all endpoint signs and keeps the global sign change.
            def neg(xs):
                return sum(x > y for x, y in combinations(xs, 2)) % 2
            def edge(u, v):
                return neg([*indices(u), *indices(v), *indices(((1 << n)-1) ^ (u | v))])
            for i in range(n-1):
                perm = list(range(n))
                perm[i], perm[i+1] = perm[i+1], perm[i]
                def move(u):
                    return [perm[t] for t in indices(u)]
                def mapped(u):
                    return sum(1 << j for j in move(u))
                delta = 0
                for u, v in combinations(sorted(options), 2):
                    if not u & v:
                        diff = edge(u, v) ^ edge(mapped(u), mapped(v))
                        require(diff ^ neg(move(u)) ^ neg(move(v)) == 1, "sign")
                        if (u, v) in g:
                            delta ^= diff
                require(delta == 1, "odd product")
    # All matching weights fail the proper marginal test for (r,D)=(1,3).
    triples = list(combinations(range(5), 3))
    constraints = [1+sum(2 << j for j in t) for t in triples]
    require(all(sum_target(constraints, x) != 1 for x in range(1 << len(triples))),
            "non-power control")
    # Prime-field generalisation. For r=1, D=3 and N=5 take every
    # triple with coefficient 1. All nonempty proper marginals vanish mod 3.
    for k in range(3):
        for part in combinations(range(5), k):
            count = sum(set(part) <= set(t) for t in triples)
            require(count % 3 == int(k == 0), "ternary incidence")
    return cases


def transform(vals, mod, inverse=False):
    a = vals.copy()
    stride = 1
    sign = -1 if inverse else 1
    while stride < len(a):
        for start in range(stride, len(a), 2*stride):
            for j in range(start, start+stride):
                a[j] = (a[j]+sign*a[j-stride]) % mod
        stride *= 2
    return a


def ranked(a, b, mod):
    d = len(a).bit_length()-1
    def lift(vals):
        return [transform([v if i.bit_count() == h else 0 for i, v in enumerate(vals)], mod)
                for h in range(d+1)]
    x, y = lift(a), lift(b)
    out = [0]*len(a)
    for h in range(d+1):
        vals = [sum(x[i][q]*y[h-i][q] for i in range(h+1)) % mod for q in range(len(a))]
        vals = transform(vals, mod, True)
        for q, v in enumerate(vals):
            if q.bit_count() == h:
                out[q] = v
    return out


@lru_cache(None)
def pairs_and_shifts(n, mod):
    # One digit per rank. An integer convolution coefficient cannot exceed
    # n*n*(mod-1)^2 even before the Mobius cancellations.
    width = (n*n*(mod-1)**2).bit_length()
    return ([(i, i ^ (1 << j)) for j in range(n.bit_length()-1)
             for i in range(n) if i >> j & 1],
            [i.bit_count()*width for i in range(n)], (1 << width)-1)


def packed_ranked(a, b, mod):
    """Zeta over integer lifts, rank polynomial evaluated at 2^width."""
    edges, shifts, mask = pairs_and_shifts(len(a), mod)
    left = [x << s for x, s in zip(a, shifts)]
    right = [x << s for x, s in zip(b, shifts)]
    for i, j in edges:
        left[i] += left[j]
        right[i] += right[j]
    c = [x*y for x, y in zip(left, right)]
    for i, j in reversed(edges):
        c[i] -= c[j]
    return [((x >> s) & mask) % mod for x, s in zip(c, shifts)]


def selector_test():
    # Exhaust all column pairs including distinct indices. Bilinear basis test.
    total = off = 0
    for d, ws in ((4, [5, 10]), (6, [21, 42]), (6, [21, 26, 38, 41])):
        cs = [c for c in range(1 << d)
              if all(c & (u & ~v) for u in ws for v in ws if u != v)]
        require(len(cs) > 1, "empty family")
        for w, c1, v, c2 in product(ws, cs, ws, cs):
            u, t = c1 & w, c2 & ~v
            if u & t or (u | t) not in cs:
                continue
            total += 1
            require(w == v, "mixed index", d, w, v)
            if c1 == c2:
                require(u | t == c1, "wrong diagonal")
            else:
                off += 1
        for mod in (2, 4, 9, 17, 64):
            for seed in range(5):
                a = [(x*x+seed*x+7) % mod for x in range(1 << d)]
                b = [(3*x+seed+2*x.bit_count()) % mod for x in range(1 << d)]
                direct = [sum(a[u]*b[c ^ u] for u in subs(c)) % mod for c in range(1 << d)]
                require(ranked(a, b, mod) == direct == packed_ranked(a, b, mod), "rank", d, mod, seed)
    # Without admissibility: C1={1}, C2=empty, W0={1}, W1={2}.
    # Only the left label 0 and right label 1 carry values.
    a, b = [0]*4, [0]*4
    a[1 & 1] = b[0 & ~2] = 1
    require(ranked(a, b, 4)[1] == 1 and not (1 & (2 & ~1)), "mixed label control")
    # Admissible, but different prefixes. The example from the blueprint.
    a, b = [0]*16, [0]*16
    a[3 & 5] = b[7 & ~5] = 1
    require(ranked(a, b, 4)[3] == 1 and off > 0, "correction control")
    return total, off


def leaf(l, factors, mod):
    """Use original position names for the final, common subset table."""
    coeff = [0]*(1 << l)
    for omitted, table in factors:
        labels = sorted(subs(((1 << l)-1) ^ omitted))
        vals = transform([table[q] for q in labels], mod, True)
        for q, v in zip(labels, vals):
            coeff[q] += v
    return transform(coeff, mod)


def leaf_test():
    checked = 0
    for l in range(1, 6):
        for mod in (2, 4, 9, 17, 32):
            for s1, s2 in product(range(1 << l), repeat=2):
                fs = [(s, {q: (i+q*q+3*q+1) % mod for q in subs(((1 << l)-1) ^ s)})
                      for i, s in enumerate((s1, s2))]
                require(leaf(l, fs, mod) == [sum(tab[x & ~s] for s, tab in fs) % mod
                                            for x in range(1 << l)], "leaf", l, s1, s2)
                checked += 1
    return checked


def paired(k, l, factors, mod, r, stats):
    """Full small recursion. Sparse indices drop invalid zero terms.

    Each index consists of an omitted-position mask and k functions on
    the whole tuple. The algebra needs admissibility and a common omitted
    set. The large proof constants are only needed for the cost bound.
    """
    if not factors:
        return [0]*(1 << (k*l))
    if k == 1:
        stats["leaves"] += 1
        reduced = []
        for omit, (fn,) in factors:
            visible = {x: fn((x,)) for x in subs(((1 << l)-1) ^ omit)}
            for x in range(1 << l):
                require(visible[x & ~omit] == fn((x,)), "leaf independence", l, omit)
            reduced.append((omit, visible))
        return leaf(l, reduced, mod)
    require(len(factors) <= 2, "toy arity", len(factors))
    ws = (5, 10)
    cs = [3, 7] if r == 1 else [c for c in range(16) if (c & 5) and (c & 10)][:1 << r]
    suffix = l-r
    bcodes = [0, (1 << suffix)-1] if r == 1 else list(range(1 << r))
    require(len(cs) == 1 << r and max(bcodes) < 1 << suffix, "selector sizes")
    for s, _ in factors:
        e = s >> r
        require(e and all(4*((b ^ c) & e).bit_count() >= e.bit_count()
                          for b, c in combinations(bcodes, 2)), "distance", l, s)
    nl, nk = 2*suffix, k//2
    dom = [tuple((x >> (nl*i)) % (1 << nl) for i in range(nk)) for x in range(1 << (nl*nk))]
    output = [None]*(1 << (k*l))
    for rest in range(1 << ((k-1)*r)):
        @lru_cache(None)
        def decode(z, c):
            a = [cs.index(c)] + [(rest >> (r*i)) % (1 << r) for i in range(k-1)]
            b = bcodes[a[0]]
            for i, word in enumerate(z):
                for j in range(suffix):
                    for side in (0, 1):
                        pos = 2*j+((b >> j & 1) ^ side)
                        a[2*i+side] |= (word >> pos & 1) << (r+j)
            return tuple(a)
        def child(t, c, side):
            s, fs = factors[t]
            b = bcodes[cs.index(c)]
            omit = sum(1 << (2*j+((b >> j & 1) ^ side)) for j in indices(s >> r))
            return omit, [lambda z, i=i: fs[2*i+side](decode(z, c)) for i in range(nk)]
        def cross(t, c1, c2):
            s, left = child(t, c1, 0)
            u, right = child(t, c2, 1)
            require(4*(s & u).bit_count() >= s.bit_count(), "joint omission")
            return s & u, [lambda z, i=i: left[i](z)*right[i](z) % mod for i in range(nk)]
        def recurse(terms):
            return paired(nk, nl, terms, mod, 1, stats)
        def build(side):
            return [recurse([child(t, c, side) for t in range(len(factors)) for c in cs
                             if (c & (~ws[t] if side else ws[t])) == u]) for u in range(16)]
        a, b = build(0), build(1)
        correction = {c: recurse([cross(t, c1, c2) for t in range(len(factors))
                                  for c1 in cs for c2 in cs if c1 != c2
                                  and (c1 ^ c) & ws[t] == 0 and (c2 ^ c) & ~ws[t] == 0])
                      for c in cs}
        for j, z in enumerate(dom):
            av = [row[j] for row in a]
            bv = [row[j] for row in b]
            h = packed_ranked(av, bv, mod)
            for c in cs:
                val = (h[c]-correction[c][j]) % mod
                stats["nonzero corrections"] += int(correction[c][j] != 0)
                if k == 4 and correction[c][j]:
                    stats["four-word corrections"] += 1
                x = decode(z, c)
                idx = sum(v << (i*l) for i, v in enumerate(x))
                require(output[idx] is None, "decode collision")
                target = sum(prod(fn(x) for fn in fs) for _, fs in factors) % mod
                require(val == target, "pairing", k, l, x, val, target)
                output[idx] = val
                stats["entries"] += 1
    require(None not in output, "decode gap")
    return output


def pairing_test():
    stats = dict.fromkeys(("entries", "leaves", "nonzero corrections", "four-word corrections"), 0)
    for k, l, r in ((2, 6, 3), (2, 4, 1), (4, 3, 1)):
        # Simultaneously cover all five moduli by reducing from a common
        # multiple. Factor formulae depend on the modulus only at output.
        mod = 64*9*17
        def factor(t, i, omit):
            def value(x):
                v = (i+1)*(t+3)
                for j, w in enumerate(x):
                    y = w & ~omit if i == j else w
                    v = 7*v+y*(j+1)+(v ^ (y << i)).bit_count()
                return v % mod
            return value
        masks = [(1 << l)-1, (1 << l)-1 if k == 4 else (1 << l)-2]
        fs = [(s, [factor(t, i, s) for i in range(k)]) for t, s in enumerate(masks)]
        paired(k, l, fs, mod, r, stats)
    require(stats["nonzero corrections"] > stats["four-word corrections"] > 0, "trivial corrections")
    return stats


def main():
    print("Union (hypotheses met, total)", union_test(), "colored complexes", colored_test())
    print("Matching Boolean assignments", matching_test(), "plus exact coefficient tests")
    print("Selector triples and off-diagonals", selector_test(), "leaf tables", leaf_test())
    print("Paired recursion", pairing_test())


if __name__ == "__main__":
    main()
