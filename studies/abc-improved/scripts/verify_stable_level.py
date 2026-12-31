#!/usr/bin/env python3
"""Exact check of the level statements of lean/AbcImproved/StableLevel.lean.

The Witt sum and product polynomials S_k, P_k are computed over the integers
from the ghost components and reduced modulo p.  A level assigns kappa_j * p^j
to the coordinate j.  It is kept by an operation if every monomial of S_k or
P_k has level at most kappa_k * p^k.

Checked for (p, n) in CASES, coordinates 0..n:

1. kappa_j = j, the level of the source, is kept by sums and products.
2. The monomial x_i^(p^j) y_j^(p^i) has coefficient 1 in P_(i+j).  This is
   what forces kappa_i + kappa_j <= kappa_(i+j).
3. Among all kappa with kappa_0 = 0 and values at most KAPPA_MAX, the levels
   kept by sums and products are exactly the nondecreasing ones with
   kappa_i + kappa_j <= kappa_(i+j) whenever i + j <= n.
4. Every such level with kappa_1 >= 1 has kappa_j >= j, so the harmonic
   sum of 1 / kappa_j over j = 1..n is at most 1 + 1/2 + ... + 1/n.
5. The level with kappa_j = 1 for 2 j > n and 0 below is kept; it has
   kappa_1 = 0 for n >= 2 and is not covered by the Lean statements.

Integer arithmetic only; no floating point.
"""
from fractions import Fraction
from itertools import product as cartesian

CASES = [(2, 4), (3, 3), (5, 2)]
KAPPA_MAX = 4


def check(condition, label):
    if not condition:
        raise ValueError(f"FAILED: {label}")


def mul(f, g):
    out = {}
    for ea, ca in f.items():
        for eb, cb in g.items():
            e = tuple(a + b for a, b in zip(ea, eb))
            c = out.get(e, 0) + ca * cb
            if c:
                out[e] = c
            else:
                out.pop(e, None)
    return out


def add(f, g, scale=1):
    out = dict(f)
    for e, c in g.items():
        c = out.get(e, 0) + scale * c
        if c:
            out[e] = c
        else:
            out.pop(e, None)
    return out


def power(f, k, nvars):
    out = {(0,) * nvars: 1}
    base = f
    while k:
        if k & 1:
            out = mul(out, base)
        k >>= 1
        if k:
            base = mul(base, base)
    return out


def witt_polynomials(p, n):
    """Return (S, P): the sum and product polynomials for coordinates 0..n.

    Variables are x_0..x_n, y_0..y_n in this order.
    """
    nvars = 2 * (n + 1)

    def var(index):
        return {tuple(1 if i == index else 0 for i in range(nvars)): 1}

    xs = [var(i) for i in range(n + 1)]
    ys = [var(n + 1 + i) for i in range(n + 1)]

    def ghost(coords, k):
        total = {}
        for i in range(k + 1):
            total = add(total, power(coords[i], p ** (k - i), nvars), p ** i)
        return total

    sums, prods = [], []
    for k in range(n + 1):
        for target, known in ((add(ghost(xs, k), ghost(ys, k)), sums),
                              (mul(ghost(xs, k), ghost(ys, k)), prods)):
            rest = target
            for i in range(k):
                rest = add(rest, power(known[i], p ** (k - i), nvars), -(p ** i))
            quotient = {}
            for e, c in rest.items():
                check(c % p ** k == 0, f"ghost division, p={p}, k={k}")
                quotient[e] = c // p ** k
            known.append(quotient)
    return sums, prods


def reduce_mod(poly, p):
    return {e: c % p for e, c in poly.items() if c % p}


def level(e, p, n, kappa):
    return sum((kappa[i] * p ** i) * (e[i] + e[n + 1 + i]) for i in range(n + 1))


def kept(polys, p, n, kappa):
    return all(level(e, p, n, kappa) <= kappa[k] * p ** k
               for k, poly in enumerate(polys) for e in poly)


def main():
    for p, n in CASES:
        sums, prods = witt_polynomials(p, n)
        sums = [reduce_mod(f, p) for f in sums]
        prods = [reduce_mod(f, p) for f in prods]

        source = list(range(n + 1))
        check(kept(sums, p, n, source) and kept(prods, p, n, source),
              f"the level j p^j is kept, p={p}")

        for i in range(n + 1):
            for j in range(n + 1 - i):
                e = [0] * (2 * (n + 1))
                e[i] += p ** j
                e[n + 1 + j] += p ** i
                check(prods[i + j].get(tuple(e)) == 1,
                      f"coefficient of x_{i}^(p^{j}) y_{j}^(p^{i}), p={p}")

        stable = 0
        for tail in cartesian(range(KAPPA_MAX + 1), repeat=n):
            kappa = [0, *tail]
            is_kept = kept(sums, p, n, kappa) and kept(prods, p, n, kappa)
            monotone = all(kappa[i] <= kappa[i + 1] for i in range(n))
            superadditive = all(kappa[i] + kappa[j] <= kappa[i + j]
                                for i in range(n + 1) for j in range(n + 1 - i))
            check(is_kept == (monotone and superadditive),
                  f"characterisation of kept levels, p={p}, kappa={kappa}")
            if is_kept:
                stable += 1
                if kappa[1] >= 1:
                    check(all(kappa[j] >= j for j in range(n + 1)),
                          f"linear growth, p={p}, kappa={kappa}")
                    check(sum(Fraction(1, kappa[j]) for j in range(1, n + 1))
                          <= sum(Fraction(1, j) for j in range(1, n + 1)),
                          f"harmonic bound, p={p}, kappa={kappa}")

        half = [1 if 2 * j > n else 0 for j in range(n + 1)]
        check(kept(sums, p, n, half) and kept(prods, p, n, half),
              f"the top-half level is kept, p={p}")
        weight = [0] + [1] * n
        check((n < 2) or not kept(prods, p, n, weight),
              f"the higher weight is not kept, p={p}")

        print(f"p={p}, coordinates 0..{n}: {stable} kept levels with "
              f"kappa <= {KAPPA_MAX}, all nondecreasing and superadditive")
    print(f"PASS {len(CASES)} cases")


if __name__ == "__main__":
    main()
