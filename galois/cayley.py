"""Sextic of the six unoriented pentagon/complement pairs on five roots."""

from collections import defaultdict
from functools import cache
from itertools import combinations

from .poly import evaluate


@cache
def _moments():
    """Collect monomials of (edge sum - diagonal sum)^(2k) by exponent orbit."""
    terms = {(0,)*5: 1}
    steps = [(i, j, 1 if j-i in (1, 4) else -1)
             for i, j in combinations(range(5), 2)]
    moments = []
    for power in range(1, 13):
        nxt = defaultdict(int)
        for exps, weight in terms.items():
            for i, j, sign in steps:
                t = list(exps)
                t[i] += 1
                t[j] += 1
                nxt[tuple(t)] += weight * sign
        terms = nxt
        if power % 2 == 0:
            groups = defaultdict(int)
            for exps, weight in terms.items():
                groups[tuple(sorted(exps))] += weight
            moments.append(tuple((a, w) for a, w in groups.items() if w))
    return tuple(moments)


def _quotient(n, d):
    q, r = divmod(n, d)
    if r:
        raise ArithmeticError("nonintegral orbit sum")
    return q


def resolvent(f):
    """Compute the Cayley sextic by Newton sums, without constructing roots."""
    if len(f) != 6 or f[-1] != 1 or any(type(c) is not int for c in f):
        raise ValueError("expected a monic integral quintic")
    # The largest total degree needed in the five roots is 4 * 6.
    sums = [5]
    for k in range(1, 25):
        s = -sum(f[5-j] * sums[k-j] for j in range(1, min(k, 6)))
        sums.append(s - (k*f[5-k] if k <= 5 else 0))

    @cache
    def distinct(a):
        # Sum over injective index tuples. Subtract collisions of the last
        # index with exactly one of the already distinct earlier indices.
        if len(a) == 1:
            return sums[a[0]]
        b = a[:-1]
        total = sums[a[-1]] * distinct(b)
        for i in range(len(b)):
            merged = b[:i] + (b[i]+a[-1],) + b[i+1:]
            total -= distinct(tuple(sorted(merged)))
        return total

    coeff = [1]
    powers = [6]
    for k, terms in enumerate(_moments(), 1):
        powers.append(_quotient(sum(w*distinct(a) for a, w in terms), 20))
        coeff.append(_quotient(-sum(coeff[k-j]*powers[j] for j in range(1, k+1)), k))
    return tuple(reversed(coeff))


def rational_roots(f, h):
    """Monic sextic. Bound |theta| by the ten quadratic terms in its square root."""
    r = 1
    while r**5 <= sum(abs(c) * r**j for j, c in enumerate(f[:-1])):
        r += 1
    bound = 100*r**4
    # Sieve by residues before Horner evaluation.
    mod = 7*11*13
    residues = [i for i in range(mod) if evaluate(h, i) % mod == 0]
    return tuple(sorted(x for i in residues
                        for x in range(-bound + (i+bound) % mod, bound+1, mod)
                        if evaluate(h, x) == 0))
