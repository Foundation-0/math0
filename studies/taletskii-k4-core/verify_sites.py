"""Exact mixed-norm comparisons for the leaf weights on degree-four vertices."""

from fractions import Fraction as Q
from functools import cache
from math import comb, isqrt


LO = Q(1059463, 10**6)
HI = Q(1059464, 10**6)


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


def root_upper(x):
    scale = 10**7
    k = isqrt(x.numerator * scale**2 // x.denominator)
    upper = Q(k+1, scale)
    require(upper**2 > x, "square root")
    return upper


@cache
def probability(d, k, j):
    """Binomial mass for j occupied among k sites of residual degree d."""
    return Q(comb(k, j) * 2**((4-d)*(k-j)), (1 + 2**(4-d))**k)


def compare(c, ns):
    k = sum(ns)
    cap = Q(1, 1 + Q(2)**(k-c-4))
    r = Q(1) if c >= 3 else (Q(3, 5) if (c, k) == (1, 5) else cap)
    require(cap <= r <= 1, "vacancy cap")

    # Powers below are in units of 2^(1/12).  The exponent at one site
    # of degree d is 12*(4-d)/d for the numerator inside the positive part.
    @cache
    def bound(d, power):
        if not d:
            return HI**max(0, power - 3*c) * (r if power else 1)
        z = sum(probability(d, ns[d-1], j) *
                bound(d-1, power + 12*(4-d)*j//d)**d for j in range(ns[d-1]+1))
        # For d=3, keep the cube for a direct rational comparison.
        return root_upper(z) if d == 2 else z

    p0 = probability(1, ns[0], 0) * probability(2, ns[1], 0) * probability(3, ns[2], 0)
    mean = p0 + r*(1-p0)
    target_power = 9*ns[0] + 3*ns[1] + ns[2]
    require(bound(3, 0) < (mean * LO**target_power)**3, (c, ns))


def example():
    """K_{3,5} with a leaf on each of its five degree-three vertices."""
    edges = [(u, v) for u in range(3) for v in range(3, 8)]
    edges.extend((v, v+5) for v in range(3, 8))
    adj = [0]*13
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    independent = dominating = 0
    for mask in range(1 << 13):
        independent += all(not (a & mask) for i, a in enumerate(adj) if mask >> i & 1)
        dominating += all((a & mask).bit_count() >= 4
                          for i, a in enumerate(adj) if not (mask >> i & 1))
    require((dominating, independent) == (39, 467), "example counts")
    require(Q(4, 3)**40 > 2**13, "allocation obstruction")


def verify():
    example()
    require(LO**12 < 2 < HI**12, "twelfth root bracket")
    for d in (1, 2, 3):
        ell = 4-d
        require((Q(2)/(1+Q(1, 2**ell)))**32 <= 2**(8*ell + 3*d), "large k")
    count = 0
    for k in range(1, 13):
        for c in (1, 2, max(3, k-4)):
            if c+4 < k:
                continue
            for n1 in range(k+1):
                for n2 in range(k-n1+1):
                    compare(c, (n1, n2, k-n1-n2))
                    count += 1
    require(count == 592, "coverage")
    print(f"Verified {count} mixed-norm inequalities and the large-degree constants")


if __name__ == "__main__":
    verify()
