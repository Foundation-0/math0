"""Polynomial CD identities and exact root counts for adjacent Jacobi blocks."""

from fractions import Fraction as Q
from functools import lru_cache
from math import lcm

if __name__ == "__main__":
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src.families import FAMILIES, ORDER, basis, require, row, strings


def cd_record(key, n):
    ps, h, _, _ = basis(FAMILIES[key])
    size = n+1
    kernel = [[Q(0)]*size for _ in range(size)]
    for p, norm in zip(ps[:size], h):
        for i, u in enumerate(p):
            for j, v in enumerate(p):
                kernel[i][j] += u*v/norm
    diagonal = [Q(0)]*(2*n+1)
    for i, values in enumerate(kernel):
        for j, value in enumerate(values):
            diagonal[i+j] += value
    return {"kind": "cd", "id": f"cd-{key}-{n}", "family": key, "n": n,
            "scale": str(ps[n][-1]/(ps[n+1][-1]*h[n])),
            "kernel": [strings(v) for v in kernel], "diagonal": strings(diagonal)}


def verify_cd(r):
    n, key = r["n"], r["family"]
    ps, h, _, _ = basis(FAMILIES[key])
    p, q = ps[n]+(Q(0),), ps[n+1]
    scale = row([r["scale"]], 1)[0]
    require(scale*q[-1]*h[n] == p[-2], "CD normalization")
    require(len(r["kernel"]) == n+1, "kernel height")
    kernel = [row(v, n+1) for v in r["kernel"]]
    # Check all coefficients including both borders after clearing x-y.
    wronskian = [Q(0)]*(2*n+1)
    for i in range(n+2):
        for j in range(n+2):
            lhs = (kernel[i-1][j] if i and j <= n else 0)
            lhs -= (kernel[i][j-1] if j and i <= n else 0)
            rhs = scale*(q[i]*p[j]-p[i]*q[j])
            require(lhs == rhs, "bivariate CD residual")
            if i and i+j <= 2*n+1:
                wronskian[i+j-1] += i*rhs
    # The same coefficients must be the weighted outer-product sum.
    diagonal = [Q(0)]*(2*n+1)
    require(ps[0] == (1,) and all(v > 0 for v in h[:n+1]), "positive squares")
    for i in range(n+1):
        for j in range(n+1):
            value = sum(ps[k][i]*ps[k][j]/h[k] for k in range(max(i, j), n+1))
            require(value == kernel[i][j], "kernel sum")
            diagonal[i+j] += value
    require(diagonal == wronskian and strings(diagonal) == r["diagonal"], "confluent CD")


def _integer(p):
    factor = lcm(*(x.denominator for x in p))
    return tuple(int(v*factor) for v in p)


def _sign(p, x):
    """Horner evaluation of denominator**degree * p(x), denominator positive."""
    y, scale = p[-1], 1
    for a in reversed(p[:-1]):
        scale *= x.denominator
        y = y*x.numerator + scale*a
    return (y > 0) - (y < 0)


def _variations(signs):
    v = 0
    prev = 0
    for s in signs:
        if s:
            v += int(prev*s < 0)
            prev = s
    return v


def _isolate(key, n):
    """Bisect using inertia of both leading blocks. Avoid roots at splits."""
    ps, _, diag, sub = basis(FAMILIES[key])
    chain = [_integer([v/p[-1] for v in p]) for p in ps[:n+2]]
    bound = Q(3 + int(max(map(abs, diag)) + max(sub)))

    def count(x):
        signs = [_sign(p, x) for p in chain]
        if not signs[-1] or not signs[-2]:
            return None
        return 2*n+1 - _variations(signs) - _variations(signs[:-1])

    def split(a, b, left, right):
        if left == right:
            return
        if right == left+1 and b-a <= Q(1, 16):
            yield strings((a, b))
            return
        middle = (a+b)/2
        mid = count(middle)
        while mid is None:
            middle = (a+middle)/2
            mid = count(middle)
        yield from split(a, middle, left, mid)
        yield from split(middle, b, mid, right)

    yield from split(-bound, bound, 0, 2*n+1)


def sturm_record(key, n):
    return {"kind": "sturm", "id": f"sturm-{key}-{n}", "family": key, "n": n,
            "intervals": list(_isolate(key, n))}


def _sturm(p):
    """Euclidean Sturm chain p, p', -rem, ... with positive rescaling."""
    a = list(map(Q, p))
    b = [i*v for i, v in enumerate(a) if i]
    chain = [_integer(a), _integer(b)]
    while len(b) > 1:
        while len(a) >= len(b):
            shift = len(a)-len(b)
            factor = a[-1]/b[-1]
            for j, v in enumerate(b):
                a[shift+j] -= factor*v
            while a and not a[-1]:
                a.pop()
        require(a, "multiple characteristic root")
        a, b = b, [-v/abs(a[-1]) for v in a]
        chain.append(_integer(b))
    return tuple(chain)


@lru_cache(maxsize=None)
def jacobi_chains(key):
    """Derive every characteristic polynomial by a determinant expansion."""
    ps, _, diag, sub = basis(FAMILIES[key])
    polys = [[Q(1)]]
    chains = [()]
    require(min(sub) > 0, "Jacobi symmetrizability")
    for i in range(ORDER):
        v = [Q(0)] + polys[-1]
        for k, c in enumerate(polys[-1]):
            v[k] -= diag[i]*c
        if i:
            for k, c in enumerate(polys[-2]):
                v[k] -= sub[i-1]*c
        require(v == [x/ps[i+1][-1] for x in ps[i+1]], "Jacobi determinant")
        polys.append(v)
        chains.append(_sturm(v))
    return tuple(chains)


def _index(chain, x):
    require(_sign(chain[0], x), "endpoint is a root")
    return _variations(_sign(p, x) for p in chain)


def verify_sturm(r):
    n = r["n"]
    chains = jacobi_chains(r["family"])
    require(len(r["intervals"]) == 2*n+1, "interval count")
    end = None
    for j, interval in enumerate(r["intervals"]):
        a, b = row(interval, 2)
        require(a < b and (end is None or end <= a), "overlapping or empty intervals")
        for degree in (n, n+1):
            chain = chains[degree]
            roots = _index(chain, a) - _index(chain, b)
            require(roots == int(degree == n+1-j%2), "Sturm count or interlacing")
        end = b
