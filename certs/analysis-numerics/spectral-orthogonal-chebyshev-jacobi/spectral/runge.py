"""Exact interpolation and global Lebesgue bounds on two rational grids."""

from fractions import Fraction as Q
from math import comb, prod

from .poly import add, mul, reject, require, scale, value

PROBES = (Q(19, 20), Q(24, 25))


def clustered(n):
    """Round cos(j*pi/n) to the nearest 1/d, breaking ties away from zero."""
    d = 1 + max(n + 20, (n*n + 5)//6)

    def sign_test(k):
        # (2d)^(n-1) U_(n-1)(k/(2d)) at half-mesh boundaries.
        a, b = 0, 1
        for _ in range(n-1):
            a, b = b, 2*k*b - 4*d*d*a
        return b

    edges = [sign_test(2*k + 1) for k in range(d)]
    positive = [k for k in range(1, d)
                if edges[k-1] == 0 or edges[k-1]*edges[k] < 0]
    positive.append(d)
    require(len(positive)*2 == n, "lost a Chebyshev extremum")
    return d, [-k for k in reversed(positive)] + [0] + positive


def runge(x):
    return Q(1) / (1 + 25*x*x)


def interpolate(nodes):
    p = (Q(0),)
    for y in nodes:
        term = (Q(1),)
        for z in nodes:
            if z != y:
                term = mul(term, (-z, 1))
        p = add(p, scale(term, runge(y) / value(term, y)))
    return p


def check_interpolant(nodes, p):
    require(len(nodes) == len(set(nodes)) == len(p), "degree or node count")
    for y in nodes:
        require(value(p, y) == runge(y), "interpolation residual")


def probe(nodes, p, x):
    cardinal = [prod((x-z)/(y-z) for z in nodes if y != z) for y in nodes]
    require(sum(cardinal) == 1, "partition of unity")
    actual = value(p, x)
    require(actual == sum(w*runge(y) for w, y in zip(cardinal, nodes)),
            "direct Lagrange evaluation")
    error = abs(actual - runge(x))
    # The even residual (1+25x^2)p(x)-1 vanishes at zero to order two.
    product = prod(abs(x*x-y*y) / (y*y + Q(1, 25)) for y in nodes if y > 0)
    require(error == 25*x*x*runge(x)*product, "Runge product identity")
    return dict(x=x, value=actual, error=error, lebesgue=sum(map(abs, cardinal)))


def check_piece(raw, midpoint):
    require(sum(raw) == midpoint*2**(len(raw)-1), "Bernstein midpoint mismatch")


def lebesgue_bounds(grid):
    """Bound the continuous maximum by Bernstein coefficients on half-gaps."""
    n = len(grid) - 1
    doubled = [2*y for y in grid]
    denominators = [prod(abs(y-z) for z in doubled if y != z) for y in doubled]
    cuts = [2*grid[0]]
    for y, z in zip(grid, grid[1:]):
        cuts.extend((y+z, 2*z))
    lower = upper = Q(1)
    for a, b in zip(cuts, cuts[1:]):
        # Each absolute linear factor is (1-t)|a-z| + t|b-z| on this gap.
        raw = [Q(0)] * (n+1)
        for y, den in zip(doubled, denominators):
            coeff = (1,)
            for z in doubled:
                if y != z:
                    coeff = mul(coeff, (abs(a-z), abs(b-z)))
            for i, c in enumerate(coeff):
                raw[i] += Q(c, den)
        midpoint = sum(Q(prod(abs(a+b-2*z) for z in doubled if z != y), den*2**n)
                       for y, den in zip(doubled, denominators))
        check_piece(raw, midpoint)
        lower = max(lower, midpoint)
        upper = max(upper, max(c/comb(n, i) for i, c in enumerate(raw)))
    return lower, upper


def certificate(n, kind, d, grid):
    nodes = [Q(k, d) for k in grid]
    require(len(nodes) == n+1 and nodes == sorted(set(nodes)), "invalid grid")
    require(nodes[-1] == 1 and nodes == [-x for x in reversed(nodes)],
            "grid symmetry")
    p = interpolate(nodes)
    check_interpolant(nodes, p)
    probes = [probe(nodes, p, sign*x) for sign in (1, -1) for x in PROBES]
    for left, right in zip(probes[:2], probes[2:]):
        require(left == dict(right, x=-right["x"]), "probe asymmetry")
    lower, upper = lebesgue_bounds(grid)
    lower = max(lower, *(pt["lebesgue"] for pt in probes))
    require(1 <= lower <= upper, "Lebesgue bounds")
    return dict(n=n, grid=kind, nodes=nodes, coefficients=p, probes=probes,
                lebesgue_lower=lower, lebesgue_upper=upper)


def records():
    previous = [Q(1, 10)] * 2
    previous_eq = [Q(0)] * 2
    last_upper = Q(1)
    for n in range(4, 17, 2):
        eq = certificate(n, "equispaced", n, range(-n, n+1, 2))
        cl = certificate(n, "clustered", *clustered(n))
        require(last_upper < eq["lebesgue_lower"] and
                cl["lebesgue_upper"] < min(eq["lebesgue_lower"], 3),
                "Lebesgue separation")
        last_upper = eq["lebesgue_upper"]
        for i, pt in enumerate(cl["probes"][:2]):
            require(0 < pt["error"] < previous[i], "clustered error order")
            previous[i] = pt["error"]
            error = eq["probes"][i]["error"]
            require(error > previous_eq[i], "equispaced error order")
            previous_eq[i] = error
        e, nearby = (pt["error"] for pt in eq["probes"][:2])
        require(e > {10: 1, 12: 3, 16: 7}.get(n, 0), "equispaced error threshold")
        if n == 4:
            interior = probe(cl["nodes"], cl["coefficients"], Q(1, 4))
            require(interior["error"] == Q(42740625, 95240704), "interior error")
        if n == 14:
            require(6 < e < 7 < nearby, "degree 14 threshold location")
        yield eq
        yield cl


def mutations():
    d, grid = clustered(6)
    nodes = [Q(k, d) for k in grid]
    p = interpolate(nodes)
    killed = reject(check_interpolant, nodes, add(p, (0, Q(1, 101))))
    killed += reject(check_interpolant, nodes[:-1] + [nodes[0]], p)
    killed += reject(probe, nodes, scale(p, -1), PROBES[0])
    killed += reject(probe, nodes[1:], interpolate(nodes[1:]), PROBES[0])
    # On the half-gap [0, 1/2] for {-1, 0, 1}, Lambda(x) = 1+x-x^2.
    raw = [Q(1), Q(5, 2), Q(5, 4)]
    check_piece(raw, Q(19, 16))
    raw[1] += Q(1, 64)
    return killed + reject(check_piece, raw, Q(19, 16))
