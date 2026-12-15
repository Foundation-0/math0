"""Exact independent graph oracle. Run with python3 -I -B verification/verify.py.

An edge is (i, j, conductance). Vertices 0 through len(pins)-1 are fixed.
The solve uses a reduced Laplacian over exact fractions, independently of Lean.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
from typing import NamedTuple


class Rejected(ValueError):
    pass


def require(ok, reason):
    if not ok:
        raise Rejected(reason)


def solve(n, edges, pins):
    """Gauss-Jordan elimination. Pin nonpivot unknowns to zero on floating components."""
    k = len(pins)
    require(k <= n and all(type(x) in (int, Q) for x in pins), "pins")
    rows = [[Q(0)] * (n - k + 1) for _ in range(n - k)]
    for u, v, w in edges:
        require(0 <= u < n and 0 <= v < n, "vertex")
        require(type(w) in (int, Q) and w >= 0, "conductance")
        for i, j in ((u, v), (v, u)):
            if i >= k:
                row = rows[i - k]
                row[i - k] += w
                if j >= k:
                    row[j - k] -= w
                else:
                    row[-1] += w * pins[j]
    pivots = []
    for col in range(n - k):
        r = len(pivots)
        pivot = next((i for i in range(r, n - k) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        rows[r] = [x / rows[r][col] for x in rows[r]]
        for i, row in enumerate(rows):
            if i != r and row[col]:
                rows[i] = [x - row[col] * y for x, y in zip(row, rows[r])]
        pivots.append(col)
    require(all(row[-1] == 0 for row in rows[len(pivots):]), "inconsistent")
    voltage = list(map(Q, pins)) + [Q(0)] * (n - k)
    for col, row in zip(pivots, rows):
        voltage[k + col] = row[-1]
    return voltage


def pair(edges, p, q):
    return sum((w * (p[i] - p[j]) * (q[i] - q[j]) for i, j, w in edges), Q(0))


def energy(edges, p):
    return pair(edges, p, p)


def combine(a, p, b, q):
    return [a * x + b * y for x, y in zip(p, q, strict=True)]


def certify(edges, pins, p):
    """Compute power from terminal currents. Check KCL and the Dirichlet gap."""
    k = len(pins)
    require(tuple(p[:k]) == pins, "boundary")
    current = [Q(0)] * len(p)
    for i, j, w in edges:
        flow = w * (p[i] - p[j])
        current[i] += flow
        current[j] -= flow
    require(not any(current[k:]), "Kirchhoff")
    power = sum((x * current[i] for i, x in enumerate(pins)), Q(0))
    require(power == energy(edges, p), "power")
    trial = list(pins) + [Q((-1)**i * i, i + 1) for i in range(k, len(p))]
    gap = energy(edges, trial) - power
    require(gap == energy(edges, combine(1, trial, -1, p)) >= 0, "Dirichlet")
    if pins == (1, 0):
        # Flood fill uses positive support only, independently of the currents.
        reached, todo = {0}, [0]
        while todo:
            i = todo.pop()
            for u, v, w in edges:
                if w > 0 and i in (u, v):
                    j = u if i == v else v
                    if j not in reached:
                        reached.add(j)
                        todo.append(j)
        require((power > 0) == (1 in reached), "connectivity")
    return power


class Gaps(NamedTuple):
    lower: Q
    upper: Q
    tangent: Q


def check(g, h, t, n=4, pins=(1, 0), candidate=None):
    """Compute the four scalars directly and test independently predicted residuals."""
    require(type(t) in (int, Q) and t > 0, "scale")
    full = g + h
    scaled = g + [(i, j, t * w) for i, j, w in h]
    p, q, r = (solve(n, edges, pins) for edges in (g, full, scaled))
    c0 = certify(g, pins, p)
    b = certify(full, pins, q) - c0
    f = certify(scaled, pins, r) - c0
    a, d = energy(h, p), energy(h, q)
    u, v = combine(1, q, -1, p), combine(1, r, -1, p)
    require(b == pair(h, p, q) and f == t * pair(h, p, r), "transfer")
    require(f - b == (t - 1) * pair(h, q, r), "reciprocity")
    require(f == energy(g, v) + t * energy(h, r) >= 0, "Rayleigh")
    live = any(w > 0 and r[i] != r[j] for i, j, w in h)
    require((f > 0) == live, "strictness")
    if c0 > 0:
        require((1 / (c0 + f) < 1 / c0) == live, "resistance")
    require(a >= b >= d >= 0 and a * d >= b**2, "moments")

    x, y = t * (b - d) + d, b - d + t * (a - 2 * b + d)
    gaps = Gaps(x * f - t * b**2, y * (t * a - f) - t**2 * (a - b)**2,
                b + (t - 1) * d - f) if candidate is None else candidate
    low, high, tangent = gaps
    require(x * low == energy(g, combine(x, v, -t * b, u))
            + t * energy(h, combine(x, r, -b, q)), "lower identity")
    require(y * high == energy(scaled, combine(y, v, -t * (a - b), u)), "upper identity")
    require(tangent == energy(scaled, combine(1, q, -1, r)), "tangent identity")
    require(min(gaps) >= 0, "envelope")
    require(x * high + y * low == t * (t - 1)**2 * (b - d) * (a * d - b**2), "width")
    if b == d:
        require(f == t * d and low == high == 0, "flat")
    if n - len(pins) <= 1:
        require(high == 0, "one interior vertex")
    if len(pins) <= 1:
        require(b == 0 and f == 0, "at most one pin")
    if n <= 3:
        require(b == 0 or high == 0, "three-vertex dichotomy")
    if len(h) == 1:
        require(low == high == 0, "single edge")
    return (a, b, d, f), gaps


def compress(data, t, corrupt=False):
    """Invert the response for a direct conductance, then solve a fresh 4-node graph.

    In the non-flat case f/t = k + (b-k)^2/(x-k). Recover k directly,
    without forming the convex weights used in the interpolation proof.
    """
    a, b, d, f = data
    if b == d:
        k, g, h = b, Q(0), Q(0)
    else:
        x = t * (b - d) + d
        k = Q(0) if t == 1 else (x * f - t * b**2) / (f + t * (x - 2 * b))
        require(0 <= k < d, "direct branch")
        g, h = (b - k)**2 / (b - d), (b - k)**2 / (d - k)
    spur = a - k - h
    bundle = [(0, 2, h), (0, 1, k), (0, 3, 0 if corrupt else spur)]
    result, _ = check([(2, 1, g)], bundle, t)
    require(result == data, "compression")


def extremizers(a, b, d, t, upper_midpoint=4):
    """Same input moments, different responses. A disconnected old graph is allowed."""
    a, b, d = map(Q, (a, b, d))
    det, k, m = a * d - b**2, a - b, a - 2 * b + d
    lower = ([(0, 2, b**2 / (b - d))], [(2, 1, b**2 / d), (0, 3, det / d)])
    j = upper_midpoint
    upper = ([(0, j, k**2 * (b - d) / m**2)], [(0, 1, det / m), (j, 1, k**2 / m)])
    lo, l = check(*lower, t)
    hi, u = check(*upper, t, n=5)
    require(lo[:3] == hi[:3] == (a, b, d), "matched data")
    require(l.lower == u.upper == 0, "attainment")
    x, y = t * (b - d) + d, b - d + t * m
    require((hi[3] - lo[3]) * x * y == t * (t - 1)**2 * (b - d) * det, "sharp width")

    # Parallel superposition identifies only the two terminals.
    def scaled(edges, factor):
        return [(u, v, factor * w) for u, v, w in edges]

    for left in (Q(1, 3), Q(5, 7)):
        right = 1 - left
        g = scaled(lower[0], left) + scaled(upper[0], right)
        h = scaled(lower[1], left) + scaled(upper[1], right)
        mixed, _ = check(g, h, t, n=5)
        require(mixed[:3] == (a, b, d), "mixture moments")
        compress(mixed, t)
        require(mixed[3] == left * lo[3] + right * hi[3], "interpolation")


BASE = [(0, 1, 1), (0, 2, 1), (0, 3, 1)]
BUNDLE = [(1, 2, 1), (1, 3, 2)]


def small_networks():
    """Exhaust all 3-vertex support masks across every pin count (0, 1, 2, 3 pins)."""
    rng = Random(743)
    pin_configs = ((), (Q(5, 3),), (1, 0), (Q(3, 2), -1, Q(1, 4)))
    count = 0
    for masks in product(range(4), repeat=3):
        base, bundle = [], []
        for (i, j), mask in zip(combinations(range(3), 2), masks, strict=True):
            if mask & 1:
                base.append((i, j, 1))
            if mask & 2:
                bundle.append((i, j, 1))
        weighted = [[(i, j, Q(rng.randrange(1, 12), rng.randrange(2, 12)))
                     for i, j, _ in edges] for edges in (base, bundle)]
        for pins in pin_configs:
            for t in (Q(1, 3), 1, Q(7, 5), 2):
                check(base, bundle, t, n=3, pins=pins)
                check(*weighted, t, n=3, pins=pins)
                count += 2
    return count


def four_vertex_witness(g, h, n):
    moments, gaps = check(g, h, 2, n=n)
    require(moments[:3] == (10, 6, 4), "witness moments")
    require(moments[3] == 9, "witness response")
    require((gaps.lower, gaps.upper) == (0, 2), "vertex obstruction")


def witnesses():
    four_vertex_witness([(2, 1, 18)], [(0, 2, 9), (0, 3, 1)], 4)
    bridge = [(0, 2, 1), (2, 1, 1), (0, 3, 1)]
    h = [(2, 3, 1)]
    balanced, _ = check(bridge + [(3, 1, 1)], h, 2)
    tilted, _ = check(bridge + [(3, 1, 2)], h, 2)
    require(balanced == (0, 0, 0, 0), "balanced")
    require(tilted == (Q(1, 36), Q(1, 66), Q(1, 121), Q(1, 48)), "tilted")
    floating = [(0, 1, 1), (2, 3, 1)]
    gauge, _ = check(floating, [(0, 2, 1)], 2)
    require(gauge == (1, 0, 0, 0), "old drop can mislead")
    require(certify(floating, (1, 0), [1, 0, 17, 17]) == 1, "gauge freedom")
    moments, gaps = check(BASE, BUNDLE, 2)
    require(moments == (3, Q(7, 6), Q(17, 36), Q(22, 15)), "two branches")
    require(gaps == (Q(1, 135), Q(4, 135), Q(31, 180)), "strict gaps")
    for t in (Q(1, 5), 1, 2, Q(9, 4)):
        for triple in (tilted[:3], moments[:3], (Q(5), Q(3), Q(2))):
            extremizers(*triple, t)


def mutants():
    """Each corruption must fail its intended test. Unexpected exceptions propagate."""
    killed = 0

    def reject(reason, fn, *args, **kwargs):
        nonlocal killed
        try:
            fn(*args, **kwargs)
        except Rejected as error:
            if str(error) != reason:
                raise
            killed += 1
            return
        raise RuntimeError(f"surviving mutant for {reason}")

    pins = (1, 0)
    edges = BASE + BUNDLE
    old = solve(4, BASE, pins)
    q = solve(4, edges, pins)
    certify(edges, pins, q)
    reject("conductance", solve, 4, BASE + [(1, 2, -1)], pins)
    reject("scale", check, BASE, BUNDLE, 0)
    reject("boundary", certify, edges, pins, [0, *q[1:]])
    reject("Kirchhoff", certify, edges, pins, old)
    reject("Kirchhoff", certify, edges, pins, [*q[:2], -q[2], q[3]])
    reject("Kirchhoff", certify, edges, pins, [*q[:3], q[3] + Q(1, 10**30)])
    t = 2
    (a, b, d, f), good = check(BASE, BUNDLE, t)
    check(BASE, BUNDLE, t, candidate=good)
    wrong = [
        ("lower identity", good._replace(lower=(t * (b - d) + d) * f - b**2)),
        ("lower identity", good._replace(lower=(t * d + b - d) * f - t * b**2)),
        ("upper identity", good._replace(upper=(b - d + t * (a - 2 * b + d)) * (t * a - f)
                                         - t * (a - b)**2)),
        ("upper identity", good._replace(upper=(b - d + t * (a + 2 * b + d)) * (t * a - f)
                                         - t**2 * (a - b)**2)),
        ("tangent identity", good._replace(tangent=b + (t - 1) * a - f)),
        ("tangent identity", good._replace(tangent=b - (t - 1) * d - f)),
    ]
    for reason, bad in wrong:
        reject(reason, check, BASE, BUNDLE, t, candidate=bad)
    reject("mixture moments", extremizers, 5, 3, 2, t, upper_midpoint=2)
    compress((Q(5), Q(2), Q(2), Q(4)), t)
    reject("compression", compress, (Q(5), Q(2), Q(2), Q(4)), t, corrupt=True)
    # Both multipliers can vanish. A forged positive gap must still be caught.
    check(BASE, [], t, candidate=Gaps(Q(0), Q(0), Q(0)))
    reject("flat", check, BASE, [], t, candidate=Gaps(Q(1), Q(1), Q(0)))
    # The three-vertex upper extremizer preserves A, B, D but gives 28/3 at t=2.
    reject("witness response", four_vertex_witness, [(0, 2, 8)], [(0, 1, 2), (2, 1, 8)], 3)
    # A three-vertex network with 3 pins (0 free vertices) rejects a forged positive upper defect.
    reject("width", check, [(0, 1, 1)], [(1, 2, 1)], 2, n=3, pins=(1, 0, Q(1, 2)),
           candidate=Gaps(Q(0), Q(1), Q(0)))
    # A three-vertex network with 1 pin has A > 0 (floating spur) and rejects a forged positive defect.
    reject("upper identity", check, [(0, 1, 1)], [(1, 2, 1)], 2, n=3, pins=(1,),
           candidate=Gaps(Q(0), Q(1), Q(0)))
    require(killed == 18, "mutation count")
    return killed


def main():
    witnesses()
    small = small_networks()
    count = 0
    # Every unordered K4 pair is absent, a base edge, or a bundle edge.
    for labels in product(range(3), repeat=6):
        g, h = [], []
        for (i, j), label in zip(combinations(range(4), 2), labels, strict=True):
            if label:
                (g if label == 1 else h).append((i, j, 1))
        for t in (Q(1, 3), 1, 2):
            compress(check(g, h, t)[0], t)
            count += 1

    rng = Random(75)
    for i in range(64):
        n = rng.randrange(3, 9)
        pins = (1, 0) if i % 2 == 0 else (Q(3, 7), -2, 1)
        g, h = [], []
        for _ in range(3 * n):
            edge = rng.randrange(n), rng.randrange(n), Q(rng.randrange(9), rng.randrange(1, 10))
            rng.choice((g, h)).append(edge)
        t = Q(rng.randrange(1, 12), rng.randrange(1, 12))
        compress(check(g, h, t, n, pins)[0], t)
    killed = mutants()
    print(f"EXACT PASS K3_all_pins={small} K4={count} seeded=64 witnesses=5 "
          f"matched_pairs=12 mixtures=24 compressed={count + 64 + 24}")
    print(f"MUTANTS PASS killed={killed}/18")


if __name__ == "__main__":
    main()
