#!/usr/bin/env python3
"""Exact finite witnesses for time reversal and metriplectic flow. Run with python3 -I -B.

Q denotes Fraction. We compare squared Euclidean lengths to avoid square
roots, and fiber counts to avoid logarithms. These checks are finite tests.
"""

import hashlib
import json
from fractions import Fraction as Q


def check(condition, label):
    if not condition:
        raise SystemExit("FAIL " + label)
    check.count += 1


check.count = 0


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def scale(c, x):
    return tuple(c * a for a in x)


def sub(x, y):
    return add(x, scale(-1, y))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def sq(x):
    return dot(x, x)


def wedge(x, y):
    return x[0] * y[1] - x[1] * y[0]


def turn(x):
    return -x[1], x[0]


def reversal():
    """Counting measure, velocity reversal and a time-even observation."""
    cells = "ABCCCB"
    n = len(cells)
    states = range(n)
    sizes = {a: cells.count(a) for a in "ABC"}
    for k in range(n + 1):
        check(sorted((x + k) % n for x in states) == list(states), "permutation")
        words = []
        for x in states:
            end = (x + k) % n
            check(cells[(end - k) % n] == cells[x], "inverse before projection")
            check((-(-x)) % n == x and cells[-x] == cells[x], "even projection")
            check((-end) % n == (-x - k) % n, "reversal conjugacy")
            forward = "".join(cells[(x + j) % n] for j in range(k + 1))
            reverse = "".join(cells[(-end + j) % n] for j in range(k + 1))
            check(forward[::-1] == reverse, "path reversal")
            words.append(forward)
        check(sorted(words) == sorted(w[::-1] for w in words), "uniform path law")

    check(cells[1] == cells[5] and cells[2] != cells[0], "no closed cell map")
    for x in states:
        check(((x + 1) % n) % 2 == 1 - x % 2, "closed reversible parity factor")
    forward = [sizes[cells[x]] for x in (0, 1, 2)]
    reversed_path = [sizes[cells[x]] for x in (4, 5, 0)]
    check(forward == [1, 2, 3] == reversed_path[::-1], "opposite size changes")
    check(cells[-1] == cells[1] == "B", "growth both ways from rare cell")
    return dict(cells=cells, forward=forward, reversed=reversed_path)


def clocks_and_frames():
    # r_s = E = 1, x = sqrt(r). Ingoing coordinates stay regular at x = 1.
    statuses = set()
    for x in (Q(1, 2), Q(1), Q(101, 100), Q(3, 2), Q(2)):
        r = x**2
        f = 1 - 1 / r
        dr = -1 / x
        dv = x / (x + 1)
        check(-f * dv**2 + 2 * dv * dr == -1, "ingoing unit timelike")
        check(f * dv - dr == 1, "infall energy")
        check(2 * x * (-1 / (2 * x**2)) == dr, "finite-time parametrization")
        if x > 1:
            dt = 1 / f
            check(-f * dt**2 + dr**2 / f == -1, "exterior unit timelike")
            check(dt + dr / f == dv, "advanced time")
        if x == 1:
            check(f == 0 and dr == -1 and dv == Q(1, 2), "horizon crossing")
        # Independent probe S(u,v) = u+v-(u-v)^2 with delta = u-v and fixed u+v.
        if x >= 1:
            for delta in (Q(0), Q(1, 3)):
                d_s = (1 - 2 * delta, 1 + 2 * delta)
                exchange = dot(d_s, (1, -1))
                check(exchange == -4 * delta, "exchange derivative")
                check(sq(d_s) > 0, "ambient derivative survives")
                statuses.add((f == 0, exchange == 0))
    check(len(statuses) == 4, "independent clock and exchange tests")
    tau = Q(2, 3) * (2**3 - 1)
    check(tau == Q(14, 3), "infall duration from r = 4")

    # Two masses 1 and 2. Their relative vector closes after four quarter turns.
    track = []
    u = (1, 0)
    for k in range(9):
        center = (0, 0, k)
        relative = (*u, 0)
        a = add(center, scale(Q(2, 3), relative))
        b = sub(center, scale(Q(1, 3), relative))
        check(scale(Q(1, 3), add(a, scale(2, b))) == center, "mass center")
        track.append((a, sub(a, b)))
        u = turn(u)
    for old, new in zip(track[:-4], track[4:], strict=True):
        check(old[0] != new[0] and old[1] == new[1], "translation quotient")
    return dict(horizon_tau=tau, relative_period=4, lab_displacement=[0, 0, 4])


def discriminant(a, b, c, d):
    return (a + d)**2 - 4 * (a * d - b * c)


def spectra():
    grid = (Q(-2), Q(-1, 2), Q(0), Q(1, 2), Q(1), Q(2))
    x = (Q(-4, 5), Q(1, 3))
    for a in grid:
        for w in grid:
            delta = discriminant(-a, -w, w, -a)
            check(delta == -4 * w**2 and (delta < 0) == (w != 0), "isotropic roots")
            y = add(scale(-a, x), scale(w, turn(x)))
            check(sq(y) == (a**2 + w**2) * sq(x), "generator gain")
            check(dot(x, y) == -a * sq(x), "instantaneous radial rate")
            check(wedge(x, y) == w * sq(x), "instantaneous angular rate")
        for b in grid:
            for d in grid:
                gap = discriminant(-a, -b, -b, -d)
                check(gap == (a - d)**2 + 4 * b**2 >= 0, "symmetric roots")
                for w in grid:
                    delta = discriminant(-a, -b - w, -b + w, -d)
                    check(delta == gap - 4 * w**2, "anisotropic threshold")
    check(discriminant(-1, -1, 1, -4) == 5, "skew need not produce a spiral")
    check(sq(add(scale(-1, x), turn(x))) > sq(x), "stable generator can amplify as map")

    # Projection of diag(exp(-s),exp(-2s),exp(-3s)) at u = exp(-s).
    samples = [dot((Q(1, 8), Q(-3, 4), 1), (u, u**2, u**3))
               for u in (Q(1), Q(1, 3), Q(1, 8))]
    check(samples[0] > 0 > samples[1] and samples[2] > 0, "transient sign changes")
    return dict(anisotropic_delta=5, gradient_readout=samples)


def cross(x, y):
    a, b, c = x
    d, e, f = y
    return b * f - c * e, c * d - a * f, a * e - b * d


def spin():
    # C v = m cross v. P v is the component tangent to the unit sphere.
    spins = ((0, 0, 1), (Q(3, 5), Q(4, 5), 0), (Q(-2, 3), Q(1, 3), Q(2, 3)))
    gamma = Q(5, 4)
    for m in spins:
        check(sq(m) == 1, "unit spin")
        for h in (m, scale(-1, m), (0, 1, 2), (Q(2, 7), -1, Q(3, 2))):
            ch = cross(m, h)
            cch = cross(m, ch)
            ph = sub(h, scale(dot(m, h), m))
            check(cch == scale(-1, ph), "C squared")
            check(dot(ch, (1, 2, 3)) == -dot(h, cross(m, (1, 2, 3))), "C skew")
            check(sq(ch) == sq(ph) == dot(h, ph), "projected norm")
            for alpha in (Q(0), Q(1, 3), Q(2)):
                velocity = sub(scale(-gamma, ch), scale(alpha, cch))
                check(velocity == add(scale(-gamma, ch), scale(alpha, ph)), "LLG split")
                check(dot(m, velocity) == 0, "tangent velocity")
                check(-dot(h, velocity) == -alpha * sq(ph) <= 0, "energy loss")

                # Extended state (m,r), total energy F(m)+r, entropy r, h=-grad F.
                # Evaluate the positive operator alpha B B^T, B v = (Pv, h.Pv).
                def metric(z):
                    v = add(z[:3], scale(z[3], h))
                    pv = sub(v, scale(dot(m, v), m))
                    return scale(alpha, (*pv, dot(h, pv)))

                de, ds = (*scale(-1, h), 1), (0, 0, 0, 1)
                check(sq(metric(de)) == 0 and sq(cross(m, ds[:3])) == 0, "degeneracies")
                z = (1, 2, -1, 3)
                check(dot(z, metric(z)) >= 0 and dot(z, metric(ds)) == dot(ds, metric(z)),
                      "symmetric positive metric")
                flow = add((*scale(gamma, cross(m, de[:3])), 0), metric(ds))
                check(flow[:3] == velocity and dot(de, flow) == 0, "reservoir balance")
                check(dot(ds, flow) == alpha * sq(ph), "entropy production")
    return dict(unit_spins=len(spins), gamma=gamma)


def step(t, c, x):
    """c times the Cayley rotation. t and c are rational."""
    t, c = Q(t), Q(c)
    a, b = c * (1 - t**2) / (1 + t**2), c * 2 * t / (1 + t**2)
    return a * x[0] - b * x[1], b * x[0] + a * x[1]


def round_grid(x, h):
    """Unclipped nearest rounding with half ties towards positive infinity."""
    return tuple(h * ((2 * a + h) // (2 * h)) for a in x)


def bloch(z):
    return scale(Q(1) / (1 + sq(z)), (2 * z[0], 2 * z[1], 1 - sq(z)))


def transport():
    unit = Q(3, 5), Q(4, 5)
    check(sq(unit) == 1, "unit direction")
    eps, h = Q(1, 32), Q(1, 64)
    angles = (Q(-2), Q(-1), Q(-1, 2), Q(0), Q(1, 2), Q(1), Q(2))
    gains = (Q(1, 8), Q(1, 2), Q(3, 4), Q(99, 100), Q(1))
    horizon = 32
    for t in angles:
        for c in gains:
            first = step(t, c, unit)
            check(sub(first, scale(t, turn(first))) == scale(c, add(unit, scale(t, turn(unit)))),
                  "implicit Cayley equation")
            check(step(-t, 1 / c, first) == unit, "inverse")
            check(wedge(first, step(t, c, turn(unit))) == c**2, "area scaling")
            check((wedge(unit, first) == 0) == (t == 0), "rotation threshold")
            check(dot(unit, first) == c * (1 - t**2) / (1 + t**2), "cosine")
            check(wedge(unit, first) == c * 2 * t / (1 + t**2), "sine")
            factor = (1 - c)**2 + 4 * c * t**2 / (1 + t**2)
            for z in ((0, 0), unit, (Q(-3, 7), Q(5, 2))):
                y = step(t, c, z)
                check(sq(sub(y, z)) == factor * sq(z), "chart residual")
                m, n = bloch(z), bloch(y)
                check(sq(m) == sq(n) == 1, "unit Bloch vectors")
                chord = 4 * factor * sq(z) / ((1 + sq(z)) * (1 + c**2 * sq(z)))
                check(sq(sub(m, n)) == 2 * (1 - dot(m, n)) == chord, "chordal residual")
            phase = ideal = rounded = unit
            aligned = alternating = (Q(0), Q(0))
            series = Q(0)
            for k in range(horizon + 1):
                check(sq(ideal) == c**(2 * k), "impulse retention")
                check(ideal == scale(c**k, phase), "phase independent of gain")
                if t == 0:
                    check(ideal == scale(c**k, unit), "zero rotation")
                check((1 - c) * series == 1 - c**k < 1, "geometric identity")
                check(aligned == scale(eps * series, phase), "sharp kick response")
                check(sq(alternating) <= (eps * series)**2, "alternating kick bound")
                if c == 1:
                    check(sq(aligned) == (k * eps)**2, "resonant growth")
                    check(sq(alternating) == (k % 2 * eps)**2, "pair cancellation")
                else:
                    check(sq(aligned) < (eps / (1 - c))**2, "steady envelope")
                check(sq(sub(rounded, ideal)) <= h**2 * series**2 / 2, "rounding envelope")
                if k == horizon:
                    break
                series += c**k
                phase = step(t, Q(1), phase)
                ideal = step(t, c, ideal)
                raw = step(t, c, rounded)
                rounded = round_grid(raw, h)
                check(sq(sub(raw, rounded)) <= h**2 / 2, "rounding kick")
                aligned = add(step(t, c, aligned), scale(eps, phase))
                alternating = add(step(t, c, alternating), scale((-1)**k * eps, phase))
    # The bound does not force convergence to zero under repeated rounding.
    grid_state = (h, Q(0))
    check(round_grid(step(Q(0), Q(3, 4), grid_state), h) == grid_state, "grid fixed point")
    return dict(t=angles, c=gains, k_max=horizon, epsilon=eps, mesh=h,
                worst_gain_at_c_three_quarters=sum(Q(3, 4)**j for j in range(horizon)))


def decoding():
    """Realize target errors by inverse rotation, testing both sides of contact."""
    eps, direction = Q(1, 32), (Q(-5, 13), Q(12, 13))
    gains = (Q(1, 2), Q(3, 4), Q(1))
    horizons = (1, 4, 7)
    thresholds = {}
    for k in horizons:
        row = []
        for c in gains:
            series = sum(c**j for j in range(k))
            radius = eps * series
            threshold = 2 * eps * sum(c**(-i) for i in range(1, k + 1))
            check(threshold * c**k == 2 * radius, "input separation threshold")
            check(not row or threshold < row[-1], "strict decrease with gain")
            row.append(threshold)
            for t in (Q(-1, 2), Q(0), Q(2)):
                for ratio in (Q(1, 2), Q(1), Q(3, 2)):
                    d = ratio * threshold
                    x = (Q(1), Q(-2))
                    y = add(x, scale(d, direction))
                    a, b = x, y
                    for _ in range(k):
                        a, b = step(t, c, a), step(t, c, b)
                    check(sq(sub(a, b)) == (c**k * d)**2, "center distance")
                    check((sq(sub(a, b)) > (2 * radius)**2) == (d > threshold),
                          "disjoint closed balls")
                    midpoint = scale(Q(1, 2), add(a, b))
                    for start, center in ((x, a), (y, b)):
                        # Build kicks from the last backwards, then replay in order.
                        kicks = [scale(1 / series, sub(midpoint, center))]
                        for _ in range(1, k):
                            kicks.append(step(-t, 1, kicks[-1]))
                        check(all(sq(v) == (ratio * eps)**2 for v in kicks), "kick lengths")
                        check(all(sq(v) <= eps**2 for v in kicks) == (d <= threshold),
                              "midpoint admissibility including tangency")
                        state = start
                        for v in reversed(kicks):
                            state = add(step(t, c, state), v)
                        check(state == midpoint, "constructive midpoint")
        thresholds[str(k)] = row
    return dict(epsilon=eps, c=gains, input_thresholds=thresholds)


def tradeoff():
    for p, q in ((Q(1), Q(3)), (Q(1), Q(1)), (Q(7, 3), Q(2, 5))):
        optimum = q / (p + q)
        check(0 < optimum < 1, "interior optimizer")
        previous = None
        for c in sorted({Q(i, 100) for i in range(1, 100)} | {optimum}):
            loss = p**2 / (1 - c) + q**2 / c
            shifted = p**2 / (1 - c) + q**2 * (1 - c) / c
            check(loss - shifted == q**2, "shift by memory weight")
            excess = loss - (p + q)**2
            check(excess == (c * p - (1 - c) * q)**2 / (c * (1 - c)) >= 0, "square gap")
            check((excess == 0) == (c == optimum), "unique minimum")
            if previous is not None:
                check(loss < previous if c <= optimum else loss > previous, "two branches")
            previous = loss
            if (p, q) == (1, 3):
                check((loss <= 20) == (Q(1, 2) <= c <= Q(9, 10)), "sublevel interval")
                check(c * (1 - c) * (loss - 20) == 20 * (c - Q(1, 2)) * (c - Q(9, 10)),
                      "sublevel factors")
    return dict(p=1, q=3, c_star=Q(3, 4), minimum=16, shifted_minimum=7,
                at_most_twenty=[Q(1, 2), Q(9, 10)])


def main():
    checks, witnesses = {}, {}
    for section in (reversal, clocks_and_frames, spectra, spin, transport, decoding, tradeoff):
        check.count = 0
        witnesses[section.__name__] = section()
        checks[section.__name__] = check.count
    body = json.dumps(witnesses, default=str, sort_keys=True, separators=(",", ":"))
    print(json.dumps(dict(certificate="time_quotient_metriplectic", status="PASS", checks=checks,
                          total_checks=sum(checks.values()), witnesses=witnesses,
                          witnesses_sha256=hashlib.sha256(body.encode()).hexdigest()),
                     default=str, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
