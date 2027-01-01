#!/usr/bin/env python3
"""Floating-point cross-check of THEOREM.md. Shares no code with verify.py.

The boundary measures are measured directly: cut each circle at all its
crossings and test the midpoint of every arc for coverage. In dimension 3 the
sphere is swept by horizontal slices (Archimedes: dS = r dtheta dz). Nothing
here is a proof; it guards against a mistake in the derivation.
"""
import math
import random
import sys

TAU = 2 * math.pi


def exposed_angle(i, P, R, kind):
    (px, py), r = P[i], R[i]
    cuts = [0.0, TAU]
    others = [j for j in range(len(P)) if j != i]
    for j in others:
        dx, dy, s = P[j][0] - px, P[j][1] - py, R[j]
        d = math.hypot(dx, dy)
        if s > 0 and abs(r - s) < d < r + s:
            half = math.acos(max(-1, min(1, (d * d + r * r - s * s) / (2 * d * r))))
            mid = math.atan2(dy, dx)
            cuts += [(mid - half) % TAU, (mid + half) % TAU]
    cuts.sort()
    tot = 0.0
    for u, v in zip(cuts, cuts[1:]):
        x, y = px + r * math.cos((u + v) / 2), py + r * math.sin((u + v) / 2)
        ins = [R[j] > 0 and math.hypot(x - P[j][0], y - P[j][1]) < R[j] for j in others]
        if (kind == "U" and not any(ins)) or (kind == "I" and all(ins)):
            tot += v - u
    return tot


def measure(P, R, w, kind, d, n=8000):
    if d == 2:
        return sum(w[i] * R[i] * exposed_angle(i, P, R, kind) for i in range(len(P)))
    tot = 0.0
    for i, r in enumerate(R):
        # z = r*sin(phi) clusters nodes at the pole, where the slices shrink
        for k in range(n):
            phi = (k + 0.5) * math.pi / 2 / n
            z, dz = r * math.sin(phi), r * math.cos(phi) * math.pi / 2 / n
            S = [math.sqrt(s * s - z * z) if s > z else 0.0 for s in R]
            tot += 2 * w[i] * r * exposed_angle(i, P, S, kind) * dz
    return tot


def triangle(a, b, c):
    """p1 = origin, |p1p2| = c, |p1p3| = b, |p2p3| = a."""
    x = (b * b + c * c - a * a) / (2 * c)
    return [(0.0, 0.0), (c, 0.0), (x, math.sqrt(max(0.0, b * b - x * x)))]


def config(q, th):
    return [(q[0] * math.cos(th), -abs(q[0]) * math.sin(th)), (q[1], 0.0), (q[2], 0.0)]


def formula(q, c, h, th, kind, d):
    """Equation (1) of THEOREM.md for d = 2, 3."""
    lam = lambda x: (c[1] * (q[2] - x) + c[2] * (x - q[1])) / (q[2] - q[1])
    first = {2: 1.0, 3: 2 * h}[d] * (lam(q[0] * math.cos(th)) - c[0]) / (abs(q[0]) * math.sin(th))
    second = {2: 1 / h, 3: math.pi}[d] * lam(0.0)
    return first + second if kind == "U" else first - second


def slope(P, R, w, kind, d):
    a, b, c = math.dist(P[1], P[2]), math.dist(P[0], P[2]), math.dist(P[0], P[1])
    # the step must stay well below the distance to a collinear triangle
    t = (1e-4 if d == 2 else 1e-2) * min(b + c - a, a - abs(b - c))
    return (measure(triangle(a + t, b, c), R, w, kind, d)
            - measure(triangle(a - t, b, c), R, w, kind, d)) / (2 * t)


def main():
    rng = random.Random(7)
    for d, rounds, tol in ((2, 400, 1e-3), (3, 25, 5e-3)):
        worst, done = 0.0, 0
        while done < rounds:
            h = rng.uniform(.4, 1)
            q = [rng.choice([-1, 1]) * rng.uniform(.2, 2) for _ in range(3)]
            th = rng.uniform(.1, 1.4)
            if abs(q[1] - q[2]) < .3:
                continue
            p = config(q, th)
            if d == 3 and abs(math.dist(p[0], p[2]) - math.dist(p[0], p[1])) > abs(q[1] - q[2]) - .03:
                continue  # nearly collinear: the slice quadrature is too coarse there
            R = [math.hypot(h, x) for x in q]
            w = [rng.uniform(-2, 2) for _ in q]
            c = [x * r for x, r in zip(w, R)]
            for kind in "UI":
                f = formula(q, c, h, th, kind, d)
                g = slope(config(q, th), R, w, kind, d)
                worst = max(worst, abs(f - g) / (1 + abs(f)))
            done += 1
        print("d=%d: formula (1) against direct measurement, worst relative error %.1e" % (d, worst))
        if worst > tol:
            sys.exit("FAIL: formula")

    # Random expansions that start near the configurations of Section 3, where
    # violations live. Weight 1 must be caught there, weight 1/r must not be.
    bad = {(name, kind): 0 for name in ("1/r", "1") for kind in "UI"}
    done = 0
    while done < 20000:
        h = rng.uniform(.4, 1)
        q = [rng.choice([-1, 1]) * rng.uniform(.2, 2) for _ in range(3)]
        R = [math.hypot(h, x) * rng.uniform(.97, 1.03) for x in q]
        P = config(q, rng.uniform(.02, .6))
        a, b, c = math.dist(P[1], P[2]), math.dist(P[0], P[2]), math.dist(P[0], P[1])
        a2, b2, c2 = (x * (1 + rng.choice([0, 1]) * rng.uniform(0, .05)) for x in (a, b, c))
        if min(a, b, c) < .05 or a2 >= b2 + c2 or b2 >= a2 + c2 or c2 >= a2 + b2:
            continue
        done += 1
        for kind, sign in (("U", 1), ("I", -1)):
            for name, w in (("1/r", [1 / r for r in R]), ("1", [1.0] * 3)):
                gain = measure(triangle(a2, b2, c2), R, w, kind, 2) - measure(triangle(a, b, c), R, w, kind, 2)
                bad[name, kind] += sign * gain < -1e-9
    print("violations in %d random planar expansions:" % done, bad)
    if bad["1/r", "U"] or bad["1/r", "I"] or not bad["1", "U"] or not bad["1", "I"]:
        sys.exit("FAIL: random expansions")

    for kind, R, P, Pn in (("U", (2, 5, 5), ((0, 0), (4, 0), (-4, 1)), ((0, 0), (5, 0), (-2, 4))),
                           ("I", (2, 4, 4), ((0, 0), (3, 0), (-1, 3)), ((0, 0), (3, 0), (-3, 1)))):
        print("witness %s: %.6f -> %.6f" % (kind, measure(P, R, (1, 1, 1), kind, 2),
                                            measure(Pn, R, (1, 1, 1), kind, 2)))
    print("PASS")


if __name__ == "__main__":
    main()
