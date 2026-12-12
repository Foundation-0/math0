"""Closed Newton–Cotes rules and finite Runge interpolation witnesses."""

from fractions import Fraction as Q
from math import prod


def inverse(n):
    """Invert V[k,i] = x_i**k on [-1,1] by exact Gauss–Jordan elimination."""
    points = [Q(2 * i - n, n) for i in range(n + 1)]
    a = [[x**k for x in points] + [Q(j == k) for j in range(n + 1)]
         for k in range(n + 1)]
    for j in range(n + 1):
        p = next(i for i in range(j, n + 1) if a[i][j])
        a[j], a[p] = a[p], a[j]
        pivot = a[j][j]
        a[j] = [v / pivot for v in a[j]]
        for i, row in enumerate(a):
            if i != j and row[j]:
                a[i] = [v - row[j] * u for v, u in zip(row, a[j])]
    return [row[n + 1:] for row in a]


def rule(n, inv):
    if len(inv) != n + 1 or any(len(row) != n + 1 for row in inv):
        raise ValueError("inverse shape")
    # Row i contains the monomial coefficients of cardinal polynomial i.
    points = [Q(2 * i - n, n) for i in range(n + 1)]
    for i, row in enumerate(inv):
        for j, x in enumerate(points):
            if sum(c * x**k for k, c in enumerate(row)) != int(i == j):
                raise ValueError("invalid inverse")
    return [sum(2 * row[k] / (k + 1) for k in range(0, n + 1, 2))
            for row in inv]


def unit_cardinal(n, i):
    """Independent construction on [0,1] by multiplying (nt-j)/(i-j)."""
    coeff = [Q(1)]
    for j in range(n + 1):
        if j != i:
            coeff = [(n * a - j * b) / (i - j)
                     for a, b in zip([0] + coeff, coeff + [0])]
    return coeff


def runge(x):
    return 1 / (1 + 25 * x * x)


def check(n, weights):
    pts = [Q(i, n) for i in range(n + 1)]
    unit = []
    error = -runge(Q(19, 20))
    negatives = []
    for i, t in enumerate(pts):
        coeff = unit_cardinal(n, i)
        w = sum(c / (k + 1) for k, c in enumerate(coeff))
        unit.append(w)
        value = sum(c * Q(39, 40)**k for k, c in enumerate(coeff))
        error += value * runge(2 * t - 1)
        if w < 0:
            # A nonnegative input whose quadrature sum is strictly negative.
            samples = [sum(c * z**k for k, c in enumerate(coeff)) for z in pts]
            exact = 2 * sum(a * b / (j + k + 1)
                            for j, a in enumerate(coeff) for k, b in enumerate(coeff))
            sampled = sum(v * y**2 for v, y in zip(weights, samples))
            if exact <= 0 or sampled != 2 * w:
                raise ValueError("cardinal square")
            negatives.append({"index": i, "integral_square": str(exact),
                              "quadrature_square": str(sampled)})
    if [2 * w for w in unit] != weights:
        raise ValueError("cardinal integral")
    if weights != weights[::-1] or 0 in weights:
        raise ValueError("symmetry or zero weight")
    if bool(negatives) != (n == 8 or n >= 10):
        raise ValueError("sign pattern for 1 to 12 panels")
    if n == 8 and (unit[2], unit[4], unit[6]) != (
            Q(-464, 14175), Q(-454, 2835), Q(-464, 14175)):
        raise ValueError("nine-node weights")
    if n == 10 and (weights[2], weights[4]) != (Q(-16175, 99792), Q(-4825, 5544)):
        raise ValueError("eleven-node weights")

    # Test precision, including the first degree at which exactness fails.
    precision = n + 1 - n % 2
    for k in range(precision + 2):
        residual = Q(1 + (-1)**k, k + 1) - sum(
            w * (2 * t - 1)**k for w, t in zip(weights, pts))
        if (residual == 0) != (k <= precision):
            raise ValueError("Newton–Cotes precision")
    # Compute the interpolant a second way in the original variable.
    xs = [2 * t - 1 for t in pts]
    z = Q(19, 20)
    direct = sum(runge(x) * prod((z - y) / (x - y) for y in xs if y != x)
                 for x in xs)
    if direct - runge(z) != error:
        raise ValueError("Runge interpolant")
    return {
        "panels": n, "nodes": list(map(str, xs)),
        "weights": list(map(str, weights)), "unit_weights": list(map(str, unit)),
        "precision": precision, "first_missed_error": str(residual),
        "negative_witnesses": negatives, "norm": str(sum(map(abs, unit))),
        "runge_error_at_19_over_20": str(error),
    }


def certificates():
    rows = [check(n, rule(n, inverse(n))) for n in range(1, 13)]
    by_panel = {r["panels"]: r for r in rows}
    if not 1 < Q(by_panel[8]["norm"]) < Q(by_panel[10]["norm"]) < Q(by_panel[12]["norm"]):
        raise ValueError("weight norm growth")
    errors = [abs(Q(by_panel[n]["runge_error_at_19_over_20"])) for n in range(2, 13, 2)]
    if any(a >= b for a, b in zip(errors, errors[1:])) or errors[-1] <= 3:
        raise ValueError("Runge error growth")
    return {"newton_cotes": rows}


def mutations():
    killed = 0
    for n in range(1, 13):
        inv = inverse(n)
        weights = rule(n, inv)
        try:
            rule(n, inv[:-1])
        except ValueError as err:
            if str(err) != "inverse shape":
                raise
            killed += 1
        inv[0][1] += 1  # An odd coefficient is invisible to integration.
        try:
            rule(n, inv)
        except ValueError as err:
            if str(err) != "invalid inverse":
                raise
            killed += 1
        for i in range(n + 1):
            bad = weights.copy()
            bad[i] += Q(1, 1 << 50)
            bad[(i + 1) % (n + 1)] -= Q(1, 1 << 50)
            try:
                check(n, bad)
            except ValueError as err:
                if str(err) not in {"cardinal integral", "cardinal square"}:
                    raise
                killed += 1
            else:
                raise RuntimeError(f"balanced weight fault survived for n={n}, i={i}")
    if killed != 114:
        raise RuntimeError("inverse mutation survived")
    return killed
