"""Exact primal and all-degree dual witnesses for the four-dimensional LP."""

from fractions import Fraction as Q

_HALF = Q(1, 2)
_SCALE = 10**14
ROOTS = tuple(Q(x, _SCALE) for x in (
    -82754872879219, -40913451100442, -13181940043909,
))
NODES = (*ROOTS, _HALF)
MASSES = tuple(Q(x, _SCALE) * Q(_SCALE - 20, _SCALE) for x in (
    316977448910835, 480531057116419, 744280846014473, 914053557715296,
))
LOWER = Q("25.55842909756")
UPPER = Q("25.55842909758")


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _multiply(left, right):
    product = [Q(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            product[i + j] += a * b
    return product


def _chebyshev(poly):
    """Horner in the U basis using 2t U_k = U_{k+1} + U_{k-1}, U_{-1} = 0."""
    coeff = []
    for constant in reversed(poly):
        shifted = [constant] + [Q(0)] * len(coeff)
        for k, a in enumerate(coeff):
            shifted[k + 1] += a * _HALF
            if k:
                shifted[k - 1] += a * _HALF
        coeff = shifted
    return coeff


def primal_bound(roots):
    """Construct a nonpositive polynomial and check Gegenbauer feasibility."""
    _require(len(roots) == 3, "expected three squared factors")
    p = [-_HALF, Q(1)]
    for t in roots:
        p = _multiply(p, [t * t, -2 * t, 1])

    # In U_9/512 the t^8 and t^7 coefficients are 0 and -2.
    b = -p[6]
    c = -2 - p[5] - p[6] * b
    _require(4 * c > b * b, "quadratic positivity failed")
    poly = _multiply(p, [c, b, 1])
    coeff = _chebyshev(poly)
    _require(coeff[0] > 0 and min(coeff) >= 0, "infeasible Gegenbauer coefficients")
    value = sum((k + 1) * a for k, a in enumerate(coeff))
    _require(value == sum(poly), "evaluation at one disagrees")
    return value / coeff[0]


def dual_bound(nodes, masses):
    """Check the positive measure δ_1 + Σ m_i δ_{t_i} in every degree."""
    _require(len(nodes) == len(masses) > 0, "dual support size mismatch")
    total = sum(masses)
    _require(min(masses) > 0, "nonpositive dual mass")
    _require(2 * total < 50, "dual tail exceeds degree cutoff")
    moments = [Q(k + 1) for k in range(49)]
    for t, mass in zip(nodes, masses):
        _require(-1 <= t <= _HALF, "dual node off interval")
        _require(4 * (1 - t * t) >= 1, "dual node outside tail estimate")
        previous, current = Q(0), Q(1)
        for k in range(49):
            moments[k] += mass * current
            previous, current = current, 2 * t * current - previous

    # |U_k(t_i)| <= 2, so k+1 >= 50 is enough from k = 49 onwards.
    _require(min(moments[1:]) >= 0, "negative dual moment")
    return moments[0]


def certify_gap():
    """Enclose the optimal one-variable LP ratio, independent of degree."""
    lower = dual_bound(NODES, MASSES)
    upper = primal_bound(ROOTS)
    _require(25 < LOWER < lower <= upper < UPPER < 26, "LP bracket failed")
    return {
        "lp_infimum_above": str(LOWER),
        "lp_infimum_below": str(UPPER),
        "lp_integer_bound": upper.numerator // upper.denominator,
    }
