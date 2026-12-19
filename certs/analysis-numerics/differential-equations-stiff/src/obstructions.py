"""Exact multistep root conditions and two rounded Newton solves."""

from fractions import Fraction as F
from math import comb, factorial


def _rho(k):
    """Coefficients in ascending order of zeta^k sum_j (1-1/zeta)^j/j."""
    return [
        sum(F((-1)**m * comb(j, m), j) for j in range(1, k + 1))
        for m in range(k, -1, -1)
    ]


def _multistep(k):
    rho = _rho(k)
    # Coefficients of rho(exp(w)) - w exp(kw) through the first defect.
    defect = []
    for m in range(k + 2):
        moment = sum(a * j**m for j, a in enumerate(rho))
        if m:
            moment -= m * k**(m - 1)
        defect.append(moment / factorial(m))
    if any(defect[:-1]) or defect[-1] != F(-1, k + 1):
        raise ArithmeticError("BDF order defect")
    return {
        "id": f"bdf{k}",
        "rho": list(map(str, rho)),
        "sigma": ["0"] * k + ["1"],
        "order": k,
        "defect": list(map(str, defect)),
    }


def _low_order(k):
    record = _multistep(k)
    rho = _rho(k)
    roots = [F(1)] if k == 1 else [F(1), F(1, 3)]
    if len(set(roots)) != k or any(abs(r) > 1 for r in roots):
        raise ArithmeticError("root condition")
    if any(sum(a * r**j for j, a in enumerate(rho)) for r in roots):
        raise ArithmeticError("invalid root")

    # Re[rho(zeta)/zeta^k] in the basis 1, x, x^2, y^2 with x+iy = 1/zeta.
    c, b, a = (rho[::-1] + [F(0)])[:3]
    coefficients = [c, b, a, -a]
    if k == 1:
        target = [1, -1, 0, 0]  # 1-x
    else:
        target = [1 + F(1, 2), -2, 1 - F(1, 2), F(-1, 2)]  # (1-x)^2 + (1-|u|^2)/2
    if coefficients != target:
        raise ArithmeticError("positive real part identity")
    record.update(
        roots=list(map(str, roots)),
        real_coefficients=list(map(str, coefficients)),
        zero_stable=True,
        a_stable=True,
    )
    return record


# Gaussian rationals are pairs (real, imaginary). Avoid complex's implicit floats.
def _mul(z, w):
    x, y = z
    u, v = w
    return x * u - y * v, x * v + y * u


def _translate(rho, center):
    """Translate by Horner composition with center + t over Q[i]."""
    out = [(rho[-1], F(0))]
    for a in rho[-2::-1]:
        shifted = [(a, F(0))] + out
        for j, b in enumerate(out):
            x, y = _mul(center, b)
            shifted[j] = shifted[j][0] + x, shifted[j][1] + y
        out = shifted
    return out


def _bdf3():
    record = _multistep(3)
    rho = _rho(3)
    # (zeta-1)(a*zeta^2+b*zeta+c) with a nonreal interior pair.
    a, b, c = F(11, 6), F(-7, 6), F(1, 3)
    if rho != [-c, c - b, b - a, a] or b*b >= 4*a*c or not 0 < c/a < 1:
        raise ArithmeticError("BDF3 factorization")

    zeta = F(9, 17), F(-15, 17)
    z = F(-1, 36), F(-205, 162)
    modulus_sq = sum(t*t for t in zeta)
    if z[0] >= 0 or modulus_sq <= 1:
        raise ArithmeticError("BDF3 witness outside required region")
    if _translate(rho, zeta)[0] != _mul(z, _mul(zeta, _mul(zeta, zeta))):
        raise ArithmeticError("BDF3 characteristic equation")
    record.update(
        zero_stable=True,
        a_stable=False,
        parasitic_modulus_squared=str(c/a),
        z=list(map(str, z)),
        zeta=list(map(str, zeta)),
        zeta_modulus_squared=str(modulus_sq),
    )
    return record


def _isolate_exterior_root(rho, center, radius):
    """Prove precisely one zero in the open disk using strict Rouché bounds."""
    if radius <= 0 or center[1] - radius <= 1:
        raise ValueError("need a disk strictly above Im(zeta) = 1")
    coeff = _translate(rho, center)
    linear_lower = max(map(abs, coeff[1])) * radius
    remainder_upper = sum(
        (abs(x) + abs(y)) * radius**j
        for j, (x, y) in enumerate(coeff) if j != 1
    )
    if linear_lower <= remainder_upper:
        raise ValueError("inconclusive root isolation")
    return {
        "center": list(map(str, center)),
        "radius": str(radius),
        "linear_lower": str(linear_lower),
        "remainder_upper": str(remainder_upper),
        "modulus_lower": str(center[1] - radius),
        "root_count": 1,
    }


def _bdf7():
    record = _multistep(7)
    center = F(76805, 10**6), F(1019329, 10**6)
    disk = _isolate_exterior_root(_rho(7), center, F(1, 10**6))
    record.update(zero_stable=False, a_stable=False, disk=disk)
    return record


def _barrier():
    # The coefficient of s^m in log(1 + 2s/(1-s)) uses powers j = 1..m.
    # Order >= 3 forces these first three coefficients on every consistent pair.
    jet = [
        sum(F((-1)**(j + 1) * 2**j * comb(m - 1, j - 1), j)
            for j in range(1, m + 1))
        for m in range(1, 4)
    ]
    # Schwarz-Pick forces g(x)/x <= g'(0) on the positive real axis.
    # With vanishing quadratic coefficient, the cubic must be nonpositive.
    if jet[0] <= 0 or jet[1] or jet[2] <= 0:
        raise ArithmeticError("Dahlquist obstruction")
    return {
        "id": "dahlquist",
        "required_cayley_coefficients": list(map(str, jet)),
        "cubic_upper_bound_if_a_stable_and_quadratic_zero": "0",
        "max_a_stable_order": 2,
    }


def _binary32(value):
    """Nearest binary32 value as a rational, ties to even. Reject overflow."""
    if type(value) not in (int, F):
        raise TypeError("expected an exact rational")
    x = abs(F(value))
    if not x:
        return F(0)
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    if x < F(2)**exponent:
        exponent -= 1
    ulp = F(2)**max(-149, exponent - 23)
    units = round(x / ulp)  # Fraction.__round__ uses integer arithmetic.
    rounded = units * ulp
    if rounded >= 2**128:
        raise OverflowError("outside finite binary32 range")
    return -rounded if value < 0 else rounded


def _newton(h):
    """Two-mode backward Euler solve with separately rounded operations."""
    fast = 10**8
    diagonal = 1 + h * F(fast + 1, 2)
    off_diagonal = h * F(fast - 1, 2)
    rhs = 1 + h
    if diagonal - off_diagonal != rhs or diagonal + off_diagonal != 1 + h * fast:
        raise ArithmeticError("incorrect slow or fast eigenvalue")

    r = _binary32
    d, u, b = map(r, (diagonal, off_diagonal, rhs))
    multiplier = r(u / d)
    pivot = r(d - r(multiplier * u))
    reduced_rhs = r(-b - r(multiplier * b))
    record = {
        "step": str(h),
        "stiffness_ratio": fast,
        "diagonal": str(diagonal),
        "off_diagonal": str(off_diagonal),
        "rhs": [str(rhs), str(-rhs)],
        "exact_solution": ["1", "-1"],
        "rounded_diagonal": str(d),
        "rounded_off_diagonal": str(u),
        "multiplier": str(multiplier),
        "pivot": str(pivot),
        "reduced_rhs": str(reduced_rhs),
    }
    if h == 1:
        if d != u or pivot or not reduced_rhs:
            raise ArithmeticError("expected inconsistent rounded system")
        record.update(id="binary32_singular", rounded_solution=None)
    else:
        y = r(reduced_rhs / pivot)
        x = r(r(b - r(u * y)) / d)
        slow = (x - y) / 2
        if slow != F(3, 4):
            raise ArithmeticError("incorrect slow-mode witness")
        record.update(
            id="binary32_inaccurate",
            rounded_solution=[str(x), str(y)],
            relative_slow_error=str(abs(1 - slow)),
        )
    return record


def records():
    """Recompute the root, barrier and binary32 certificates."""
    return [
        _low_order(1), _low_order(2), _bdf3(), _bdf7(), _barrier(),
        _newton(F(1)), _newton(F(1, 2)),
    ]
