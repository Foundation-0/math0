#!/usr/bin/env python3
"""Verify the exact certificate by coefficient arithmetic and rational elimination."""
import argparse
import json
from fractions import Fraction
from pathlib import Path

CERTIFICATE = "positivity_certificate.json"
DIGITS = 15
DEGREE = 24
HANKEL_SIZE = 8


class Refusal(Exception):
    """A failed mathematical or certificate check."""


def require(condition, label):
    if not condition:
        raise Refusal(label)


class Polynomial:
    """Sparse integer or rational coefficients indexed by sorted monomials."""

    def __init__(self, value):
        if isinstance(value, str):
            value = {(value,): 1}
        if not isinstance(value, dict):
            value = {(): value}
        self.terms = {monomial: value for monomial, value in value.items() if value}

    def __add__(self, other):
        terms = self.terms.copy()
        other = other if isinstance(other, Polynomial) else Polynomial(other)
        for monomial, coefficient in other.terms.items():
            terms[monomial] = terms.get(monomial, 0) + coefficient
        return Polynomial(terms)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({key: -value for key, value in self.terms.items()})

    def __sub__(self, other):
        return self + -other

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        terms = {}
        other = other if isinstance(other, Polynomial) else Polynomial(other)
        for left, a in self.terms.items():
            for right, b in other.terms.items():
                key = tuple(sorted(left + right))
                terms[key] = terms.get(key, 0) + a * b
        return Polynomial(terms)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        result = Polynomial(1)
        for _ in range(exponent):
            result = result * self
        return result

    def derivative(self, name):
        terms = {}
        for monomial, coefficient in self.terms.items():
            if name in monomial:
                offset = monomial.index(name)
                key = monomial[:offset] + monomial[offset + 1:]
                terms[key] = coefficient * monomial.count(name)
        return Polynomial(terms)

    def coefficient(self, name, exponent):
        return self.terms.get((name,) * exponent, 0)

    def at(self, **values):
        result = 0
        for monomial, coefficient in self.terms.items():
            for name in monomial:
                coefficient *= values[name]
            result += coefficient
        return result

    def substitute(self, name, replacement):
        result = Polynomial(0)
        for monomial, coefficient in self.terms.items():
            others = tuple(symbol for symbol in monomial if symbol != name)
            result += Polynomial({others: coefficient}) * replacement**monomial.count(name)
        return result

    def reduce_square(self, name, replacement):
        result = Polynomial(0)
        for monomial, coefficient in self.terms.items():
            power = monomial.count(name)
            others = tuple(symbol for symbol in monomial if symbol != name)
            key = tuple(sorted(others + (name,)*(power % 2)))
            result += Polynomial({key: coefficient}) * replacement**(power//2)
        return result


def identity(left, right, label):
    require(not (left - right).terms, label)


def discriminant(a, b, c, d):
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d


def isolate(evaluate, lower, upper):
    scale = 10**DIGITS
    low, high = lower * scale, upper * scale
    require(evaluate(Fraction(low, scale)) < 0 < evaluate(Fraction(high, scale)),
            "root-search")
    while high - low > 1:
        mid = (low + high) // 2
        value = evaluate(Fraction(mid, scale))
        require(value != 0, "root-on-grid")
        if value < 0:
            low = mid
        else:
            high = mid
    result = [Fraction(low, scale), Fraction(high, scale)]
    require(result[1] - result[0] == Fraction(1, scale)
            and evaluate(result[0]) < 0 < evaluate(result[1]), "root-bracket")
    return result


def algebra():
    t, r, c, s, z, x, v, i, y = map(Polynomial, "trcszxviy")
    p = (1 + t)**3 - 27*t*t
    identity(p, t**3 - 24*t*t + 3*t + 1, "threshold-polynomial")
    identity(p.derivative("t"), 3*t*t - 48*t + 3, "threshold-derivative")
    phi = (1 + r)*(1 + r + t*r*r)
    identity(phi, 1 + 2*r + (1 + t)*r*r + t*r**3, "phi")
    g = r*phi.derivative("r") - phi
    identity(g, (1 + t)*r*r + 2*t*r**3 - 1, "saddle-polynomial")
    necessary_difference = p - 27*t*t*g
    necessary_product = (1 + t + 3*t*r)**2*(1 + t - 6*t*r)
    identity(necessary_difference, necessary_product, "necessity-factor")

    radial = (1 + t)*r*r + 2*t*c*r**3 - 1
    b0 = 1 + t + 3*t*c*r
    identity(radial.derivative("r"), 2*r*b0, "radial-r-derivative")
    identity(radial.derivative("c"), 2*t*r**3, "radial-c-derivative")
    # Write w/r = c+iy. On the unit circle its reciprocal is c-iy.
    unit = c + i*y
    scaled_lambda = (c - i*y) + 2*r + (1 + t)*r**2*unit + t*r**3*unit**2
    reduced_lambda = scaled_lambda.reduce_square("i", Polynomial(-1)).reduce_square("y", 1-c*c)
    real_times_r = reduced_lambda.substitute("i", 0)
    imag_times_r = reduced_lambda.derivative("i")
    identity(real_times_r, 2*r + 2*c - t*r**3 + c*radial, "contour-real")
    identity(imag_times_r, y*radial, "contour-imaginary")
    # Differentiate L along the contour and clear the factor 2/(r^3 B_0).
    r_times_l = 2*r + 2*c - t*r**3
    numerator = r*r*b0 + t*r**3*(c + t*r**3)
    identity(r*r*b0*r_times_l.derivative("c")
             - t*r**3*(r*r_times_l.derivative("r") - r_times_l),
             2*numerator, "contour-chain-rule")
    squares = (1 + t*c*r**3)**2 + t*t*r**6*(1 - c*c)
    identity(numerator, squares + radial, "contour-squares")
    # Multiply the derivative of lambda(-r) by r^2.
    r_times_negative_lambda = -phi.substitute("r", -r)
    endpoint = r*r_times_negative_lambda.derivative("r") - r_times_negative_lambda
    identity(endpoint, -radial.substitute("c", -1), "endpoint-derivative")
    identity(endpoint.substitute("r", 1), t, "endpoint-slope")
    identity(r_times_negative_lambda.substitute("r", 1), Polynomial(0), "endpoint-value")
    # Set c=1 and evaluate at r*=-(1+t)/(3t) with denominators cleared.
    a0 = 1 + t
    scale = 3*t
    radial_at_one = radial.substitute("c", 1)

    def at_critical(poly, degree):
        result = Polynomial(0)
        for monomial, coefficient in poly.terms.items():
            power = monomial.count("r")
            others = tuple(symbol for symbol in monomial if symbol != "r")
            result += Polynomial({others: coefficient}) * (-a0)**power * scale**(degree-power)
        return result

    first = radial_at_one.derivative("r")
    identity(at_critical(radial_at_one + 1, 3), t*a0**3, "radial-maximum")
    identity(at_critical(first, 2), Polynomial(0), "radial-critical-point")
    identity(at_critical(first.derivative("r"), 1), -2*a0*scale, "radial-second-derivative")

    b = s*s + 22*s + 1
    cc = 22*s*s + 22*s + 4
    cross = b**3*s*(4*s + 1) - 4*cc**3
    identity(cross, 4*s**8 + 265*s**7 - 36706*s**6 - 83201*s**5
             - 134408*s**4 - 87337*s**3 - 27386*s*s - 4223*s - 256,
             "crossover-expansion")
    coefficients = [cross.coefficient("s", i) for i in range(9)]
    slope = [value*(i - 6) for i, value in enumerate(coefficients)]
    require(slope[6] == 0 and all(slope[i] > 0 for i in range(9) if i != 6),
            "crossover-derivative")
    chi = 4*t*x**3 + (t*t - 22*t + 1)*x*x - (22*t*t - 22*t + 4)*x + t*t*(1 - 4*t)
    a, b1, c1, d1 = [Polynomial({tuple(k for k in key if k != "x"): value
                                 for key, value in chi.terms.items() if key.count("x") == j})
                      for j in (3, 2, 1, 0)]
    identity(discriminant(a, b1, c1, d1), 16*p**3, "characteristic-discriminant")
    identity(discriminant(t*z, (1 + t)*z, 2*z - 1, z),
             z*(4*t + b1*z + c1*z*z + d1*z**3), "inverse-discriminant")
    chi_negative = -4*s*x**3 + b*x*x - cc*x + s*s*(1 + 4*s)
    identity(chi_negative, chi.substitute("t", -s), "negative-characteristic")
    identity(chi_negative - x*(b*x - cc), -s*(4*x**3 - s*(1 + 4*s)), "crossover-vieta")

    half = Fraction(1, 2)
    # Reverse the w-polynomials at t=-1/2 to compute the chart at infinity.
    numerator_phi = phi.substitute("t", -half)
    denominator_f = -(r*numerator_phi.derivative("r") - numerator_phi)
    degree = max(map(len, numerator_phi.terms))

    def reverse(poly):
        return sum(poly.coefficient("r", j)*v**(degree - j) for j in range(degree + 1))

    d = reverse(numerator_phi)
    e = reverse(denominator_f)
    # The two parts of w/phi(w) must be reversed with the same degree.
    z_numerator = reverse(r)
    order = degree - 1
    require(order == 2 and min(map(len, z_numerator.terms)) == order, "branch-order")
    identity(d, v**3 + 2*v*v + half*v - half, "branch-numerator")
    identity(e, v**3 - half*v + 1, "branch-denominator")
    d0, d_linear = [Fraction(d.coefficient("v", j)) for j in (0, 1)]
    e0, e_linear = [Fraction(e.coefficient("v", j)) for j in (0, 1)]
    require(d0 != 0 and e0 != 0, "branch-units")
    f_linear = (d_linear*e0 - d0*e_linear) / e0**2
    require(f_linear == Fraction(1, 4), "branch-linear")

    yield "p_coefficients", [p.coefficient("t", i) for i in range(4)]
    brackets = [[Fraction(-1, 2), 0], [0, 1], [1, 24]]
    for (lo, hi), sign in zip(brackets, (1, -1, 1)):
        require(sign*p.at(t=lo) < 0 < sign*p.at(t=hi), "three-real-roots")
    yield "root_intervals", [[str(bound) for bound in pair] for pair in brackets]
    alpha = isolate(lambda value: p.at(t=value), -1, 0)
    require(Fraction(-1, 2) < alpha[0] < alpha[1] < 0, "negative-root")
    yield "alpha_bracket", list(map(str, alpha))
    yield "crossover_coefficients", coefficients
    crossing = isolate(lambda value: cross.at(s=value), 1, 1000)
    yield "crossover_bracket", list(map(str, crossing))
    yield "branch", {"z_order": order, "z_leading": str(z_numerator.coefficient("v", order)/d0),
                     "f_constant": str(d0/e0), "f_linear": str(f_linear)}


def choose(n, k):
    if not 0 <= k <= n:
        return 0
    k = min(k, n-k)
    value = 1
    for j in range(1, k + 1):
        value = value*(n - k + j)//j
    return value


def coefficient_rows():
    t = Polynomial("t")
    power = {0: Polynomial(1)}
    steps = ((-1, 1), (0, 2), (1, 1 + t), (2, t))
    rows = []
    for n in range(DEGREE + 1):
        row = [choose(2*n-k, n+k)*choose(n, k) for k in range(n//2 + 1)]
        identity(power[0], sum(value*t**k for k, value in enumerate(row)), "constant-term")
        rows.append(row)
        next_power = {}
        for j, coefficient in power.items():
            for step, multiplier in steps:
                key = j + step
                next_power[key] = next_power.get(key, 0) + coefficient*multiplier
        power = next_power
    return rows


def determinant(matrix):
    rows = [list(map(Fraction, row)) for row in matrix]
    result = Fraction(1)
    for j in range(len(rows)):
        pivot_row = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot_row is None:
            return Fraction(0)
        if pivot_row != j:
            rows[j], rows[pivot_row] = rows[pivot_row], rows[j]
            result = -result
        pivot = rows[j][j]
        result *= pivot
        for i in range(j + 1, len(rows)):
            multiplier = rows[i][j] / pivot
            for k in range(j + 1, len(rows)):
                rows[i][k] -= multiplier*rows[j][k]
    return result


def hankel(rows, alpha_upper):
    for t in (Fraction(-3, 20), Fraction(-1, 8), Fraction(-1, 20), Fraction(0)):
        require(alpha_upper < t <= 0, "hankel-parameter")
        values = [sum(coefficient*t**k for k, coefficient in enumerate(row)) for row in rows]
        minors = []
        for m in range(1, HANKEL_SIZE + 1):
            det = determinant([[values[i+j] for j in range(m)] for i in range(m)])
            require(det > 0, "hankel-positive")
            minors.append(str(det))
        yield {"t": str(t), "determinants": minors}


def scaled_value(n, t):
    """Compute the numerator over denominator(t)^floor(n/2) by adjacent terms."""
    a, q = t.numerator, t.denominator
    term = choose(2*n, n)*q**(n//2)
    result = term
    for k in range(n//2):
        term, remainder = divmod(term*a*(n-k)*(n-2*k)*(n-2*k-1),
                                 q*(k+1)*(2*n-k)*(n+k+1))
        require(remainder == 0, "witness-exact-division")
        result += term
    return result


def witnesses(alpha_lower, rows):
    cases = [(Fraction(-1, 2), (7, 8, 19, 30, 41)),
             (Fraction(-1, 4), (26, 27, 66, 104)),
             (Fraction(-19, 125), (12102, 12103, 28500, 44302))]
    for t, indices in cases:
        require(t < alpha_lower and all(a < b for a, b in zip(indices, indices[1:])),
                "witness-domain")
        entries = []
        for j, n in enumerate(indices):
            value = scaled_value(n, t)
            sign = (value > 0) - (value < 0)
            require(sign == (-1)**j, "witness-alternation")
            entry = {"n": n, "sign": sign}
            if n <= DEGREE:
                exact = Fraction(value, t.denominator**(n//2))
                require(exact == sum(coefficient*t**k for k, coefficient in enumerate(rows[n])),
                        "witness-row")
                entry["value"] = str(exact)
            entries.append(entry)
        yield {"t": str(t), "terms": entries}


def canonical(data):
    return (json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n").encode()


def reject_number(_):
    raise Refusal("certificate-number")


def verify(path, write):
    raw = None
    if not write or path.exists() or path.is_symlink():
        try:
            raw = path.read_bytes()
            supplied = json.loads(raw, parse_float=reject_number, parse_constant=reject_number)
        except (FileNotFoundError, IsADirectoryError, json.JSONDecodeError, UnicodeDecodeError):
            raise Refusal("certificate-format") from None
        require(type(supplied) is dict and bool(supplied), "certificate-object")

    computed = {}

    def record(key, value):
        if raw is not None:
            require(key in supplied and canonical(supplied[key]) == canonical(value), key)
        computed[key] = value

    record("schema", 1)
    for key, value in algebra():
        record(key, value)
    rows = coefficient_rows()
    record("coefficient_rows", rows)
    lower, upper = map(Fraction, computed["alpha_bracket"])
    record("hankel", list(hankel(rows, upper)))
    record("sign_witnesses", list(witnesses(lower, rows)))
    encoded = canonical(computed)
    if raw is None:
        with path.open("xb") as target:
            target.write(encoded)
    else:
        require(raw == encoded, "certificate-canonical")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check", action="store_true")
    modes.add_argument("--write", action="store_true")
    parser.add_argument("--certificate", type=Path,
                        default=Path(__file__).resolve().with_name(CERTIFICATE))
    args = parser.parse_args()
    try:
        verify(args.certificate, args.write)
    except Refusal as error:
        print(f"REJECT {error}")
        return 2
    print("PASS primary: exact algebra, 25 coefficient rows, Hankel orders 1 to 8, strict signs")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
