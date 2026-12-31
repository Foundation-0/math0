#!/usr/bin/env python3
"""Recompute the certificate using evaluation grids, interpolation and integer elimination."""
import argparse
import json
from fractions import Fraction as Q
from itertools import product
from pathlib import Path


class Disagreement(Exception):
    """An exact check disproved an identity or certificate field."""


def demand(proposition, test):
    if not proposition:
        raise Disagreement(test)


def threshold(t):
    return 1 + t*(3 + t*(t - 24))


def cross_value(s):
    b = 1 + s*(22 + s)
    c = 4 + 22*s*(s + 1)
    return (4*s*s + s)*b**3 - 4*c**3


def interpolate(samples):
    """Return monomial coefficients from Lagrange interpolation at consecutive integers."""
    result = [Q(0)]*len(samples)
    for i, value in enumerate(samples):
        basis = [Q(value)]
        for j in range(len(samples)):
            if j == i:
                continue
            expanded = [Q(0)]*(len(basis) + 1)
            for k, term in enumerate(basis):
                expanded[k] -= j*term/(i-j)
                expanded[k+1] += term/(i-j)
            basis = expanded
        result = [a+b for a, b in zip(result, basis)]
    demand(all(a.denominator == 1 for a in result), "integral-interpolant")
    return [a.numerator for a in result]


def decade_bracket(function, first, last):
    """Find the consecutive decimal grid points straddling an increasing sign change."""
    left = next((i for i in range(first, last) if function(i + 1) > 0), None)
    demand(left is not None and function(left) < 0, "bracket-domain")
    unit = 1
    for _ in range(15):
        unit *= 10
        start = 10*left
        left = next((i for i in range(start, start + 10) if function(Q(i + 1, unit)) > 0),
                    None)
        demand(left is not None and function(Q(left, unit)) < 0, "bracket-refinement")
    return [Q(left, unit), Q(left + 1, unit)]


def fraction_free(rows):
    """Bareiss elimination over the integers with exact division and row pivoting."""
    a = [list(row) for row in rows]
    previous, orientation = 1, 1
    for k in range(len(a)-1):
        if not a[k][k]:
            pivot_row = next((i for i in range(k+1, len(a)) if a[i][k]), None)
            if pivot_row is None:
                return 0
            a[k], a[pivot_row] = a[pivot_row], a[k]
            orientation = -orientation
        pivot = a[k][k]
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                a[i][j], remainder = divmod(pivot*a[i][j] - a[i][k]*a[k][j], previous)
                demand(remainder == 0, "bareiss-exact-division")
            a[i][k] = 0
        previous = pivot
    return orientation*a[-1][-1]


def resultant(a, b, c, d):
    """The Sylvester determinant of a cubic and its derivative."""
    return fraction_free(((a, b, c, d, 0), (0, a, b, c, d),
                          (3*a, 2*b, c, 0, 0), (0, 3*a, 2*b, c, 0),
                          (0, 0, 3*a, 2*b, c)))


def phi_value(t, r):
    return (r+1)*(t*r*r+r+1)


def radial_value(t, r, c):
    return r*r*(1+t+2*t*c*r)-1


def radial_slope(t, r, c):
    # The centered stencil cancels the cubic term and leaves the derivative.
    nearby = radial_value(t, r+1, c)-radial_value(t, r-1, c)
    farther = radial_value(t, r+2, c)-radial_value(t, r-2, c)
    return Q(8*nearby-farther, 12)


def contour_parts(t, r, c):
    # Pairs represent a+b*(iy), with (iy)^2=-(1-c^2).
    # The imaginary coefficient can be evaluated even at c=+/-1.
    inverse = (c, -1)
    unit = (c, 1)
    u, v = unit
    squared = (u*u-(1-c*c)*v*v, 2*u*v)
    linear = (1+t)*r*r
    quadratic = t*r**3
    return (inverse[0]+2*r+linear*u+quadratic*squared[0],
            inverse[1]+linear*v+quadratic*squared[1])


def check_geometry():
    # A tensor grid with one more point than each degree proves a polynomial
    # identity. These residuals have degree bounds (3, 6, 2) in (t, r, c).
    for t, r, c in product(range(-2, 2), range(-3, 4), (Q(-1), Q(1, 3), Q(1))):
        phi = phi_value(t, r)
        phi_r = (t*r*r+r+1) + (r+1)*(2*t*r+1)
        saddle = r*phi_r-phi
        demand(phi == 1+2*r+(1+t)*r*r+t*r**3, "phi")
        demand(saddle == -1+r*r*(1+t+2*t*r), "saddle-polynomial")
        difference = threshold(t)-27*t*t*saddle
        factorization = (1+t+3*t*r)**2*(1+t-6*t*r)
        demand(difference == factorization, "necessity-factor")
        radial = radial_value(t, r, c)
        radial_r = radial_slope(t, r, c)
        # A unit difference is the derivative because radial is affine in c.
        radial_c = radial_value(t, r, c+1)-radial
        b = 1+t+3*t*r*c
        demand(radial_r == 2*r*b, "radial-r-derivative")
        demand(radial_c == 2*t*r**3, "radial-c-derivative")
        real, imag_per_y = contour_parts(t, r, c)
        demand(real-c*radial == 2*r+2*c-t*r**3, "contour-real")
        demand(imag_per_y == radial, "contour-imaginary")
        # Chain rule for L with r'=-radial_c/radial_r, with no division.
        numerator = (2*r*radial_r+(2*c+2*t*r**3)*radial_c)
        sos = (1+t*c*r**3)**2+(t*r**3)**2*(1-c*c)
        demand(numerator == 4*(sos+radial), "contour-squares")
        if c == -1:
            # lambda(-r) = -phi(-r)/r. Clear r^2 in its derivative
            # so the same polynomial test also works at r=0.
            negative_phi = phi_value(t, -r)
            negative_phi_r = -(1-r+t*r*r)+(1-r)*(-1+2*t*r)
            end_derivative_times_r2 = negative_phi-r*negative_phi_r
            demand(end_derivative_times_r2 == -radial, "endpoint-derivative")
            if r == 1:
                demand(end_derivative_times_r2 == t, "endpoint-slope")
                demand(-negative_phi == 0, "endpoint-value")

    for t in range(-5, 6):
        demand(threshold(t) == (1+t)**3-27*t*t, "threshold-polynomial")
        # Divide out the known denominators by using exact rational samples.
        if t:
            critical = Q(-(1+t), 3*t)
            at_critical = radial_value(t, critical, 1)
            demand(27*t*t*at_critical == threshold(t), "radial-maximum")
            demand(radial_slope(t, critical, 1) == 0, "radial-critical-point")
            second = radial_value(t, critical+1, 1)-2*at_critical+radial_value(t, critical-1, 1)
            demand(second == -2*(1+t), "radial-second-derivative")
        a, b, c, d = 4*t, t*t-22*t+1, -22*t*t+22*t-4, t*t*(1-4*t)
        # For a cubic, resultant(f,f') = -leading(f) * discriminant(f).
        demand(resultant(a, b, c, d) == -a*16*threshold(t)**3,
               "characteristic-discriminant")
        for z in range(-3, 3):
            a_z = t*z
            disc = z*(a+z*(b+z*(c+d*z)))
            demand(resultant(a_z, (1+t)*z, 2*z-1, z) == -a_z*disc,
                   "inverse-discriminant")
    for s, x in product(range(4), range(4)):
        t = -s
        chi = 4*t*x**3+(t*t-22*t+1)*x*x+(-22*t*t+22*t-4)*x+t*t*(1-4*t)
        b, c = s*s+22*s+1, 22*s*s+22*s+4
        demand(chi+4*s*x**3-s*s*(4*s+1) == x*(b*x-c), "crossover-vieta")


def branch_data():
    twice_phi = interpolate([2*phi_value(Q(-1, 2), w) for w in range(4)])
    degree = max(j for j, coeff in enumerate(twice_phi) if coeff)
    phi = [Q(coeff, 2) for coeff in twice_phi[:degree+1]]
    # Reverse phi and phi-w*phi'. Reversing w at the same degree
    # gives v^(degree-1), with leading coefficient 1.
    d = phi[::-1]
    e = [(1-j)*coeff for j, coeff in enumerate(phi)][::-1]
    order = degree - 1
    demand(order == 2, "branch-order")
    demand(d == [Q(-1, 2), Q(1, 2), 2, 1], "branch-numerator")
    demand(e == [1, Q(-1, 2), 0, 1], "branch-denominator")
    demand(d[0] != 0 and e[0] != 0, "branch-units")
    constant = d[0]/e[0]
    linear = (d[1]-constant*e[1])/e[0]
    demand(linear == Q(1, 4), "branch-linear")
    return dict(z_order=order, z_leading=str(1/d[0]),
                f_constant=str(constant), f_linear=str(linear))


def binomial_table(limit):
    rows = [[1]]
    for _ in range(limit):
        old = rows[-1]
        rows.append([1]+[a+b for a, b in zip(old, old[1:])]+[1])
    return rows


def sequence_polynomials():
    pascal = binomial_table(48)
    sequence = []
    for n in range(25):
        # Multinomial counts of w^-1, 2, w, tw and tw^2.
        # If the counts of w, tw and tw^2 are i,j,k, the count of
        # w^-1 is i+j+2k and the remaining slots supply powers of 2.
        summed = [0]*(n//2+1)
        for k in range(n//3+1):
            for j in range((n-3*k)//2+1):
                for i in range((n-3*k-2*j)//2+1):
                    minus = i+j+2*k
                    zero = n-minus-i-j-k
                    copies = (pascal[n][k] * pascal[n-k][j]
                              * pascal[n-k-j][i] * pascal[n-k-j-i][minus])
                    summed[j+k] += copies*2**zero
        definition = [pascal[n][k]*pascal[2*n-k][n-2*k] for k in range(n//2+1)]
        demand(summed == definition, "constant-term")
        sequence.append(summed)
    return sequence


def hankel_sequence(rows, bound):
    result = []
    for t in (Q(-3, 20), Q(-1, 8), Q(-1, 20), Q(0)):
        demand(bound < t <= 0, "hankel-parameter")
        a, q = t.as_integer_ratio()
        # One denominator clears all moments needed for size 8, including f_14.
        denominator = q**7
        moments = [sum(value*a**k*q**(7-k) for k, value in enumerate(row))
                   for row in rows[:15]]
        values = []
        for size in range(1, 9):
            matrix = [moments[i:i+size] for i in range(size)]
            numerator = fraction_free(matrix)
            demand(numerator > 0, "hankel-positive")
            values.append(str(Q(numerator, denominator**size)))
        result.append(dict(t=str(t), determinants=values))
    return result


def diagonal_coefficient(n, a, q):
    """Extract [w^n] phi^n with its denominator q**(n//2) cleared."""
    # For A=phi^n, phi*A'=n*phi'*A. The coefficient of w^(j-1)
    # solves for [w^j] A using only the preceding three coefficients.
    # Scale by q**(j//2) since each factor of t takes at least two degrees.
    first, second, third = 1, 0, 0
    second_coefficient = q + a
    for j in range(1, n+1):
        scale = q if j % 2 == 0 else 1
        total = (scale*(2*(n+1-j)*first + (3*(n+1)-j)*a*third)
                 + (2*(n+1)-j)*second_coefficient*second)
        value, remainder = divmod(total, j)
        demand(remainder == 0, "witness-exact-division")
        first, second, third = value, first, second
    return first


def sign_trials(bound, rows):
    plan = [(-1, 2, [7, 8, 19, 30, 41]), (-1, 4, [26, 27, 66, 104]),
            (-19, 125, [12102, 12103, 28500, 44302])]
    for a, q, indices in plan:
        t = Q(a, q)
        demand(t < bound and indices == sorted(set(indices)), "witness-domain")
        entries = []
        desired = 1
        for n in indices:
            numerator = diagonal_coefficient(n, a, q)
            actual = 1 if numerator > 0 else -1 if numerator < 0 else 0
            demand(actual == desired, "witness-alternation")
            record = dict(n=n, sign=actual)
            if n < len(rows):
                exact = Q(numerator, q**(n//2))
                row_value = 0
                for coefficient in reversed(rows[n]):
                    row_value = row_value*t+coefficient
                demand(exact == row_value, "witness-row")
                record["value"] = str(exact)
            entries.append(record)
            desired = -desired
        yield dict(t=str(t), terms=entries)


def fields():
    yield "schema", 1
    check_geometry()
    p = interpolate([threshold(i) for i in range(4)])
    demand([j*p[j] for j in range(1, 4)] == [3, -48, 3], "threshold-derivative")
    yield "p_coefficients", p
    intervals = [(Q(-1, 2), 0), (0, 1), (1, 24)]
    demand(all(threshold(a)*threshold(b) < 0 for a, b in intervals), "three-real-roots")
    yield "root_intervals", [[str(a), str(b)] for a, b in intervals]
    lo, hi = decade_bracket(threshold, -1, 0)
    demand(Q(-1, 2) < lo < hi < 0, "negative-root")
    yield "alpha_bracket", [str(lo), str(hi)]

    coefficients = interpolate([cross_value(s) for s in range(9)])
    demand(coefficients == [-256, -4223, -27386, -87337, -134408, -83201, -36706, 265, 4],
           "crossover-expansion")
    demand(all((i-6)*v > 0 for i, v in enumerate(coefficients) if i != 6),
           "crossover-derivative")
    yield "crossover_coefficients", coefficients
    yield "crossover_bracket", [str(x) for x in decade_bracket(cross_value, 1, 1000)]
    yield "branch", branch_data()
    rows = sequence_polynomials()
    yield "coefficient_rows", rows
    yield "hankel", hankel_sequence(rows, hi)
    yield "sign_witnesses", list(sign_trials(lo, rows))


def refuse_decimal(_text):
    raise Disagreement("certificate-number")


def render(value):
    return json.dumps(value, separators=(",", ":"), sort_keys=True, ensure_ascii=True)


def audit(path):
    try:
        data = path.read_bytes()
        info = json.loads(data, parse_float=refuse_decimal, parse_constant=refuse_decimal)
    except (json.JSONDecodeError, UnicodeError, FileNotFoundError, IsADirectoryError):
        raise Disagreement("certificate-format") from None
    demand(isinstance(info, dict) and info, "certificate-object")
    rebuilt = {}
    for key, output in fields():
        demand(key in info and render(info[key]) == render(output), key)
        rebuilt[key] = output
    demand(data == (render(rebuilt)+"\n").encode("ascii"), "certificate-canonical")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--certificate", type=Path,
                        default=Path(__file__).resolve().with_name("positivity_certificate.json"))
    args = parser.parse_args()
    try:
        audit(args.certificate)
    except Disagreement as exc:
        print("REJECT", exc)
        return 2
    print("PASS oracle: evaluation grids, decimal brackets, Bareiss minors, power-series signs")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
