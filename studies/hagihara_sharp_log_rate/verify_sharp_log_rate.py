#!/usr/bin/env python3
"""Build and check the finite exact certificates."""
import sys

if sys.version_info < (3, 10):
    sys.exit("Python 3.10 or newer is required")

import argparse
from fractions import Fraction as F
import json
from pathlib import Path

SCALE = 1 << 28
GRID = 10000
HORIZON = 520
SAMPLES = (8, 32, 128, 512)
RAYS = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


class Refusal(Exception):
    """A failed mathematical or certificate check."""


class Checks:
    def __init__(self):
        self.count = 0

    def need(self, condition, label):
        if not condition:
            raise Refusal(label)
        self.count += 1


def coefficients(j, n):
    denominator = (n + 2) if j == 1 else (n + 2)**2
    a = F(1, denominator)
    b = a * F(1, 2)
    return a, b, 1 - a - b


def scaled_step(g0, g1, g2, p, q):
    return 3*g2 + 9*p*g1 + 27*q*g0


def cone_coordinates(g0, g1, g2, b):
    return g0, g0 - g1, g2 - 2*g1 + (1 - b)*g0


def consecutive(x, y, z, b):
    return x, x - y, (1 + b)*x - 2*y + z


def forward(x, y, z, a, b):
    return x - y, y - z - b*x, z - a*x


def inverse_numerator(X, Y, Z, a, b, c):
    total = X + Y + Z
    return total, c*(Y + Z) + (a + b)*total, c*Z + a*total


def inverse(X, Y, Z, a, b, c):
    return tuple(F(value, c) for value in inverse_numerator(X, Y, Z, a, b, c))


def kernel(n, k, a, b):
    return (n - 1 - k)*(b - F(n - 2 - k, 2)*a)


def tail_weights(n, k):
    return k - n + 1, (k - n + 1)*(k - n + 2)//2


def weighted(x, y, z, h):
    return x + F(y, h) + F(z, h**2)


def fixed_numerator(x, y, z, a, b, h):
    return (1 - h)*(h**2*x + h*y + z) + (h**3 - a - h*b)*x


def update_bounds(lo, hi):
    return min(1, lo, lo**2), max(1, hi, hi**2)


def comparison(h):
    return 1 + F(1, h) + F(1, h**2)


def rate_factor(j):
    return F(3, 3 - j)


def floor_scaled(value, scale):
    return value.numerator*scale//value.denominator


def cube_bracket(value):
    target = floor_scaled(value, SCALE**3)
    low, high = 0, 1 << ((target.bit_length() + 2)//3 + 1)
    while high - low > 1:
        middle = (low + high)//2
        if middle**3 <= target:
            low = middle
        else:
            high = middle
    return F(low, SCALE), F(high, SCALE)


def atanh_log(value):
    t = F(value - 1, value + 1)
    term = t
    partial = F(0)
    terms = 16
    for k in range(terms):
        partial += F(2*term, 2*k + 1)
        term *= t*t
    error = F(2*term, (2*terms + 1)*(1 - t*t))
    return partial, partial + error


def negative_log(value):
    power = value.denominator.bit_length() - value.numerator.bit_length()
    mantissa = value*(1 << power)
    if mantissa < 1:
        power += 1
        mantissa *= 2
    elif mantissa >= 2:
        power -= 1
        mantissa *= F(1, 2)
    # Bound the mantissa before taking powers of its rational approximation.
    rounded = floor_scaled(mantissa, 1 << 48)
    low, _ = atanh_log(F(rounded, 1 << 48))
    _, high = atanh_log(min(F(2), F(rounded + 1, 1 << 48)))
    two_low, two_high = atanh_log(F(2))
    log_low = power*two_low - high
    log_high = power*two_high - low
    resolution = 1 << 48
    return F(floor_scaled(log_low, resolution), resolution), F(-floor_scaled(-log_high, resolution), resolution)


def check_intervals(checks):
    h = F(1, 3)
    state = (2, 3, 5)
    x, y, z = state
    checks.need(h**2*weighted(*state, h) == h*(h*x+y)+z, "weighted functional")
    for next_h in (F(5, 12), F(4, 15)):
        ratio = F(h, next_h)
        lo, hi = update_bounds(ratio, ratio)
        # The Z ray attains the lower bound for ratio < 1 and the upper bound for ratio > 1.
        ray_ratios = [F(weighted(*state, next_h), weighted(*state, h)) for state in RAYS]
        checks.need(lo == min(ray_ratios), "h-update lower extremum")
        checks.need(hi == max(ray_ratios), "h-update upper extremum")
        checks.need(lo*weighted(*state, h) <= weighted(*state, next_h) <= hi*weighted(*state, h),
                    "h-update mixed state")

    # Integrate the endpoint bounds on 1/t over [value, 1].
    for value in (F(1, 2), F(2, 3), F(5, 64)):
        lo, hi = negative_log(value)
        checks.need(lo <= hi and 1-value <= hi and lo <= F(1-value, value),
                    "logarithm integral bounds")


def rational_tree(value):
    if isinstance(value, F):
        return str(value)
    if isinstance(value, dict):
        return {key: rational_tree(item) for key, item in value.items()}
    if isinstance(value, (tuple, list)):
        return [rational_tree(item) for item in value]
    return value


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


class Poly:
    """Sparse polynomials with sorted words as monomials."""

    def __init__(self, value):
        if isinstance(value, Poly):
            self.terms = value.terms
        elif isinstance(value, dict):
            self.terms = {word: coefficient for word, coefficient in value.items() if coefficient}
        elif isinstance(value, str):
            self.terms = {(value,): 1}
        else:
            self.terms = {(): value} if value else {}

    def __add__(self, other):
        terms = dict(self.terms)
        for word, coefficient in Poly(other).terms.items():
            terms[word] = terms.get(word, 0) + coefficient
        return Poly(terms)

    __radd__ = __add__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + -Poly(other)

    def __rsub__(self, other):
        return Poly(other) + -self

    def __mul__(self, other):
        terms = {}
        for left, p in self.terms.items():
            for right, q in Poly(other).terms.items():
                word = tuple(sorted(left + right))
                terms[word] = terms.get(word, 0) + p*q
        return Poly(terms)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        result = Poly(1)
        for _ in range(exponent):
            result *= self
        return result


def algebra(checks):
    a, b, h, x, y, z, p, q, w = map(Poly, ("a", "b", "h", "x", "y", "z", "p", "q", "w"))
    c = 1 - a - b
    matrix = ((1, -1, 0), (-b, 1, -1), (-a, 0, 1))
    adjugate = ((1, 1, 1), (a + b, 1, 1), (a, a, a + c))
    for left, right in ((adjugate, matrix), (matrix, adjugate)):
        for i in range(3):
            for j in range(3):
                residual = sum(Poly(left[i][k])*right[k][j] for k in range(3))
                checks.need(not (residual - (c if i == j else 0)).terms, "matrix product")
    X, Y, Z = forward(x, y, z, a, b)
    numerators = inverse_numerator(X, Y, Z, a, b, c)
    for actual, expected in zip(numerators, (c*x, c*y, c*z)):
        checks.need(not (actual - expected).terms, "inverse action")
    checks.need(not (h*h*X + h*Y + Z - fixed_numerator(x, y, z, a, b, h)).terms,
                "weighted polynomial")
    checks.need(not (fixed_numerator(x, y, z, h**3, b, h)
                     - ((1-h)*(h*h*x+h*y+z)-h*b*x)).terms, "cube substitution")
    g3 = scaled_step(x, y, z, p, q)
    g3_defect = g3 - 3*z + 3*y - x
    checks.need(not (g3_defect - ((9*p+27*q+2)*x+(9*p+3)*(y-x))).terms,
                "scaled difference operator")
    state = cone_coordinates(x, y, z, b)
    next_state = cone_coordinates(y, z, g3, 9*p+3)
    for actual, expected in zip(next_state, forward(*state, 1-27*q-b, b)):
        checks.need(not (actual - expected).terms, "recurrence change of coordinates")
    for actual, expected in zip(consecutive(*state, b), (x, y, z)):
        checks.need(not (actual - expected).terms, "coordinate reconstruction")
    checks.need(not (kernel(8, 2, a, b) - (5*b-10*a)).terms, "kernel coefficient")
    wrong_increment = ((g3-2*z+y-w*y) - (z-2*y+x-(9*p+3)*x))
    shift_error = (-((1-27*q-b)*x) + (9*p+3-w)*y - (b-(9*p+3))*x)
    checks.need(not (wrong_increment-shift_error).terms, "unshifted difference")
    for n in range(1, 19):
        weights = [tail_weights(1, k) for k in range(1, n + 1)]
        checks.need(sum(pair[1] for pair in weights) == n*(n+1)*(n+2)//6, "weight sum")
    checks.need(all(rate_factor(j)*(1-F(j, 3)) == 1 for j in (1, 2)), "integral factors")


def observations():
    a, b, c = coefficients(2, 3)
    X, Y, Z = (F(2), F(3), F(5))
    lo, hi = cube_bracket(F(1, 8))
    return rational_tree({
        "coefficients": (coefficients(1, 4), (a, b, c)),
        "scaled": scaled_step(2, 3, 5, F(-2, 7), F(1, 39)),
        "coordinates": cone_coordinates(2, 3, 5, b),
        "consecutive": consecutive(X, Y, Z, b),
        "forward": forward(X, Y, Z, a, b),
        "inverse": inverse(X, Y, Z, a, b, c),
        "kernel": kernel(8, 2, a, b),
        "weights": tail_weights(3, 8),
        "weighted": weighted(X, Y, Z, F(1, 3)),
        "fixed": fixed_numerator(X, Y, Z, a, b, F(1, 3)),
        "update": update_bounds(F(4, 5), F(5, 4)),
        "comparison": comparison(F(1, 3)),
        "factor": [rate_factor(j) for j in (1, 2)],
        "cube": (lo, hi),
        "log": negative_log(F(5, 64)),
    })


def check_observations(checks, report):
    expected = {
        "coefficients": [["1/6", "1/12", "3/4"], ["1/25", "1/50", "47/50"]],
        "scaled": str(F(15)-F(54, 7)+F(18, 13)),
        "coordinates": [2, -1, "24/25"],
        "consecutive": ["2", "-1", "26/25"],
        "forward": ["-1", "-51/25", "123/25"],
        "inverse": ["500/47", "406/47", "255/47"],
        "kernel": "-3/10", "weights": [6, 21], "weighted": "56",
        "fixed": str(F(2, 3)*F(56, 9) + 2*(F(1, 27)-F(1, 25)-F(1, 150))),
        "update": ["16/25", "25/16"], "comparison": "13", "factor": ["3/2", "3"],
        "cube": ["1/2", str(F(1, 2)+F(1, SCALE))],
    }
    for key, value in expected.items():
        checks.need(encode(report[key]) == encode(value), "probe " + key)
    low, high = map(F, report["log"])
    checks.need(F(2549, 1000) < low <= high < F(255, 100)
                and high-low < F(1, 1 << 40), "probe logarithm")


def family(j, checks):
    steps = {n: coefficients(j, n) for n in range(1, HORIZON)}
    roots = {n: cube_bracket(coefficients(j, n)[0])
             for n in sorted(set(SAMPLES) | {n + 1 for n in SAMPLES})}
    for n, (lo, hi) in roots.items():
        checks.need(0 < lo and lo**3 <= steps[n][0] < hi**3
                    and hi-lo == F(1, SCALE), "root enclosure")
    prefix = {1: 1}
    for n, (a, b, c) in steps.items():
        checks.need(a > 0 and 0 <= b <= a and c > 0 and a >= F(1, 9*n*n),
                    "family hypotheses")
        m = (n + 2) if j == 1 else (n + 2)**2
        checks.need(c == F(2*m-3, 2*m), "integer scale")
        prefix[n + 1] = prefix[n]*(2*m-3)
    data = {n: {"rate": [], "weighted": []} for n in SAMPLES}
    for terminal in RAYS:
        states = {HORIZON: terminal}
        for n in range(HORIZON - 1, 0, -1):
            a, b, c = steps[n]
            m = (n + 2) if j == 1 else (n + 2)**2
            divisor = 2*m-3
            X, Y, Z = states[n + 1]
            raw = (
                2*m*(X+Y+Z),
                divisor*(Y+Z)+3*(X+Y+Z),
                divisor*Z+2*(X+Y+Z),
            )
            states[n] = raw
            checks.need(min(raw) > 0, "strict inverse cone")
            checks.need(forward(*raw, a, b) == tuple(divisor*v for v in states[n+1]),
                        "independent integer inverse round trip")
        for n in SAMPLES:
            a, b, c = steps[n]
            value = F(states[n][0]*prefix[n], states[1][0])
            checks.need(0 < value < 1, "normalised rate input")
            g_lo, g_hi = negative_log(value)
            power = n*n if j == 1 else n
            t_lo, t_hi = cube_bracket(F(power))
            checks.need(t_lo**3 <= power < t_hi**3 and t_lo > 0, "rate power")
            factor = rate_factor(j)
            data[n]["rate"].append((F(g_lo, factor*t_hi), F(g_hi, factor*t_lo)))
            lo, hi = roots[n]
            new_lo, new_hi = roots[n+1]
            old = states[n]
            after = states[n+1]
            divisor = prefix[n+1]//prefix[n]
            ratio_lo = F(divisor*weighted(*after, new_hi), weighted(*old, lo))
            ratio_hi = F(divisor*weighted(*after, new_lo), weighted(*old, hi))
            scale_lo, scale_hi = update_bounds(F(lo, new_hi), F(hi, new_lo))
            checks.need(0 < scale_lo*(1-hi-F(b, lo)) <= ratio_lo <= ratio_hi
                        <= scale_hi*(1-lo), "weighted ratio enclosure")
            checks.need(old[0] <= weighted(*old, hi) <= weighted(*old, lo)
                        <= comparison(lo)*old[0], "two-sided coordinate comparison")
            data[n]["weighted"].append((ratio_lo, ratio_hi))
    return [{"n": n, **{
        key: [floor_scaled(min(low for low, _ in bounds), GRID),
              -floor_scaled(-max(high for _, high in bounds), GRID)]
        for key, bounds in data[n].items()
    }} for n in SAMPLES]


def boundaries(checks):
    a, b, c = coefficients(1, 1)
    _, next_b, _ = coefficients(1, 2)
    _, later_b, _ = coefficients(1, 3)
    g = (1, 32, 64)
    g3 = scaled_step(*g, F(next_b-3, 9), F(c, 27))
    z = cone_coordinates(*g, b)[2]
    next_z = cone_coordinates(*g[1:], g3, next_b)[2]
    wrong = next_z+(next_b-later_b)*g[1]-z-(b-next_b)*g[0]
    checks.need(min(*g, g3) > 0 and next_z-z == -a and wrong == F(17, 40),
                "unshifted monotonicity failure")
    negative = inverse(1, 0, 0, 2, 0, -1)
    checks.need(negative == (-1, -2, -2) and scaled_step(1, 1, 1, F(-1, 3), F(-1, 27)) == -1,
                "negative Q")
    checks.need(forward(0, 1, 0, a, b)[0] < 0, "forward octant failure")
    checks.need(inverse(1, 0, 0, 0, 0, 1) == (1, 0, 0), "closed boundary")
    return rational_tree({"shifted_increment": -a, "unshifted_increment": wrong,
                          "negative_inverse": negative, "negative_next": -1})


def finite_sums(checks):
    s = 2
    start = (F(2), F(-3, 7), F(-1, 4))
    states = {s: start}
    for n in range(s, 13):
        a, b, _ = coefficients(1, n)
        states[n+1] = forward(*states[n], a, b)
    for n in range(s + 2, 14):
        m = n-s
        x, y, z = start
        expected = x-m*y+m*(m-1)*F(z, 2)
        expected += sum(kernel(n, k, *coefficients(1, k)[:2])*states[k][0]
                        for k in range(s, n-1))
        checks.need(states[n][0] == expected, "finite forward kernel")
        X, Y, Z = states[n]
        back = X+m*Y+m*(m+1)*F(Z, 2)
        for k in range(s, n):
            a, b, _ = coefficients(1, k)
            wb, wa = tail_weights(s, k)
            back += (wb*b+wa*a)*states[k][0]
        checks.need(back == x, "finite tail telescoping")


def mathematics(checks):
    algebra(checks)
    finite_sums(checks)
    check_intervals(checks)
    witness = {str(j): family(j, checks) for j in (1, 2)}
    for samples in witness.values():
        previous = None
        for sample in samples:
            lower, upper = sample["rate"]
            distance = max(abs(lower-GRID), abs(upper-GRID))
            checks.need(lower <= upper and lower > 0, "positive rate enclosure")
            if sample["n"] >= 32:
                checks.need(previous is None or distance < previous, "rate convergence sample")
                previous = distance
    return {
        "format": 1, "grid": GRID, "horizon": HORIZON, "start": 1,
        "samples": witness, "boundaries": boundaries(checks),
    }


def certificate(checks):
    observed = observations()
    check_observations(checks, observed)
    return {**mathematics(checks), "probe": observed}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--probe", action="store_true")
    mode.add_argument("--check-probe", action="store_true")
    mode.add_argument("--check-math", action="store_true",
                      help="run the mathematical checks without the probe or stored certificate")
    parser.add_argument("--certificate", type=Path, default=Path(__file__).parent.joinpath("CERTIFICATES.json"))
    args = parser.parse_args()
    checks = Checks()
    try:
        if args.probe:
            print(encode(observations()).decode(), end="")
            return 0
        if args.check_probe:
            check_observations(checks, observations())
        elif args.check_math:
            mathematics(checks)
        else:
            blob = encode(certificate(checks))
            if args.write:
                args.certificate.write_bytes(blob)
            else:
                checks.need(args.certificate.read_bytes() == blob, "certificate bytes")
    except Refusal as error:
        print(f"REFUSED primary {error}")
        return 2
    print(f"PASS primary checks={checks.count}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
