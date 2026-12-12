"""Exact Euler–Maclaurin identities and a family of divergent expansions.

Use right-endpoint sums over a < j <= b. The endpoint correction to the
integral is (f(b) - f(a))/2. The r-th Bernoulli correction is B[2r]/(2r)!
times the endpoint difference of derivative 2r-1.

For f(x) = 1/x² on [N, 2N], write C_r for this last correction and R_m
for the sum minus the approximation through C_m. The finite certificate
extends to every order past its last entry by the following argument.

Set g(t) = t/(exp(t)-1) + t/2. Comparing coefficients in
t g' = g - g² + t²/4 gives alternating coefficients (-1)^(m+1) a_m
at t^(2m) with a_1 = 1/12 and, for m >= 2,

    (2m+1) a_m = sum_{j=1}^{m-1} a_j a_{m-j}.

In particular a_2/a_1 = 1/60. Separate the last summand for a_{m+1}
and apply the previous ratio bounds to each remaining second factor.
Then (2m+3) a_{m+1} >= (a_1 + (2m+1)/60) a_m >= (2m+3) a_m/60.
The factor 1 - 2^(-2m-1) increases with m, hence

    |C_{m+1}|/|C_m| > (2m+1)(2m+2)/(60 N²).

From m = 30 onwards the lower bound exceeds a fixed constant c > 2.
R_30 has sign opposite to C_30 and smaller magnitude. Since
R_{m+1} = R_m - C_{m+1} and the corrections alternate, this property
persists and |R_{m+1}| > (c-1)|R_m|. Thus the errors grow without bound.
"""

from fractions import Fraction
from math import comb, factorial


ORDER = 30
STARTS = range(1, 6)


def _polynomial(d, bernoulli):
    """Coefficients of the approximation on (0, x] for f(t) = t^d."""
    m = d // 2 + 1
    coefficients = [Fraction(0)] * (d + 2)
    coefficients[d + 1] = Fraction(1, d + 1)
    if d:
        coefficients[d] = Fraction(1, 2)
    for r in range(1, m + 1):
        # A constant derivative cancels at the endpoints, higher ones vanish.
        if d >= 2 * r:
            coefficients[d + 1 - 2 * r] = (
                bernoulli[2 * r] * comb(d, 2 * r - 1) / (2 * r)
            )
    return {"degree": d, "order": m, "coefficients": list(map(str, coefficients))}


def _harmonic(n, bernoulli):
    total = sum(Fraction(1, j**2) for j in range(n + 1, 2 * n + 1))
    a, b = Fraction(1, n), Fraction(1, 2 * n)
    approximation = a - b + (b**2 - a**2) / 2
    errors = [total - approximation]
    for m in range(1, ORDER + 1):
        k = 2 * m + 1
        approximation += bernoulli[2 * m] * (a**k - b**k)
        errors.append(total - approximation)
    optimum = min(range(ORDER + 1), key=lambda m: abs(errors[m]))
    return {"n": n, "optimum": optimum, "remainders": list(map(str, errors))}


def build(bernoulli):
    return {
        "polynomial": [_polynomial(d, bernoulli) for d in range(2 * ORDER)],
        "harmonic": [_harmonic(n, bernoulli) for n in STARTS],
    }


def _verify_polynomial(row, d, a):
    """Prove F(x)-F(x-1) = x^d coefficient by coefficient, with F(0) = 0."""
    if (type(row) is not dict or row.keys() != {"degree", "order", "coefficients"}
            or type(row["degree"]) is not int or row["degree"] != d
            or type(row["order"]) is not int or row["order"] != d // 2 + 1):
        raise ValueError(f"incorrect polynomial order or degree at {d}")
    # Recover each derivative term from the convolution, independently of
    # the binomial formula in the producer. F(0) = 0 fixes the constant.
    coefficients = [Fraction(0)] * (d + 2)
    for j in range(1, d + 2):
        k = d + 1 - j
        if k == 0:
            coefficients[j] = Fraction(1, j)
        elif k == 1:
            coefficients[j] = Fraction(1, 2)
        elif k % 2 == 0:
            r = k // 2
            coefficients[j] = (-1)**(r + 1) * a[r] * factorial(d) / factorial(j)
    if row["coefficients"] != list(map(str, coefficients)):
        raise ValueError(f"incorrect polynomial coefficients at degree {d}")
    for j in range(d + 1):
        difference = sum(
            (-1)**(i - j + 1) * comb(i, j) * coefficients[i]
            for i in range(j + 1, d + 2)
        )
        if difference != int(j == d):
            raise ValueError(f"backward difference failed at degree {d}, power {j}")


def _magnitudes(bernoulli):
    """Independently obtain |B[2m]|/(2m)! by the convolution above."""
    a = [Fraction(0), Fraction(1, 12)]
    for m in range(2, ORDER + 1):
        a.append(sum(a[j] * a[m - j] for j in range(1, m)) / (2 * m + 1))
    for m in range(1, ORDER + 1):
        if bernoulli[2 * m] != (-1)**(m + 1) * factorial(2 * m) * a[m]:
            raise ValueError(f"Bernoulli convolution failed at order {m}")
    if a[2] * 60 != a[1] or a[1] * 60 < 2:
        raise ValueError("correction growth induction failed")
    return a


def _verify_harmonic(row, n, a):
    if (type(row) is not dict or row.keys() != {"n", "optimum", "remainders"}
            or type(row["n"]) is not int or row["n"] != n
            or type(row["optimum"]) is not int or not 0 < row["optimum"] < ORDER):
        raise ValueError(f"incorrect harmonic interval or optimum at N={n}")
    # Sum the one-step trapezoidal errors instead of subtracting whole sums.
    error = sum(Fraction(1, 2 * j**2 * (j + 1)**2) for j in range(n, 2 * n))
    expected = [str(error)]
    for m in range(1, ORDER + 1):
        k = 2 * m + 1
        correction = factorial(2 * m) * a[m] * Fraction(2**k - 1, (2 * n)**k)
        # Requiring the sign to change also proves |R_m| < |C_m|.
        following = correction - error
        shrinking = m <= row["optimum"]
        if following <= 0 or not (following < error if shrinking else following > error):
            raise ValueError(f"truncation inequality failed at N={n}, m={m}")
        error = following
        expected.append(str((-1)**m * error))
    if row["remainders"] != expected:
        raise ValueError(f"incorrect signed harmonic remainders at N={n}")
    if (2 * ORDER + 1) * (2 * ORDER + 2) <= 2 * 60 * n**2:
        raise ValueError(f"growth bound insufficient at N={n}")


def verify(data, bernoulli):
    if type(data) is not dict or data.keys() != {"polynomial", "harmonic"}:
        raise ValueError("incorrect Euler–Maclaurin sections")
    for key, size in (("polynomial", 2 * ORDER), ("harmonic", len(STARTS))):
        if type(data[key]) is not list or len(data[key]) != size:
            raise ValueError(f"incorrect {key} row count")
    a = _magnitudes(bernoulli)
    for d, row in enumerate(data["polynomial"]):
        _verify_polynomial(row, d, a)
    for n, row in zip(STARTS, data["harmonic"]):
        _verify_harmonic(row, n, a)
