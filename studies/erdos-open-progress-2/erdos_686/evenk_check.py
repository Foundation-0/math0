"""Exact checks of the polynomial facts used for even lengths 2 <= k <= 200.

For k = 2h let H(Z) = prod_{j odd, j<k} (Z^2 - j^2) and let
sqrt(H(Z)) = Z^h sum_r a_r Z^(-2r) at infinity.  P(Z) = 2^h sum_{2r<=h} a_r Z^(h-2r).
The script checks, for every even k in range:
  * 4^r a_r is an integer for every computed r, and P has integer coefficients;
  * R = P^2 - 4^h H is nonzero, has only even exponents and degree at most h-1;
  * the absolute coefficient sums of P, H and R obey the bounds used in HEIGHT.md;
  * the partial sums of |a_r| k^(-2r) stay at most 2^h;
  * the two numerical inequalities needed at Z >= 2^1024 hold.
A negative control adds 1 to the lowest coefficient of P and requires the degree
test to fail.  Arithmetic is with integers and fractions only.
"""
from fractions import Fraction

BITS = 1024


def demand(ok, info):
    if not ok:
        raise ArithmeticError(info)


def half_power_series(q, terms):
    # S with S^2 = q (q[0] = 1) as a power series, first `terms` coefficients.
    s = [Fraction(1)]
    for r in range(1, terms):
        qr = q[r] if r < len(q) else 0
        acc = sum((s[i] * s[r - i] for i in range(1, r)), Fraction(0))
        s.append((qr - acc) / 2)
    return s


def poly_mul(f, g):
    out = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        if x:
            for j, y in enumerate(g):
                out[i + j] += x * y
    return out


def degree(f):
    for e in range(len(f) - 1, -1, -1):
        if f[e]:
            return e
    return -1


def r_poly(p_coeffs, h_coeffs, h):
    sq = poly_mul(p_coeffs, p_coeffs)
    size = max(len(sq), len(h_coeffs))
    return [(sq[e] if e < len(sq) else 0) - 4**h * (h_coeffs[e] if e < len(h_coeffs) else 0)
            for e in range(size)]


def check(k):
    h = k // 2
    odd = range(1, k, 2)
    # q(s) = prod (1 - j^2 s), so H(Z) = Z^(2h) q(Z^-2).
    q = [1]
    for j in odd:
        q = poly_mul(q, [1, -j * j])
    terms = h // 2 + 2
    a = half_power_series(q, terms)
    for r, ar in enumerate(a):
        demand((ar * 4**r).denominator == 1, ("4^r a_r", k, r))
    partial = sum((abs(ar) / k ** (2 * r) for r, ar in enumerate(a)), Fraction(0))
    demand(partial <= 2**h, ("coefficient sum of the root", k))
    # H as a polynomial in Z: coefficient of Z^(2h-2i) is q[i].
    hz = [0] * (2 * h + 1)
    for i, c in enumerate(q):
        hz[2 * h - 2 * i] = c
    pz = [0] * (h + 1)
    for r in range(h // 2 + 1):
        c = a[r] * 2**h
        demand(c.denominator == 1, ("P integral", k, r))
        pz[h - 2 * r] = c.numerator
    rz = r_poly(pz, hz, h)
    e = degree(rz)
    demand(0 <= e <= h - 1, ("degree of R", k, e))
    demand(all(rz[i] == 0 for i in range(1, len(rz), 2)), ("odd exponent in R", k))
    sum_p = sum(abs(c) for c in pz)
    sum_h = sum(abs(c) for c in hz)
    sum_r = sum(abs(c) for c in rz)
    demand(sum_p <= 4**h * k**h, ("sum P", k))
    demand(sum_h <= (2 * k * k) ** h, ("sum H", k))
    demand(sum_r <= 2 * (4 * k) ** (2 * h), ("sum R", k))
    # Truncation error 4^h k^(h+2) / Z < 2^-8 and 2 (4k)^(2h) / Z^2 < 1/4 at Z >= 2^1024.
    demand(4**h * k ** (h + 2) * 2**8 < 2**BITS, ("truncation", k))
    demand(2 * (4 * k) ** (2 * h) * 4 < 2 ** (2 * BITS), ("leading term", k))
    # Negative control: perturbing P must break the degree bound.
    bad = list(pz)
    bad[h % 2] += 1
    demand(degree(r_poly(bad, hz, h)) > h - 1, ("control accepted", k))
    return e, degree(pz), sum_r.bit_length()


if __name__ == "__main__":
    rows = 0
    for k in range(2, 201, 2):
        e, dp, bits = check(k)
        rows += 1
        if k <= 12 or k % 50 == 0:
            print("k", k, "deg P", dp, "deg R", e, "bits of |R|_1", bits)
    print("even lengths checked", rows, "negative controls", rows)
    print("PASS even-length polynomial facts")
