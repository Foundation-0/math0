"""Exact finite checks for the DAZE arithmetic readouts. Standard library only.

Index 0 of each Dirichlet vector is padding. All coefficient computations
are in Q. A pair (a,b) represents a+b*sqrt(p) without evaluating a root.
"""
from fractions import Fraction as Q
from math import comb, factorial, gcd, isqrt

N = 200


class Mismatch(ValueError):
    pass


def check(label, actual, expected):
    if actual != expected:
        raise Mismatch(f"{label} got {actual}, expected {expected}")


def control(label, corrupted, expected):
    """The same comparison must reject a deliberately corrupted witness."""
    try:
        check(label, corrupted, expected)
    except Mismatch:
        return
    raise RuntimeError(f"missed control {label}")


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def totient(n):
    return sum(1 for j in range(1, n + 1) if gcd(n, j) == 1)


def primes_to(n):
    return [p for p in range(2, n + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def pascal(phi):
    # Transfer on (F_{m+1}, F_m). Also test a proposed marked-dimer
    # transform B/(1+t^2 B) followed by divisor inversion.
    u, v = 1, 0
    B = []
    for m in range(N + 2):
        mass = sum(comb(m - k, k) for k in range(m // 2 + 1))
        check(f"diagonal {m}", mass, u)
        B.append(mass)
        u, v = u + v, u
    H = []
    for m, mass in enumerate(B):
        H.append(mass - sum(B[j] * H[m - 2 - j] for j in range(m - 1)))
    primitive = [0]
    for n in range(1, N + 1):
        marked = sum(H[j] * H[n - 1 - j] for j in range(n))
        check(f"one dimer {n}", marked, comb(n, 1))
        primitive.append(marked - sum(primitive[d] for d in divisors(n) if d < n))
        check(f"primitive positions {n}", primitive[n], phi[n])
    control("extra diagonal term", B[40] + 1, 165580141)
    control("unfiltered positions", 4, phi[4])
    print(f"Pascal m=0..{N+1} F41={B[40]} marked transform n=1..{N}")


def empty():
    return [Q(0)] * (N + 1)


def convolution(a, b):
    out = empty()
    for i in range(1, N + 1):
        if a[i]:
            for j in range(1, N // i + 1):
                out[i*j] += a[i] * b[j]
    return out


def exp_dirichlet(logarithm):
    check("log constant", logarithm[1], 0)
    power = empty()
    power[1] = Q(1)
    result = power.copy()
    # k factors of index >= 2 have product >= 2^k.
    for k in range(1, N.bit_length()):
        power = convolution(power, logarithm)
        result = [a + b / factorial(k) for a, b in zip(result, power)]
    check("nilpotent tail", convolution(power, logarithm), empty())
    return result


def coefficients(phi, primes):
    ratio = empty()
    ratio[1] = Q(1)
    ab, adjacent = empty(), empty()
    # Each dict holds coefficients of independent formal symbols log(p).
    mangoldt = [{} for _ in range(N + 1)]
    for p in primes:
        factor = empty()
        factor[1] = Q(1)
        n, m = p, 1
        while n <= N:
            factor[n] = 1 - Q(1, p)
            ab[n] = Q(1, m)
            adjacent[n] = (1 - Q(1, n)) * ab[n]
            mangoldt[n][p] = m * ab[n]
            n, m = n*p, m+1
        ratio = convolution(ratio, factor)
    zeta = [Q(0)] + [Q(1)] * N
    shifted = [Q(0)] + [Q(1, n) for n in range(1, N + 1)]
    check("exp AB", exp_dirichlet(ab), zeta)
    check("exp adjacent", exp_dirichlet(adjacent), ratio)
    check("undo shift", convolution(ratio, shifted), zeta)
    for n in range(1, N + 1):
        ds = divisors(n)
        check(f"divisor {n}", sum(phi[d] for d in ds), n)
        check(f"Euler {n}", ratio[n], Q(phi[n], n))
        # Independently factor n by trial division. Check both -L' and
        # (-L')*zeta = -zeta' coefficientwise in the log basis.
        remaining, valuations = n, {}
        for p in primes:
            while remaining % p == 0:
                valuations[p] = valuations.get(p, 0) + 1
                remaining //= p
        check(f"factorization {n}", remaining, 1)
        expected = {next(iter(valuations)): 1} if len(valuations) == 1 else {}
        check(f"Mangoldt {n}", mangoldt[n], expected)
        summed = {}
        for d in ds:
            for p, value in mangoldt[d].items():
                summed[p] = summed.get(p, 0) + value
        check(f"log derivative {n}", summed, valuations)
    broken = ab.copy()
    broken[4] = 1
    control("missing half winding", exp_dirichlet(broken)[4], zeta[4])
    control("missing shift", exp_dirichlet(ab)[2], ratio[2])
    control("spurious composite spike", {2: 1}, mangoldt[6])
    control("omitted divisor", sum(phi[d] for d in divisors(12) if d < 12), 12)
    print(f"Dirichlet n=1..{N} primes={len(primes)} powers={sum(map(bool, ab))}"
          f" q[6]={ratio[6]} log_zeta[4]={ab[4]} log_ratio[4]={adjacent[4]}")


def positive(pair, p):
    """Strict sign of a+b*sqrt(p) by comparing squares only if needed."""
    a, b = pair
    if b < 0:
        return a > 0 and a*a > p*b*b
    return a > 0 or (b > 0 and p*b*b > a*a)


def quadratic_norm(c, d, x, y, p):
    # |c + d*z*sqrt(p)|^2
    return c*c + p*d*d*(x*x + y*y), 2*c*d*x


def cells(primes):
    counts = [0, 0, 0]
    for p in primes:
        for i in range(-6, 7):
            for j in range(-6, 7):
                x, y = Q(i, 3), Q(j, 3)
                r2 = x*x + y*y
                if r2 >= p:
                    continue
                counts[0 if r2 < 1 else 1 if r2 == 1 else 2] += 1
                # f=A/B with A=1-z*sqrt(p)/p^2, B=1-z*sqrt(p)/p.
                a, b = -Q(1, p*p), -Q(1, p)
                den = quadratic_norm(1, b, x, y, p)
                num = (1 + a*b*p*r2, (a+b)*x)  # Re(A conjugate(B))
                gap = tuple(2*p*n - (p+1)*d for n, d in zip(num, den))
                check("real-part identity", gap, ((p-1)*(1-r2/p), 0))
                plus = quadratic_norm(2, a+b, x, y, p)
                minus = quadratic_norm(0, a-b, x, y, p)
                diff = tuple(u-v for u, v in zip(plus, minus))
                check("Cayley identity", diff, tuple(4*n for n in num))
                check("strict signs", all(positive(v, p) for v in (den, num, gap, diff)), True)
    control("exterior gap", positive((1-Q(4, 2), 0), 2), True)
    control("wrong radical sign", positive((1, -1), 2), True)
    control("zero gap", positive((0, 0), 2), True)
    print(f"Rational z in |z|^2<p total={sum(counts)} below/on/above unit={counts}")


def radical(n):
    """Return d,k with n=d^2 k and k squarefree."""
    for d in range(isqrt(n), 0, -1):
        if n % (d*d) == 0:
            return d, n // (d*d)
    raise ArithmeticError(n)


def growth(phi):
    # The half-power sum is kept exactly as a rational vector on sqrt(k).
    # Rational enclosures are only for displaying and ordering those sums.
    scale = 10**8
    exact = [Q(0)] * 3
    half = {}
    old = [Q(0)] * 3
    last_hi = Q(0)
    for n in range(1, N + 1):
        for s in range(3):
            exact[s] += Q(phi[n], n**(s+1))
        d, k = radical(n)
        half[k] = half.get(k, Q(0)) + Q(phi[n], n*d*k)
        if n not in (10, 25, 50, 100, 200):
            continue
        lo = hi = Q(0)
        for k, weight in half.items():
            root = isqrt(k * scale**2)
            lo += weight * Q(root, scale)
            hi += weight * Q(root+1, scale)
        check("growth", all(u > v for u, v in zip(exact, old)) and lo > last_hi, True)
        check("sigma ordering", exact[0] > hi > lo > exact[1] > exact[2], True)
        # Round outwards for display.
        display = 10000
        low, high = (lo*display)//1, -((-hi*display)//1)
        check("width", high-low <= 2, True)
        print(f"N={n} S0={exact[0]} S1={exact[1]} S2={exact[2]}"
              f" S_half in [{low},{high}]/{display}")
        old, last_hi = exact.copy(), hi
    control("reversed enclosure", hi < lo, True)


def finite_operator():
    """Two primes at s=3/2 and an illustrative external unitary."""
    def rotate(x, y):
        return (3*x - 4*y)/5, (4*x + 3*y)/5

    def flight(x, y):
        return x/2, y/3

    def norm_sq(v):
        return sum(x*x for x in v)

    initial = (Q(1), Q(2))
    v = initial
    loss = Q(0)
    for m in range(1, 7):
        x, y = v
        next_v = rotate(*flight(x, y))
        loss += Q(3, 4)*x*x + Q(8, 9)*y*y
        check("ordered loss", norm_sq(initial)-norm_sq(next_v), loss)
        check("contraction", norm_sq(next_v) <= norm_sq(initial)*Q(1, 4**m), True)
        a, b = next_v
        check("Plucker", norm_sq(v)*norm_sq(next_v)-(x*a+y*b)**2, (x*b-y*a)**2)
        check("strict residual", (x-a)**2+(y-b)**2 >= norm_sq(v)/4, True)
        v = next_v
    control("commuting the factors", flight(*rotate(*initial)), rotate(*flight(*initial)))
    control("missing winding", loss, Q(3, 4) + 4*Q(8, 9))
    print("Two-prime rotation: ordered loss, contraction, Plucker and gap through m=6")


def main():
    phi = [0] + [totient(n) for n in range(1, N + 1)]
    primes = primes_to(N)
    pascal(phi)
    coefficients(phi, primes)
    cells(primes)
    growth(phi)
    finite_operator()
    print("PASS exact finite checks and rejection controls")


if __name__ == "__main__":
    main()
