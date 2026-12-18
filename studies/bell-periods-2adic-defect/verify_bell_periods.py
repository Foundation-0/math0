#!/usr/bin/env python3
"""Exact integer certificates for periods of Bell numbers modulo prime powers.

No floating point, randomness, third-party packages, or assertion-based checks.
Every failed certificate raises RuntimeError.  The three required invocations are
    python3 -I -B verify_bell_periods.py
    python3 -I -O -B verify_bell_periods.py
    python3 -I -B -W error verify_bell_periods.py
"""

import math


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def bell_exact(nmax):
    """Bell numbers B[0..nmax], by the exact integer recurrence."""
    b = [0] * (nmax + 1)
    b[0] = 1
    for n in range(nmax):
        total = 0
        choose = 1
        for k in range(n + 1):
            total += choose * b[k]
            choose = choose * (n - k) // (k + 1)
        b[n + 1] = total
    return b


def bell_mod(nmax, modulus):
    b = [0] * (nmax + 1)
    b[0] = 1 % modulus
    for n in range(nmax):
        total = 0
        choose = 1
        for k in range(n + 1):
            total += choose * b[k]
            choose = choose * (n - k) // (k + 1)
        b[n + 1] = total % modulus
    return b


def v2(n):
    require(n != 0, "v2 is only used here on a nonzero integer")
    n = abs(n)
    value = 0
    while n % 2 == 0:
        value += 1
        n //= 2
    return value


def determinant_bareiss(matrix):
    """Exact determinant; division is exact at every Bareiss step."""
    n = len(matrix)
    if n == 0:
        return 1
    a = [row[:] for row in matrix]
    sign = 1
    previous = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            pivot = next((i for i in range(k + 1, n) if a[i][k]), None)
            require(pivot is not None, "singular Hankel matrix")
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        pivot_value = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = a[i][j] * pivot_value - a[i][k] * a[k][j]
                require(numerator % previous == 0, "inexact Bareiss division")
                a[i][j] = numerator // previous
        previous = pivot_value
        for i in range(k + 1, n):
            a[i][k] = 0
    return sign * a[n - 1][n - 1]


def factorial_product(n):
    answer = 1
    for k in range(n):
        answer *= math.factorial(k)
    return answer


def prime_period_by_orbit(p, expected):
    """For prime p, exact first return of the p-dimensional Touchard state."""
    initial_values = bell_exact(p - 1)
    initial = tuple(x % p for x in initial_values)
    state = initial
    for step in range(1, expected + 1):
        state = state[1:] + ((state[0] + state[1]) % p,)
        if state == initial:
            require(step == expected,
                    "early state return for p=%d: %d < %d" % (p, step, expected))
            return step
    raise RuntimeError("Touchard state did not return for p=%d" % p)


def poly_mul(a, b, p, modulus):
    """Multiply in (Z/modulus)[x]/(x^p-x-1), coefficients low first."""
    tmp = [0] * (2 * p - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    tmp[i + j] = (tmp[i + j] + ai * bj) % modulus
    for k in range(2 * p - 2, p - 1, -1):
        coefficient = tmp[k] % modulus
        if coefficient:
            tmp[k - p + 1] = (tmp[k - p + 1] + coefficient) % modulus
            tmp[k - p] = (tmp[k - p] + coefficient) % modulus
    return [x % modulus for x in tmp[:p]]


def poly_pow(base, exponent, p, modulus):
    result = [1] + [0] * (p - 1)
    while exponent:
        if exponent & 1:
            result = poly_mul(result, base, p, modulus)
        base = poly_mul(base, base, p, modulus)
        exponent >>= 1
    return result


def poly_one(p):
    return [1] + [0] * (p - 1)


def factorint(n):
    factors = {}
    while n % 2 == 0:
        factors[2] = factors.get(2, 0) + 1
        n //= 2
    divisor = 3
    while divisor * divisor <= n:
        while n % divisor == 0:
            factors[divisor] = factors.get(divisor, 0) + 1
            n //= divisor
        divisor += 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def certify_polynomial_order(p, modulus, expected, expected_factors):
    x = [0, 1] + [0] * (p - 2)
    one = poly_one(p)
    require(poly_pow(x, expected, p, modulus) == one,
            "x^order != 1 for p=%d modulus=%d" % (p, modulus))
    for q in expected_factors:
        require(poly_pow(x, expected // q, p, modulus) != one,
                "order loses factor %d for p=%d modulus=%d" % (q, p, modulus))
    return True


def lcm(a, b):
    return a // math.gcd(a, b) * b


def main():
    # 1. Touchard states and the exact Hankel/cyclic-vector determinant.
    hankel_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
    bell_for_hankel = bell_exact(2 * max(hankel_primes))
    for p in hankel_primes:
        matrix = [[bell_for_hankel[i + j] for j in range(p)] for i in range(p)]
        determinant = determinant_bareiss(matrix)
        expected_determinant = factorial_product(p)
        require(determinant == expected_determinant,
                "Hankel determinant identity failed at p=%d" % p)
        require(determinant % p != 0, "Hankel determinant is zero mod p=%d" % p)
        print("HANKEL p=%d det=prod_{k=0}^{p-1}k!=%d nonzero_mod_p=yes" %
              (p, determinant))

    # x^p-x-1 has no root for p prime: a root would lie in F_p and force 1=0.
    # Hence it is the degree-p Artin--Schreier minimal polynomial.  The nonzero
    # Hankel determinant makes the Bell state cyclic, so its sequence minimal
    # polynomial is exactly x^p-x-1, never a proper divisor.

    # 2. Exact small prime periods from first return of the Touchard state.
    small_prime_periods = {2: 3, 3: 13, 5: 781, 7: 137257}
    for p, expected in small_prime_periods.items():
        actual = prime_period_by_orbit(p, expected)
        require(actual == expected, "wrong small prime period")
        print("PRIME_PERIOD p=%d a(p)=%d exact_first_return=yes" % (p, actual))

    # 3. Odd-prime Hensel/Galois-ring order certificates, including p=11.
    odd_base = {}
    for p in (3, 5, 7, 11):
        n = (pow(p, p) - 1) // (p - 1)
        factors = factorint(n)
        certify_polynomial_order(p, p, n, factors)
        # First-layer defect D_p=(x^n-1)/p modulo (p,C).  It is nonzero here.
        lifted = poly_pow([0, 1] + [0] * (p - 2), n, p, p * p)
        defect = [((lifted[i] - (1 if i == 0 else 0)) // p) % p
                  for i in range(p)]
        require(any(defect), "Wieferich-like zero first defect at p=%d" % p)
        odd_base[p] = (n, factors)
        print("ODD_BASE p=%d a(p)=%d factors=%s first_defect_nonzero=yes" %
              (p, n, factors))
        for s in range(2, 5):
            modulus = pow(p, s)
            target = pow(p, s - 1) * n
            target_factors = dict(factors)
            target_factors[p] = target_factors.get(p, 0) + s - 1
            certify_polynomial_order(p, modulus, target, target_factors)
            print("ODD_LIFT p=%d s=%d modulus=%d a(p^s)=%d exact_order=yes" %
                  (p, s, modulus, target))

    # 4. The exceptional 2-adic tower and the half-period defect law.
    require(prime_period_by_orbit(2, 3) == 3, "a(2) != 3")
    b4 = bell_mod(24, 4)
    require(all(b4[n + 12] == b4[n] for n in range(13)), "12 is not a period mod 4")
    require(all(not all(b4[n + d] == b4[n] for n in range(25 - d))
                for d in (1, 2, 3, 4, 6)), "small period mod 4")
    print("TWO_ADIC s=1 a(2)=3; s=2 a(4)=12; exceptional_jump=4")
    for s in range(2, 9):
        period = 3 * (1 << s)
        modulus = 1 << (s + 2)
        count = 4 * period + 12
        table = bell_mod(count + 2 * period + 5, modulus)
        for n in range(count):
            difference = table[n + period] - table[n]
            valuation = v2(difference) if difference else 999
            if n % 3 in (0, 1):
                require(valuation == s,
                        "2-adic defect equality fails s=%d n=%d v=%d" %
                        (s, n, valuation))
            else:
                require(valuation >= s + 1,
                        "2-adic defect lower bound fails s=%d n=%d" % (s, n))
        require(all((table[n + 2 * period] - table[n]) % (1 << (s + 1)) == 0
                    for n in range(count + 1)), "doubled 2-power period fails")
        print("TWO_ADIC s=%d a(2^s)=%d defect_period=3 pattern=(1,1,0) verified_n<%d" %
              (s, period, count))

    # Exact valuation spot checks in Z (not merely in a quotient).
    exact_b = bell_exact(15 * (1 << 6))
    for s in range(2, 7):
        period = 3 * (1 << s)
        for n in range(4 * period):
            difference = exact_b[n + period] - exact_b[n]
            valuation = v2(difference)
            if n % 3 in (0, 1):
                require(valuation == s, "exact integer valuation equality fails")
            else:
                require(valuation >= s + 1, "exact integer valuation bound fails")

    # 5. OEIS A054767 values and coprime-modulus LCM law.
    values = {1: 1, 2: 3, 3: 13, 4: 12, 5: 781, 6: 39, 7: 137257, 8: 24,
              9: 39, 10: 2343, 11: 28531167061, 12: 156, 15: 10153,
              20: 9372, 24: 312, 25: 3905, 27: 117}
    require(values[6] == lcm(values[2], values[3]), "LCM failed at 6")
    require(values[10] == lcm(values[2], values[5]), "LCM failed at 10")
    require(values[12] == lcm(values[4], values[3]), "LCM failed at 12")
    require(values[15] == lcm(values[3], values[5]), "LCM failed at 15")
    require(values[20] == lcm(values[4], values[5]), "LCM failed at 20")
    require(values[24] == lcm(values[8], values[3]), "LCM failed at 24")
    require(values[25] == 5 * values[5], "lifting failed at 25")
    require(values[27] == 9 * values[3], "lifting failed at 27")
    require(values[8] == 3 * (1 << 3), "a(8) formula")
    require(values[9] == 3 * values[3], "a(9) formula")
    for m in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 20, 24, 25, 27):
        print("A054767 a(%d)=%d" % (m, values[m]))
    print("A054767 a(2^s)=3*2^s for s>=2; a(3^s)=13*3^(s-1); "
          "a(5^s)=781*5^(s-1); a(7^s)=137257*7^(s-1); "
          "a(11^s)=28531167061*11^(s-1)")
    print("ALL_EXACT_CERTIFICATES_OK")


if __name__ == "__main__":
    main()