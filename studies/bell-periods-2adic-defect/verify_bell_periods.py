#!/usr/bin/env python3
"""Exact integer certificates for periods of Bell numbers modulo prime powers.

No floating point, randomness, third-party packages, or assertion-based checks.
Every failed certificate raises RuntimeError.  The three required invocations are
    python3 -I -B verify_bell_periods.py
    python3 -I -O -B verify_bell_periods.py
    python3 -I -B -W error verify_bell_periods.py
"""

import math
import struct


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


def bell_triangle_mod(nmax, modulus):
    """[B_0 .. B_nmax] mod modulus via the Bell (Aitken) triangle: O(nmax^2)."""
    out = []
    row = [1 % modulus]
    for _ in range(nmax + 1):
        out.append(row[0])
        new = [row[-1]]
        for x in row:
            new.append((new[-1] + x) % modulus)
        row = new
    return out


# Recurrence lemma (this is what turns finite checks into all-n statements).
# Let L be the linear functional on Z[x] with L(x^n) = B_n.  Since
# B_{n+1} = sum_j C(n,j) B_j, we have L(x g(x)) = L(g(x+1)) for every g, and by
# induction L((x)_k g(x)) = L(g(x+k)), where (x)_k = x(x-1)...(x-k+1).  For k = m,
# g(x+m) - g(x) has all coefficients divisible by m.  Hence for G_m = (x)_m - 1,
#     L(G_m * g) = 0 (mod m)  for every g in Z[x],
# i.e. B_n mod m obeys the monic order-m linear recurrence with characteristic
# polynomial G_m (constant term -1, a unit).  Consequently a statement about the
# sequence mod m that is itself a linear-recurrence statement needs to be checked
# on only finitely many consecutive indices to hold for ALL n >= 0.

def falling_factorial_minus_one(m):
    """Coefficients (low first, length m, monic leading term dropped) of
    (x)_m - 1 reduced mod m."""
    coeffs = [1]
    for k in range(m):
        new = [0] * (len(coeffs) + 1)
        for i, a in enumerate(coeffs):
            new[i + 1] = (new[i + 1] + a) % m
            new[i] = (new[i] - k * a) % m
        coeffs = new
    coeffs[0] = (coeffs[0] - 1) % m
    require(coeffs[m] == 1, "(x)_m is monic")
    return coeffs[:m]


def mulmod_g(a, b, g, m):
    """a*b in (Z/m)[x]/(x^m + sum g_i x^i); Kronecker-packed product, then reduce."""
    n = 2 * m - 1
    packed_a = int.from_bytes(struct.pack("<%dQ" % m, *a), "little")
    packed_b = int.from_bytes(struct.pack("<%dQ" % m, *b), "little")
    raw = (packed_a * packed_b).to_bytes(8 * n, "little")
    t = list(struct.unpack("<%dQ" % n, raw))
    for k in range(n - 1, m - 1, -1):
        c = t[k] % m
        if c:
            t[k - m:k] = [x - c * y for x, y in zip(t[k - m:k], g)]
    return [x % m for x in t[:m]]


def powmod_g(exponent, g, m):
    result = [1] + [0] * (m - 1)
    base = [0, 1] + [0] * (m - 2)
    while exponent:
        if exponent & 1:
            result = mulmod_g(result, base, g, m)
        base = mulmod_g(base, base, g, m)
        exponent >>= 1
    return result


def certify_bell_period(m, expected):
    """Prove that the minimal period of B_n mod m is exactly `expected`.

    x^e = r(x) mod G_m gives B_{n+e} = sum_i r_i B_{n+i} (mod m) for ALL n, so
    "e is a period" is equivalent to B_{n+e} = B_n for n = 0..m-1 (both sides obey
    the order-m recurrence).  The sequence is then purely periodic, its minimal
    period divides `expected`, and it equals `expected` iff expected/q is not a
    period for any prime q | expected; each of those is refuted by a witness n < m.
    """
    if m == 1:
        require(expected == 1, "everything is 0 mod 1")
        return True
    g = falling_factorial_minus_one(m)
    b = bell_triangle_mod(2 * m, m)

    def shifted(e):
        r = powmod_g(e, g, m)
        return [sum(r[i] * b[n + i] for i in range(m)) % m for n in range(m)]

    require(shifted(expected) == b[:m], "%d is not a period mod %d" % (expected, m))
    for q in factorint(expected):
        require(shifted(expected // q) != b[:m],
                "%d is a period mod %d, so a(%d) < %d" %
                (expected // q, m, m, expected))
    return True


def certify_two_adic_law_all_n(s):
    """The defect law at level s holds for every n >= 0 (not just a range).

    D_n = B_{n+P} - B_n (P = 3*2^s) mod M = 2^{s+1} obeys the order-M recurrence of
    the lemma, and T_n = 2^s*[n mod 3 != 2] obeys x^3 = 1.  So D - T is annihilated
    by the monic polynomial G_M * (x^3 - 1) of degree M + 3, and is zero for all n as
    soon as it vanishes for n < M + 3.  D_n = 2^s mod 2^{s+1} means v2 = s exactly
    and D_n = 0 mod 2^{s+1} means v2 >= s + 1.
    """
    period = 3 << s
    modulus = 1 << (s + 1)
    horizon = modulus + 3
    b = bell_triangle_mod(horizon + period, modulus)
    for n in range(horizon):
        difference = (b[n + period] - b[n]) % modulus
        target = (1 << s) if n % 3 in (0, 1) else 0
        require(difference == target,
                "2-adic defect law fails mod 2^%d at n=%d" % (s + 1, n))
    return horizon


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

    # x^p-x-1 is irreducible over F_p by the Artin--Schreier theorem (x^p-x-a is
    # irreducible over F_p for a != 0; absence of a root in F_p alone would not
    # suffice for degree p).  Proof sketch: if alpha is a root then alpha+i is a root
    # for each i in F_p, and alpha is not in F_p (alpha^p-alpha = 0 != 1), so the p
    # roots are alpha+i.  A monic factor of degree d has x^{d-1} coefficient
    # -(d*alpha + c) with c in F_p, which lies in F_p only when p | d, so d = p.
    # The nonzero Hankel determinant makes the Bell state cyclic, so its sequence
    # minimal polynomial is exactly x^p-x-1, never a proper divisor.

    # 2. Exact small prime periods from first return of the Touchard state.
    small_prime_periods = {2: 3, 3: 13, 5: 781, 7: 137257}
    for p, expected in small_prime_periods.items():
        actual = prime_period_by_orbit(p, expected)
        require(actual == expected, "wrong small prime period")
        print("PRIME_PERIOD p=%d a(p)=%d exact_first_return=yes" % (p, actual))

    # 3. Odd-prime Galois-ring order certificates, including p=11.  These certify
    # the multiplicative order of x in (Z/p^s)[x]/(x^p-x-1).  That ring is NOT the
    # one the Bell numbers mod p^s live in (they do not obey B_{n+p}=B_n+B_{n+1}
    # mod p^s for s >= 2), so these lines are ring orders, not Bell periods.  The
    # Bell periods themselves are certified from the Bell numbers in section 3b.
    odd_base = {}
    ring_orders = {}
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
            ring_orders[modulus] = target
            print("RING_ORDER p=%d s=%d modulus=%d ord_x_in_(Z/p^s)[x]/(x^p-x-1)=%d "
                  "exact_order=yes" % (p, s, modulus, target))

    # 3b. Bell periods computed from the Bell numbers themselves (recurrence lemma
    # above).  Each line proves "minimal period of B_n mod m is exactly a(m)" for
    # all n.  Cases beyond the degree-m polynomial arithmetic that is feasible here
    # (p^s with p^s > 2401, i.e. only 11^4) are not certified from Bell numbers.
    bell_periods = {1: 1, 2: 3, 3: 13, 4: 12, 5: 781, 6: 39, 7: 137257, 8: 24,
                    9: 39, 10: 2343, 11: 28531167061, 12: 156, 15: 10153,
                    16: 48, 20: 9372, 24: 312, 25: 3905, 27: 117, 32: 96,
                    49: 960799, 64: 192, 81: 351, 121: 313842837671,
                    125: 19525, 128: 384, 256: 768, 343: 6725593, 625: 97625,
                    1331: 3452271214381, 2401: 47079151}
    for m in sorted(bell_periods):
        certify_bell_period(m, bell_periods[m])
        print("BELL_PERIOD m=%d a(m)=%d exact_from_bell_numbers=yes" %
              (m, bell_periods[m]))
    for modulus, order in sorted(ring_orders.items()):
        if modulus in bell_periods:
            require(bell_periods[modulus] == order,
                    "ring order differs from Bell period at modulus %d" % modulus)
            print("RING_VS_BELL modulus=%d ring_order=bell_period=%d" %
                  (modulus, order))
        else:
            print("RING_VS_BELL modulus=%d ring_order=%d bell_period_not_computed" %
                  (modulus, order))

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

    # The same law for ALL n >= 0, for each s separately (not for all s).
    for s in range(2, 9):
        horizon = certify_two_adic_law_all_n(s)
        print("TWO_ADIC_ALL_N s=%d law_holds_for_every_n>=0 "
              "(recurrence lemma, checked n<%d)" % (s, horizon))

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

    # 5. OEIS A054767 values: every entry below was certified from the Bell numbers
    # in section 3b (none is merely derived from other entries).  The coprime LCM
    # law a(mn) = lcm(a(m), a(n)) is then a consistency check between certified
    # values.
    values = bell_periods
    for m, factors in ((6, (2, 3)), (10, (2, 5)), (12, (4, 3)), (15, (3, 5)),
                       (20, (4, 5)), (24, (8, 3))):
        require(values[m] == lcm(values[factors[0]], values[factors[1]]),
                "LCM failed at %d" % m)
    require(values[25] == 5 * values[5], "lifting failed at 25")
    require(values[27] == 9 * values[3], "lifting failed at 27")
    require(values[8] == 3 * (1 << 3), "a(8) formula")
    require(values[9] == 3 * values[3], "a(9) formula")
    for m in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 20, 24, 25, 27):
        print("A054767 a(%d)=%d" % (m, values[m]))
    print("A054767 certified from Bell numbers: a(2^s)=3*2^s for 2<=s<=8; "
          "a(3^s)=13*3^(s-1) for s<=4; a(5^s)=781*5^(s-1) for s<=4; "
          "a(7^s)=137257*7^(s-1) for s<=4; a(11^s)=28531167061*11^(s-1) for s<=3")
    print("ALL_EXACT_CERTIFICATES_OK")


if __name__ == "__main__":
    main()