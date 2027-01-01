#!/usr/bin/env python3
"""R4 companion for exponent-aligned exact RNS and quaternion channel splitting.

Every failed check raises AssertionError. Stdlib only.
Stdout is deterministic across python3 -I -B, -I -O -B, and -I -B -W error.
"""

from __future__ import annotations


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def tdiv(a: int, b: int) -> int:
    check(b != 0, "tdiv by zero")
    q = abs(a) // abs(b)
    if (a < 0) != (b < 0):
        q = -q
    return q


def tmod(a: int, b: int) -> int:
    return a - b * tdiv(a, b)


def egcd(a: int, b: int) -> tuple[int, int, int]:
    if b == 0:
        return a, 1, 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def crt_pair(r1: int, m1: int, r2: int, m2: int) -> tuple[int, int]:
    g, s, _t = egcd(m1, m2)
    check(g == 1, f"moduli {m1} and {m2} are not coprime")
    k = ((r2 - r1) % m2) * (s % m2) % m2
    return r1 + m1 * k, m1 * m2


def crt_centered(residues: list[tuple[int, int]]) -> tuple[int, int]:
    r, m = 0, 1
    for ri, mi in residues:
        check(mi > 0, "modulus must be positive")
        r, m = crt_pair(r, m, ri % mi, mi)
    r %= m
    # Lean bmod range: -(P / 2) <= a < (P + 1) / 2.
    if r >= (m + 1) // 2:
        r -= m
    return r, m


def odd_primes_le(limit: int) -> list[int]:
    primes: list[int] = []
    for n in range(3, limit + 1, 2):
        root = int(n**0.5)
        if all(n % d != 0 for d in range(3, root + 1, 2)):
            primes.append(n)
    return primes


def find_neg_one_root(p: int) -> int | None:
    for t in range(1, p):
        if (t * t + 1) % p == 0:
            return t
    return None


def find_hamilton_root(p: int) -> tuple[int, int]:
    for x in range(p):
        for y in range(p):
            if (x * x + y * y + 1) % p == 0:
                return x, y
    raise AssertionError(f"no Hamilton root mod {p}")


def quat_add(q: tuple[int, int, int, int], r: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (q[0] + r[0], q[1] + r[1], q[2] + r[2], q[3] + r[3])


def quat_mul(q: tuple[int, int, int, int], r: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    a, b, c, d = q
    e, f, g, h = r
    return (
        a * e - b * f - c * g - d * h,
        a * f + b * e + c * h - d * g,
        a * g - b * h + c * e + d * f,
        a * h + b * g - c * f + d * e,
    )


def quat_to_mat(x: int, y: int, q: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    a, b, c, d = q
    return (
        a + b * x + d * y,
        b * y - c - d * x,
        b * y + c - d * x,
        a - b * x - d * y,
    )


def mat_add(m: tuple[int, int, int, int], n: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (m[0] + n[0], m[1] + n[1], m[2] + n[2], m[3] + n[3])


def mat_mul(m: tuple[int, int, int, int], n: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    a, b, c, d = m
    e, f, g, h = n
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def cong(m: tuple[int, int, int, int], n: tuple[int, int, int, int], p: int) -> bool:
    return all((m[i] - n[i]) % p == 0 for i in range(4))


def check_gauss(p: int, t: int) -> None:
    check((t * t + 1) % p == 0, f"t^2 + 1 not 0 mod {p}")
    check(p % 2 == 1, f"{p} is even")
    inv2 = (p + 1) // 2
    check((inv2 * 2) % p == 1, f"2 has no inverse mod {p}")
    pairs = ((0, 0), (1, 0), (0, 1), (p - 1, 3), (5, 8), (12, 40), (-3, 9), (100, -7))
    for u, v in pairs:
        a = (u + v) * inv2
        b = (u - v) * inv2 * (-t)
        check((a + b * t) % p == u % p, f"gauss left plus failed mod {p}")
        check((a - b * t) % p == v % p, f"gauss left minus failed mod {p}")
    for a, b in pairs:
        u = a + b * t
        v = a - b * t
        ap = (u + v) * inv2
        bp = (u - v) * inv2 * (-t)
        check(ap % p == a % p, f"gauss right re failed mod {p}")
        check(bp % p == b % p, f"gauss right im failed mod {p}")
    samples = ((1, 2, 3, 4), (-1, 5, 0, 2), (8, -3, 6, 1), (0, 1, 0, 0))
    for a, b, c, d in samples:
        re = a * c - b * d
        im = a * d + b * c
        check((a + b * t) * (c + d * t) % p == (re + im * t) % p, f"gauss plus mul mod {p}")
        check((a - b * t) * (c - d * t) % p == (re - im * t) % p, f"gauss minus mul mod {p}")
        norm = a * a + b * b
        check((a + b * t) * (a - b * t) % p == norm % p, f"gauss norm split mod {p}")


def check_quaternion(p: int, x: int, y: int) -> None:
    check((x * x + y * y + 1) % p == 0, f"Hamilton relation fails mod {p}")
    samples = (
        (1, 0, 0, 0),
        (0, 1, 0, 0),
        (0, 0, 1, 0),
        (0, 0, 0, 1),
        (1, 2, 3, 4),
        (5, -1, 2, -3),
        (-2, 4, 1, -6),
        (3, 3, -5, 1),
        (p - 1, 2, -4, 6),
    )
    for q in samples:
        for r in samples[:6]:
            left = quat_to_mat(x, y, quat_add(q, r))
            right = mat_add(quat_to_mat(x, y, q), quat_to_mat(x, y, r))
            check(left == right, f"quaternion add not preserved mod {p}")
            got = mat_mul(quat_to_mat(x, y, q), quat_to_mat(x, y, r))
            exp = quat_to_mat(x, y, quat_mul(q, r))
            check(cong(got, exp, p), f"quaternion mul not preserved mod {p}")
    i_basis = (0, 1, 0, 0)
    j_basis = (0, 0, 1, 0)
    k_basis = (0, 0, 0, 1)
    neg_k = (0, 0, 0, -1)
    check(quat_mul(i_basis, j_basis) == k_basis, "ij != k")
    check(quat_mul(j_basis, i_basis) == neg_k, "ji != -k")
    image_ij = quat_to_mat(x, y, quat_mul(i_basis, j_basis))
    image_ji = quat_to_mat(x, y, quat_mul(j_basis, i_basis))
    check(not cong(image_ij, image_ji, p), f"ij and ji images commute mod {p}")


def shift_cap(mant: int, exp: int, emin: int, anchor: int) -> int:
    del mant
    if anchor <= exp:
        return 0
    return (pow(2, anchor - exp) - 1) * pow(2, exp - emin)


def split_terms(
    terms: list[tuple[int, int]], emin: int, anchor: int
) -> tuple[int, int, int, int]:
    quantum = pow(2, anchor - emin)
    exact = 0
    aligned = 0
    tail = 0
    sharp = 0
    for mant, exp in terms:
        check(emin <= exp, "exponent below the common scale")
        value = mant * pow(2, exp - emin)
        q = tdiv(value, quantum)
        r = tmod(value, quantum)
        check(q * quantum + r == value, "truncating split failed")
        check(abs(r) <= quantum - 1, "tail escaped the quantum")
        check(abs(r) <= shift_cap(mant, exp, emin, anchor), "sharp tail bound failed")
        exact += value
        aligned += q
        tail += r
        sharp += shift_cap(mant, exp, emin, anchor)
    check(exact == aligned * quantum + tail, "aligned decomposition failed")
    check(abs(tail) <= len(terms) * (quantum - 1), "count tail bound failed")
    check(abs(tail) <= sharp, "sharp tail sum bound failed")
    return exact, aligned, tail, quantum


def sign_of(n: int) -> int:
    if n > 0:
        return 1
    if n < 0:
        return -1
    return 0


def check_alignment() -> tuple[int, int]:
    # binary64 swallows a 1500-bit gap. The aligned window does not.
    big = float(1 << 500)
    small = 1.0 / float(1 << 1000)
    check(big + small == big, "binary64 failed to swallow 2^-1000 beside 2^500")
    check(big - small == big, "binary64 failed to swallow a negative 2^-1000")
    span = 500 - (-1000)
    check(span > 131, "exponent span is not past a 131-bit modulus product")
    common = (1 << (500 - (-1000))) + 1
    check(2 * common > (1 << 132), "naive 131-bit capacity would still hold")

    emin = -1000
    anchor = 440
    window = 60
    positive = [(1, 500), (1, -1000), (-3, 480), (5, 200)]
    negative = [(-1, 500), (1, -1000), (3, 480), (5, 200)]
    for terms in (positive, negative):
        for mant, exp in terms:
            check(emin <= exp <= anchor + window, "term leaves the window")
        exact, aligned, tail, quantum = split_terms(terms, emin, anchor)
        check(abs(aligned) > len(terms), "aligned sum does not dominate the count")
        check(sign_of(exact) == sign_of(aligned), "certified sign was not preserved")
        check(sign_of(exact) == sign_of(aligned * quantum + tail), "rebuild mismatch")
        moduli = [10007, 10009, 10037, 10039, 10061]
        product = 1
        for m in moduli:
            product *= m
        cap = 2 * len(terms) * 5 * pow(2, window)
        check(cap < product, "RNS product does not cover the aligned capacity")
        check(2 * abs(aligned) < product, "aligned sum is not strictly centered")
        residues = [(aligned % m, m) for m in moduli]
        recovered, modulus = crt_centered(residues)
        check(modulus == product, "CRT modulus drifted")
        check(recovered == aligned, "CRT missed the aligned sum")
    # Concrete Lean witness: (3, 4) and (1, 1) at emin 0, anchor 3.
    exact, aligned, tail, quantum = split_terms([(3, 4), (1, 1)], 0, 3)
    check(exact == 50 and aligned == 6 and tail == 2 and quantum == 8, "dyadic witness drifted")
    check(sign_of(exact) == sign_of(aligned) == 1, "dyadic witness sign drifted")
    return exact, aligned


def check_dot() -> int:
    pairs = [(10**6, -(10**6)), (-3, 10**9), (1 << 20, -(1 << 10)), (7, -11), (-50, 80)]
    dot = 0
    max_a = 0
    max_b = 0
    for a, b in pairs:
        dot += a * b
        max_a = max(max_a, abs(a))
        max_b = max(max_b, abs(b))
    bound = len(pairs) * max_a * max_b
    check(abs(dot) <= bound, "dot magnitude escaped n*A*B")
    moduli = [99991, 99989, 99971, 99961, 99929]
    product = 1
    for m in moduli:
        product *= m
    check(2 * bound < product, "dot capacity does not fit the modulus product")
    check(2 * abs(dot) < product, "dot is not strictly centered")
    residues = [(dot % m, m) for m in moduli]
    # Channel accumulation matches the full product residue.
    acc = 0
    for a, b in pairs:
        acc = (acc + (a % product) * (b % product)) % product
    check(acc == dot % product, "channel dot drifted from the integer dot")
    recovered, modulus = crt_centered(residues)
    check(modulus == product and recovered == dot, "CRT missed the integer dot")
    # Boundary witness from the Lean module: P = 105, S = -52, 2*|S| = 104.
    boundary, bp = crt_centered([(-52 % 3, 3), (-52 % 5, 5), (-52 % 7, 7)])
    check(bp == 105 and boundary == -52, "centered CRT missed -52 mod 105")
    check(2 * 52 < 105, "boundary capacity is not strict")
    return dot


def check_channels() -> tuple[int, int]:
    primes = odd_primes_le(251)
    check(primes[0] == 3 and primes[-1] == 251, "odd-prime sieve drifted")
    check(2 not in primes and all(p % 2 == 1 for p in primes), "even prime slipped in")
    gauss_count = 0
    for p in primes:
        x, y = find_hamilton_root(p)
        check_quaternion(p, x, y)
        if p % 4 == 1:
            t = find_neg_one_root(p)
            check(t is not None, f"-1 is not a square mod {p}")
            check_gauss(p, t if t is not None else 0)
            gauss_count += 1
        else:
            check(find_neg_one_root(p) is None, f"-1 became a square mod {p}")
    return len(primes), gauss_count


def main() -> None:
    witness_exact, witness_aligned = check_alignment()
    dot = check_dot()
    nprimes, ngauss = check_channels()
    # Fixed lines. Mode flags must not appear: -O would change them.
    print("aligned_rns_verify")
    print(f"odd_primes={nprimes}")
    print(f"gauss_primes={ngauss}")
    print("spread=-1000:500")
    print("float64_swallows=1")
    print(f"dyadic_witness={witness_exact}:{witness_aligned}")
    print(f"dot={dot}")
    print("crt_boundary=-52")
    print("PASS")


if __name__ == "__main__":
    main()
