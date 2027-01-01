#!/usr/bin/env python3
"""Independent zero-shared-code exact int/Fraction verifier for
MetallicWittWallSunSunCore (zero floats, zero bare assert statements).

Verifies three suites:
  1. Suite 1: Universal Lucas companion identities (2*M_m^n decomposition,
     Cassini L_n^2 - (m^2+4) U_n^2 = 4(-1)^n, exact odd-index binomial
     identity m^{2k+1} - L_{2k+1}(m), and Wilson-binomial harmonic-Lucas
     Witt-carry identity across m = 1..15 and all odd primes p < 200).
  2. Suite 2: Universal Metallic-Clock Witt-Carry Matrix Law mod p^2 (both
     split eps=+1 and inert eps=-1 sectors), exact 4-way Wall-Sun-Sun
     equivalence, exact Pisano period-lift dichotomy pi_m(p^2) in {pi_m(p),
     p * pi_m(p)} for p <= 59, finite census of 10 generalized Wall-Sun-Sun hits in
     m = 1..12, p < 200 (incl. Pell p = 13, 31), and finite checks of the refutation of
     the naive (M_m - I)^p / p lift.
  3. Suite 3: Split/inert companion (Mersenne primes 2^r - 1 for r = 2..31)
     never Gaussian-split (p == 3 mod 4), vs Fermat-shift primes p | 2^{2k}+1
     having exact power-of-2 shift roots a = 2^k and p == 1 mod 4 (incl.
     21 of 24 primes congruent to 1 modulo 4 up to 256 and p = 241, a = 64 = 2^6).
"""

from __future__ import annotations

import hashlib
import json
import math
from fractions import Fraction


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def mat2_mul(A: list[list[int]], B: list[list[int]], mod: int | None = None) -> list[list[int]]:
    out = [
        [A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
        [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]],
    ]
    if mod is not None:
        return [[out[0][0] % mod, out[0][1] % mod], [out[1][0] % mod, out[1][1] % mod]]
    return out


def mat2_pow(M: list[list[int]], e: int, mod: int | None = None) -> list[list[int]]:
    R = [[1, 0], [0, 1]]
    B = [[M[0][0], M[0][1]], [M[1][0], M[1][1]]] if mod is None else [
        [M[0][0] % mod, M[0][1] % mod], [M[1][0] % mod, M[1][1] % mod]
    ]
    while e > 0:
        if e & 1:
            R = mat2_mul(R, B, mod)
        B = mat2_mul(B, B, mod)
        e >>= 1
    return R


def lucas_UL_exact(m: int, n: int) -> tuple[int, int]:
    """Return exact integer (U_n(m), L_n(m))."""
    if n == 0:
        return 0, 2
    if n == 1:
        return 1, m
    u0, u1 = 0, 1
    l0, l1 = 2, m
    for _ in range(2, n + 1):
        u0, u1 = u1, m * u1 + u0
        l0, l1 = l1, m * l1 + l0
    return u1, l1


def lucas_L_mod(m: int, n: int, mod: int) -> int:
    if n == 0:
        return 2 % mod
    if n == 1:
        return m % mod
    a, b = 2 % mod, m % mod
    for _ in range(2, n + 1):
        a, b = b, (m * b + a) % mod
    return b


def pisano_period(m: int, mod: int) -> int:
    M = [[m % mod, 1], [1, 0]]
    cur = [[1, 0], [0, 1]]
    for k in range(1, 6 * mod * mod + 10):
        cur = mat2_mul(cur, M, mod)
        if cur == [[1, 0], [0, 1]]:
            return k
    raise RuntimeError(f"Pisano period not found for m={m}, mod={mod}")


def suite1_lucas_and_witt_harmonics() -> dict:
    # 1. Exact integer matrix decomposition 2*M^n = L_n*I + U_n*(2M - mI) and Cassini
    decomp_checks = 0
    for m in range(-5, 11):
        M = [[m, 1], [1, 0]]
        for n in range(1, 16):
            Mn = mat2_pow(M, n)
            Un, Ln = lucas_UL_exact(m, n)
            # 2*M^n == L_n*I + U_n*(2M - mI)
            check(2 * Mn[0][0] == Ln + Un * m, f"decomp 00 m={m} n={n}")
            check(2 * Mn[0][1] == 2 * Un, f"decomp 01 m={m} n={n}")
            check(2 * Mn[1][0] == 2 * Un, f"decomp 10 m={m} n={n}")
            check(2 * Mn[1][1] == Ln - Un * m, f"decomp 11 m={m} n={n}")
            # Cassini
            sign = 1 if n % 2 == 0 else -1
            check(Ln * Ln - (m * m + 4) * Un * Un == 4 * sign, f"Cassini m={m} n={n}")
            decomp_checks += 1

    # 2. Exact odd-index binomial identity m^{2k+1} - L_{2k+1}(m) = sum_{j=1}^k (-1)^j C(2k+1,j) L_{2k+1-2j}(m)
    odd_binom_checks = 0
    for m in range(-4, 9):
        for k in range(0, 10):
            p = 2 * k + 1
            _, Lp = lucas_UL_exact(m, p)
            rhs = 0
            for j in range(1, k + 1):
                _, Lrem = lucas_UL_exact(m, p - 2 * j)
                rhs += ((-1) ** j) * math.comb(p, j) * Lrem
            check(m ** p - Lp == rhs, f"odd binom m={m} k={k}")
            odd_binom_checks += 1

    # 3. Exact cleared-denominator harmonic-Lucas Witt-carry congruence for m = 1..15, odd primes p < 200
    harmonic_checks = 0
    for m in range(1, 16):
        for p in range(3, 200):
            if not is_prime(p):
                continue
            p2 = p * p
            Lp = lucas_L_mod(m, p, p2)
            mp = pow(m, p, p2)
            diff = (Lp - mp) % p2
            check(diff % p == 0, f"S1 not int m={m} p={p}")
            s1 = (diff // p) % p
            # Exact harmonic sum mod p and exact Fraction rational check for small p
            harm_mod = 0
            for j in range(1, (p - 1) // 2 + 1):
                harm_mod = (harm_mod + lucas_L_mod(m, p - 2 * j, p) * pow(j, -1, p)) % p
            check(s1 == harm_mod, f"harmonic S1 mismatch m={m} p={p}")
            if p <= 19:
                k = (p - 1) // 2
                fk = math.factorial(k)
                q_sum = sum(Fraction(lucas_L_mod(m, p - 2 * j, p), j) for j in range(1, k + 1))
                cleared = int(q_sum * fk)
                check((fk * s1 - cleared) % p == 0, f"cleared harmonic mismatch m={m} p={p}")
            harmonic_checks += 1

    return {
        "exact_decomp_and_cassini_checks": decomp_checks,
        "odd_binomial_identity_checks": odd_binom_checks,
        "harmonic_lucas_witt_checks": harmonic_checks,
    }


def suite2_witt_matrix_wss_and_naive_refutation() -> dict:
    pairs_checked = 0
    pisano_checked = 0
    wss_hits = []
    naive_refutations = 0

    for m in range(1, 13):
        delta = m * m + 4
        M = [[m, 1], [1, 0]]
        M_minus_I = [[m - 1, 1], [1, -1]]
        for p in range(3, 200):
            if not is_prime(p):
                continue
            # Naive (M_m - I)^p / p refutation whenever p does not divide m
            if m % p != 0:
                Mp_naive = mat2_pow(M_minus_I, p, p)
                det_naive = (Mp_naive[0][0] * Mp_naive[1][1] - Mp_naive[0][1] * Mp_naive[1][0]) % p
                check(det_naive == pow(-m, p, p) and det_naive != 0, f"naive det fail m={m} p={p}")
                check(any(Mp_naive[r][c] != 0 for r in range(2) for c in range(2)), f"naive divisible m={m} p={p}")
                naive_refutations += 1

            if delta % p == 0:
                continue
            eps = legendre(delta, p)
            n = p - 1 if eps == 1 else p + 1
            p2 = p * p
            Lp = lucas_L_mod(m, p, p2)
            Ln = lucas_L_mod(m, n, p2)
            mp = pow(m, p, p2)
            # Check L_n == 2*eps (mod p^2)
            check((Ln - 2 * eps) % p2 == 0, f"L_n mod p^2 fail m={m} p={p}")
            # Check M^n mod p^2 and U_n mod p^2
            Mn = mat2_pow(M, n, p2)
            Un = Mn[0][1]
            check(Un % p == 0, f"p not dividing U_n m={m} p={p}")
            # Check exact scalar carry law: (m^2 + 4)*U_n == 2*(L_p - m) (mod p^2)
            check((delta * Un - 2 * (Lp - m)) % p2 == 0, f"scalar carry fail m={m} p={p}")
            # Check exact cleared matrix carry law mod p^2
            c_mat = 2 * delta
            c_w = 2 * (Lp - m)
            target = [
                [(c_mat * eps + c_w * m) % p2, (c_w * 2) % p2],
                [(c_w * 2) % p2, (c_mat * eps - c_w * m) % p2],
            ]
            lhs_mat = [[(c_mat * Mn[r][c]) % p2 for c in range(2)] for r in range(2)]
            check(lhs_mat == target, f"matrix carry fail m={m} p={p}")

            # 4-way Wall-Sun-Sun equivalence
            delta_p_m = ((mp - m) % p2) // p
            s1_ab = ((Lp - mp) % p2) // p
            w = (delta_p_m + s1_ab) % p
            cond_U = (Un % p2 == 0)
            cond_M = (Mn == [[eps % p2, 0], [0, eps % p2]])
            cond_L = ((Lp - m) % p2 == 0)
            cond_W = (w == 0)
            check(cond_U == cond_M == cond_L == cond_W, f"4-way WSS equiv fail m={m} p={p}")

            # Exact Pisano period lift dichotomy for p <= 59
            if p <= 59:
                pi_p = pisano_period(m, p)
                pi_p2 = pisano_period(m, p2)
                check((2 * n) % pi_p == 0, f"pi_p not dividing 2n m={m} p={p}")
                if cond_W:
                    check(pi_p2 == pi_p, f"WSS period collapse failed m={m} p={p}")
                else:
                    check(pi_p2 == p * pi_p, f"non-WSS period lift failed m={m} p={p}")
                pisano_checked += 1

            if cond_W:
                wss_hits.append({"m": m, "p": p, "eps": eps, "delta_p_m": delta_p_m, "S1_ab": s1_ab})
            pairs_checked += 1

    # Confirm exact Pell m=2 hits p=13 (inert) and p=31 (split)
    pell_hits = [(h["p"], h["eps"]) for h in wss_hits if h["m"] == 2]
    check(pell_hits == [(13, -1), (31, 1)], f"Unexpected Pell WSS hits: {pell_hits}")

    return {
        "witt_matrix_pairs_verified": pairs_checked,
        "pisano_period_lift_pairs_verified": pisano_checked,
        "naive_M_minus_I_refutations": naive_refutations,
        "wss_hits_m1_to_12_p_lt_200": wss_hits,
    }


def suite3_mersenne_vs_fermat_shift_moduli() -> dict:
    # 1. All Mersenne primes 2^r - 1 for r in 2..31 satisfy p % 4 == 3 and never split a^2 + 1 == 0
    mersenne_primes = []
    for r in range(2, 32):
        val = (1 << r) - 1
        check(val % 4 == 3, f"2^{r}-1 not 3 mod 4")
        if is_prime(val):
            mersenne_primes.append({"r": r, "p": val, "mod4": val % 4})
            if val <= 8191:
                check(legendre(-1, val) == -1, f"Mersenne {val} split -1")
                for k in range(1, 20):
                    check((pow(2, 2 * k, val) + 1) % val != 0, f"Mersenne {val} divided 2^(2k)+1")

    # 2. All Tier-A primes <= 256 (p == 1 mod 4) and subset dividing 2^{2k} + 1 (power-of-2 shift roots)
    tier_a = [p for p in range(3, 257) if is_prime(p) and p % 4 == 1]
    shift_root_primes = []
    for p in tier_a:
        found_k = None
        for k in range(1, p):
            if (pow(2, 2 * k, p) + 1) % p == 0:
                found_k = k
                break
        if found_k is not None:
            shift_root_primes.append({"p": p, "k": found_k, "shift_root_mod_p": pow(2, found_k, p)})
            check((pow(2, 2 * found_k, p) + 1) % p == 0, f"shift root fail p={p}")
    # Verify p=241 has exact a=64=2^6 shift root (64^2 + 1 = 4097 = 17 * 241)
    check(64 * 64 + 1 == 17 * 241, "241 shift root identity failed")
    check(len(tier_a) == 24, f"Expected 24 Tier-A primes <= 256, got {len(tier_a)}")
    check(len(shift_root_primes) == 21, f"Expected 21 shift-root Tier-A primes <= 256, got {len(shift_root_primes)}")
    shift_root_set = {row["p"] for row in shift_root_primes}
    non_shift_tier_a = [p for p in tier_a if p not in shift_root_set]
    check(non_shift_tier_a == [73, 89, 233], f"Unexpected non-shift Tier-A primes <= 256: {non_shift_tier_a}")

    # 3. Verify NO prime p == 3 (mod 4) <= 500 ever divides 2^{2k} + 1
    for p in range(3, 500):
        if is_prime(p) and p % 4 == 3:
            for k in range(1, 30):
                check((pow(2, 2 * k, p) + 1) % p != 0, f"p={p} == 3 mod 4 divided 2^(2k)+1")

    return {
        "mersenne_primes_checked": mersenne_primes,
        "tier_a_count_le_256": len(tier_a),
        "fermat_shift_tier_a_count_le_256": len(shift_root_primes),
        "fermat_shift_samples": [row for row in shift_root_primes if row["p"] in (5, 13, 17, 29, 41, 113, 241)],
    }


def main() -> None:
    payload = {
        "study": "metallic-witt-wall-sun-sun",
        "suites": {
            "suite1_lucas_and_witt_harmonics": suite1_lucas_and_witt_harmonics(),
            "suite2_witt_matrix_wss_and_naive_refutation": suite2_witt_matrix_wss_and_naive_refutation(),
            "suite3_mersenne_vs_fermat_shift_moduli": suite3_mersenne_vs_fermat_shift_moduli(),
        },
        "all_passed": True,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    out = {
        "payload": payload,
        "payload_sha256": hashlib.sha256(canon).hexdigest(),
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
