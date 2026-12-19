#!/usr/bin/env python3
"""Oracle A for Erdos #276 (partial result).  Exact integers only; no floats; no assert.

Method A: forward integer recurrences, math.gcd, Eratosthenes bytearray sieve,
deterministic Miller-Rabin, Euler's criterion, brute-force gcd cover check plus a
Pisano-type period certificate.  Independent of verify_b.py (no shared code).

Usage: python3 -I -B verify_a.py seed276.json cert276.json
"""
import json
from pathlib import Path
import math
import sys

OUT = []


def emit(kind, name, ok):
    if kind == "CHECK":
        OUT.append("CHECK %s %s" % (name, "PASS" if ok else "FAIL"))
    else:
        OUT.append("NEG %s %s" % (name, "REJECTED" if not ok else "ACCEPTED"))


# ---------------------------------------------------------------- primitives
def is_prime_mr(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:  # deterministic for n < 3.3e24
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sieve(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[0] = 0
    flags[1] = 0
    i = 2
    while i * i <= limit:
        if flags[i]:
            flags[i * i::i] = bytearray(len(range(i * i, limit + 1, i)))
        i += 1
    return [i for i in range(limit + 1) if flags[i]]


def lucas_terms(a0, a1, count):
    seq = [a0, a1]
    while len(seq) < count:
        seq.append(seq[-1] + seq[-2])
    return seq


def fib_list(count):
    return lucas_terms(0, 1, count)


def rank_mod(r, N):
    a, b = 0, 1 % r
    for d in range(1, N + 1):
        a, b = b, (a + b) % r
        if a == 0:
            return d
    return 0


def euler_legendre(a, p):
    a %= p
    if a == 0:
        return 0
    t = pow(a, (p - 1) // 2, p)
    return 1 if t == 1 else -1


# ---------------------------------------------------------------- seed validation
def seed_terms(q, count):
    return lucas_terms(1 + q * q, 2 * q + q * q, count)


def validate_seed(q, cover, N):
    """Return True iff all structural cover claims hold for x0=1+q^2, x1=q^2+2q."""
    primes = [c["prime"] for c in cover]
    if len(set(primes)) != len(primes):
        return False
    for c in cover:
        r = c["prime"]
        if not is_prime_mr(r):
            return False
        if not (r == 2 or r % 4 == 1):
            return False
    M = 1
    for r in primes:
        M *= r
    # period certificate: F_N == 0 mod M and gcd(F_{N+1}, M) == 1
    a, b = 0, 1
    for _ in range(N):
        a, b = b, (a + b) % M
    if a % M != 0 or math.gcd(b, M) != 1:
        return False
    x = seed_terms(q, N + 2)
    # rank / class claims
    for c in cover:
        r, w, cj = c["prime"], c["w"], c["class_j"]
        z = rank_mod(r, N)
        if z == 0 or N % z != 0:
            return False
        if w != (z if z % 2 == 1 else z // 2):
            return False
        if not (0 <= cj < w):
            return False
        if x[2 * cj] % r != 0 or x[2 * cj + 1] % r == 0:
            return False
    # brute-force cover of every even index in one period
    for n in range(0, N, 2):
        if math.gcd(x[n], M) == 1:
            return False
    # coprime seed, sizes: x0 > max prime, x1 > x0 > 0 (so x is increasing)
    if math.gcd(x[0], x[1]) != 1:
        return False
    if not (x[0] > max(primes) and x[1] > x[0] and q >= 2):
        return False
    return True


def identity_holds(q, n_max, variant):
    x = seed_terms(q, 2 * n_max + 4)
    G = lucas_terms(1, q, n_max + 4)
    for n in range(n_max):
        if variant == "true":
            odd = G[n + 1] * (G[n] + G[n + 2])
        elif variant == "wrong1":
            odd = G[n + 1] * (G[n] + G[n + 1])
        else:
            odd = G[n] * (G[n] + G[n + 2])
        if x[2 * n + 1] != odd:
            return False
        if x[2 * n] != G[n] * G[n] + G[n + 1] * G[n + 1]:
            return False
    return True


def witness_ok(q, W, primes_upto_B, Z):
    x = seed_terms(q, W + 1)
    v = x[W]
    for p in primes_upto_B:
        if v % p == 0:
            return False
    F = fib_list(Z + 2)
    for k in range(1, Z + 1):
        if math.gcd(v, F[k]) != 1:
            return False
    return True


# ---------------------------------------------------------------- structural lemmas
def anchor_impossibility(box, window):
    """Two-sided square-seed sequences: a term +-1 forces a zero of G nearby."""
    for g0 in range(-box, box + 1):
        for g1 in range(-box, box + 1):
            if math.gcd(g0, g1) != 1:
                continue
            G = {0: g0, 1: g1}
            for m in range(2, window + 3):
                G[m] = G[m - 1] + G[m - 2]
            for m in range(-1, -window - 3, -1):
                G[m] = G[m + 2] - G[m + 1]
            for m in range(-window, window + 1):
                ev = G[m] * (2 * G[m + 1] - G[m])
                od = G[m] * G[m] + G[m + 1] * G[m + 1]
                if ev in (1, -1) or od == 1:
                    if not (G[m - 1] == 0 or G[m] == 0 or G[m + 1] == 0):
                        return False
    return True


def legendre_parity(box, pbound, signed):
    primes = [p for p in sieve(pbound) if p > 5]
    for g0 in range(1, box + 1):
        for g1 in range(-box, box + 1):
            if math.gcd(g0, g1) != 1:
                continue
            gm1 = g1 - g0
            normv = gm1 * gm1 + gm1 * g0 - g0 * g0
            for p in primes:
                if normv % p == 0:
                    continue
                G = [gm1, g0, g1]
                for _ in range(2 * p + 6):
                    G.append(G[-1] + G[-2])
                for m in range(0, 2 * p + 4):
                    gm = G[m + 1]
                    hm = G[m] + G[m + 2]
                    sgn = -1 if (m % 2 == 1 and signed) else 1
                    if gm % p == 0 and euler_legendre(sgn * normv, p) != 1:
                        return False
                    if hm % p == 0 and euler_legendre(-5 * sgn * normv, p) != 1:
                        return False
    return True


def consecutive_factored_coprime(q, count):
    x = seed_terms(q, 2 * count + 4)
    for n in range(count):
        if math.gcd(x[2 * n + 1], x[2 * n + 3]) != 1:
            return False
    return True


def fib_tail_anchor(start, mmax):
    """For every modulus m, some F_n with n >= start is coprime to m (anchor F_1 = 1)."""
    for m in range(2, mmax + 1):
        a, b = 0, 1
        for _ in range(start):
            a, b = b, (a + b) % m
        found = False
        for _ in range(6 * m + 6):
            if math.gcd(m, a) == 1:
                found = True
                break
            a, b = b, (a + b) % m
        if not found:
            return False
    return True


def covered_control(a0, a1, n_range, pb, want_witness):
    primes = sieve(pb)
    x = lucas_terms(a0, a1, n_range)
    for n in range(n_range):
        if all(x[n] % p != 0 for p in primes):
            return want_witness
    return not want_witness


def fib_cover_claim(P, n_range):
    F = fib_list(n_range)
    for n in range(1, n_range):
        if all(F[n] % p != 0 for p in P):
            return False
    return True


def is_square_seed_IS(x0, x1):
    lim = math.isqrt(abs(x0)) + 1
    for g0 in range(-lim, lim + 1):
        rest = x0 - g0 * g0
        if rest < 0:
            continue
        g1 = math.isqrt(rest)
        for s in (g1, -g1):
            if s * s == rest and 2 * g0 * s + s * s == x1:
                return True
    return False


# ---------------------------------------------------------------- main
def main():
    seed = json.loads(Path(sys.argv[1]).read_text())
    cert = json.loads(Path(sys.argv[2]).read_text())
    q = int(seed["q"])
    N = seed["period_N"]
    cover = seed["cover"]
    W = cert["witness_index"]
    W2 = cert["second_witness_index"]
    B = cert["prime_bound_B"]
    Z = cert["rank_bound_Z"]

    emit("CHECK", "P01_seed_cover_structure", validate_seed(q, cover, N))
    emit("CHECK", "P02_factor_identity", identity_holds(q, cert["identity_check_range"], "true"))
    emit("CHECK", "P03_factors_exceed_one", q >= 2)
    primesB = sieve(B)
    emit("CHECK", "P04_witness_free_of_primes_le_B_and_rank_le_Z", witness_ok(q, W, primesB, Z) and W % 2 == 1)
    x = seed_terms(q, W2 + 1)
    emit("CHECK", "P05_second_witness_coprime_to_first", math.gcd(x[W], x[W2]) == 1 and witness_ok(q, W2, primesB, Z))
    emit("CHECK", "P06_anchor_impossibility_square_seeds", anchor_impossibility(cert["anchor_box"], cert["anchor_index_window"]))
    emit("CHECK", "P07_legendre_parity_lemma", legendre_parity(cert["legendre_seed_box"], cert["legendre_prime_bound"], True))
    emit("CHECK", "P08_consecutive_factored_terms_coprime", consecutive_factored_coprime(q, 1000))
    emit("CHECK", "P09_fibonacci_tail_anchor", fib_tail_anchor(cert["fib_tail_start"], cert["fib_tail_moduli_max"]))
    cc = cert["covered_sequence_control"]
    emit("CHECK", "P10_graham_type_control_is_covered", covered_control(cc["a0"], cc["a1"], cc["n_range"], cc["prime_bound"], False))

    # ------------------------------------------------ negative controls (each must be REJECTED)
    for i, r in enumerate([2, 13, 241, 8641, 571385160581761]):
        c2 = [dict(c) for c in cover if c["prime"] != r]
        emit("NEG", "N%02d_drop_prime_%d" % (i + 1, r), validate_seed(q, c2, N))
    for i, r in enumerate([5, 17, 2161, 35239681]):
        c2 = [dict(c) for c in cover]
        for c in c2:
            if c["prime"] == r:
                c["class_j"] = (c["class_j"] + 1) % c["w"]
        emit("NEG", "N%02d_shift_class_%d" % (i + 6, r), validate_seed(q, c2, N))
    emit("NEG", "N10_seed_q_plus_1", validate_seed(q + 1, cover, N))
    emit("NEG", "N11_seed_q_minus_1", validate_seed(q - 1, cover, N))
    c2 = [dict(c) for c in cover]
    for c in c2:
        if c["prime"] == 5:
            c["prime"] = 25
    emit("NEG", "N12_composite_modulus_25", validate_seed(q, c2, N))
    emit("NEG", "N13_insert_prime_3_mod4_3", validate_seed(q, cover + [{"prime": 3, "w": 2, "class_j": 0}], N))
    emit("NEG", "N14_insert_prime_3_mod4_7", validate_seed(q, cover + [{"prime": 7, "w": 4, "class_j": 0}], N))
    emit("NEG", "N15_wrong_period_2520", validate_seed(q, cover, 2520))
    x01 = seed_terms(q, 2)
    emit("NEG", "N16_seed_doubled_not_coprime", math.gcd(2 * x01[0], 2 * x01[1]) == 1)
    emit("NEG", "N17_wrong_identity_variant1", identity_holds(q, 50, "wrong1"))
    emit("NEG", "N18_wrong_identity_variant2", identity_holds(q, 50, "wrong2"))
    emit("NEG", "N19_fake_witness_401", witness_ok(q, 401, primesB, Z))
    emit("NEG", "N20_fake_witness_even_404", witness_ok(q, 404, primesB, Z))
    emit("NEG", "N21_graham_type_has_witness_claim", covered_control(cc["a0"], cc["a1"], cc["n_range"], cc["prime_bound"], True))
    emit("NEG", "N22_fibonacci_cover_by_2_3_5_7_claim", fib_cover_claim([2, 3, 5, 7], 200))
    emit("NEG", "N23_legendre_lemma_without_sign", legendre_parity(cert["legendre_seed_box"], 200, False))
    emit("NEG", "N24_lucas_numbers_square_seed_claim", is_square_seed_IS(2, 1))
    emit("NEG", "N25_small_seed_q1_composite_claim", validate_seed(1, cover, N))
    c2 = [dict(c) for c in cover]
    for c in c2:
        if c["prime"] == 13:
            c["w"] = 14
    emit("NEG", "N26_wrong_rank_for_13", validate_seed(q, c2, N))
    c2 = [dict(c) for c in cover]
    for c in c2:
        if c["prime"] == 29:
            c["prime"] = 31
    emit("NEG", "N27_replace_29_by_31", validate_seed(q, c2, N))
    c2 = [dict(c) for c in cover]
    for c in c2:
        if c["prime"] == 2:
            c["class_j"] = 1
    emit("NEG", "N28_unachievable_class_for_2", validate_seed(q, c2, N))
    c2 = [dict(c) for c in cover]
    cl = {c["prime"]: c["class_j"] for c in c2}
    for c in c2:
        if c["prime"] == 181:
            c["class_j"] = cl[541]
        if c["prime"] == 541:
            c["class_j"] = cl[181]
    emit("NEG", "N29_swap_classes_181_541", validate_seed(q, c2, N))
    emit("NEG", "N30_insert_rank11_prime_89", validate_seed(q, cover + [{"prime": 89, "w": 11, "class_j": 0}], N))

    checks = [l for l in OUT if l.startswith("CHECK")]
    negs = [l for l in OUT if l.startswith("NEG")]
    cp = sum(1 for l in checks if l.endswith("PASS"))
    nr = sum(1 for l in negs if l.endswith("REJECTED"))
    for l in OUT:
        print(l)
    print("SUMMARY checks=%d/%d negative_controls_rejected=%d/%d" % (cp, len(checks), nr, len(negs)))
    return 0 if (cp == len(checks) and nr == len(negs)) else 1


if __name__ == "__main__":
    sys.exit(main())
