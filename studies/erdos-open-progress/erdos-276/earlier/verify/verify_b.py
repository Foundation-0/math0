#!/usr/bin/env python3
"""Oracle B for Erdos #276 (partial result).  Exact integers only; no floats; no assert.

Method B (independent of verify_a.py, no shared code): every sequence value is computed
in closed form in Z[phi] (pairs (s, t) meaning s + t*phi, phi^2 = phi + 1) by binary
powering; gcd is a hand-written Euclid; primes come from an odd-only sieve; primality of
cover moduli is proved by trial division up to isqrt; quadratic characters use the Jacobi
symbol; the even-index cover is proved by residue-class arithmetic using the single-zero-
class lemma (Lean: Erdos276.zero_class) instead of brute-force gcds.

Usage: python3 -I -B verify_b.py seed276.json cert276.json
"""
import json
from pathlib import Path
import sys

LINES = []


def record(tag, label, good):
    if tag == "C":
        LINES.append("CHECK " + label + (" PASS" if good else " FAIL"))
    else:
        LINES.append("NEG " + label + (" ACCEPTED" if good else " REJECTED"))


# ------------------------------------------------------------------ arithmetic
def egcd(u, v):
    u = -u if u < 0 else u
    v = -v if v < 0 else v
    while v:
        u, v = v, u % v
    return u


def isqrt_newton(n):
    if n < 2:
        return n
    x = n
    y = (x + 1) >> 1
    while y < x:
        x = y
        y = (x + n // x) >> 1
    return x


def zphi_mul(a, b, m):
    # (s1 + t1 phi)(s2 + t2 phi) = s1 s2 + t1 t2 + (s1 t2 + t1 s2 + t1 t2) phi
    s1, t1 = a
    s2, t2 = b
    s = s1 * s2 + t1 * t2
    t = s1 * t2 + t1 * s2 + t1 * t2
    if m:
        return (s % m, t % m)
    return (s, t)


def zphi_pow_phi(n, m):
    """phi^n for n >= 0 as (F_{n-1}, F_n), reduced mod m if m."""
    result = (1, 0)
    base = (0, 1)
    k = n
    while k > 0:
        if k & 1:
            result = zphi_mul(result, base, m)
        base = zphi_mul(base, base, m)
        k >>= 1
    return result


def term(theta, n, m):
    """phi-coefficient of theta*phi^n: the n-th term of the Lucas sequence attached to theta."""
    return zphi_mul(theta, zphi_pow_phi(n, m), m)[1]


def theta_of_seed(x0, x1):
    return (x1 - x0, x0)


def fib(n):
    return zphi_pow_phi(n, 0)[1]


def odd_sieve(limit):
    """Primes <= limit via an odd-only sieve (index i <-> 2i+1)."""
    if limit < 2:
        return []
    size = (limit - 1) // 2
    mark = bytearray([1]) * (size + 1)
    mark[0] = 0
    i = 1
    while (2 * i + 1) * (2 * i + 1) <= limit:
        if mark[i]:
            p = 2 * i + 1
            start = (p * p - 1) // 2
            mark[start::p] = bytearray(len(range(start, size + 1, p)))
        i += 1
    out = [2]
    for j in range(1, size + 1):
        if mark[j]:
            out.append(2 * j + 1)
    return out


SMALLP = []


def prime_by_trial(n):
    if n < 2:
        return False
    r = isqrt_newton(n)
    for p in SMALLP:
        if p > r:
            return True
        if n % p == 0:
            return False
    return r <= SMALLP[-1]


def jacobi(a, n):
    a %= n
    res = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


# ------------------------------------------------------------------ cover validation
def divisors_of(N):
    return [d for d in range(1, N + 1) if N % d == 0]


def rank_via_divisors(r, N):
    for d in divisors_of(N):
        if term((1, 0), d, r) % r == 0:
            return d
    return 0


def check_cover(q, cover, N):
    x0 = 1 + q * q
    x1 = q * q + 2 * q
    theta = theta_of_seed(x0, x1)
    mods = [e["prime"] for e in cover]
    if len(mods) != len(set(mods)):
        return False
    for e in cover:
        r = e["prime"]
        if not prime_by_trial(r):
            return False
        if r != 2 and r % 4 != 1:
            return False
    prodM = 1
    for r in mods:
        prodM *= r
    pw = zphi_pow_phi(N, prodM)  # (F_{N-1}, F_N) mod M
    if pw[1] % prodM != 0:
        return False
    if egcd((pw[0] + pw[1]) % prodM, prodM) != 1:
        return False
    J = N // 2
    covered = bytearray(J)
    for e in cover:
        r, w, c = e["prime"], e["w"], e["class_j"]
        z = rank_via_divisors(r, N)
        if z == 0:
            return False
        want = z if z % 2 else z // 2
        if w != want or c < 0 or c >= w:
            return False
        if term(theta, 2 * c, r) % r != 0:
            return False
        if term(theta, 2 * c + 1, r) % r == 0:
            return False
        # zero_class: r | x_n  <=>  n == 2c (mod z); restricted to n = 2j this is j == c (mod w)
        for j in range(c, J, w):
            covered[j] = 1
    if 0 in covered:
        return False
    if egcd(x0, x1) != 1:
        return False
    if not (q >= 2 and x0 > max(mods) and x1 > x0):
        return False
    return True


def identity_check(q, n_max, which):
    theta = theta_of_seed(1 + q * q, q * q + 2 * q)
    eta = (q - 1, 1)  # G_m = phi-coefficient of eta*phi^m, G_0 = 1, G_1 = q
    for n in range(n_max):
        g0 = term(eta, n, 0)
        g1 = term(eta, n + 1, 0)
        g2 = term(eta, n + 2, 0)
        if which == 0:
            rhs = g1 * (g0 + g2)
        elif which == 1:
            rhs = g1 * (g0 + g1)
        else:
            rhs = g0 * (g0 + g2)
        if term(theta, 2 * n + 1, 0) != rhs:
            return False
        if term(theta, 2 * n, 0) != g0 * g0 + g1 * g1:
            return False
    return True


def witness_check(q, W, plist, Z):
    v = term(theta_of_seed(1 + q * q, q * q + 2 * q), W, 0)
    for p in plist:
        if v % p == 0:
            return False
    fa, fb = 0, 1
    for _k in range(1, Z + 1):
        fa, fb = fb, fa + fb
        if egcd(fa, v % fa if fa else v) != 1:
            return False
    return True


# ------------------------------------------------------------------ structural lemmas
def anchor_scan(box, window):
    for s in range(-box, box + 1):
        for t in range(-box, box + 1):
            if egcd(s, t) != 1:
                continue
            eta = (s, t)  # G_{-1} = s, G_0 = t; negative indices via phi^{-1} = phi - 1
            vals = {}
            inv = (-1, 1)
            cur = eta
            for m in range(0, window + 3):
                vals[m] = cur[1]
                cur = zphi_mul(cur, (0, 1), 0)
            cur = zphi_mul(eta, inv, 0)
            for m in range(-1, -window - 3, -1):
                vals[m] = cur[1]
                cur = zphi_mul(cur, inv, 0)
            for m in range(-window, window + 1):
                gm, gn = vals[m], vals[m + 1]
                e = gm * (gn + gn - gm)
                o = gm * gm + gn * gn
                if e == 1 or e == -1 or o == 1:
                    if vals[m - 1] != 0 and gm != 0 and gn != 0:
                        return False
    return True


def legendre_scan(box, pbound, use_sign):
    plist = [p for p in odd_sieve(pbound) if p > 5]
    for g0 in range(1, box + 1):
        for g1 in range(-box, box + 1):
            if egcd(g0, g1) != 1:
                continue
            eta = (g1 - g0, g0)
            nrm = eta[0] * eta[0] + eta[0] * eta[1] - eta[1] * eta[1]
            sqrt5 = (-1, 2)  # 2 phi - 1
            eta5 = zphi_mul(eta, sqrt5, 0)
            for p in plist:
                if nrm % p == 0:
                    continue
                for m in range(0, 2 * p + 4):
                    sg = -1 if (use_sign and m % 2) else 1
                    if term(eta, m, p) == 0 and jacobi(sg * nrm, p) != 1:
                        return False
                    if term(eta5, m, p) == 0 and jacobi(-5 * sg * nrm, p) != 1:
                        return False
    return True


def consecutive_coprime(q, count):
    theta = theta_of_seed(1 + q * q, q * q + 2 * q)
    prev = term(theta, 1, 0)
    for n in range(1, count + 1):
        nxt = term(theta, 2 * n + 1, 0)
        if egcd(prev, nxt) != 1:
            return False
        prev = nxt
    return True


def fib_anchor_tail(start, mmax):
    """Via the period: phi^T == 1 (mod m) gives F_{kT+1} == 1 (mod m) for all k."""
    for m in range(2, mmax + 1):
        T = 0
        pw = (1, 0)
        while True:
            pw = zphi_mul(pw, (0, 1), m)
            T += 1
            if pw == (1 % m, 0):
                break
        k = (start + T - 1) // T + 1
        n = k * T + 1
        if n < start or egcd(m, term((1, 0), n, m)) != 1:
            return False
    return True


def covered_seq_has_witness(a0, a1, nr, pb):
    plist = odd_sieve(pb)
    theta = theta_of_seed(a0, a1)
    for n in range(nr):
        v = term(theta, n, 0)
        hit = False
        for p in plist:
            if v % p == 0:
                hit = True
                break
        if not hit:
            return True
    return False


def fib_covered_by(P, nr):
    for n in range(1, nr):
        v = fib(n)
        if not any(v % p == 0 for p in P):
            return False
    return True


def square_seed_IS(x0, x1):
    for g0 in range(-x0 - 1, x0 + 2):
        for g1 in range(-x0 - 1, x0 + 2):
            if g0 * g0 + g1 * g1 == x0 and 2 * g0 * g1 + g1 * g1 == x1:
                return True
    return False


# ------------------------------------------------------------------ driver
def run():
    seed = json.loads(Path(sys.argv[1]).read_text())
    cert = json.loads(Path(sys.argv[2]).read_text())
    q = int(seed["q"])
    N = int(seed["period_N"])
    cover = seed["cover"]
    biggest = max(e["prime"] for e in cover)
    SMALLP.extend(odd_sieve(isqrt_newton(biggest) + 1000))  # margin so a prime above the square root is present
    W = cert["witness_index"]
    W2 = cert["second_witness_index"]
    B = cert["prime_bound_B"]
    Z = cert["rank_bound_Z"]
    plistB = [p for p in SMALLP if p <= B] if SMALLP[-1] >= B else odd_sieve(B)

    record("C", "P01_seed_cover_structure", check_cover(q, cover, N))
    record("C", "P02_factor_identity", identity_check(q, cert["identity_check_range"], 0))
    record("C", "P03_factors_exceed_one", q >= 2)
    record("C", "P04_witness_free_of_primes_le_B_and_rank_le_Z", W % 2 == 1 and witness_check(q, W, plistB, Z))
    th = theta_of_seed(1 + q * q, q * q + 2 * q)
    record("C", "P05_second_witness_coprime_to_first",
           egcd(term(th, W, 0), term(th, W2, 0)) == 1 and witness_check(q, W2, plistB, Z))
    record("C", "P06_anchor_impossibility_square_seeds", anchor_scan(cert["anchor_box"], cert["anchor_index_window"]))
    record("C", "P07_legendre_parity_lemma", legendre_scan(cert["legendre_seed_box"], cert["legendre_prime_bound"], True))
    record("C", "P08_consecutive_factored_terms_coprime", consecutive_coprime(q, 1000))
    record("C", "P09_fibonacci_tail_anchor", fib_anchor_tail(cert["fib_tail_start"], cert["fib_tail_moduli_max"]))
    cc = cert["covered_sequence_control"]
    record("C", "P10_graham_type_control_is_covered",
           not covered_seq_has_witness(cc["a0"], cc["a1"], cc["n_range"], cc["prime_bound"]))

    def edit(prime, key, value):
        out = []
        for e in cover:
            f = {"prime": e["prime"], "w": e["w"], "class_j": e["class_j"]}
            if f["prime"] == prime:
                f[key] = value(f)
            out.append(f)
        return out

    k = 1
    for r in (2, 13, 241, 8641, 571385160581761):
        record("N", "N%02d_drop_prime_%d" % (k, r), check_cover(q, [e for e in cover if e["prime"] != r], N))
        k += 1
    for r in (5, 17, 2161, 35239681):
        record("N", "N%02d_shift_class_%d" % (k, r),
               check_cover(q, edit(r, "class_j", lambda f: (f["class_j"] + 1) % f["w"]), N))
        k += 1
    record("N", "N10_seed_q_plus_1", check_cover(q + 1, cover, N))
    record("N", "N11_seed_q_minus_1", check_cover(q - 1, cover, N))
    record("N", "N12_composite_modulus_25", check_cover(q, edit(5, "prime", lambda f: 25), N))
    record("N", "N13_insert_prime_3_mod4_3", check_cover(q, cover + [{"prime": 3, "w": 2, "class_j": 0}], N))
    record("N", "N14_insert_prime_3_mod4_7", check_cover(q, cover + [{"prime": 7, "w": 4, "class_j": 0}], N))
    record("N", "N15_wrong_period_2520", check_cover(q, cover, 2520))
    y0 = 2 * (1 + q * q)
    y1 = 2 * (q * q + 2 * q)
    record("N", "N16_seed_doubled_not_coprime", egcd(y0, y1) == 1)
    record("N", "N17_wrong_identity_variant1", identity_check(q, 50, 1))
    record("N", "N18_wrong_identity_variant2", identity_check(q, 50, 2))
    record("N", "N19_fake_witness_401", witness_check(q, 401, plistB, Z))
    record("N", "N20_fake_witness_even_404", witness_check(q, 404, plistB, Z))
    record("N", "N21_graham_type_has_witness_claim",
           covered_seq_has_witness(cc["a0"], cc["a1"], cc["n_range"], cc["prime_bound"]))
    record("N", "N22_fibonacci_cover_by_2_3_5_7_claim", fib_covered_by((2, 3, 5, 7), 200))
    record("N", "N23_legendre_lemma_without_sign", legendre_scan(cert["legendre_seed_box"], 200, False))
    record("N", "N24_lucas_numbers_square_seed_claim", square_seed_IS(2, 1))
    record("N", "N25_small_seed_q1_composite_claim", check_cover(1, cover, N))
    record("N", "N26_wrong_rank_for_13", check_cover(q, edit(13, "w", lambda f: 14), N))
    record("N", "N27_replace_29_by_31", check_cover(q, edit(29, "prime", lambda f: 31), N))
    record("N", "N28_unachievable_class_for_2", check_cover(q, edit(2, "class_j", lambda f: 1), N))
    c181 = [e["class_j"] for e in cover if e["prime"] == 181][0]
    c541 = [e["class_j"] for e in cover if e["prime"] == 541][0]
    swapped = []
    for e in cover:
        f = dict(e)
        if f["prime"] == 181:
            f["class_j"] = c541
        elif f["prime"] == 541:
            f["class_j"] = c181
        swapped.append(f)
    record("N", "N29_swap_classes_181_541", check_cover(q, swapped, N))
    record("N", "N30_insert_rank11_prime_89", check_cover(q, cover + [{"prime": 89, "w": 11, "class_j": 0}], N))

    npass = len([s for s in LINES if s.startswith("CHECK") and s.endswith(" PASS")])
    ntot = len([s for s in LINES if s.startswith("CHECK")])
    nrej = len([s for s in LINES if s.startswith("NEG") and s.endswith(" REJECTED")])
    nneg = len([s for s in LINES if s.startswith("NEG")])
    sys.stdout.write("\n".join(LINES) + "\n")
    sys.stdout.write("SUMMARY checks=%d/%d negative_controls_rejected=%d/%d\n" % (npass, ntot, nrej, nneg))
    return 0 if npass == ntot and nrej == nneg else 1


if __name__ == "__main__":
    sys.exit(run())
