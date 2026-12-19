#!/usr/bin/env python3
"""Exact verifier for the affine prime triple (6t+1, 8t+1, 12t+1) behind the
polycube excess-16 obstruction.

Everything theorem-grade is computed in unbounded integers and fractions.Fraction.
The Bateman-Horn / Hardy-Littlewood prediction integral is bounded rigorously with
fixed-point integer Darboux sums (directed rounding, certified atanh tail); there
are no floating-point operations anywhere in this file. Decimal strings are produced
by exact integer long division.

The arithmetic dichotomy verified here is the kernel-checked `parameter_iff` of the
source manuscript: for n >= 12 the five box-construction parameters exist iff n is
NOT exceptional, where exceptional means (n+3)/2, (n+5)/4, (n+4)/3 are all prime.
The geometric bridge (that these parameters exactly realize the excess-16 hull-volume
spectrum) is a manuscript result and is NOT re-proved here; the infinitude of the
prime triple is a CONDITIONAL Dickson / Bateman-Horn prediction, never a theorem.

Zero bare asserts: every check goes through check(); failures are counted and the
process exits nonzero if any fail. Writes a deterministic sorted-key JSON certificate.
"""
import hashlib
import json
import os
import sys
from fractions import Fraction
from math import isqrt

sys.set_int_max_str_digits(200000)

CERT_NAME = "POLYCUBE_PRIME_TRIPLES_CERT"

FAILURES = []
CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        FAILURES.append(msg)
    return cond


def frac_dec(x, places=6, mode="nearest"):
    """Exact decimal string of a Fraction by integer long division (no floats).

    mode "down" floors and "up" ceils (use these for the ends of an enclosure);
    mode "nearest" rounds half up and is not an enclosure.
    """
    if mode not in ("nearest", "down", "up"):
        raise ValueError("frac_dec mode must be nearest, down or up")
    neg = x < 0
    if neg and mode != "nearest":
        mode = "up" if mode == "down" else "down"
    x = abs(x)
    scale = 10 ** places
    q, r = divmod(x.numerator * scale, x.denominator)
    if mode == "up":
        if r:
            q += 1
    elif mode == "nearest":
        if 2 * r >= x.denominator:
            q += 1
    s = str(q).rjust(places + 1, "0")
    out = s[:-places] + "." + s[-places:]
    return ("-" if neg else "") + out


# ---------------------------------------------------------------------------
# integer polynomial helpers (coefficients low -> high), exact
# ---------------------------------------------------------------------------
def pmul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
            for i in range(n)]


def peval(a, t):
    r = 0
    for c in reversed(a):
        r = r * t + c
    return r


def pmod(a, m):
    return [c % m for c in a]


# ---------------------------------------------------------------------------
# Section 1 — exact algebraic identities
# ---------------------------------------------------------------------------
def section_algebra():
    res = {}
    f6, f8, f12 = [1, 6], [1, 8], [1, 12]
    prod = pmul(pmul(f6, f8), f12)
    check(prod == [1, 26, 216, 576], "algebra: (6t+1)(8t+1)(12t+1) expansion")
    res["product_coeffs_low_to_high"] = prod
    # n - 1 = 2t(288t^2 + 108t + 13)
    nm1 = padd(prod, [-1])
    check(nm1 == [0, 26, 216, 576], "algebra: n-1 coeffs")
    factor = pmul([0, 2], [13, 108, 288])
    check(factor == nm1, "algebra: n-1 = 2t(288t^2+108t+13)")
    res["n_minus_1_factorization"] = "2*t*(288*t^2+108*t+13)"
    # n = 24t - 1  <=>  (n+3)/2 = 12t+1, (n+5)/4 = 6t+1, (n+4)/3 = 8t+1
    n = [-1, 24]
    check(pmul([2], f12) == padd(n, [3]), "algebra: n+3 = 2(12t+1)")
    check(pmul([4], f6) == padd(n, [5]), "algebra: n+5 = 4(6t+1)")
    check(pmul([3], f8) == padd(n, [4]), "algebra: n+4 = 3(8t+1)")
    res["progression"] = "n = 24t-1; (n+3)/2=12t+1, (n+5)/4=6t+1, (n+4)/3=8t+1"
    # excess-16 identity at n = 119, hull volume 365/3
    vol = Fraction(365, 3)
    m = 6 * (vol - 119)
    check(m == 16, "algebra: 6*(365/3 - 119) = 16")
    check(vol == 119 + Fraction(8, 3), "algebra: hull volume identity")
    check(119 == 24 * 5 - 1, "algebra: 119 = 24*5-1")
    res["excess16"] = {"n": 119, "hull_volume": "365/3", "m": 16, "t": 5}
    # distinct factors for t >= 1
    check(all(peval(f6, t) < peval(f8, t) < peval(f12, t) for t in range(1, 50)),
          "algebra: 6t+1 < 8t+1 < 12t+1 for t>=1")
    res["factors_distinct_for_t_ge_1"] = True
    return res


# ---------------------------------------------------------------------------
# Section 2 — parameter_iff exhaustive sweep (literal Lean predicates)
# ---------------------------------------------------------------------------
def spf_sieve(m):
    spf = list(range(m + 1))
    for i in range(2, isqrt(m) + 1):
        if spf[i] == i:
            for j in range(i * i, m + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def section_parameter_iff(N=1000000):
    M = (N + 5) // 2 + 1
    spf = spf_sieve(M)

    def divisors(P):
        ds = [1]
        while P > 1:
            q, e = spf[P], 0
            while P % q == 0:
                P //= q
                e += 1
            ds = [d * q ** k for d in ds for k in range(e + 1)]
        return ds

    def factorable(P, la, lb):
        # literal: exists a >= la, b >= lb with a*b == P
        return any(d >= la and P // d >= lb for d in divisors(P))

    def parameters(n):
        # Lean `Parameters`: the five box-construction disjuncts, tested literally
        if (n + 4) % 4 == 0 and (n + 4) // 4 >= 4:
            return True
        if (n + 6) % 4 == 0 and (n + 6) // 4 >= 5:
            return True
        if (n + 3) % 2 == 0 and factorable((n + 3) // 2, 2, 3):
            return True
        if (n + 5) % 2 == 0 and factorable((n + 5) // 2, 3, 3):
            return True
        if (n + 4) % 3 == 0 and factorable((n + 4) // 3, 3, 3):
            return True
        return False

    def exceptional(n):
        if (n + 3) % 2 or (n + 5) % 4 or (n + 4) % 3:
            return False
        p, q, r = (n + 3) // 2, (n + 5) // 4, (n + 4) // 3
        if p < 2 or q < 2 or r < 2:
            return False
        return spf[p] == p and spf[q] == q and spf[r] == r

    exc = []
    mismatches = 0
    for n in range(12, N + 1):
        e = exceptional(n)
        if e == parameters(n):
            mismatches += 1
        if e:
            exc.append(n)
    check(mismatches == 0, f"parameter_iff: {mismatches} mismatches in [12,{N}]")
    check(len(exc) == 279, f"parameter_iff: exception count {len(exc)} != 279")
    check(exc[:2] == [119, 839], f"parameter_iff: first exceptions {exc[:2]}")
    check(all(n % 24 == 23 for n in exc), "parameter_iff: all exceptions 23 mod 24")
    check(min(exc) == 119, "parameter_iff: minimum exception 119")
    check(exceptional(119) and not exceptional(143), "parameter_iff: 119 gap / 143 not")
    check((143 + 4) // 3 == 49 == 7 * 7, "parameter_iff: 143 separated by 49=7^2")
    return {
        "range": [12, N], "mismatches": mismatches, "exception_count": len(exc),
        "first_exceptions": exc[:12], "all_23_mod_24": True, "minimum": 119,
        "n119_primes": [(119 + 3) // 2, (119 + 5) // 4, (119 + 4) // 3],
        "n143_separation": "(143+4)/3 = 49 = 7^2 composite",
    }


# ---------------------------------------------------------------------------
# Section 3 — local residue densities and admissibility
# ---------------------------------------------------------------------------
def nu_of(slopes, p):
    roots = set()
    for a in slopes:
        if a % p == 0:
            continue
        roots.add((-pow(a, -1, p)) % p)
    return len(roots)


def primes_upto(m):
    s = bytearray(b"\x01") * (m + 1)
    s[0] = s[1] = 0
    for i in range(2, isqrt(m) + 1):
        if s[i]:
            s[i * i::i] = b"\x00" * ((m - i * i) // i + 1)
    return [i for i in range(2, m + 1) if s[i]]


def section_local(P=100000):
    ps = primes_upto(P)
    slopes = (6, 8, 12)
    nu = {p: nu_of(slopes, p) for p in ps}
    check(nu[2] == 0, "local: nu_2 = 0")
    check(nu[3] == 1, "local: nu_3 = 1")
    check(all(nu[p] == 3 for p in ps if p >= 5), "local: nu_p = 3 for p>=5")
    check(all(nu[p] < p for p in ps), "local: admissibility nu_p < p")
    small = {str(p): nu[p] for p in (2, 3, 5, 7, 11, 13, 17, 19, 23)}
    # general (+1,+1,+1) triples are always admissible: nu_2<=1, nu_3<=2, nu_p<=3<p
    sibling_ok = True
    for a in range(2, 40, 2):
        for b in range(a + 2, 42, 2):
            for c in range(b + 2, 44, 2):
                for p in (2, 3, 5, 7):
                    if nu_of((a, b, c), p) >= p:
                        sibling_ok = False
    check(sibling_ok, "local: even-slope (+1) sibling triples admissible at 2,3,5,7")

    # contrasting inadmissible triple (2t+1,2t+3,2t+5): nu_3 = 3
    def nu_general(forms, p):
        roots = set()
        for a, b in forms:
            if a % p == 0:
                if b % p == 0:
                    return p  # identically zero
                continue
            roots.add((-b * pow(a, -1, p)) % p)
        return len(roots)
    check(nu_general(((2, 1), (2, 3), (2, 5)), 3) == 3,
          "local: (2t+1,2t+3,2t+5) inadmissible nu_3=3")
    return {
        "nu_small": small, "nu_2": 0, "nu_3": 1, "nu_p_ge_5": 3,
        "admissible": True, "primes_checked": len(ps),
        "plus_one_triples_always_admissible": True,
        "inadmissible_example": "(2t+1,2t+3,2t+5) has nu_3=3",
    }


# ---------------------------------------------------------------------------
# Section 4 — singular series S(6,8,12), exact rational + certified tail
# ---------------------------------------------------------------------------
def section_singular_series(P=100000):
    ps = primes_upto(P)
    S = Fraction(1)
    for p in ps:
        v = nu_of((6, 8, 12), p)
        S *= (1 - Fraction(v, p)) / (1 - Fraction(1, p)) ** 3
    # for p>P factor = 1 - 3/(p-1)^2 - 2/(p-1)^3 in (1-deficit, 1)
    # sum_{u>=P} 3/u^2 <= 3/(P-1); sum 2/u^3 <= 1/(P-1)^2
    deficit = Fraction(3, P - 1) + Fraction(1, (P - 1) ** 2)
    S_lo, S_hi = S * (1 - deficit), S
    check(S_lo < S_hi, "series: nonempty interval")
    check(Fraction(1143, 100) < S_lo and S_hi < Fraction(1144, 100),
          "series: S in (11.43, 11.44)")
    cert = {
        "P": P, "tail_deficit": str(deficit),
        "partial_product_dec": frac_dec(S, 15, "up"),
        "S_lo_dec": frac_dec(S_lo, 15, "down"), "S_hi_dec": frac_dec(S_hi, 15, "up"),
        "p2_factor": "8", "p3_factor": "9/4",
        "p_ge_5_factor": "p^2(p-3)/(p-1)^3 = 1-3/(p-1)^2-2/(p-1)^3",
        "note": "exact rational partial product computed in Fraction; decimal enclosures by integer long division",
    }
    return cert, S_lo, S_hi


# ---------------------------------------------------------------------------
# Section 5 — Korselt / Chernick obstruction
# ---------------------------------------------------------------------------
def section_korselt():
    # 288t^2+108t+13 == 1 (mod 3) for every t => 6t never divides n-1
    poly = pmod([13, 108, 288], 3)
    check(poly == [1, 0, 0], "korselt: 288t^2+108t+13 = 1 mod 3")
    # also Q = 1 mod 4, so 8t and 12t never divide n-1 = 2tQ either
    check(pmod([13, 108, 288], 4) == [1, 0, 0], "korselt: 288t^2+108t+13 = 1 mod 4")
    never = True
    for t in range(1, 2001):
        n = (6 * t + 1) * (8 * t + 1) * (12 * t + 1)
        if (n - 1) % (6 * t) == 0 or (n - 1) % (8 * t) == 0 or (n - 1) % (12 * t) == 0:
            never = False
    check(never, "korselt: 6t divides n-1 for some t<=2000 (should never)")
    # Chernick (6t+1)(12t+1)(18t+1) satisfies Korselt whenever all three prime
    chernick_ok = True
    spf = spf_sieve(18 * 2000 + 1)
    for t in range(1, 2001):
        a, b, c = 6 * t + 1, 12 * t + 1, 18 * t + 1
        if spf[a] == a and spf[b] == b and spf[c] == c:
            n = a * b * c
            if (n - 1) % (a - 1) or (n - 1) % (b - 1) or (n - 1) % (c - 1):
                chernick_ok = False
    check(chernick_ok, "korselt: Chernick family fails Korselt (should hold)")
    return {
        "obstruction_residue_mod_3": 1,
        "obstruction_residue_mod_4": 1,
        "for_all_t_ge_1": "none of 6t, 8t, 12t divides n-1 = 2t(288t^2+108t+13)",
        "not_carmichael_scope": "every t >= 1 with 6t+1 prime (Korselt fails at p = 6t+1); in particular every prime-triple t",
        "reason": "6t | n-1 would require 3 | (288t^2+108t+13) = 1 mod 3",
        "chernick_6_12_18_korselt_holds": True,
        "contrast": "(6,12,18) is Carmichael-when-prime; (6,8,12) is not Carmichael whenever 6t+1 is prime",
    }


# ---------------------------------------------------------------------------
# Section 6 — exact triple-prime counts (segmented-free bytearray sieve)
# ---------------------------------------------------------------------------
def section_counts(T=1000000):
    LIM = 12 * T + 1
    sieve = bytearray(b"\x01") * (LIM + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, isqrt(LIM) + 1):
        if sieve[i]:
            sieve[i * i::i] = b"\x00" * ((LIM - i * i) // i + 1)
    targets = {10 ** k for k in range(1, 7)}
    cp = {}
    c = 0
    first = []
    for t in range(1, T + 1):
        if sieve[6 * t + 1] and sieve[8 * t + 1] and sieve[12 * t + 1]:
            c += 1
            if len(first) < 12:
                first.append(t)
        if t in targets:
            cp[t] = c
    check(cp[1000000] == 3556, f"counts: t<=1e6 = {cp[1000000]} != 3556")
    check(cp[10] == 1 and cp[100] == 5 and cp[1000] == 18, "counts: small checkpoints")
    check(first[0] == 5 and first[1] == 35, "counts: first t hits 5,35")
    n1e5 = sum(1 for t in range(1, 4167)
               if sieve[6 * t + 1] and sieve[8 * t + 1] and sieve[12 * t + 1])
    n1e6 = sum(1 for t in range(1, 41667)
               if sieve[6 * t + 1] and sieve[8 * t + 1] and sieve[12 * t + 1])
    check(n1e5 == 49, f"counts: n<=1e5 = {n1e5} != 49")
    check(n1e6 == 279, f"counts: n<=1e6 = {n1e6} != 279")
    return {
        "checkpoints_t": {str(k): v for k, v in sorted(cp.items())},
        "total_t_le_1e6": c, "first_t_hits": first,
        "n_convention": {"n_le_1e5": n1e5, "n_le_1e6": n1e6},
        "sieve_limit": LIM,
    }


# ---------------------------------------------------------------------------
# Section 7 — rigorous Bateman-Horn prediction (fixed-point Darboux, no floats)
# ---------------------------------------------------------------------------
B = 60
SCALE = 1 << B
SCALE4 = SCALE ** 4


def atanh_bounds(y, D):
    s = Fraction(0)
    yp = y
    for j in range(D + 1):
        s += yp / (2 * j + 1)
        yp *= y * y
    tail = yp / ((2 * D + 3) * (1 - y * y))
    return 2 * s, 2 * (s + tail)


_L2 = atanh_bounds(Fraction(1, 3), 40)


def ln_fp(n):
    k = n.bit_length() - 1
    m = Fraction(n, 1 << k)
    l2lo, l2hi = _L2
    if m == 1:
        lo, hi = k * l2lo, k * l2hi
    else:
        y = (m - 1) / (m + 1)
        slo, shi = atanh_bounds(y, 22)
        lo, hi = k * l2lo + slo, k * l2hi + shi
    A = (lo.numerator * SCALE) // lo.denominator
    C = -((-hi.numerator * SCALE) // hi.denominator)
    return A, C


_GCACHE = {}


def g_fp(t):
    v = _GCACHE.get(t)
    if v is not None:
        return v
    A6, C6 = ln_fp(6 * t + 1)
    A8, C8 = ln_fp(8 * t + 1)
    A12, C12 = ln_fp(12 * t + 1)
    Glo = SCALE4 // (C6 * C8 * C12)
    Ghi = -((-SCALE4) // (A6 * A8 * A12))
    v = (Glo, Ghi)
    _GCACHE[t] = v
    return v


def integral_bounds(T, nblocks=1200):
    # geometric partition of [1,T]; g decreasing -> Darboux lower/upper sums
    # integer-only block count ~ nblocks / ln T (ln 2 ~ 693/1000); any q >= 2 is rigorous
    q = max(2, (nblocks * 1000) // (693 * T.bit_length()))
    ratio = Fraction(q + 1, q)
    pts = [Fraction(1)]
    x = Fraction(1)
    while x < T:
        x = min(x * ratio, Fraction(T))
        pts.append(x)
    lo = 0
    hi = 0
    for a, b in zip(pts, pts[1:]):
        ai = int(a)
        bi = int(b) if b == int(b) else int(b) + 1
        if bi < ai:
            bi = ai
        w = b - a
        glo_b, _ = g_fp(bi)
        _, ghi_a = g_fp(ai)
        lo += (w.numerator * glo_b) // w.denominator
        hi += -((-(w.numerator * ghi_a)) // w.denominator)
    return Fraction(lo, SCALE), Fraction(hi, SCALE)


def section_prediction(counts, S_lo, S_hi):
    # checkpoints in t; n-convention rows use T = floor((n+1)/24)
    rows = []
    specs = [(10, None), (100, None), (1000, None), (10000, None),
             (100000, None), (1000000, None), (4166, 100000), (41666, 1000000)]
    cp = {int(k): v for k, v in counts["checkpoints_t"].items()}
    cp[4166] = counts["n_convention"]["n_le_1e5"]
    cp[41666] = counts["n_convention"]["n_le_1e6"]
    for T, nlabel in specs:
        ilo, ihi = integral_bounds(T)
        plo, phi = S_lo * ilo, S_hi * ihi
        obs = cp[T]
        rlo = Fraction(obs) / phi
        rhi = Fraction(obs) / plo
        check(plo <= phi, f"prediction: interval order at T={T}")
        rows.append({
            "T": T, "n_label": nlabel, "observed": obs,
            "pred_lo_dec": frac_dec(plo, 3, "down"), "pred_hi_dec": frac_dec(phi, 3, "up"),
            "ratio_lo_dec": frac_dec(rlo, 4, "down"), "ratio_hi_dec": frac_dec(rhi, 4, "up"),
        })
    return {"status": "CONDITIONAL Bateman-Horn / Hardy-Littlewood heuristic",
            "method": "rigorous fixed-point integer Darboux bounds, zero floats",
            "rows": rows}


# ---------------------------------------------------------------------------
# Section 8 — negative mutation controls (must be REJECTED)
# ---------------------------------------------------------------------------
def section_negative_controls():
    controls = []

    def reject(name, bad_predicate):
        # bad_predicate must evaluate False on the mutated input
        ok = not bad_predicate()
        check(ok, f"negative control NOT rejected: {name}")
        controls.append({"name": name, "rejected": ok})

    reject("excess_16_mutated_to_15",
           lambda: 6 * (Fraction(365, 3) - 119) == 15)
    reject("t4_all_prime_false_25_33_49_composite",
           lambda: is_prime_small(6 * 4 + 1) and is_prime_small(8 * 4 + 1)
           and is_prime_small(12 * 4 + 1))
    reject("nu3_mutated_to_0", lambda: nu_of((6, 8, 12), 3) == 0)
    reject("first_exception_mutated_to_143",
           lambda: (143 + 3) % 2 == 0 and (143 + 5) % 4 == 0 and (143 + 4) % 3 == 0
           and is_prime_small((143 + 3) // 2) and is_prime_small((143 + 5) // 4)
           and is_prime_small((143 + 4) // 3))
    reject("korselt_6t_divides_n_minus_1_at_t5",
           lambda: ((6 * 5 + 1) * (8 * 5 + 1) * (12 * 5 + 1) - 1) % (6 * 5) == 0)
    reject("product_expansion_mutated",
           lambda: pmul(pmul([1, 6], [1, 8]), [1, 12]) == [1, 26, 216, 577])
    check(len(controls) >= 3, "negative controls: fewer than 3")
    check(all(c["rejected"] for c in controls), "negative controls: some not rejected")
    return controls


def is_prime_small(n):
    if n < 2:
        return False
    for k in range(2, isqrt(n) + 1):
        if n % k == 0:
            return False
    return True


# ---------------------------------------------------------------------------
def main():
    algebra = section_algebra()
    iff = section_parameter_iff(1000000)
    local = section_local(100000)
    series, S_lo, S_hi = section_singular_series(100000)
    korselt = section_korselt()
    counts = section_counts(1000000)
    prediction = section_prediction(counts, S_lo, S_hi)
    negatives = section_negative_controls()
    cert = {
        "certificate": CERT_NAME,
        "checks": CHECKS,
        "failures": len(FAILURES),
        "failure_messages": FAILURES,
        "algebra": algebra,
        "parameter_iff": iff,
        "local_densities": local,
        "singular_series": series,
        "korselt_chernick": korselt,
        "exact_counts": counts,
        "prediction": prediction,
        "negative_controls": negatives,
        "scope": {
            "unconditional": [
                "excess-16 arithmetic identity and n=24t-1 correspondence",
                "parameter_iff dichotomy on [12,1000000], literal five-disjunct test (kernel-checked in source for all n >= 12)",
                "exact local densities nu_2=0, nu_3=1, nu_p=3 (p>=5); admissibility",
                "exact rational singular series with certified convergent tail",
                "(6,8,12) product not Carmichael whenever 6t+1 is prime; Chernick (6,12,18) contrast",
                "exact finite prime-triple counts and rigorous prediction bounds",
            ],
            "conditional": [
                "infinitude of the prime triple (Dickson / Bateman-Horn)",
                "Hardy-Littlewood asymptotic count",
            ],
            "manuscript_bridge_not_reproved": [
                "geometric realization of the five box families as excess-16 hull volumes",
            ],
        },
        "arithmetic": "exact int / fractions.Fraction / fixed-point integer Darboux; zero floats",
    }
    payload = json.dumps(cert, sort_keys=True, indent=2, separators=(",", ": "))
    sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    cert["sha256"] = sha
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), CERT_NAME + ".json")
    with open(out, "w", encoding="utf-8") as f:
        f.write(json.dumps(cert, sort_keys=True, indent=2) + "\n")
    print(json.dumps({"CHECKS": CHECKS, "FAILURES": len(FAILURES), "CERT_SHA256": sha},
                     sort_keys=True))
    if FAILURES:
        for msg in FAILURES[:20]:
            print("FAIL:", msg, file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
