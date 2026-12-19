#!/usr/bin/env python3
"""Research extension of the exact prime-triple count to t <= 10^7.

This extends the main verifier (which covers
t <= 10^6 in < 15 s). It sieves primes up to 12*10^7 + 1 with a byte-per-number
Eratosthenes sieve (peak resident set ~240 MiB, well under 500 MiB) and counts
t with 6t+1, 8t+1, 12t+1 all prime. Output is a deterministic sorted-key JSON
(counts only, no timing fields) so it is byte-reproducible and hash-stable.

Stdlib only, zero floats, zero bare asserts. Run: python3 -I -B extend_counts_1e7.py
"""
import hashlib
import importlib.util
import json
import os
import sys
from fractions import Fraction
from math import isqrt

T = 10000000
LIM = 12 * T + 1
HERE = os.path.dirname(os.path.abspath(__file__))
VERIFIER = "verify_polycube_prime_triples.py"
CERT_NAME = "POLYCUBE_PRIME_TRIPLES_1E7"


def load_verifier():
    spec = importlib.util.spec_from_file_location("triple_verifier", os.path.join(HERE, VERIFIER))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    sieve = bytearray(b"\x01") * (LIM + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, isqrt(LIM) + 1):
        if sieve[i]:
            sieve[i * i::i] = b"\x00" * ((LIM - i * i) // i + 1)

    targets_t = {10 ** k for k in range(1, 8)}
    nbound = {10 ** k: (10 ** k + 1) // 24 for k in range(5, 9)}
    nbound_set = set(nbound.values())
    cp_t = {}
    cp_n = {}
    first = []
    c = 0
    for t in range(1, T + 1):
        if sieve[6 * t + 1] and sieve[8 * t + 1] and sieve[12 * t + 1]:
            c += 1
            if len(first) < 12:
                first.append(t)
        if t in targets_t:
            cp_t[t] = c
        if t in nbound_set:
            cp_n[t] = c

    failures = 0
    if cp_t[1000000] != 3556:
        failures += 1
    if cp_n[(100000 + 1) // 24] != 49 or cp_n[(1000000 + 1) // 24] != 279:
        failures += 1
    if first[:2] != [5, 35]:
        failures += 1

    # rigorous Bateman-Horn prediction at T = 10^7 (CONDITIONAL heuristic; bounds are exact)
    v = load_verifier()
    _, S_lo, S_hi = v.section_singular_series(100000)
    ilo, ihi = v.integral_bounds(T)
    plo, phi = S_lo * ilo, S_hi * ihi
    # the prediction is a heuristic: reported, never used as a pass/fail gate
    prediction = {
        "status": "CONDITIONAL Bateman-Horn / Hardy-Littlewood heuristic",
        "T": T, "observed": c,
        "pred_lo_dec": v.frac_dec(plo, 3, "down"), "pred_hi_dec": v.frac_dec(phi, 3, "up"),
        "ratio_lo_dec": v.frac_dec(Fraction(c) / phi, 4, "down"),
        "ratio_hi_dec": v.frac_dec(Fraction(c) / plo, 4, "up"),
    }
    failures += len(v.FAILURES)

    cert = {
        "prediction_t_le_1e7": prediction,
        "certificate": CERT_NAME,
        "T_max": T,
        "sieve_limit": LIM,
        "count_t_le_1e7": c,
        "checkpoints_t": {str(k): v for k, v in sorted(cp_t.items())},
        "n_convention": {str(n): cp_n[(n + 1) // 24] for n in sorted(nbound)},
        "first_t_hits": first,
        "failures": failures,
        "arithmetic": "exact integers, byte sieve, zero floats",
    }
    payload = json.dumps(cert, sort_keys=True, indent=2, separators=(",", ": "))
    sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    cert["sha256"] = sha
    with open(os.path.join(HERE, CERT_NAME + ".json"), "w", encoding="utf-8") as f:
        f.write(json.dumps(cert, sort_keys=True, indent=2) + "\n")
    print(json.dumps({"COUNT_t_le_1e7": c, "FAILURES": failures, "CERT_SHA256": sha,
                      "RATIO_1E7": [prediction["ratio_lo_dec"], prediction["ratio_hi_dec"]]},
                     sort_keys=True))
    if failures:
        sys.exit(1)


if __name__ == "__main__":
    main()
