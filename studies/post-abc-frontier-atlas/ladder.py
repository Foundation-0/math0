#!/usr/bin/env python3
"""Exact arithmetic behind PRIZE_LADDER.md.

Everything is integer arithmetic. No floats, no true division. The script
recomputes the constants quoted in the study, checks them a second way where
a second way exists, and writes CERT.json.

Scope: the script certifies arithmetic only. It takes the inequalities of
PRIZE_LADDER.md as given (for example rad(n!) <= 4^n, n! >= (n/3)^n and
z^n <= K (xyz)^2) and checks the numbers that follow from them. It does not
check the derivations, and some checks, such as fermat_budget, are close to
restating a definition. With --check it compares the
recomputed certificate with the committed one byte for byte.

Run in the three modes:
    python3 -I -B ladder.py --check
    python3 -I -O -B ladder.py --check
    python3 -I -B -W error ladder.py --check
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


class CheckFailed(Exception):
    pass


CHECKS = []


def check(name, ok, detail):
    if not ok:
        raise CheckFailed(name + ": " + detail)
    CHECKS.append({"name": name, "detail": detail})


def log2_3_bounds():
    """Rational bounds lo < log2(3) < hi, each proved by one integer comparison.

    a/b < log2 3  iff  2^a < 3^b ;  a/b > log2 3  iff  2^a > 3^b.
    """
    lo = (50508, 31867)
    hi = (24727, 15601)
    check("log2_3_lower", 2 ** lo[0] < 3 ** lo[1], "2^50508 < 3^31867")
    check("log2_3_upper", 2 ** hi[0] > 3 ** hi[1], "2^24727 > 3^15601")
    return lo, hi


def waring_direct(limit):
    """Second oracle: test 3^k mod 2^k + floor(3^k / 2^k) <= 2^k directly."""
    bad = []
    p3 = 1
    p2 = 1
    for k in range(1, limit + 1):
        p3 *= 3
        p2 *= 2
        q, r = divmod(p3, p2)
        if r + q > p2:
            bad.append(k)
    return bad


def waring_chain_instance(k):
    """Evaluate the quantities used in the proof at one k and confirm the
    elementary inequalities that do not depend on abc.

    3^k = q 2^k + r, s = 2^k - r, c = (q + 1) 2^k = 3^k + s.
    Proof uses: (q + 1) 2^k <= 2 * 3^k, and for the gcd g of 3^k and s that
    g divides q + 1 and 3^k / g is a power of 3.
    """
    p3 = 3 ** k
    p2 = 2 ** k
    q, r = divmod(p3, p2)
    s = p2 - r
    ok = (q + 1) * p2 == p3 + s and (q + 1) * p2 <= 2 * p3 and s >= 1
    g = gcd(p3, s)
    ok = ok and (q + 1) % g == 0
    a = p3 // g
    while a % 3 == 0:
        a //= 3
    ok = ok and a == 1
    return ok


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def ceil_div(a, b):
    return -((-a) // b)


def sub75_least_exponent(n, l_max):
    """Least E for which the side conditions of the lemma `projective_abc_of_Bexp`
    (pull request #268, study sub-7-5-rational-abc-and-threshold-decoupling) can be met
    at index n, searching l from 6 to l_max. For each l the least admissible r and then
    the least admissible B_exp are used; the left sides of the last two conditions are
    increasing in r and in B_exp, so nothing smaller is missed for that l.
    Returns (E, l, r, B_exp)."""
    best = None
    for l in range(6, l_max + 1):
        d = 3200 * l + 6900
        gap = d - (n + 2) * 11799
        if gap <= 0:
            continue
        r = max(2, ceil_div(8 * d * (n + 2), gap))
        m = 2 ** l
        k = ((20 * (r + m) + 1) * r + d - 1) // d
        lhs_b = 2 * (m + 1) * k * (2 * d + 11799) + 2
        b_exp = (lhs_b - 1).bit_length()
        lhs_e = 2 ** 35 * 25 * (15 * r + 18) * (m + 1) * (1 + (m + 2) * b_exp)
        e = (lhs_e - 1).bit_length()
        if best is None or (e, l) < (best[0], best[1]):
            best = (e, l, r, b_exp)
    return best


def sub75_conditions(n, l, r, b_exp, e):
    """The five arithmetic hypotheses of `projective_abc_of_Bexp`, verbatim."""
    d = 3200 * l + 6900
    k = ((20 * (r + 2 ** l) + 1) * r + d - 1) // d
    return (6 <= l and 2 <= r
            and (n + 2) * 11799 < d
            and 8 * d * (n + 2) <= r * (d - (n + 2) * 11799)
            and 2 * (2 ** l + 1) * k * (2 * d + 11799) + 2 <= 2 ** b_exp
            and 2 ** 35 * 25 * (15 * r + 18) * (2 ** l + 1) * (1 + (2 ** l + 2) * b_exp)
            <= 2 ** e)


def main():
    lo, hi = log2_3_bounds()

    # --- constants used by the Lean file lean/MahlerWaring.lean -------------
    # e < 2.7182818286 (Mathlib: Real.exp_one_lt_d9). Then e^3 < (256/243)^58
    # follows from 27182818286^3 * 243^58 < 10^30 * 256^58.
    check("exp3_lt_ratio58",
          27182818286 ** 3 * 243 ** 58 < 10 ** 30 * 256 ** 58,
          "(27182818286/10^10)^3 < (256/243)^58")
    check("ratio218_gt_2x41472",
          256 ** 218 > 2 * 41472 * 243 ** 218,
          "(256/243)^218 > 82944")
    check("ratio217_not_enough",
          not (256 ** 217 > 2 * 41472 * 243 ** 217),
          "218 is the least exponent with (256/243)^e > 82944")
    check("ratio57_not_enough",
          not (27182818286 ** 3 * 243 ** 57 < 10 ** 30 * 256 ** 57),
          "58 is the least exponent this route can use")
    check("constant_41472", 6 ** 4 * 2 ** 5 == 41472, "6^4 * 2^5 = 41472")
    check("ratio_identity", 2 ** 8 == 256 and 3 ** 5 == 243, "2^8, 3^5")
    # 58 D + 218 <= 64 D as soon as 6 D >= 218, in particular for D = 2^(2^e), e >= 3.
    check("threshold_simplify", 6 * 2 ** (2 ** 3) >= 218, "6 * 2^8 >= 218")

    # --- direct verification of the Waring condition for small k -------------
    limit = 4000
    bad = waring_direct(limit)
    check("waring_direct", bad == [], "condition holds for 1 <= k <= %d" % limit)
    inst = [k for k in range(1, 400) if not waring_chain_instance(k)]
    check("waring_chain_instances", inst == [], "proof identities at 1 <= k < 400")

    # --- the ladder ------------------------------------------------------------
    # Write an abc constant as K <= 2^B (B = log2 K, in bits).
    #
    # Waring. Cubed abc at exponent 4/3 with constant C = K^3 gives: failure at k
    # implies 256^k <= 41472 * K^3 * 243^k, so k * (8 - 5 log2 3) <= 16 + 3 B
    # (41472 < 2^16). With log2 3 < hi this is k * (8 hi_d - 5 hi_n) <= (16 + 3B) hi_d.
    check("41472_lt_2_16", 41472 < 2 ** 16, "41472 < 65536")
    w_num = 8 * hi[1] - 5 * hi[0]      # (8 - 5*hi) * hi_d  > 0
    check("waring_gap_positive", w_num > 0, "8 - 5*(24727/15601) > 0")
    K_WARING = 471600000               # Kubina-Wunderlich 1990 verification limit
    # Need: every k > K_WARING satisfies k * w_num > (16 + 3B) * hi_d.
    # Largest B with (K_WARING + 1) * w_num > (16 + 3B) * hi_d:
    b_waring = ((K_WARING + 1) * w_num - 1) // hi[1]
    b_waring = (b_waring - 16) // 3
    check("waring_budget_sound",
          (K_WARING + 1) * w_num > (16 + 3 * b_waring) * hi[1],
          "B = %d bits closes Waring's ideal formula for every k" % b_waring)
    # lower bound on what is needed by this route (using lo): if B is this large
    # the route no longer reaches K_WARING.
    w_num_lo = 8 * lo[1] - 5 * lo[0]
    b_waring_fail = ceil_div((K_WARING + 1) * w_num_lo, lo[1])
    b_waring_fail = ceil_div(b_waring_fail - 15, 3) + 1

    # Brocard. n! + 1 = m^2 with abc at exponent 3/2 and constant K gives
    # n! <= K^4 * 4096^n (see PRIZE_LADDER.md). With n! >= (n/3)^n this fails as
    # soon as n (log2 n - log2 3 - 12) > 4 B. Search limit N = 10^15.
    N_BROCARD = 10 ** 15
    check("log2_N_brocard", 2 ** 49 < N_BROCARD < 2 ** 50, "49 < log2(10^15) < 50")
    # n (49 - 12 - hi) > 4B  at n = N + 1, and the left side increases with n.
    b_brocard = ((N_BROCARD + 1) * (37 * hi[1] - hi[0]) - 1) // (4 * hi[1])
    check("brocard_budget_sound",
          (N_BROCARD + 1) * (37 * hi[1] - hi[0]) > 4 * b_brocard * hi[1],
          "B = %d bits closes Brocard's problem" % b_brocard)

    # Fermat by abc alone (calibration only; Fermat's last theorem is a theorem).
    # x^n + y^n = z^n, coprime: z^n <= K (xyz)^2 < K z^6, so z^(n-6) < K.
    # Classical: x > n (Gruenert 1856), hence z >= n + 2 and (n-6) log2(n+2) < B.
    N_FERMAT = 2 ** 31                 # irregular-prime computations reach 2^31
    b_fermat = (N_FERMAT - 6) * 31     # log2(n + 2) > 31 for n >= 2^31
    check("fermat_budget", (N_FERMAT + 2).bit_length() - 1 >= 31 and b_fermat > 0,
          "log2(n + 2) >= 31 at n = 2^31")

    # What the Lean constants are, in the same unit (bits of log2 K):
    # upstream abc_explicit at n = 2: K = exp(2^(2^113)); B = 2^(2^113) / ln 2.
    # We only record the exponent tower, exactly.
    upstream = {"n": 2, "log_K_nats": "2^(2^113)", "waring_threshold": "2^(2^113 + 6)"}
    sharpened = {"n": 2, "log_K_nats": "2^(2^107)", "waring_threshold": "2^(2^107 + 6)",
                 "note": "constant exp(2^(2^(floor(23n/2)+84))) from the study abc-erdos-closures; not rechecked here"}

    # Pull request #268: its lemma has five arithmetic side conditions. Check the witness
    # used in lean/MahlerWaringSub75.lean, that 86 is the least exponent the lemma gives at
    # n = 2, and that the same search reproduces that study's published table.
    check("sub75_witness_n2", sub75_conditions(2, 13, 1191, 43, 86),
          "(n, l, r, B_exp, E) = (2, 13, 1191, 43, 86) meets the five side conditions")
    check("sub75_least_exponent_n2", sub75_least_exponent(2, 200) == (86, 13, 1191, 43),
          "86 is the least E the lemma gives at n = 2, for 6 <= l <= 200")
    table = {0: (68, 6, 167, 28), 1: (77, 10, 267, 35), 3: (94, 17, 1064, 51),
             5: (110, 24, 4235, 67), 11: (157, 46, 22478, 113)}
    check("sub75_table_reproduced",
          all(sub75_least_exponent(n, 200) == table[n] for n in sorted(table)),
          "the search returns that study's witnesses at n = 0, 1, 3, 5, 11")
    sub75 = {"n": 2, "log_K_nats": "2^(2^86)", "waring_threshold": "2^(2^86 + 6)",
             "witness_l_r_Bexp_E": [13, 1191, 43, 86],
             "note": "lemma projective_abc_of_Bexp of pull request #268; side conditions "
                     "checked here, lemma built locally (lean/BUILD_RECEIPT.txt)"}

    # bits of the budget numbers, to make the gap legible
    def bitlen(x):
        return x.bit_length()

    cert = {
        "schema": "post-abc-frontier-atlas.ladder.v1",
        "log2_3_bounds": {"lower": "%d/%d" % lo, "upper": "%d/%d" % hi},
        "waring": {
            "verified_through_k": K_WARING,
            "budget_bits_log2K_at_exponent_4_3": b_waring,
            "budget_bit_length": bitlen(b_waring),
            "route_cannot_reach_limit_if_bits_at_least": b_waring_fail,
        },
        "brocard": {
            "searched_through_n": N_BROCARD,
            "budget_bits_log2K_at_exponent_3_2": b_brocard,
            "budget_bit_length": bitlen(b_brocard),
        },
        "fermat_calibration": {
            "verified_through_n": N_FERMAT,
            "budget_bits_log2K_at_exponent_2": b_fermat,
        },
        "lean_constants": {"upstream": upstream, "sharpened": sharpened, "sub75": sub75},
        "checks": CHECKS,
    }
    text = json.dumps(cert, indent=2, sort_keys=True) + "\n"
    path = os.path.join(HERE, "CERT.json")
    if "--check" in sys.argv[1:]:
        with open(path, "r", encoding="utf-8") as fh:
            old = fh.read()
        if old != text:
            raise CheckFailed("CERT.json differs from the recomputed certificate")
        sys.stdout.write("PASS %d checks; CERT.json matches\n" % len(CHECKS))
    else:
        with open(path, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(text)
        sys.stdout.write("WROTE CERT.json with %d checks\n" % len(CHECKS))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailed as exc:
        sys.stderr.write("FAIL " + str(exc) + "\n")
        sys.exit(1)
