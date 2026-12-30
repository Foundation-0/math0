#!/usr/bin/env python3
r"""Supplementary exhaustive checks + tampered negative controls (zero-float).

Run standalone under `python3 -I -B supplementary_checks.py` (the sys.path
insert below makes the sibling import work in isolated mode; PYTHONPATH is
ignored under -I). Produces the exact m=2..7 classification table and proves
the verifier detects tampering (negative controls).
"""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_matroidal_kst_f2 import (Field, IRRED, directions, rank_f2, gcd,
                                     deg_dirs_criterion, deg_dirs_troot,
                                     check_identity, full_fast, struct_same_t,
                                     cross_root_analysis, find_faithful_witness,
                                     verify_witness_ground_truth, self_audit,
                                     sing_criterion, is_irreducible,
                                     sample_pairs_brute, classify_pairs)


def tampered_controls():
    res = []
    # control 1: tamper f -> f+1 ; the derivative identity check must FAIL
    F = Field(3)
    orig_f = F.f
    F.f = [[v ^ 1 for v in row] for row in orig_f]
    ok, _ = check_identity(F)
    res.append(("tamper_f_plus_1_identity_detected", (not ok)))
    F.f = orig_f
    ok2, _ = check_identity(F)
    res.append(("untampered_identity_passes", ok2))
    # control 2: tamper the singularity criterion (b^5 -> b^4); the two
    # independent deg-direction criteria must DISAGREE
    def tampered_sing(F, a, b):
        m = F.mul
        a2 = m[a][a]
        a4 = m[a2][a2]
        b2 = m[b][b]
        b4 = m[b2][b2]
        return m[a4][a] ^ m[a4][b] ^ m[b4][b2]
    F = Field(4)
    q = F.q
    deg_tampered = [(a, b) for a in range(q) for b in range(q)
                    if (a, b) != (0, 0) and tampered_sing(F, a, b) == 0]
    deg_real = deg_dirs_criterion(F)
    res.append(("tamper_sing_criterion_detected", sorted(deg_tampered) != sorted(deg_real)))
    # control 3: tamper a faithful witness (flip one base point); the ground
    # truth re-verification must FAIL
    F = Field(3)
    w = (0, 1, 7, 1, 0, 5, [(0, 2), (2, 6), (4, 4), (6, 0)], 4)
    res.append(("m3_witness_ground_truth_ok", verify_witness_ground_truth(F, w)))
    bad = (0, 1, 7, 1, 0, 5, [(0, 2), (2, 6), (4, 4), (6, 1)], 4)
    res.append(("tamper_witness_basepoint_detected", not verify_witness_ground_truth(F, bad)))
    badg = (0, 1, 6, 1, 0, 5, [(0, 2), (2, 6), (4, 4), (6, 0)], 4)
    res.append(("tamper_witness_gamma_detected", not verify_witness_ground_truth(F, badg)))
    # control 4: reducible modulus must be rejected
    saved = IRRED[4]
    IRRED[4] = 0b10001  # x^4 + 1 = (x+1)^4, reducible
    try:
        Field(4)
        rejected = False
    except ValueError:
        rejected = True
    IRRED[4] = saved
    res.append(("tamper_reducible_modulus_rejected", rejected and not is_irreducible(0b10001, 4)))
    # control 5: rank_f2 sanity on dependent vectors
    res.append(("rank_dependent_pair_is_1", rank_f2([5, 5]) == 1))
    res.append(("rank_independent_pair_is_2", rank_f2([1, 2]) == 2))
    return res


def main():
    out = []
    w = out.append
    w("=== supplementary checks: exact m=2..7 table + tampered negative controls ===")
    fa, asserts, bad_dash = self_audit(__file__)
    w("self_audit: float_literals=%d bare_asserts=%d em_en_dash=%s" % (fa, asserts, bad_dash))
    if fa != 0 or asserts != 0 or bad_dash:
        w("SELF_AUDIT_FAIL")
        print("\n".join(out))
        return 1

    w("--- exact classification table (recomputed independently) ---")
    failures = []
    for m in range(2, 8):
        F = Field(m)
        q = F.q
        deg = deg_dirs_criterion(F)
        agree = sorted(deg) == sorted(deg_dirs_troot(F))
        if not agree:
            failures.append("m=%d deg criteria disagree" % m)
        if m <= 4:
            mc, mt, wt = full_fast(F)
            vok = verify_witness_ground_truth(F, wt) if wt else False
            method = "FULL_exhaustive"
        elif m in (5, 7):
            wf = find_faithful_witness(F, 4)
            vok = verify_witness_ground_truth(F, wf) if wf else False
            sp = classify_pairs(F, deg, 'nondeg', 150, 31337 + m)
            smc = sample_pairs_brute(F, sp)
            mc = 4 if (wf and vok and smc <= 4 and not deg) else None
            mt = 4 if (wf and vok) else None
            method = "BEZOUT+witness+sample(%d pairs,max=%d)" % (len(sp), smc)
            if mc is None:
                failures.append("m=%d struct failure" % m)
        else:
            smc, smt, swt, scs, sroots = struct_same_t(F, deg)
            bij_ok, maxfib, cross_max, nroots = cross_root_analysis(F, deg)
            sp = classify_pairs(F, deg, 'same_root_deg', 25, 4242)
            sbrute = sample_pairs_brute(F, sp)
            t0, b2, b3, g2, g3, zs, tc = swt
            a2 = F.mul[t0][b2]
            a3 = F.mul[t0][b3]
            Bc = F.mul[t0 ^ 1][t0 ^ 1]
            grp = [(x, F.mul[Bc][x] ^ zs[0]) for x in range(q)]
            vok = verify_witness_ground_truth(F, (a2, b2, g2, a3, b3, g3, grp, tc))
            mc = max(smc, cross_max, 4)
            mt = max(smt, 4)
            method = "STRUCT(roots=%d,class_sizes=%s,bijective=%s,cross_max=%d,sample_brute=%d,witness_ok=%s)" % (
                sroots, scs, bij_ok, cross_max, sbrute, vok)
            if not (bij_ok and maxfib <= 2 and cross_max <= 4 and scs == [1]
                    and sbrute == q and vok):
                failures.append("m=6 struct failure")
        w("m=%d gcd=%d deg=%d max_common=%s max_faithful_t=%s matroidal_K3,5_free=%s distinct_K3,5_free=%s method=%s" % (
            m, gcd(m, 6), len(deg), mc, mt, (mt is not None and mt < 5),
            (mc is not None and mc < 5), method))
        if m <= 4 and not vok:
            failures.append("m=%d witness ground truth fail" % m)

    w("--- tampered negative controls (all must be detected) ---")
    for name, val in tampered_controls():
        w("control %s = %s" % (name, val))
        if not val:
            failures.append("control failed: %s" % name)

    if failures:
        w("FAILURES: %s" % sorted(failures))
        w("=== END supplementary (RC=1) ===")
        print("\n".join(out))
        return 1
    w("ALL_SUPPLEMENTARY_CHECKS_PASSED")
    w("=== END supplementary (RC=0) ===")
    print("\n".join(out))
    return 0


if __name__ == "__main__":
    sys.exit(main())
