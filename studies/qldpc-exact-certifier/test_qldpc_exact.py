"""
test_qldpc_exact.py — Semantic Mutant, Hardware IEEE-754 Cross-Check & Integrity Suite

Zero bare `assert` (ast.Assert), zero float literals, zero `/` (ast.Div),
zero `**` (ast.Pow). Runs cleanly with 0 stdout bytes under `-I -B`,
`-I -O -B`, and `-I -B -W error` (pass `--verbose` for human-readable summary).
"""

import json
import operator
from pathlib import Path
import struct
import sys

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import qldpc_exact_verify as qv


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def f64_hex_hw(val):
    return struct.pack(">d", val).hex()


def run_all_mutants():
    killed = 0

    # M01: CSS orthogonality violation on abelian IBM Gross [[144, 12, 12]]
    gross_spec = next(sp for sp in qv.CODE_SPECS if sp["name"] == "IBM_Gross_144_12_12")
    gross = qv.build_code_from_spec(gross_spec)
    require(qv.css_check_orth(gross), "M01 baseline failed")
    gross_mut = dict(gross)
    gross_mut["hx"] = list(gross["hx"])
    gross_mut["hx"][0] ^= 1
    require(not qv.css_check_orth(gross_mut), "M01 mutant survived")
    killed += 1

    # M02: CSS orthogonality violation on non-abelian Z_15 rt4 Z_6 [[180, 12, 12]]
    na180_spec = next(sp for sp in qv.CODE_SPECS if sp["name"] == "NA_Z15rt4Z6_180_12_12_w6")
    na180 = qv.build_code_from_spec(na180_spec)
    require(qv.css_check_orth(na180), "M02 baseline failed")
    na180_mut = dict(na180)
    na180_mut["hz"] = list(na180["hz"])
    na180_mut["hz"][0] ^= 1
    require(not qv.css_check_orth(na180_mut), "M02 mutant survived")
    killed += 1

    # M03: Non-abelian left-left instead of left-right action breaks CSS orthogonality
    G_f21 = qv.grp_semidirect(7, 3, 2)
    L = G_f21["L"]
    mul = G_f21["mul"]
    inv = G_f21["inv"]
    sa_f21 = (0, 13, 18)
    sb_f21 = (0, 9, 13, 19)
    hx_bad = [0] * L
    hz_bad = [0] * L
    for x in range(L):
        for a in sa_f21:
            y = mul[inv[a]][x]
            hx_bad[x] ^= 1 << y
            hz_bad[y] ^= 1 << (L + x)
        for b in sb_f21:
            # Deliberately wrong: left multiplication instead of right multiplication
            y = mul[inv[b]][x]
            hx_bad[x] ^= 1 << (L + y)
            hz_bad[y] ^= 1 << x
    require(not qv.css_check_orth({"hx": hx_bad, "hz": hz_bad}), "M03 mutant survived")
    killed += 1

    # M04: Logical dimension k tampering via dropped stabilizer row on Steane [[7, 1, 3]]
    steane = qv.build_steane_7_1_3()
    rx_s = qv.compute_rref(steane["hx"], steane["n"])
    rz_s = qv.compute_rref(steane["hz"], steane["n"])
    require(steane["n"] - rx_s["rank"] - rz_s["rank"] == 1, "M04 baseline failed")
    rx_drop = qv.compute_rref(steane["hx"][:-1], steane["n"])
    require(steane["n"] - rx_drop["rank"] - rz_s["rank"] == 2, "M04 mutant survived")
    killed += 1

    # M05: Tanner girth-4 short-cycle injection on BB [[72, 12, 6]]
    bb72_spec = next(sp for sp in qv.CODE_SPECS if sp["name"] == "BB_72_12_6")
    bb72 = qv.build_code_from_spec(bb72_spec)
    require(qv.tanner_girth(bb72["hx"], bb72["n"]) == 6, "M05 baseline failed")
    hx_g4 = list(bb72["hx"])
    # Share two columns with row 0 on row 1 to create a 4-cycle
    r0_bits = []
    tmp = hx_g4[0]
    while tmp and len(r0_bits) < 2:
        lsb = tmp & -tmp
        r0_bits.append(lsb.bit_length() - 1)
        tmp ^= lsb
    hx_g4[1] |= (1 << r0_bits[0]) | (1 << r0_bits[1])
    require(qv.tanner_girth(hx_g4, bb72["n"]) == 4, "M05 mutant survived")
    killed += 1

    # M06: Zero vector rejected as logical witness
    rx_g = qv.compute_rref(gross["hx"], gross["n"])
    rz_g = qv.compute_rref(gross["hz"], gross["n"])
    require(not qv.check_logical_witness(gross["hz"], rx_g, 0), "M06 mutant survived")
    killed += 1

    # M07: Nonzero syndrome bit-flip corrupts valid witness on Steane [[7, 1, 3]]
    dx_s = qv.run_exact_dist_side(
        steane["hz"], rx_s, steane["n"], steane["n_orbits"], steane["orbit_id"], steane["orbit_rep"], 7, 100000
    )
    require(dx_s["exact"] and dx_s["d_ub"] == 3, "M07 baseline failed")
    require(qv.check_logical_witness(steane["hz"], rx_s, dx_s["witness"]), "M07 baseline witness failed")
    require(not qv.check_logical_witness(steane["hz"], rx_s, dx_s["witness"] ^ 1), "M07 mutant survived")
    killed += 1

    # M08: Trivial stabilizer row rejected as logical witness
    require(not qv.check_logical_witness(gross["hz"], rx_g, gross["hx"][0]), "M08 mutant survived")
    killed += 1

    # M09: Non-trivial sum of two stabilizer rows rejected as logical witness
    require(not qv.check_logical_witness(gross["hz"], rx_g, gross["hx"][0] ^ gross["hx"][1]), "M09 mutant survived")
    killed += 1

    # M10: Distance overclaim killed on BB [[72, 12, 6]] (d=6 exact, d>=7 impossible)
    rx_72 = qv.compute_rref(bb72["hx"], bb72["n"])
    res5 = qv.run_exact_dist_side(
        bb72["hz"], rx_72, bb72["n"], bb72["n_orbits"], bb72["orbit_id"], bb72["orbit_rep"], 5, 1000000
    )
    res6 = qv.run_exact_dist_side(
        bb72["hz"], rx_72, bb72["n"], bb72["n_orbits"], bb72["orbit_id"], bb72["orbit_rep"], 6, 1000000
    )
    require((not res5["exact"]) and res5["d_lb"] == 6, "M10 lb failed")
    require(res6["exact"] and res6["d_lb"] == 6 and res6["d_ub"] == 6, "M10 overclaim mutant survived")
    killed += 1

    # M11: Non-abelian asymmetric d_X != d_Z witness (Z_7 rt2 Z_3 [[42, 4, d_X=3, d_Z=4]])
    f21_spec = next(sp for sp in qv.CODE_SPECS if sp["name"] == "NA_F21_42_4_asym")
    f21_rec = qv.verify_code_spec(f21_spec, deep_mode=False)
    require(f21_rec["d_x_lb"] == 3 and f21_rec["d_x_ub"] == 3, "M11 d_X failed")
    require(f21_rec["d_z_lb"] == 4 and f21_rec["d_z_ub"] == 4, "M11 d_Z failed")
    require(f21_rec["d_x_ub"] != f21_rec["d_z_ub"], "M11 asymmetry failed")
    f21_code = qv.build_code_from_spec(f21_spec)
    rz_f21 = qv.compute_rref(f21_code["hz"], f21_code["n"])
    wx_f21 = qv.bits_from_hex(f21_rec["witness_x_hex"], f21_code["n"])
    # Naive abelian inversion-swap map on non-abelian group fails to produce a Z-logical!
    mapped_bad = 0
    w_tmp = wx_f21
    while w_tmp:
        lsb = w_tmp & -w_tmp
        c = lsb.bit_length() - 1
        w_tmp ^= lsb
        img = (L + inv[c]) if c < L else inv[c - L]
        mapped_bad |= 1 << img
    require(not qv.check_logical_witness(f21_code["hx"], rz_f21, mapped_bad), "M11 abelian-map mutant survived")
    killed += 1

    # M12: Non-automorphism qubit permutation rejected by perm_preserves_code
    bad_perm = list(range(bb72["n"]))
    bad_perm[0], bad_perm[1] = bad_perm[1], bad_perm[0]
    require(not qv.perm_preserves_code(bb72, bad_perm), "M12 mutant survived")
    killed += 1

    # M13: Corrupted abelian duality image rejected on BB [[72, 12, 6]]
    rz_72 = qv.compute_rref(bb72["hz"], bb72["n"])
    wx_72 = res6["witness"]
    wz_72 = 0
    wt = wx_72
    while wt:
        lsb = wt & -wt
        c = lsb.bit_length() - 1
        wt ^= lsb
        wz_72 |= 1 << bb72["phi"][c]
    require(qv.check_logical_witness(bb72["hx"], rz_72, wz_72), "M13 baseline failed")
    require(not qv.check_logical_witness(bb72["hx"], rz_72, wz_72 ^ 2), "M13 mutant survived")
    killed += 1

    # M14: Tier-2 witness hex tampering rejected on BB_192_18_14_w8
    bb192_spec = next(sp for sp in qv.CODE_SPECS if sp["name"] == "BB_192_18_14_w8")
    bb192 = qv.build_code_from_spec(bb192_spec)
    rx_192 = qv.compute_rref(bb192["hx"], bb192["n"])
    wx_192 = qv.bits_from_hex(bb192_spec["wit_x"], bb192["n"])
    require(wx_192 is not None and wx_192.bit_count() == 14, "M14 baseline weight failed")
    require(qv.check_logical_witness(bb192["hz"], rx_192, wx_192), "M14 baseline witness failed")
    require(not qv.check_logical_witness(bb192["hz"], rx_192, wx_192 ^ 4), "M14 mutant survived")
    killed += 1

    # M15: Malformed / truncated / out-of-range hex rejected by bits_from_hex
    require(qv.bits_from_hex("00", 144) is None, "M15 length mutant survived")
    require(qv.bits_from_hex("zzzz", 16) is None, "M15 char mutant survived")
    require(qv.bits_from_hex("ff", 7) is None, "M15 range mutant survived")
    killed += 1

    # M16: Farkas [[5, 1, 4]] dual sign violation u[3] < 0
    f5_bad_u = qv.verify_farkas_quaternary_rains(
        "m16", 5, 1, 4, (-220, -173, -53, -1, 0), (220, 120, 0, 0, 56, 0)
    )
    require((not f5_bad_u["dual_signs_ok"]) and (not f5_bad_u["impossibility_certified"]), "M16 mutant survived")
    killed += 1

    # M17: Farkas [[5, 1, 4]] Rains shadow dual sign violation v[0] < 0
    f5_bad_v = qv.verify_farkas_quaternary_rains(
        "m17", 5, 1, 4, (-220, -173, -53, 0, 0), (-1, 120, 0, 0, 56, 0)
    )
    require((not f5_bad_v["dual_signs_ok"]) and (not f5_bad_v["impossibility_certified"]), "M17 mutant survived")
    killed += 1

    # M18: Farkas [[5, 1, 4]] without Rains shadow (v = 0) fails to certify impossibility
    f5_no_shadow = qv.verify_farkas_quaternary_rains(
        "m18", 5, 1, 4, (-220, -173, -53, 0, 0), (0, 0, 0, 0, 0, 0)
    )
    require(not f5_no_shadow["impossibility_certified"], "M18 mutant survived")
    killed += 1

    # M19: Farkas [[7, 1, 4]] residual sign violation
    f7_bad = qv.verify_farkas_even_css("m19", 7, 1, 4, (10, -5, -9, 10, 0, 0, 0))
    require((not f7_bad["all_active_residuals_nonpos"]) and (not f7_bad["impossibility_certified"]), "M19 mutant survived")
    killed += 1

    # M20: Farkas [[23, 1, 8]] dual sign violation u[7] < 0
    u23_bad = list(
        (
            -47520, -47520, -18135, -17655, -4656, -656, -47520,
            -651, 0, 0, 0, 0, 0, 0, 0, 47306, 0, 0, 1890, 0, 0, 47520, 0,
        )
    )
    f23_bad = qv.verify_farkas_even_css("m20", 23, 1, 8, tuple(u23_bad))
    require((not f23_bad["dual_signs_ok"]) and (not f23_bad["impossibility_certified"]), "M20 mutant survived")
    killed += 1

    # M21: Farkas [[23, 1, 8]] trivial zero dual cannot certify impossibility (R0 == 0)
    f23_zero = qv.verify_farkas_even_css("m21", 23, 1, 8, (0,) * 23)
    require(f23_zero["r0"] == "0" and (not f23_zero["impossibility_certified"]), "M21 mutant survived")
    killed += 1

    # M22: Matched random null determinism and seed sensitivity
    st1 = [0x514C445043323032]
    st2 = [0x514C445043323033]
    require(qv.xorshift64(st1) != qv.xorshift64(st2), "M22 seed sensitivity failed")
    null_small = qv.run_matched_null_control(seed=0x514C445043323032, trials=5)
    require(null_small["unstructured_sparse_n144_w6"]["css_orthogonal_count"] == 0, "M22 unstruct failed")
    require(null_small["uniform_cyclic_Z72_n144_w6"]["css_orthogonal_count"] == 5, "M22 cyclic orth failed")
    killed += 1

    # M23: Coupler Scenario A reciprocity breaking mutant
    Y_PP_asym = [[qv.qi_zero() for _ in range(6)] for _ in range(6)]
    for i in range(6):
        Y_PP_asym[i][i] = qv.qi_make(qv.q_norm(1, 2), qv.q_norm(1, 4))
    Y_PP_asym[0][1] = qv.qi_make(qv.q_zero(), qv.q_norm(1, 16))
    sa_asym = qv.verify_coupler_scenario_a(Y_PP=Y_PP_asym)
    require(not sa_asym["reciprocity_exact"], "M23 mutant survived")
    killed += 1

    # M24: Coupler Scenario A active negative-resistance mutant breaks passivity while preserving Cayley
    Y_PP_act = [[qv.qi_zero() for _ in range(6)] for _ in range(6)]
    for i in range(6):
        re_diag = qv.q_norm(-1, 2) if i == 0 else qv.q_norm(1, 2)
        Y_PP_act[i][i] = qv.qi_make(re_diag, qv.q_norm(1, 4))
    sa_act = qv.verify_coupler_scenario_a(Y_PP=Y_PP_act)
    require(sa_act["cayley_identity_exact"] and (not sa_act["strictly_passive"]), "M24 mutant survived")
    killed += 1

    # M25: Coupler Scenario A singular internal mode matrix rejected
    Y_II_sing = [[qv.qi_zero(), qv.qi_zero()], [qv.qi_zero(), qv.qi_zero()]]
    sa_sing = qv.verify_coupler_scenario_a(Y_II=Y_II_sing)
    require((not sa_sing["y_ii_invertible"]) and (not sa_sing["strictly_passive"]), "M25 mutant survived")
    killed += 1

    # M26: Coupler Scenario B hardware IEEE-754 FPU cross-check + precision-scale mutant
    sb = qv.verify_coupler_scenario_b()
    require(sb["divergence_certified"], "M26 baseline failed")
    p27 = 1 << 27
    m26 = 1 << 26
    hw_1 = float(1)
    hw_2 = float(2)
    hw_y12 = operator.truediv(float(p27 - 1), float(p27))
    hw_ypp00 = operator.truediv(float(2 * m26 + 1), float(2))
    hw_ypp01 = operator.truediv(float(-4 * m26 + 3), float(4))
    hw_det = operator.sub(operator.mul(hw_1, hw_1), operator.mul(hw_y12, hw_y12))
    hw_h00 = operator.sub(operator.mul(hw_2, hw_ypp00), operator.mul(hw_2, operator.truediv(hw_1, hw_det)))
    hw_h01 = operator.add(operator.mul(hw_2, hw_ypp01), operator.mul(hw_2, operator.truediv(hw_y12, hw_det)))
    hw_deth = operator.sub(operator.mul(hw_h00, hw_h00), operator.mul(hw_h01, hw_h01))
    require(f64_hex_hw(hw_det) == sb["f64_det_y_ii_hex"], "M26 hw det mismatch")
    require(f64_hex_hw(hw_h00) == sb["f64_h00_hex"], "M26 hw h00 mismatch")
    require(f64_hex_hw(hw_h01) == sb["f64_h01_hex"], "M26 hw h01 mismatch")
    require(f64_hex_hw(hw_deth) == sb["f64_det_h_hex"], "M26 hw deth mismatch")
    sb_small = qv.verify_coupler_scenario_b(p27_exp=10, m26_exp=9)
    require((not sb_small["f64_false_passive"]) and (not sb_small["divergence_certified"]), "M26 scale mutant survived")
    killed += 1

    # M27: Coupler Scenario C hardware IEEE-754 FPU cross-check + det!=0 perturbation mutant
    sc = qv.verify_coupler_scenario_c()
    require(sc["divergence_certified"], "M27 baseline failed")
    hw_49 = float(49)
    hw_a00 = operator.truediv(float(9), hw_49)
    hw_a01 = operator.truediv(float(15), hw_49)
    hw_a11 = operator.truediv(float(25), hw_49)
    hw_detc = operator.sub(operator.mul(hw_a01, hw_a01), operator.mul(hw_a00, hw_a11))
    require(f64_hex_hw(hw_detc) == sc["f64_det_y_ii_re_hex"], "M27 hw detc mismatch")
    require(sc["f64_det_y_ii_re_hex"] == "bc70000000000000", "M27 expected -2^-56 hex")
    sc_pert = qv.verify_coupler_scenario_c(num00=10)
    require((not sc_pert["exact_pole_detected"]) and (not sc_pert["divergence_certified"]), "M27 mutant survived")
    killed += 1

    # M28: Coupler Scenario C wrong null vector rejected
    sc_badv = qv.verify_coupler_scenario_c(vec=(5, -2))
    require((not sc_badv["exact_null_residual_zero"]) and (not sc_badv["exact_pole_detected"]), "M28 mutant survived")
    killed += 1

    # M29: Canonical JSON formatter round-trip identity & single-field tamper rejection
    cert_path = STUDY_DIR.joinpath("certificate.json")
    deep_path = STUDY_DIR.joinpath("deep_frontier_certificate.json")
    raw_cert = cert_path.read_text(encoding="utf-8")
    raw_deep = deep_path.read_text(encoding="utf-8")
    std_doc = json.loads(raw_cert)
    deep_doc = json.loads(raw_deep)
    require(qv.format_certificate_json(std_doc) == raw_cert, "M29 std canonical round-trip failed")
    require(qv.format_certificate_json(deep_doc) == raw_deep, "M29 deep canonical round-trip failed")
    tampered_doc = json.loads(raw_cert)
    tampered_doc["benchmarks"][0]["d_lb"] = 99
    require(qv.format_certificate_json(tampered_doc) != raw_cert, "M29 tamper rejection failed")
    killed += 1

    # M30: Cross-certificate integrity & Law-4 scope invariants across standard and deep JSONs
    require(std_doc["mode"] == "standard" and deep_doc["mode"] == "deep", "M30 mode mismatch")
    require(std_doc["orbit_symmetry_self_check"]["distances_agree"], "M30 orbit check failed")
    require(len(std_doc["farkas_impossibility_certificates"]) == 3, "M30 farkas count failed")
    for fcert in std_doc["farkas_impossibility_certificates"]:
        require(fcert["impossibility_certified"], f"M30 farkas uncertified: {fcert['name']}")
    require(std_doc["coupler_qi_certifier"]["scenario_a_weight6_check_star"]["strictly_passive"], "M30 Scen A failed")
    require(std_doc["coupler_qi_certifier"]["scenario_b_dyadic_false_passivity"]["divergence_certified"], "M30 Scen B failed")
    require(std_doc["coupler_qi_certifier"]["scenario_c_parasitic_resonance_pole"]["divergence_certified"], "M30 Scen C failed")

    exact_std = 0
    exact_deep = 0
    total_codes = 0
    for sec in ("benchmarks", "tier1_discoveries", "tier2_frontier"):
        require(len(std_doc[sec]) == len(deep_doc[sec]), f"M30 section length mismatch: {sec}")
        for cs, cd in zip(std_doc[sec], deep_doc[sec]):
            total_codes += 1
            require(cs["name"] == cd["name"], "M30 name mismatch")
            for rec in (cs, cd):
                require(rec["css_orthogonal"], f"M30 orth failed: {rec['name']}")
                require(rec["aut_orbits_verified"], f"M30 aut failed: {rec['name']}")
                require(rec["witness_x_verified"] and rec["witness_z_verified"], f"M30 witness failed: {rec['name']}")
                if rec["is_abelian_2bga"]:
                    require(rec["abelian_duality_map_verified"], f"M30 abelian map failed: {rec['name']}")
                if rec["distance_status"] == "EXACT_CERTIFIED":
                    require(rec["d_lb"] == rec["d_ub"], f"M30 exact status violation: {rec['name']}")
                else:
                    require(rec["distance_status"] == "UPPER_BOUND_WITNESS", f"M30 bad tag: {rec['name']}")
                    require(rec["d_lb"] < rec["d_ub"], f"M30 ub tag violation: {rec['name']}")
            require(cs["d_lb"] <= cd["d_lb"] <= cd["d_ub"] <= cs["d_ub"], f"M30 std/deep bracket violation: {cs['name']}")
            if cs["distance_status"] == "EXACT_CERTIFIED":
                exact_std += 1
            if cd["distance_status"] == "EXACT_CERTIFIED":
                exact_deep += 1
    require(total_codes == 29 and exact_std == 15 and exact_deep == 28, "M30 code counts mismatch")
    killed += 1

    return killed


def main(argv=None):
    args = sys.argv[1:] if argv is None else argv
    verbose = "--verbose" in args
    killed = run_all_mutants()
    require(killed == 30, f"Expected 30/30 mutants killed, got {killed}")
    if verbose:
        sys.stdout.write(f"ALL_{killed}_OF_{killed}_SEMANTIC_MUTANTS_KILLED=1\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
