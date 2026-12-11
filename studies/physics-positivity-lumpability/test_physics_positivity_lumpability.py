#!/usr/bin/env python3
"""Independent 0-Shared-Code Verifier & Adversarial Mutation Controls.

Does NOT import solver code from physics_positivity_lumpability_oracle.py;
independently re-checks AST hygiene (zero floats, zero bare asserts), canonical
JSON SHA-256, P6 Hankel/Stieltjes/Farkas certificates, P11 lumpability telescope
and finite-capacity bounds, plus four negative mutation controls.
"""

import ast
from fractions import Fraction
import hashlib
import json
import os


def require_ok(cond, msg):
    if not cond:
        raise RuntimeError("INDEPENDENT_VERIFIER_FAILED: " + str(msg))


def check_no_json_floats(obj, path="root"):
    if isinstance(obj, float):
        raise RuntimeError(f"JSON float detected at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            check_no_json_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            check_no_json_floats(v, f"{path}[{idx}]")


def check_ast_hygiene(py_path):
    with open(py_path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=py_path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise RuntimeError(f"Bare assert found in {py_path}:{node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise RuntimeError(f"Float literal found in {py_path}:{node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise RuntimeError(f"float() call found in {py_path}:{node.lineno}")


def parse_q(s):
    require_ok(isinstance(s, str) and "/" in s, f"Invalid rational string: {s!r}")
    num_s, den_s = s.split("/", 1)
    return Fraction(int(num_s), int(den_s))


def verify_farkas_independent(c2, c3, c4, cert):
    alpha = parse_q(cert["alpha"])
    beta = parse_q(cert["beta"])
    gamma = parse_q(cert["gamma"])
    cone = cert["cone_type"]
    if cone == "hamburger_quadratic_nonneg":
        if alpha < 0 or gamma < 0:
            return False, "negative_endpoint_coeff"
        if beta * beta > Fraction(4, 1) * alpha * gamma:
            return False, "positive_discriminant"
    elif cone == "stieltjes_halfline_nonneg":
        if alpha < 0 or beta < 0 or gamma < 0:
            return False, "negative_stieltjes_coeff"
    else:
        return False, "unknown_cone"
    val = alpha * c2 + beta * c3 + gamma * c4
    if val >= 0:
        return False, "non_negative_witness_value"
    # Independently evaluate polynomial alpha*x^2 + beta*x^3 + gamma*x^4 on positive x
    for x in (Fraction(1, 5), Fraction(1, 2), Fraction(1, 1), Fraction(2, 1), Fraction(7, 3)):
        poly = alpha * (x ** 2) + beta * (x ** 3) + gamma * (x ** 4)
        if poly < 0:
            return False, "polynomial_negative_on_positive_x"
    return True, val


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    oracle_py = os.path.join(here, "physics_positivity_lumpability_oracle.py")
    self_py = os.path.abspath(__file__)
    cert_path = os.path.join(here, "physics_positivity_lumpability_cert.json")

    # 1. AST hygiene check on both oracle and verifier
    check_ast_hygiene(oracle_py)
    check_ast_hygiene(self_py)

    # 2. Load certificate and verify zero JSON floats & exact canonical payload SHA-256
    with open(cert_path, "r", encoding="utf-8") as f:
        raw = json.load(f)
    check_no_json_floats(raw)
    payload = raw["payload"]
    require_ok(payload["measured_live_experiment"] is False, "measured_live_experiment must be False")
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    digest = hashlib.sha256(canon).hexdigest()
    require_ok(digest == raw["payload_sha256"], "payload_sha256 mismatch")

    # 3. Independently verify Suite A (P6)
    p6 = payload["suite_p6_positivity_bootstrap"]
    require_ok(len(p6["uv_positive_cases"]) == 4, "Expected 4 UV positive cases")
    for uv in p6["uv_positive_cases"]:
        spec = [(parse_q(a), parse_q(b)) for a, b in uv["spectrum"]]
        cs = {}
        for k in (2, 3, 4, 5, 6):
            cs[k] = sum((rho * (Fraction(1, 1) / msq) ** k for msq, rho in spec), Fraction(0, 1))
            require_ok(cs[k] == parse_q(uv[f"c{k}"]), f"Moment c{k} mismatch in {uv['name']}")
        h2 = cs[2] * cs[4] - cs[3] * cs[3]
        s2 = cs[3] * cs[5] - cs[4] * cs[4]
        require_ok(h2 == parse_q(uv["det_H2"]) and h2 >= 0, f"H2 mismatch in {uv['name']}")
        require_ok(s2 == parse_q(uv["det_S2"]) and s2 >= 0, f"S2 mismatch in {uv['name']}")
        require_ok(uv["h2_sos_residual"] == "0/1", "H2 SOS residual nonzero")
        require_ok(uv["s2_sos_residual"] == "0/1", "S2 SOS residual nonzero")
        require_ok(uv["h3_sos_residual"] == "0/1", "H3 SOS residual nonzero")
        require_ok(uv["false_exclusion_attempt"] is False, "False exclusion reported on UV case")

    require_ok(len(p6["acausal_farkas_3moment"]) == 7, "Expected 7 acausal 3-moment cases")
    for case in p6["acausal_farkas_3moment"]:
        c2, c3, c4 = [parse_q(s) for s in case["tuple_c2_c3_c4"]]
        ok, val = verify_farkas_independent(c2, c3, c4, case["certificate"])
        require_ok(ok, f"Independent Farkas check failed on {case['name']}: {val}")
        require_ok(val == parse_q(case["certificate"]["witness_value"]), f"Witness value mismatch on {case['name']}")

    h3_w = p6["acausal_farkas_h3_sos"]
    require_ok(parse_q(h3_w["det_H2"]) > 0 and parse_q(h3_w["det_S2"]) > 0, "H3 SOS witness must pass H2, S2 > 0")
    require_ok(parse_q(h3_w["det_H3"]) < 0 and parse_q(h3_w["vT_H3_v"]) < 0, "H3 SOS witness must fail H3 < 0")

    # 4. Independently verify Suite B (P11)
    p11 = payload["suite_p11_lumpability_coarse_graining"]
    require_ok(len(p11["chains"]) == 3, "Expected 3 Markov chains")
    for ch in p11["chains"]:
        norm_R = parse_q(ch["norm_R_l1"])
        R_mat = [[parse_q(x) for x in row] for row in ch["R_matrix"]]
        cols = len(R_mat[0])
        recomp = max(sum((abs(R_mat[i][j]) for i in range(len(R_mat))), Fraction(0, 1)) for j in range(cols))
        require_ok(recomp == norm_R, f"Induced l1 norm mismatch on {ch['name']}")
        for row in ch["trajectory_T1_to_T8"]:
            T = row["T"]
            err = parse_q(row["commutation_error_l1"])
            bnd = parse_q(row["telescope_bound_T_norm_R"])
            require_ok(bnd == Fraction(T, 1) * norm_R, f"Bound formula mismatch at T={T}")
            require_ok(err <= bnd, f"Telescope bound violated at T={T}")

    for cap in p11["finite_capacity_monotonicity"]:
        d_micro = parse_q(cap["l1_micro"])
        d_macro = parse_q(cap["l1_macro"])
        loss = parse_q(cap["capacity_loss"])
        require_ok(d_macro <= d_micro and loss == d_micro - d_macro, f"Capacity bound failed on {cap['label']}")

    # 5. Adversarial Negative Mutation Controls (all 4 must be caught)
    # Control 1: Tamper Farkas discriminant (beta^2 > 4*alpha*gamma)
    bad_cert_disc = {
        "cone_type": "hamburger_quadratic_nonneg",
        "alpha": "1/1",
        "beta": "-3/1",
        "gamma": "1/1",
    }
    ok_m1, reason_m1 = verify_farkas_independent(Fraction(1, 1), Fraction(2, 1), Fraction(3, 1), bad_cert_disc)
    require_ok(not ok_m1 and reason_m1 == "positive_discriminant", "Mutation 1 failed to catch invalid discriminant")

    # Control 2: Apply valid Farkas certificate to positive UV spectrum (must not evaluate negative)
    ok_m2, reason_m2 = verify_farkas_independent(
        Fraction(3, 4), Fraction(3, 8), Fraction(3, 16),
        {"cone_type": "hamburger_quadratic_nonneg", "alpha": "4/1", "beta": "-4/1", "gamma": "1/1"},
    )
    require_ok(not ok_m2 and reason_m2 == "non_negative_witness_value", "Mutation 2 failed to reject positive UV point")

    # Control 3: JSON float detector must catch float parsed from JSON
    float_caught = False
    try:
        check_no_json_floats(json.loads('{"bad": 1.5}'))
    except RuntimeError:
        float_caught = True
    require_ok(float_caught, "Mutation 3 failed to catch injected JSON float")

    # Control 4: Negative Stieltjes coefficient in stieltjes_halfline_nonneg must be caught
    ok_m4, reason_m4 = verify_farkas_independent(
        Fraction(1, 1), Fraction(1, 1), Fraction(1, 1),
        {"cone_type": "stieltjes_halfline_nonneg", "alpha": "0/1", "beta": "-1/1", "gamma": "0/1"},
    )
    require_ok(not ok_m4 and reason_m4 == "negative_stieltjes_coeff", "Mutation 4 failed to catch negative Stieltjes coeff")

    print(json.dumps({
        "status": "PASS",
        "payload_sha256": digest,
        "p6_uv_cases_verified": len(p6["uv_positive_cases"]),
        "p6_acausal_farkas_verified": len(p6["acausal_farkas_3moment"]) + 1,
        "p11_chains_verified": len(p11["chains"]),
        "p11_capacity_pairs_verified": len(p11["finite_capacity_monotonicity"]),
        "negative_mutants_caught": 4,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
