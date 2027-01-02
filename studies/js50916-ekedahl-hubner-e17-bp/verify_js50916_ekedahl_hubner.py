#!/usr/bin/env python3
"""Finite integer and rational corroboration for standalone arithmetic statements. Legacy output names do not establish external source correspondence, geometry or an erratum."""

import ast
import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path


CHECK_COUNT = 0


def check(condition, label):
    global CHECK_COUNT
    if not condition:
        raise SystemExit("FAIL: " + label)
    CHECK_COUNT += 1


def nat_sub(a, b):
    if a >= b:
        return a - b
    return 0


def mat_mul(a, b):
    return (
        a[0] * b[0] + a[1] * b[2],
        a[0] * b[1] + a[1] * b[3],
        a[2] * b[0] + a[3] * b[2],
        a[2] * b[1] + a[3] * b[3],
    )


def mat_smul(s, a):
    return tuple(s * x for x in a)


def mat_mod_eq(m, a, b):
    return all(x % m == y % m for x, y in zip(a, b))


def fact(n):
    result = 1
    for k in range(2, n + 1):
        result *= k
    return result


def p_seq(d):
    return 3 * 2 ** nat_sub(2 * d, 1) * d * fact(d)


def lag_count(n):
    result = 1
    for k in range(1, n + 1):
        result *= 2 ** k + 1
    return result


def bp_floor_term(p, n, i):
    return (p ** i - 1) * (n // p ** (2 * i))


def bp_floor_sum(p, n, k):
    return sum(bp_floor_term(p, n, i) for i in range(1, k + 1))


def bp_div_sum(p, n, k):
    return sum(n // p ** i for i in range(1, k + 1))


def bp_term(p, n, i):
    return 2 * (p ** i - 1) * (p - 1 + n // p ** (2 * i))


def bp_degree_sum(p, n, k):
    return sum(bp_term(p, n, i) for i in range(1, k + 1))


def bp_degree(p, n):
    return bp_degree_sum(p, n, nat_sub(n, 1))


def bp_floor(p, n):
    return bp_floor_sum(p, n, nat_sub(n, 1))


def hubner_denom(y1, y2, y3, u1, u2, u3):
    return u2 * u3 * y2 * y3 + u1 * u3 * y1 * y3 + u1 * u2 * y1 * y2


def fractional(values):
    return tuple(Fraction(x) for x in values)


def verify_ekedahl():
    eye = (1, 0, 0, 1)
    zero = (0, 0, 0, 0)
    shear_a = (1, 1, 0, 1)
    shear_b = (1, 0, 1, 1)
    cases = 0
    for p in range(2, 34):
        m = p ** 2
        f = eye
        v = mat_smul(p, eye)
        d = mat_smul(p, eye)
        eta = mat_smul(nat_sub(p ** 2, p), eye)
        check(p < m, "ekedahl p less than p squared")
        check(nat_sub(p ** 2, p) == p * (p - 1), "ekedahl eta factor")
        check(mat_mod_eq(m, mat_mul(f, v), v), "ekedahl FV")
        check(mat_mod_eq(m, mat_mul(v, f), v), "ekedahl VF")
        check(mat_mod_eq(m, mat_mul(d, d), zero), "ekedahl dd")
        check(mat_mod_eq(m, mat_mul(d, f), mat_mul(f, d)), "ekedahl dF commutes")
        check(
            mat_mod_eq(m, mat_mul(v, d), mat_mul(mat_smul(p, d), v)),
            "ekedahl Vd relation",
        )
        check(mat_mod_eq(m, mat_smul(p, eta), zero), "ekedahl eta torsion")
        check(not mat_mod_eq(m, eta, zero), "ekedahl eta nonzero")
        check(
            not mat_mod_eq(m, mat_mul(d, f), mat_mul(mat_smul(p, f), d)),
            "ekedahl dF inequality",
        )
        check(
            not mat_mod_eq(m, mat_mul(shear_a, shear_b), mat_mul(shear_b, shear_a)),
            "ekedahl shear noncommutativity",
        )
        cases += 1
    return cases


def verify_composite():
    expected = (6, 96, 1728, 36864, 921600, 26542080)
    check(tuple(p_seq(d) for d in range(1, 7)) == expected, "composite exact samples")
    cases = 0
    for d in range(0, 13):
        value = p_seq(d)
        check(fact(d) > 0, "factorial positive")
        check(value % 3 == 0, "composite divisibility by three")
        if d >= 1:
            factor = 3 * 2 ** (d - 1) * d * fact(d)
            check(value == factor * 2 ** d, "composite exact factorization")
            check(value > 0, "composite positive")
            check(value % 2 == 0, "composite divisibility by two")
            check(value % 6 == 0, "composite divisibility by six")
            check(value >= 6, "composite lower bound")
            check(value // 2 >= 2 and 2 * (value // 2) == value, "composite witness")
            cases += 1
    return cases


def verify_lagrangian():
    check(tuple(lag_count(n) for n in range(1, 5)) == (3, 15, 135, 2295), "lagrangian values")
    check(15 * 2295 == 34425, "lagrangian degree product")
    cases = 0
    for n in range(0, 11):
        value = lag_count(n)
        check(value % 2 == 1, "lagrangian oddness")
        if n >= 1:
            check(value % 3 == 0, "lagrangian divisibility by three")
            cases += 1
    product = 1 * 1 * 2 * 4
    check(product == 8, "polarization product")
    check(product != 64 and 2 ** 6 == 64, "polarization obstruction")
    squared_cases = 0
    for d1 in range(9):
        for d2 in range(9):
            for d3 in range(9):
                for d4 in range(9):
                    if d1 * d2 * d3 * d4 == 8:
                        check((d1 * d2 * d3 * d4) ** 2 == 64, "polarization squared product")
                        squared_cases += 1
    check(squared_cases > 0, "polarization squared witnesses present")
    return cases, squared_cases


def verify_bp_and_erratum():
    cases = 0
    for p in range(2, 9):
        for n in range(0, 18):
            for k in range(0, 7):
                check(
                    bp_floor_sum(p, n, k) <= bp_div_sum(p, n, k),
                    "BP floor sum bound",
                )
                check(
                    bp_div_sum(p, n, k + 1)
                    == n // p + bp_div_sum(p, n // p, k),
                    "BP division sum recurrence",
                )
                check(
                    bp_degree_sum(p, n, k) + 2 * ((p - 1) * (k + 1)) + 2
                    == 2 * p ** (k + 1) + 2 * bp_floor_sum(p, n, k),
                    "BP degree sum identity",
                )
                for i in range(0, 7):
                    check(
                        bp_floor_term(p, n, i) <= n // p ** i,
                        "BP floor term bound",
                    )
                if n < p:
                    check(bp_div_sum(p, n, k) == 0, "BP small division sum")
                if n >= 1 and k >= 1:
                    check(bp_div_sum(p, n, k) < n, "BP strict division sum bound")
                if n >= 1:
                    check(
                        bp_degree(p, n) + 2 * ((p - 1) * n) + 2
                        == 2 * p ** n + 2 * bp_floor(p, n),
                        "BP degree identity",
                    )
                    check(bp_floor(p, n) < n, "BP floor strict bound")
                    check(bp_floor(p, n) < (p - 1) * n, "BP floor target bound")
                    check(bp_degree(p, n) < 2 * (p ** n - 1), "BP degree inequality")
                    cases += 1
    check(
        tuple(bp_degree(2, n) for n in range(1, 6)) == (0, 2, 8, 24, 54),
        "BP exact degree samples",
    )
    erratum_cases = 0
    for p in range(2, 21):
        printed = 3
        power_chain_height = 4
        index_height = 4
        check(printed != power_chain_height, "erratum exponent mismatch")
        check(p ** printed != p ** power_chain_height, "erratum power mismatch")
        check(p ** (2 * 2) == p ** index_height, "erratum rank exponent")
        erratum_cases += 1
    return cases, erratum_cases


def verify_hubner():
    y_values = (
        fractional((1, 1, 1)),
        fractional((2, 3, Fraction(1, 2))),
        fractional((5, Fraction(1, 3), 2)),
        fractional((Fraction(1, 4), 3, Fraction(2, 5))),
    )
    u_values = (
        fractional((1, 1, 1)),
        fractional((0, 1, 1)),
        fractional((1, 0, 1)),
        fractional((1, 1, 0)),
        fractional((0, Fraction(1, 2), Fraction(1, 3))),
        fractional((Fraction(1, 2), 0, Fraction(2, 3))),
        fractional((Fraction(1, 3), Fraction(1, 2), 0)),
        fractional((0, 0, 1)),
    )
    denominator_cases = 0
    for y1, y2, y3 in y_values:
        for u1, u2, u3 in u_values:
            value = hubner_denom(y1, y2, y3, u1, u2, u3)
            nondeg = u1 * u2 + u1 * u3 + u2 * u3
            if nondeg > 0:
                check(value > 0, "Hubner denominator positivity")
                denominator_cases += 1
            else:
                check(value == 0, "Hubner degenerate denominator")
            check(
                hubner_denom(y2, y1, y3, u2, u1, u3) == value,
                "Hubner permutation symmetry",
            )
    scalar_values = tuple(
        Fraction(x) for x in (-2, -1, 0, Fraction(1, 3), Fraction(1, 2), 1, 2)
    )
    substitution_cases = 0
    for y1, y2, y3 in y_values:
        for s in scalar_values:
            for t in scalar_values:
                left = (
                    (1 - s) * t * (1 - t) * y2 * y3
                    + s * t * (1 - t) * y1 * y3
                    + s * (1 - s) * t * t * y1 * y2
                )
                right = t * (
                    (1 - t) * ((1 - s) * y2 + s * y1) * y3
                    + t * (s * (1 - s)) * y1 * y2
                )
                check(left == right, "Hubner substitution identity")
                substitution_cases += 1
    antitone_cases = 0
    for a1 in fractional((0, Fraction(1, 2), 2)):
        for a2 in fractional((-1, 0, 2)):
            for a3 in fractional((-1, 0, 2)):
                for y1, y1_next in tuple(
                    fractional(pair)
                    for pair in ((-1, 0), (0, Fraction(1, 2)), (Fraction(1, 3), 2))
                ):
                    for y2, y3 in ((Fraction(1, 2), Fraction(2)), (Fraction(3), Fraction(1, 3))):
                        left = (a1 * y2 * y3 + a2 * y1_next * y3 + a3 * y1_next * y2) * y1
                        right = (a1 * y2 * y3 + a2 * y1 * y3 + a3 * y1 * y2) * y1_next
                        check(left <= right, "Hubner antitone bound")
                        check(right - left == y2 * y3 * a1 * (y1_next - y1), "Hubner antitone difference")
                        antitone_cases += 1
    envelope_cases = 0
    for y1, y2, _ in y_values:
        for s in fractional((0, Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), 1)):
            a_cleared = (1 - s) * y2 + s * y1
            check(y1 * y2 <= a_cleared * max(y1, y2), "Hubner A envelope bound")
            check(4 * s * (1 - s) <= 1, "Hubner B envelope bound")
            check(1 - 4 * s * (1 - s) == (2 * s - 1) ** 2, "Hubner B square identity")
            envelope_cases += 1
    for s in scalar_values:
        check(4 * s * (1 - s) <= 1, "Hubner universal B sample")
        check(1 - 4 * s * (1 - s) == (2 * s - 1) ** 2, "Hubner universal B square sample")
    collapse_cases = 0
    previous = None
    for k in range(0, 13):
        for a1, a2, a3 in (
            (Fraction(0), Fraction(0), Fraction(1)),
            (Fraction(1, 2), Fraction(0), Fraction(2)),
            (Fraction(0), Fraction(1, 3), Fraction(1, 2)),
            (Fraction(2), Fraction(3), Fraction(1, 4)),
        ):
            scale = a3 * 4 ** k
            denom = a1 + a2 + scale
            check(denom > 0 and scale <= denom, "Hubner pointwise collapse")
            check(0 < 1 / denom <= 1 / scale, "Hubner reciprocal collapse")
            collapse_cases += 1
        family_value = Fraction(1, 4 ** k)
        check(family_value > 0, "Hubner infimum family positivity")
        if previous is not None:
            check(family_value < previous, "Hubner infimum family decrease")
        previous = family_value
    for epsilon in fractional((1, Fraction(1, 10), Fraction(1, 1000), Fraction(1, 1000000))):
        check(
            any(Fraction(1, 4 ** k) < epsilon for k in range(0, 65)),
            "Hubner infimum family epsilon witness",
        )
    return denominator_cases, substitution_cases, antitone_cases, envelope_cases, collapse_cases


def source_audit():
    study_dir = Path(__file__).resolve().parent
    lean_path = study_dir / "Js50916Core.lean"
    verifier_path = Path(__file__).resolve()
    lean_bytes = lean_path.read_bytes()
    verifier_bytes = verifier_path.read_bytes()
    lean_text = lean_bytes.decode("utf-8")
    verifier_text = verifier_bytes.decode("utf-8")
    tree = ast.parse(verifier_text, filename=str(verifier_path))
    float_literals = [
        node for node in ast.walk(tree)
        if isinstance(node, ast.Constant) and type(node.value) is float
    ]
    bare_asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    float_calls = [
        node for node in ast.walk(tree)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float"
    ]
    check(not float_literals, "verifier float literals")
    check(not bare_asserts, "verifier bare asserts")
    check(not float_calls, "verifier float calls")
    theorem_names = re.findall(r"(?m)^\s*(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)", lean_text)
    theorem_count = len(re.findall(r"(?m)^\s*(?:theorem|lemma)\b", lean_text))
    check(theorem_count == len(theorem_names), "Lean theorem count")
    required = {
        "ek_eta_torsion", "ek_shear_noncomm", "pSeq_composite",
        "polarization_product_obstruction", "bpDegree_lt", "rw_erratum_witness",
        "hubner_denom_cleared_pos", "hubner_denom_antitone_cleared",
        "hubner_A_bound_cleared", "hubner_B_bound_cleared",
        "hubner_permutation_symmetry", "hubner_pointwise_collapse",
    }
    check(required.issubset(set(theorem_names)), "Lean component coverage")
    check(not re.search(r"(?m)^\s*import\b", lean_text), "Lean imports")
    check(lean_text.rstrip().endswith("end Js50916Core"), "Lean namespace ending")
    return theorem_count, hashlib.sha256(lean_bytes).hexdigest(), hashlib.sha256(verifier_bytes).hexdigest()


def main():
    theorem_count, lean_sha256, verifier_sha256 = source_audit()
    ekedahl_cases = verify_ekedahl()
    composite_cases = verify_composite()
    lagrangian_cases, squared_cases = verify_lagrangian()
    bp_cases, erratum_cases = verify_bp_and_erratum()
    hubner_cases = verify_hubner()
    summary = {
        "status": "PASS",
        "theorem_count": theorem_count,
        "check_count": CHECK_COUNT,
        "components": {
            "ekedahl_cases": ekedahl_cases,
            "composite_cases": composite_cases,
            "lagrangian_cases": lagrangian_cases,
            "polarization_squared_cases": squared_cases,
            "bp_cases": bp_cases,
            "erratum_cases": erratum_cases,
            "hubner_denominator_cases": hubner_cases[0],
            "hubner_substitution_cases": hubner_cases[1],
            "hubner_antitone_cases": hubner_cases[2],
            "hubner_envelope_cases": hubner_cases[3],
            "hubner_collapse_cases": hubner_cases[4],
        },
        "lean_sha256": lean_sha256,
        "verifier_sha256": verifier_sha256,
        "float_literals": 0,
        "bare_asserts": 0,
    }
    canonical = json.dumps(summary, sort_keys=True, separators=(",", ":")).encode("utf-8")
    summary["receipt_sha256"] = hashlib.sha256(canonical).hexdigest()
    print(json.dumps(summary, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
