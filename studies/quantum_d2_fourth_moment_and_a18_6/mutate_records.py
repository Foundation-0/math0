#!/usr/bin/env python3
"""Run certificate mutations and classifier controls against both verifiers."""
import argparse
import copy
import hashlib
import json
import sys
from collections import Counter
from fractions import Fraction as Fr
from pathlib import Path

BASE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(BASE))

import independent_oracle as oracle
import verify_quantum_d4_and_a18_6 as primary

TAG = "QD4-RECORDS-v1"
RECEIPT = "MUTATION_REPORT.json"
def bump_pair(cell):
    """Canonical [num, den] pair raised by exactly one."""
    v = Fr(cell[0], cell[1]) + 1
    return [v.numerator, v.denominator]


def bump_text(text):
    return str(Fr(text) + 1)


def ref_row(raw, n):
    for row in raw["quantum_refinements"]:
        if row["n"] == n:
            return row
    raise ValueError("row not found")


def det(raw, n):
    return raw["quantum_detect"][n]


# ------------------------------------------------------------- the mutants

def m01(raw):
    det(raw, 19)["dual"]["price1"] = bump_pair(det(raw, 19)["dual"]["price1"])


def m02(raw):
    det(raw, 19)["dual"]["energy"] = bump_pair(det(raw, 19)["dual"]["energy"])


def m03(raw):
    det(raw, 19)["dual"]["edge"] = bump_pair(det(raw, 19)["dual"]["edge"])


def m04(raw):
    det(raw, 19)["dual"]["even"] = bump_pair(det(raw, 19)["dual"]["even"])


def m05(raw):
    det(raw, 19)["dual"]["odd"] = bump_pair(det(raw, 19)["dual"]["odd"])


def m06(raw):
    det(raw, 19)["dual"]["p"] = bump_pair(det(raw, 19)["dual"]["p"])


def m07(raw):
    det(raw, 19)["dual"]["r"] = bump_pair(det(raw, 19)["dual"]["r"])


def m08(raw):
    det(raw, 19)["dual"]["lambda"] = bump_pair(det(raw, 19)["dual"]["lambda"])


def m09(raw):
    det(raw, 19)["dual"]["tangent"] = bump_pair(det(raw, 19)["dual"]["tangent"])


def m10(raw):
    det(raw, 19)["dual"]["cubic"] = bump_pair(det(raw, 19)["dual"]["cubic"])


def m11(raw):
    det(raw, 19)["dual"]["quartic"] = bump_pair(det(raw, 19)["dual"]["quartic"])


def m12(raw):
    det(raw, 19)["dual"]["root"] = bump_pair(det(raw, 19)["dual"]["root"])


def m13(raw):
    det(raw, 19)["dual"]["budget"] = bump_pair(det(raw, 19)["dual"]["budget"])


def m14(raw):
    det(raw, 19)["dual"]["spin"][0] += 1


def m15(raw):
    det(raw, 19)["theorem"]["K"] += 1


def m16(raw):
    det(raw, 19)["U"][0] -= 1


def m17(raw):
    cell = det(raw, 19)["gap"]
    value = Fr(cell[0] + 1, cell[1])
    cell[:] = [value.numerator, value.denominator]


def m18(raw):
    det(raw, 19)["blocks"][0]["gram"][0][0] = bump_pair(
        det(raw, 19)["blocks"][0]["gram"][0][0])


def m19(raw):
    gram = det(raw, 19)["blocks"][0]["gram"]
    gram[0][1] = bump_pair(gram[0][1])
    gram[1][0] = bump_pair(gram[1][0])


def m20(raw):
    gram = det(raw, 19)["blocks"][18]["gram"]
    gram[0][1] = bump_pair(gram[0][1])
    gram[1][0] = bump_pair(gram[1][0])


def m21(raw):
    det(raw, 21)["dual"]["price5"] = bump_pair(det(raw, 21)["dual"]["price5"])


def m22(raw):
    det(raw, 23)["dual"]["energy"] = bump_pair(det(raw, 23)["dual"]["energy"])


def m23(raw):
    det(raw, 25)["dual"]["price24"] = bump_pair(det(raw, 25)["dual"]["price24"])


def m24(raw):
    det(raw, 25)["theorem"]["d"] = 3


def m25(raw):
    ref_row(raw, 19)["K"] += 1


def m26(raw):
    ref_row(raw, 19)["gap"] = bump_text(ref_row(raw, 19)["gap"])


def m27(raw):
    ref_row(raw, 19)["dual"]["root"] = bump_text(ref_row(raw, 19)["dual"]["root"])


def m28(raw):
    ref_row(raw, 19)["dual"]["budget"] = bump_text(ref_row(raw, 19)["dual"]["budget"])


def m29(raw):
    ref_row(raw, 19)["dual"]["odd"] = bump_text(ref_row(raw, 19)["dual"]["odd"])


def m30(raw):
    ref_row(raw, 19)["dual"]["price3"] = bump_text(ref_row(raw, 19)["dual"]["price3"])


def m31(raw):
    ref_row(raw, 19)["scaled_floor"] += 1


def m32(raw):
    ref_row(raw, 21)["K"] += 1


def m33(raw):
    ref_row(raw, 23)["gap"] = bump_text(ref_row(raw, 23)["gap"])


def m34(raw):
    ref_row(raw, 25)["dual"]["tangent"] = bump_text(
        ref_row(raw, 25)["dual"]["tangent"])


def m35(raw):
    ref_row(raw, 25)["scaled_floor"] += 1


def m36(raw):
    ref_row(raw, 21)["dual"]["even"] = bump_text(ref_row(raw, 21)["dual"]["even"])


def m37(raw):
    doc = raw["classical_h2_18_6"]
    doc["matrices"]["P.0.0"][0][0] += 1


def m38(raw):
    doc = raw["classical_h2_18_6"]
    mat = doc["matrices"]["N.0.0"]
    mat[0][1] += 1
    mat[1][0] += 1


def m39(raw):
    raw["classical_h2_18_6"]["den"] += 1


def m40(raw):
    raw["classical_h2_18_6"]["lp_primal"][0] = bump_text(
        raw["classical_h2_18_6"]["lp_primal"][0])


def m41(raw):
    raw["classical_h2_18_6"]["lp_dual"][0] = bump_text(
        raw["classical_h2_18_6"]["lp_dual"][0])


def m42(raw):
    raw["classical_h2_18_6"]["statement"]["upper"] += 1


def m43(raw):
    raw["classical_h2_18_6"]["statement"]["bound"] = bump_text(
        raw["classical_h2_18_6"]["statement"]["bound"])


def m44(raw):
    raw["classical_h2_18_6"]["slacks"]["0.10.10.0"] = bump_text(
        raw["classical_h2_18_6"]["slacks"]["0.10.10.0"])


def m45(raw):
    raw["classical_h2_18_6"]["linear"][0] += 1


def m46(raw):
    raw["classical_h2_18_6"]["statement"]["params"][1] = 19


def m47(raw):
    raw["classical_h2_17_6_odd"]["cuts"]["O.1"] += 1


def m48(raw):
    raw["classical_h2_17_6_odd"]["cuts"]["O.2"] += 1


def m49(raw):
    raw["classical_h2_17_6_odd"]["cuts"]["S.14"] += 1


def m50(raw):
    raw["classical_h2_17_6_odd"]["cuts"]["T.6.10.12.0.6"] += 1


def m51(raw):
    raw["classical_h2_17_6_odd"]["matrices"]["P.0.0"][0][0] += 1


def m52(raw):
    mat = raw["classical_h2_17_6_odd"]["matrices"]["N.0.8"]
    mat[0][1] += 1
    mat[1][0] += 1


def m53(raw):
    raw["classical_h2_17_6_odd"]["statement"]["upper"] += 1


def m54(raw):
    raw["classical_h2_17_6_odd"]["den"] += 1


def m55(raw):
    raw["classical_h2_17_6_odd"]["lp_dual"][7] = bump_text(
        raw["classical_h2_17_6_odd"]["lp_dual"][7])


def m56(raw):
    raw["classical_h2_17_6_odd"]["slacks"]["0.10.10.0"] = bump_text(
        raw["classical_h2_17_6_odd"]["slacks"]["0.10.10.0"])


def m57(raw):
    raw["classical_h2_17_6_odd"]["cuts"]["O.13"] += 1


def m58(raw):
    raw["classical_h2_17_6_odd"]["statement"]["level"] = "base"


def m59(raw):
    raw["classical_h2_17_6_odd"]["statement"]["params"][1] = 18


def m60(raw):
    raw["classical_h2_17_6_odd"]["lp_primal"][0] = bump_text(
        raw["classical_h2_17_6_odd"]["lp_primal"][0])


MUTATIONS = [
    ("m01", "quantum n19 shell price1 coefficient +1", m01),
    ("m02", "quantum n19 shell energy weight +1", m02),
    ("m03", "quantum n19 shell edge weight +1", m03),
    ("m04", "quantum n19 even rate bound +1", m04),
    ("m05", "quantum n19 odd rate bound +1", m05),
    ("m06", "quantum n19 Young weight p +1", m06),
    ("m07", "quantum n19 Young weight r +1", m07),
    ("m08", "quantum n19 lambda multiplier +1", m08),
    ("m09", "quantum n19 tangent L +1", m09),
    ("m10", "quantum n19 cubic tangent scale +1", m10),
    ("m11", "quantum n19 quartic tangent scale +1", m11),
    ("m12", "quantum n19 lower square root +1", m12),
    ("m13", "quantum n19 budget multiplier +1", m13),
    ("m14", "quantum n19 spin multiplier +1", m14),
    ("m15", "quantum n19 excluded dimension K +1", m15),
    ("m16", "quantum n19 concluded ceiling U -1", m16),
    ("m17", "quantum n19 recorded D5 gap numerator +1 before reduction", m17),
    ("m18", "quantum n19 Gram block diagonal entry +1", m18),
    ("m19", "quantum n19 Gram block off-diagonal entry +1", m19),
    ("m20", "quantum n19 Young square off-diagonal entry +1", m20),
    ("m21", "quantum n21 shell price5 coefficient +1", m21),
    ("m22", "quantum n23 shell energy weight +1", m22),
    ("m23", "quantum n25 zero price24 coefficient +1", m23),
    ("m24", "quantum n25 certificate distance parameter d 2->3", m24),
    ("m25", "refinement n19 first excluded K +1", m25),
    ("m26", "refinement n19 recorded D4 gap +1", m26),
    ("m27", "refinement n19 recomputed root +1", m27),
    ("m28", "refinement n19 recomputed budget +1", m28),
    ("m29", "refinement n19 recomputed odd bound +1", m29),
    ("m30", "refinement n19 inherited price3 +1", m30),
    ("m31", "refinement n19 scaled gap floor +1", m31),
    ("m32", "refinement n21 first excluded K +1", m32),
    ("m33", "refinement n23 recorded D4 gap +1", m33),
    ("m34", "refinement n25 tangent L +1", m34),
    ("m35", "refinement n25 scaled gap floor +1", m35),
    ("m36", "refinement n21 even rate bound +1", m36),
    ("m37", "classical H2-18-6 coupled PSD diagonal entry +1", m37),
    ("m38", "classical H2-18-6 PSD matrix off-diagonal entry +1", m38),
    ("m39", "classical H2-18-6 common denominator +1", m39),
    ("m40", "classical H2-18-6 Krawtchouk LP primal coefficient +1", m40),
    ("m41", "classical H2-18-6 Krawtchouk LP dual coefficient +1", m41),
    ("m42", "classical H2-18-6 claimed upper bound +1", m42),
    ("m43", "classical H2-18-6 dual bound constant +1", m43),
    ("m44", "classical H2-18-6 recorded slack +1", m44),
    ("m45", "classical H2-18-6 LP row multiplier 0->1", m45),
    ("m46", "classical H2-18-6 length parameter n 18->19", m46),
    ("m47", "classical odd parity cut O.1 weight +1", m47),
    ("m48", "classical odd parity cut O.2 weight +1", m48),
    ("m49", "classical odd singleton cut S.14 weight +1", m49),
    ("m50", "classical odd Terwilliger triple cut weight +1", m50),
    ("m51", "classical odd coupled PSD diagonal entry +1", m51),
    ("m52", "classical odd PSD matrix off-diagonal entry +1", m52),
    ("m53", "classical odd claimed upper bound 340->341", m53),
    ("m54", "classical odd common denominator +1", m54),
    ("m55", "classical odd Krawtchouk LP dual coefficient +1", m55),
    ("m56", "classical odd recorded slack +1", m56),
    ("m57", "classical odd parity cut O.13 weight +1", m57),
    ("m58", "classical odd certificate level odd->base", m58),
    ("m59", "classical odd length parameter n 17->18", m59),
    ("m60", "classical odd Krawtchouk LP primal coefficient +1", m60),
]


# ------------------------------------------------------------------ runner

# Categories describe the changed field. A changed mathematical input may
# trigger a consistency check before the verifier reaches a feasibility check.
BINDING = {15, 24, 25, 32, 46, 58, 59}
CONSISTENCY = {16, 17, 26, 27, 28, 29, 30, 31, 33, 35, 36, 42, 43, 44, 53, 56}


def category(mid):
    index = int(mid[1:])
    if index in BINDING:
        return "theorem_binding"
    if index in CONSISTENCY:
        return "recorded_consistency"
    return "mathematical_input"


def classify(verifier, rejection, raw):
    try:
        verifier(raw)
    except rejection as exc:
        return {"status": "killed", "reason": str(exc), "exception": type(exc).__name__}
    except Exception as exc:
        return {"status": "crash", "reason": str(exc), "exception": type(exc).__name__}
    return {"status": "survived", "reason": "", "exception": ""}


ROUTES = {"primary": primary, "oracle": oracle}


def check_both(raw):
    return {name: classify(module.verify_bundle, module.CertificateRejected, raw)
            for name, module in ROUTES.items()}


def run_one(raw, change):
    mutated = copy.deepcopy(raw)
    change(mutated)
    return check_both(mutated)


def rename(mapping, old, new):
    mapping[new] = mapping.pop(old)


def boundary_cases(raw):
    odd, direct = "classical_h2_17_6_odd", "classical_h2_18_6"
    cases = [
        ("witness", lambda data: data[odd]["statement"].update(witness="unverified")),
        ("missing_zero_blocks", lambda data: data[direct].update(
            matrices={k: v for k, v in data[direct]["matrices"].items() if any(map(any, v))})),
        ("matrix_alias", lambda data: rename(data[direct]["matrices"], "P.0.0", "P.0.00")),
        ("zero_weight_cut", lambda data: data[odd]["cuts"].update({"O.18": 0})),
        ("invalid_triple_anchor", lambda data: rename(
            data[odd]["cuts"], "T.6.10.12.0.6", "T.6.10.12.0.7")),
        ("swapped_classical_files", lambda data: data.update({odd: data[direct], direct: data[odd]})),
    ]
    return {label: run_one(raw, change) for label, change in cases}


def crash_controls(raw):
    records = {}
    for error in (ValueError, TypeError, KeyError, RuntimeError, ZeroDivisionError):
        # Inject at the same callable boundary used for real verifier failures.
        def injected(_):
            raise error("injected classifier control")

        records[error.__name__] = {
            name: classify(injected, module.CertificateRejected, raw)
            for name, module in ROUTES.items()
        }
    return records


def run_suite():
    raw = primary.load_raw()
    baseline = {name: "ok" if result["status"] == "survived" else result
                for name, result in check_both(raw).items()}
    records = [{"id": mid, "description": desc, "category": category(mid),
                "routes": run_one(raw, change)}
               for mid, desc, change in MUTATIONS]
    return baseline, records, boundary_cases(raw), crash_controls(raw)


def summarize(baseline, records, boundaries, controls):
    statuses = [outcome for record in records for outcome in record["routes"].values()]
    probe_statuses = [result for probe in boundaries.values() for result in probe.values()]
    injected = [result for probe in controls.values() for result in probe.values()]
    totals = Counter(record["category"] for record in records)
    return {
        "mutants": len(records),
        "category_totals": dict(sorted(totals.items())),
        "primary_semantic_kills": sum(r["routes"]["primary"]["status"] == "killed" for r in records),
        "oracle_semantic_kills": sum(r["routes"]["oracle"]["status"] == "killed" for r in records),
        "primary_survivors": sum(r["routes"]["primary"]["status"] == "survived" for r in records),
        "oracle_survivors": sum(r["routes"]["oracle"]["status"] == "survived" for r in records),
        "crashes": sum(result["status"] == "crash" for result in statuses + probe_statuses),
        "boundary_semantic_kills": sum(result["status"] == "killed" for result in probe_statuses),
        "injected_crashes": sum(result["status"] == "crash" for result in injected),
        "crash_as_kill": (sum(result["status"] == "killed" for result in injected)
                          + sum(result["status"] == "killed"
                                and result["exception"] != "CertificateRejected"
                                for result in statuses + probe_statuses)),
        "baseline": baseline,
    }


def passed(summary, records, controls):
    registered = [mid for mid, _, _ in MUTATIONS]
    observed = [r["id"] for r in records]
    gap_outcomes = next((r["routes"] for r in records if r["id"] == "m17"), {})
    gap_reasons = {route: outcome["reason"] for route, outcome in gap_outcomes.items()}
    return (len(set(registered)) == 60 and observed == registered
            and summary["mutants"] == 60
            and summary["primary_semantic_kills"] == summary["oracle_semantic_kills"] == 60
            and summary["primary_survivors"] == summary["oracle_survivors"] == 0
            and summary["baseline"] == dict.fromkeys(ROUTES, "ok")
            and summary["crashes"] == summary["crash_as_kill"] == 0
            and summary["boundary_semantic_kills"] == 12
            and summary["injected_crashes"] == 10
            and gap_reasons == {"primary": "D5 numerical gap mismatch",
                                "oracle": "D5 computed gap differs from record"}
            and all(result["exception"] == error
                    for error, outcomes in controls.items() for result in outcomes.values()))


def render(summary, records):
    lines = ["mutation suite: certificate input changes against both verifiers"]
    for record in records:
        primary_result, oracle_result = (record["routes"][name] for name in ROUTES)
        lines.append(f"{record['id']} {primary_result['status']}/{oracle_result['status']} "
                     f"[{record['category']}] {record['description']} :: {primary_result['reason']}")
    for key in ("mutants", "primary_semantic_kills", "oracle_semantic_kills", "crashes",
                "primary_survivors", "oracle_survivors", "boundary_semantic_kills",
                "injected_crashes", "crash_as_kill"):
        lines.append(f"{key}={summary[key]}")
    for label, count in summary["category_totals"].items():
        lines.append(f"{label}={count}")
    lines.append("PASS mutations")
    return "\n".join(lines) + "\n"


def main(argv):
    parser = argparse.ArgumentParser()
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check", action="store_true")
    modes.add_argument("--write", action="store_true")
    modes.add_argument("--emit-receipt", action="store_true", help=argparse.SUPPRESS)
    mode = parser.parse_args(argv[1:])
    baseline, records, boundaries, controls = run_suite()
    summary = summarize(baseline, records, boundaries, controls)
    if not passed(summary, records, controls):
        raise ValueError(f"mutation suite criteria failed: {summary}")
    text = render(summary, records)
    receipt = {
        "schema": TAG, "kind": "mutation_report", "summary": summary,
        "mutants": records, "boundary_probes": boundaries, "crash_controls": controls,
        "stdout_sha256": hashlib.sha256(text.encode("ascii")).hexdigest(),
    }
    payload = (json.dumps(receipt, sort_keys=True, indent=2) + "\n").encode("ascii")
    path = BASE.joinpath(RECEIPT)
    if mode.write:
        path.write_bytes(payload)
    elif mode.emit_receipt:
        sys.stdout.buffer.write(text.encode("ascii") + b"\n" + payload)
        return
    elif path.read_bytes() != payload:
        raise ValueError("stored mutation receipt differs from the live run")
    sys.stdout.write(text)


if __name__ == "__main__":
    try:
        main(sys.argv)
    except (ValueError, OSError, primary.CertificateRejected) as exc:
        sys.stderr.write(f"FAIL mutations: {exc}\n")
        sys.exit(1)
