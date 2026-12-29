#!/usr/bin/env python3
"""Grade F0-D1 with the pinned offline harness and verify the shipped verdict."""

from __future__ import annotations

import argparse
from dataclasses import replace
from fractions import Fraction as Q
from hashlib import sha256
from math import lcm
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import f0d1_exact_verifier as exact
from f0d1_exact_verifier import Claim, ErrorCode as Code, Frames, VerificationError, require


VENDOR = HERE / "vendor"
HELPERS = VENDOR / "counterfactual_harness"
HELPER_PINS = {
    "LICENSE": "08170992e0525ef66b8f9135cc81427ca0b667ef0ebb0f5ed34f40c31a36baf8",
    "__init__.py": "2595cdbd941fa1d191ee408e3d1a85e3c1916f6dc08dd6f894b22b9a0621dbb1",
    "__main__.py": "02b98e10eb345412a62def3e9b692e7f9a5f7079005effec5a3db986ec359e80",
    "atif.py": "1ed7386066b97f5e9137e5a5c0bb073a75501dd6a8e3e35ef787303735bf64b0",
    "cli.py": "7facbedfaaf050adfc26129c6268b046e8e275eca8d79ec8a1de047b70eaed5d",
    "core.py": "4180e2d0267758d22a83051a373b785301ee77bf2fc3257d3facc8a05e45cb8a",
    "gates.py": "d80f751180467fa43bb89ee1080bf32c1f3198518365894905f0d67e28bf011d",
    "perturb.py": "ea345c7cc5b16719ea3a7470338837628a5e7f47f495127bb8523c63ec1d3604",
    "prereq_dag.py": "af7e21443e2cc61d67271412d86a58e415d3f4695e84e37a929a6b27444b5bcd",
    "sandbox.py": "20872ac1261791eaa412466b9e80b46da4608bf46b1d1c4f946d568a43f1fbfb",
    "selftest.py": "b8ed24f13f413e733971c776adba28dffe84902250488cf65973af8bf7f5b18a",
}
VERDICT = HERE / "verdict_f0d1_fugacity.json"
EPS = Q(1, 20)
DECOY_RATIO = Q(1, 10)
SLICE_IDS = (
    "necessity_cubic",
    "mobius_repaired_certs",
    "newton_interpolation_replay",
    "unit_exchange_interval",
    "exhaustive_n5_census",
)
PERTURBATIONS = (
    "vertex_relabeling_K4_2K2",
    "demand_vector_reordering",
    "mobius_interval_bisection_equivariance",
    "cleared_denominator_rescaling",
)
EXPECTED_FRAMES = {
    "branch": 3,
    "census_direct": 9587,
    "census_orbit": 52,
    "census_representative": 13718,
    "cube_mobius": 16,
    "cube_newton": 16,
    "decoy": 5,
    "equivariance": 4,
    "necessity_endpoint": 2,
    "necessity_polynomial": 5,
    "positive_control": 4,
    "square_mobius": 115,
    "square_newton": 115,
    "two_branch": 2,
    "unit_endpoint": 2,
    "unit_mobius": 125,
    "unit_newton": 125,
}


def verify_helpers(root: Path = HELPERS) -> tuple[str, ...]:
    try:
        inventory = {path.name for path in root.iterdir()}
        require(inventory == HELPER_PINS.keys(), "helper inventory differs from the 11 pins",
                Code.HELPER_DIGEST_DRIFT)
        for name, digest in HELPER_PINS.items():
            path = root / name
            require(path.is_file() and not path.is_symlink() and sha256(path.read_bytes()).hexdigest() == digest,
                    f"pinned bytes differ for {name}", Code.HELPER_DIGEST_DRIFT)
    except OSError as exc:
        raise VerificationError(f"cannot read helper pins: {exc.strerror}", Code.HELPER_DIGEST_DRIFT) from None
    return tuple(sorted(HELPER_PINS))


def load_harness():
    verify_helpers()
    sys.path.insert(0, str(VENDOR))
    try:
        import counterfactual_harness as harness
    finally:
        sys.path.pop(0)
    require(Path(harness.__file__).resolve() == HELPERS / "__init__.py",
            "harness import did not resolve to the pinned package", Code.HELPER_DIGEST_DRIFT)
    for name, module in tuple(sys.modules.items()):
        if name.startswith("counterfactual_harness."):
            path = HELPERS / (name.rpartition(".")[2] + ".py")
            require(path.name in HELPER_PINS and Path(module.__file__).resolve() == path,
                    f"{name} did not resolve to a pinned helper", Code.HELPER_DIGEST_DRIFT)
    return harness


def check_changed(before: object, after: object, label: str) -> None:
    require(before != after, f"{label} left its input unchanged", Code.MISSING_EQUIVARIANCE_PERTURB)


def _partition_signature(graph: exact.Graph, r: tuple[int, ...]) -> tuple:
    values = tuple(exact.partition_functions(graph, r, ell)
                   for ell in (Q(1, 2), Q(1), Q(107, 100), exact.CENSUS_WEIGHT, Q(1069984, 10**6)))
    return sum(exact.caps(graph, r)), values


def _representatives() -> tuple[exact.Certificate, exact.Certificate]:
    rows = {cert.label: cert for cert in exact.certificates()}
    return rows["square", "fine", 2, 5, 3, (1, 1)], rows["cube", "coarse", 2, 4, 0]


def _points(cert: exact.Certificate) -> tuple[Q, ...]:
    a, b = cert.interval
    degree = len(cert.polynomial)-1
    return tuple(a+(b-a)*Q(i, degree+1) for i in range(degree+2))


def _read_clearance(coeffs: exact.Poly, interval: tuple[Q, Q], t: Q, degree: int,
                    multiplier: int = 1) -> Q:
    a, b = interval
    scale = multiplier * lcm(a.denominator, b.denominator)
    if t == b:
        return Q(coeffs[degree] if degree < len(coeffs) else 0, scale**degree)
    u = (t-a)/(b-t)
    return coeffs.evaluate(u)/(scale*(1+u))**degree


def check_equivariance_scores(scores: dict[str, Q]) -> None:
    require(tuple(scores) == PERTURBATIONS, "registered perturbation missing",
            Code.MISSING_EQUIVARIANCE_PERTURB)
    require(all(score == 1 for score in scores.values()), "perturbed evidence differs from baseline",
            Code.BAD_EQUIVARIANCE)


def equivariance_scores(baseline: dict, frames: Frames) -> dict[str, Q]:
    name, reorder, bisect, rescale = PERTURBATIONS
    model = exact.NecessityWitness()
    order = (7, 2, 5, 0, 4, 1, 6, 3)
    graph = model.graph.relabel(order)
    demands = tuple(model.demands[order.index(i)] for i in range(graph.n))
    check_changed(model.graph, graph, name)
    check_changed(model.demands, demands, name)

    edge_demands = (1, 3)
    reversed_demands = edge_demands[::-1]
    check_changed(edge_demands, reversed_demands, reorder)

    cert, other = _representatives()
    a, b = cert.interval
    middle = (a+b)/2
    left = replace(cert, interval=(a, middle))
    right = replace(cert, interval=(middle, b))
    check_changed(cert.interval, (left.interval, right.interval), bisect)
    parts = tuple((piece.interval, exact.certify(piece, Frames())) for piece in (left, right))
    degree = len(cert.polynomial)-1
    left_gap = _read_clearance(parts[0][1], parts[0][0], middle, degree)
    right_gap = _read_clearance(parts[1][1], parts[1][0], middle, degree)
    split_values = []
    for t in _points(cert):
        interval, coeffs = parts[0] if t <= middle else parts[1]
        split_values.append(_read_clearance(coeffs, interval, t, degree))

    before = exact.mobius_clear(other.polynomial, *other.interval)
    factor = 7
    after = exact.mobius_clear(other.polynomial, *other.interval, multiplier=factor)
    check_changed(before, after, rescale)
    exact.check_mobius(after, rescale)
    exponent = len(other.polynomial)-1
    rescaled = tuple(Q(coefficient, factor**exponent) for coefficient in after)
    values = tuple(_read_clearance(after, other.interval, t, exponent, multiplier=factor) for t in _points(other))

    scores = {
        name: Q(_partition_signature(graph, demands) == baseline[name]),
        reorder: Q(_partition_signature(exact.K2, reversed_demands) == baseline[reorder]),
        bisect: Q(left_gap == right_gap and tuple(split_values) == baseline[bisect]),
        rescale: Q((rescaled, values) == baseline[rescale]),
    }
    for label in scores:
        frames.mark("equivariance", label)
    return scores


def decoy_scores(frames: Frames) -> dict[str, Q]:
    lam = Q(107, 100)
    f, i = exact.partition_functions(exact.NECESSITY_GRAPH, exact.NECESSITY_DEMANDS, lam)
    buggy, repaired, reduced = exact.cube_bug_margins(exact.BUG_POINT)
    ki_f, ki_i = exact.partition_functions(exact.K1, (3,), Q(1, 2))
    f4, i4 = exact.partition_functions(exact.K4, (2, 2, 2, 2), Q(1))
    f2, i2 = exact.partition_functions(exact.K2, (1, 3), Q(1))
    scores = {
        "above_critical_fugacity": Q(f <= i),
        "unrepaired_2_on_2_5_0": Q(not (buggy > 0 > repaired and reduced < 0)),
        "square_only_at_one_half": Q((Q(4, 3)**3)*ki_f**2 <= ki_i**2),
        "unit_base_below_K4": Q(f4 <= Q(121, 100)**4*i4),
        "unit_base_above_K2": Q(f2*Q(123, 100)**2 <= i2),
    }
    for name in scores:
        frames.mark("decoy", name)
    return scores


def control_scores(baseline: dict, frames: Frames) -> dict[str, Q]:
    left, right, split_y = baseline["split"]
    scores = {
        "cubic_witness_107_100": Q(baseline["necessity"][0] == Q(13803, 50000000)),
        "census_336535_exact": Q(baseline["census"]["labelled"] == exact.CENSUS_LABELLED
                                 and baseline["census"]["total"] == 336535),
        "repaired_2prime_split_11_10": Q(left == (Q(1), Q(11, 10)) and right == (Q(11, 10), Q(6, 5))
                                       and split_y > 0 and baseline["regression"][1] < 0),
        "unit_interval_sharp_endpoints": Q(baseline["unit"] == ((Q(11, 5), 4), (Q(2, 3), -2))),
    }
    for name in scores:
        frames.mark("positive_control", name)
    return scores


def verify_frame_counts(actual: dict[str, int]) -> None:
    changed = {key: (EXPECTED_FRAMES.get(key), actual.get(key))
               for key in sorted(EXPECTED_FRAMES.keys() | actual.keys())
               if type(actual.get(key)) is not int or EXPECTED_FRAMES.get(key) != actual.get(key)}
    require(not changed, f"expected and observed frame counts differ: {changed}", Code.DROPPED_FRAME)


def build_baseline(frames: Frames) -> dict:
    observed = {claim: exact.verify_claim(claim, witness, frames)
                for claim, witness in exact.witnesses().items()}
    cert, other = _representatives()
    rows = {row.label: row for row in exact.certificates()}
    left = rows["cube", "coarse", 2, 5, 0]
    right = rows["cube", "split_y", 2, 5, 0]
    relabel, reorder, bisect, rescale = PERTURBATIONS
    return {
        "necessity": observed[Claim.NECESSITY],
        "regression": observed[Claim.MOBIUS],
        "unit": observed[Claim.UNIT_INTERVAL],
        "two_branch": observed[Claim.TWO_BRANCH],
        "census": observed[Claim.CENSUS],
        "split": (left.interval, right.interval, right.polynomial.evaluate(exact.SPLIT)),
        relabel: _partition_signature(exact.NECESSITY_GRAPH, exact.NECESSITY_DEMANDS),
        reorder: _partition_signature(exact.K2, (1, 3)),
        bisect: tuple(cert.polynomial.evaluate(t) for t in _points(cert)),
        rescale: (exact.mobius_clear(other.polynomial, *other.interval),
                  tuple(other.polynomial.evaluate(t) for t in _points(other))),
    }


def build_verdict(harness) -> tuple[dict, dict, dict]:
    frames = Frames()
    baseline = build_baseline(frames)
    decoys = decoy_scores(frames)
    perturbations = equivariance_scores(baseline, frames)
    check_equivariance_scores(perturbations)
    controls = control_scores(baseline, frames)
    counts = frames.counts()
    verify_frame_counts(counts)
    mobius_keys = ("square_mobius", "cube_mobius", "unit_mobius")
    replay_keys = ("square_newton", "cube_newton", "unit_newton")
    slice_raw = (
        Q(counts["necessity_polynomial"] + counts["necessity_endpoint"], 7),
        Q(counts["square_mobius"] + counts["cube_mobius"], 131),
        Q(sum(counts[key] for key in replay_keys), 256),
        Q(counts["unit_mobius"] + counts["unit_endpoint"], 127),
        Q(baseline["census"]["total"], 336535),
    )
    decoy = max(decoys.values())
    chance = harness.chance_collapse_gate(decoy, Q(0), Q(0))
    require(chance.passed and chance.metric == 0, "a decoy scored above exact chance", Code.DECOY_SURVIVED)
    score = str(min(slice_raw))
    verdict = {
        "schema": "counterfactual_harness.verdict.v1",
        "eps": str(EPS),
        "slices": [{"id": name, "raw": str(raw), "nop_floor": 0, "physical_ceiling": 1}
                   for name, raw in zip(SLICE_IDS, slice_raw, strict=True)],
        "gates": {
            "decoy_collapse": {"real_score": score, "decoy_score": str(decoy),
                               "chance": 0, "max_decoy_ratio": str(DECOY_RATIO)},
            "equivariance": {"base_score": score, "max_drop": 0,
                             "perturbed_scores": {name: str(value) for name, value in perturbations.items()},
                             "required": list(PERTURBATIONS)},
            "positive_control": {"control_score": str(min(controls.values())), "min_control": 1},
            "frame_parity": {"expected_count": sum(EXPECTED_FRAMES.values()), "actual_count": sum(counts.values())},
        },
    }
    report = {
        "frame_counts": counts,
        "suite_frames": sum(counts.values()),
        "helper_pins": len(HELPER_PINS),
        "census_total": baseline["census"]["total"],
        "census": baseline["census"],
        "cubic_witness": [str(value) for value in baseline["necessity"]],
        "two_branch_sixth_powers": [str(value) for value in baseline["two_branch"]],
        "repaired_inequality_regression": [str(value) for value in baseline["regression"]],
        "unit_endpoint_witnesses": [[str(ratio), exponent] for ratio, exponent in baseline["unit"]],
        "square_rows": {"coarse": 37, "fine": 12, "bisections": 0},
        "mobius_certificates": {key.removesuffix("_mobius"): counts[key] for key in mobius_keys},
        "newton_polynomials": sum(counts[key] for key in replay_keys),
        "newton_discrepancies": sum(abs(counts[m] - counts[n])
                                    for m, n in zip(mobius_keys, replay_keys, strict=True)),
        "decoy_scores": {name: str(value) for name, value in decoys.items()},
        "chance_collapse": chance.to_dict(),
        "perturbation_scores": {name: str(value) for name, value in perturbations.items()},
        "positive_controls": {name: str(value) for name, value in controls.items()},
    }
    return verdict, report, baseline


def grade_authored_verdict(harness, payload: dict) -> dict:
    try:
        result = harness.grade_verdict(payload)
        gates = payload["gates"]
        equiv = gates["equivariance"]
        decoy = gates["decoy_collapse"]
        positive = gates["positive_control"]
        parity = gates["frame_parity"]
        q = harness.to_fraction
        require(tuple(equiv.get("required", ())) == PERTURBATIONS
                and equiv["perturbed_scores"].keys() == set(PERTURBATIONS),
                "missing or unknown required perturbation", Code.MISSING_EQUIVARIANCE_PERTURB)
        require(q(equiv["max_drop"]) == 0, "permitted equivariance drop must be zero", Code.VACUOUS_MAX_DROP)
        require(all(type(gate.get("passed")) is bool for gate in result["gates"].values())
                and type(result.get("score_is_exact")) is bool
                and type(result.get("all_gates_passed")) is bool,
                "boolean gate flags required", Code.VERDICT_SCHEMA)
        require(result["gates"]["equivariance"]["passed"] and q(equiv["base_score"]) == 1
                and all(q(score) == 1 for score in equiv["perturbed_scores"].values()),
                "equivariance evidence drift", Code.BAD_EQUIVARIANCE)
        require(result["gates"]["decoy_collapse"]["passed"]
                and q(decoy["real_score"]) == 1 and q(decoy.get("chance", 0)) == 0
                and q(decoy["decoy_score"]) == 0 and q(decoy["max_decoy_ratio"]) == DECOY_RATIO,
                "decoy collapse gate or exact chance failed", Code.DECOY_SURVIVED)
        require(result["gates"]["positive_control"]["passed"]
                and q(positive["control_score"]) == q(positive["min_control"]) == 1,
                "positive control did not score one", Code.BAD_POSITIVE_CONTROL)
        require(result["gates"]["frame_parity"]["passed"] and parity["expected_count"] == sum(EXPECTED_FRAMES.values()),
                "verdict frame parity failed", Code.DROPPED_FRAME)
        require(tuple(item["id"] for item in payload["slices"]) == SLICE_IDS
                and all(q(item["raw"]) == 1 and q(item["nop_floor"]) == 0
                        and q(item["physical_ceiling"]) == 1 for item in payload["slices"])
                and result["eps"] == str(EPS) and not result["slices_above_ceiling"]
                and result["score_is_exact"] and result["all_gates_passed"]
                and result["final_score"] == "1.000000000000",
                "slice normalization, epsilon or final grade drift", Code.VERDICT_SCHEMA)
    except harness.HarnessError as error:
        code = {
            "FLOAT_FORBIDDEN": Code.FLOAT_FORBIDDEN,
            "NO_PERTURBATIONS": Code.MISSING_EQUIVARIANCE_PERTURB,
            "INVALID_THRESHOLD": Code.VACUOUS_MAX_DROP,
            "INVALID_COUNT": Code.DROPPED_FRAME,
        }.get(error.code, Code.VERDICT_SCHEMA)
        raise VerificationError(error.message, code) from None
    return result


def verify_shipped_verdict(harness, expected_raw: bytes, shipped_bytes: bytes | None = None) -> dict:
    try:
        raw = VERDICT.read_bytes() if shipped_bytes is None else shipped_bytes
        parsed = harness.parse_strict_json(raw, exact=True)
    except (OSError, harness.HarnessError) as error:
        raise VerificationError(f"shipped verdict failed strict read: {error}", Code.VERDICT_DRIFT) from None
    grade = grade_authored_verdict(harness, parsed)
    require(raw == expected_raw, "shipped verdict bytes differ from the canonical verdict", Code.VERDICT_DRIFT)
    return grade


def run(harness) -> tuple[dict, dict, dict]:
    verdict, report, baseline = build_verdict(harness)
    raw = harness.canonical_json(verdict).encode("ascii")
    report["harness"] = verify_shipped_verdict(harness, raw)
    return verdict, report, baseline


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    try:
        harness = load_harness()
        _, report, _ = run(harness)
        print(harness.canonical_json(report), end="")
    except VerificationError as error:
        print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
