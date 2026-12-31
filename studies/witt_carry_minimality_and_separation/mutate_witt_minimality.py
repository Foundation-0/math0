#!/usr/bin/env python3
"""Exercise semantic mutations in both exact verifiers without editing the bundle."""

import argparse
import builtins
import hashlib
import io
import json
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TARGETS = ("verify_witt_minimality.py", "independent_checks.py")
CERTIFICATE = "witt_minimality_certificates.json"
MUTANT_COUNT = 36
CRASH_CONTROL_COUNT = 12
# SHA256 of the sorted registered identifiers joined with newlines.
MUTANT_IDS_SHA256 = "7119a4d1c83421cc1febef942bdab598a69b31dde4de20a6e127dc20df4829d2"

# Each row changes a mathematical operation in both implementations.
# Workers compare the affected section to the corresponding sealed result.
MUTATIONS = (
    ("connected_span_merger", "bound",
     ("d + 2 * (d + 1) - 1", "d + 2 * (d + 1)"),
     ("if sum(t) <= length + 1", "if sum(t) <= length")),
    ("pair_span_rank_lower", "bound",
     ("range(2 * d - 1,", "range(2 * d,"),
     ("range(narrowest + narrowest - 1,", "range(narrowest + narrowest,")),
    ("pair_span_rank_upper", "bound",
     ("max_excluded - d + 1", "max_excluded - d"),
     ("budget - a + 1", "budget - a")),
    ("dependent_basis", "lift_census",
     ("ok &= ~dep", "ok &= dep"),
     ("usable &= nonzero_matrix", "usable &= ~nonzero_matrix")),
    ("ignore_normal_basis_order", "lift_census",
     ("ok &= ~(pure & smaller)", "ok &= ~(pure & equal)"),
     ("usable &= ~(pure & smaller)", "usable &= ~(pure & equal)")),
    ("wrong_subset_carry", "lift_census",
     ("            k ^= w & t\n            w ^= t", "            k ^= 0\n            w ^= t"),
     ("(support & occupied).bit_count() // 2 % 2",
      "(support & occupied).bit_count() % 2")),
    ("omit_common_basis_adjustment", "lift_census",
     ("put(u, 2 << (8 * h + j))", "put(0, 2 << (8 * h + j))"),
     ("parity(form & d) << (8 * i + j)", "0 << (8 * i + j)")),
    ("even_incidence_dot", "thin_mode",
     ("half_dot = sum((x & j).bit_count() // 2",
      "half_dot = sum((x | j).bit_count() // 2"),
     ("half_dot += (x & j).bit_count() // 2",
      "half_dot += (x | j).bit_count() // 2")),
    ("punctured_affine_constant", "thin_mode",
     ("((x & b).bit_count() + a)", "((x & b).bit_count() * a)"),
     ("bit = (a + dot2(b, x)) % 2", "bit = (a * dot2(b, x)) % 2")),
    ("wrong_incidence_line", "fano_core",
     ("if not (x & j).bit_count() % 2]", "if (x & j).bit_count() % 2]"),
     ("if (x & j).bit_count() % 2 == 0]", "if (x & j).bit_count() % 2 != 0]")),
    ("fano_leading_factor", "fano_core",
     ("[(x, m, m)]", "[(x ^ 1, m, m)]"),
     ("terms.append((x, m, m))", "terms.append((x ^ 1, m, m))")),
    ("fano_filler_support", "fano_core",
     ("(x, j, m ^ j)", "(x, j, m | j)"),
     ("(x, 1 << (j - 1), m ^ (1 << (j - 1)))",
      "(x, 1 << (j - 1), m | (1 << (j - 1)))")),
    ("tensor_coordinate_order", "fano_core",
     ("pair(x, pair(y, z, shape[2]),", "pair(x, pair(y, z ^ 1, shape[2]),"),
     ("out.add(base + k)", "out.add(base + (k ^ 1))")),
    ("drop_tensor_carry", "fano_core",
     ("    w = k = 0\n    for v in U:" "\n        t = triple(v, shape)\n        k ^= w & t",
      "    w = k = 0\n    for v in U:" "\n        t = triple(v, shape)\n        k ^= 0"),
     ("if (c // 2) % 2 == 1", "if c % 2 == 1")),
    ("erase_dual_diagonal", "fano_core",
     ("lam = dual_form(shape[1], shape[2], pts)", "lam = 0"),
     ("lam = dual_form_indices(dims[1], dims[2])", "lam = set()")),
    ("keep_only_original_y_rows", "extended_core",
     ("        if reduce2(w, basis(rows)):\n            rows.append(w)",
      "        if not reduce2(w, basis(rows)):\n            continue"),
     ("        if rank2(rows + [relation], size) > len(rows):\n            rows.append(relation)",
      "        if rank2(rows + [relation], size) > len(rows):\n            continue")),
    ("alter_extended_row", "extended_core",
     ("rows.append(w)\n    U = [", "rows.append(w ^ 1)\n    U = ["),
     ("rows.append(relation)\n    terms =", "rows.append(relation ^ 1)\n    terms =")),
    ("recovery_wrong_xz_membership", "extended_core",
     ("if not reduce2(pair(x, z, dims[2]), basis(W[1]))", "if reduce2(pair(x, z, dims[2]), basis(W[1]))"),
     ("all(not parity(form & xz) for form in duals[1])", "any(parity(form & xz) for form in duals[1])")),
    ("recovery_skip_last_z", "extended_core",
     ("for z in range(1, 1 << dims[2]):", "for z in range(1, (1 << dims[2]) - 1):"),
     ("for z in range(1, 1 << dz):", "for z in range(1, (1 << dz) - 1):")),
    ("witt_core_entry", "global_separation",
     ("    # Recover all three slice spaces", "    E ^= 1\n    # Recover all three slice spaces"),
     ("E = marker | {embed(p) for p in carry}", "E = (marker | {embed(p) for p in carry}) ^ {0}")),
    ("degree_only_entry", "global_separation",
     ("                marker ^= triple(v, big)",
      "                if (i, a, p) != (0, dims[0], (w & -w).bit_length() - 1):\n"
      "                    marker ^= triple(v, big)"),
     ("                marker.add(index(c))",
      "                if (i, a, q) != (0, dims[0], (vector & -vector).bit_length() - 1):\n"
      "                    marker.add(index(c))")),
    ("marker_attachment_order", "global_separation",
     ("for a, w in enumerate(B, dims[i]):", "for a, w in enumerate(reversed(B), dims[i]):"),
     ("enumerate(ordered_residuals(columns), dims[i])",
      "enumerate(reversed(ordered_residuals(columns)), dims[i])")),
    ("drop_witt_lift_change", "global_separation",
     ("carry ^= w << (a * size ** (2 - i))", "carry ^= 0"),
     ("rebuilt.symmetric_difference_update(tensor_indices(variation, big))",
      "rebuilt.update(tensor_indices(variation, big))")),
    ("prime_cyclic_wrap", "prime_cube",
     ("p + (i - 1) % p: 1", "p + i: 1"),
     ("((i - 1) % p + p, 1)", "(i + p, 1)")),
    ("prime_filler_sign", "prime_cube",
     ("{h: -v % p for h, v in a.items() if h != j}",
      "{h: v % p for h, v in a.items() if h != j}"),
     ("else -entries[k] % p", "else entries[k] % p")),
    ("prime_split_sign", "prime_cube",
     ("({dims[0]: p - 1}, y, z)", "({dims[0]: 1}, y, z)"),
     ("[p - 1], y, z]]", "[1], y, z]]")),
    ("prime_omit_middle_saturation", "prime_cube",
     ("for axis in range(3):\n        _, relations", "for axis in (0, 2):\n        _, relations"),
     ("for i in range(3):\n        equations = list(zip", "for i in (0, 2):\n        equations = list(zip")),
    ("prime_lift_multiplier", "prime_cube",
     ("lifted[j][axis][pos] = p * coefficient", "lifted[j][axis][pos] = p * p * coefficient"),
     ("lifts[j][i][k] = p", "lifts[j][i][k] = p * p")),
    ("prime_forget_marker_entry", "prime_cube",
     ("markers[ij[:axis] + (pos,) + ij[axis:]] = value",
      "markers[ij[:axis] + (pos,) + ij[axis:]] = -value % p"),
     ("markers[tuple(coord)] = v", "markers[tuple(coord)] = -v % p")),
    ("cubic_quadratic_term", "cubic",
     ("c[key(b)] -= 14 *", "c[key(b)] -= 13 *"),
     ("ANCHOR_POLYNOMIAL = (763, -38, -14, 1)", "ANCHOR_POLYNOMIAL = (763, -38, -13, 1)")),
    ("cubic_outside_multiplicity", "cubic",
     ("LABELS - 6 if l == 6 else 1", "LABELS - 5 if l == 6 else 1"),
     ("count *= ORDER - n - k", "count *= ORDER - n")),
    ("projector_quadratic_numerator", "seven_labels",
     ("+ 109 * W[i][j][0]", "+ 108 * W[i][j][0]"),
     ("t - 21 * s + 109 * i", "t - 21 * s + 108 * i")),
    ("marked_law_increment", "seven_labels",
     ("v += F(1, 10**6)", "v += F(2, 10**6)"),
     ("MARK_INCREMENT = Fraction(1, 10**6)", "MARK_INCREMENT = Fraction(2, 10**6)")),
    ("trace_closed_walk_count", "trace",
     ("(LABELS - 1) * (LABELS - 2)", "(LABELS - 1) * (LABELS - 1)"),
     ("oriented = 6 * len(list(combinations(range(ORDER), 3)))",
      "oriented = 4 * len(list(combinations(range(ORDER), 3)))")),
    ("trace_seidel_residue", "trace",
     ("seidel_residue = closed_triangles % 4", "seidel_residue = (closed_triangles + 1) % 4"),
     ("(oriented // 6) * (-6) % 4", "(oriented // 6) * (-5) % 4")),
    ("trace_formal_modulus", "trace",
     ("formal_residue = int(tr % 4)", "formal_residue = int(tr % 5)"),
     ("residue = cubic_trace.numerator % 4", "residue = cubic_trace.numerator % 5")),
)

SECTIONS = {
    "thin_mode": ("verify_thin_mode", "check_thin_mode"),
    "lift_census": ("verify_lift_census", "check_census"),
    "fano_core": ("verify_fano_core", "check_fano_core_ind"),
    "extended_core": ("verify_extended_core", "check_extended_ind"),
    "global_separation": ("verify_global_separation", "check_global_ind"),
    "seven_labels": ("verify_seven_labels", "check_seven_ind"),
    "prime_cube": ("verify_prime_cube", "check_prime_ind"),
    "bound": ("span_bound", "independent_bound"),
    "cubic": ("cubic", "derive_cubic"),
    "trace": ("seidel_trace", "trace_obstruction"),
}
INJECTED = ("ValueError", "TypeError", "KeyError", "RuntimeError", "ZeroDivisionError",
            "AssertionError")


def section_result(namespace, oracle, section, sealed):
    fn = namespace[SECTIONS[section][oracle]]
    if section == "bound":
        floor, ranks = fn()
        actual = floor, list(ranks)
        bound = sealed["certified_results"]["binary_length_floor"]
        expected = bound["certified_interval"][0], [int(k.split("_")[1]) for k in sealed["lift_census"]]
    elif section == "lift_census":
        actual, expected = fn(7), sealed[section]["rank_7"]
    elif section == "trace":
        keys = ("formal_cubic_trace", "formal_trace_residue_mod_4", "seidel_trace_residue_mod_4")
        actual, expected = fn(), tuple(sealed["seven_labels"][key] for key in keys)
    elif section == "cubic":
        solved = fn()[0] if oracle else {
            key: min(values) for key, values in fn().items() if len(values) == 1
        }
        actual = [(d, t, f"{v.numerator}/{v.denominator}") for (d, t), v in sorted(solved.items())]
        table = sealed["seven_labels"]["moment_table"]
        expected = [(row["degrees"], row["triangles"], row["moment"]) for row in table[:-1]]
    else:
        actual, expected = fn(), sealed[section]
    return actual == expected


def worker(oracle, section, mutation, injection):
    check_class = None
    try:
        path = ROOT / TARGETS[oracle]
        source = path.read_text(encoding="utf-8")
        if mutation is not None:
            _, _, *edits = MUTATIONS[mutation]
            before, after = edits[oracle]
            if source.count(before) != 1:
                raise RuntimeError("mutation must match exactly one source occurrence")
            source = source.replace(before, after, 1)
        code = compile(source, path.name, "exec")
        namespace = {"__name__": "mutation_target", "__file__": str(path)}
        with redirect_stdout(io.StringIO()):
            exec(code, namespace)
            check_class = namespace[("VerificationFailure", "IndependentFailure")[oracle]]
            if injection:
                raise getattr(builtins, injection)("injected classifier control")
            sealed = json.loads((ROOT / CERTIFICATE).read_bytes())
            matched = section_result(namespace, oracle, section, sealed)
        result = ("accepted", "") if matched else ("semantic", "section.result")
    except Exception as error:
        if type(error) is check_class:
            result = "semantic", error.check_id
        else:
            result = "crash", type(error).__name__
    status, detail = result
    print(json.dumps({"status": status, "detail": detail}, sort_keys=True))
    return {"accepted": 0, "semantic": 1, "crash": 2}[status]


def classify(returncode, stdout, stderr):
    """Only the verifier's rejection type or an exact-result mismatch is a kill."""
    try:
        payload = json.loads(stdout)
    except (UnicodeError, ValueError):
        return "crash", "protocol"
    if (stderr or not isinstance(payload, dict) or set(payload) != {"status", "detail"}
            or not isinstance(payload["status"], str) or not isinstance(payload["detail"], str)):
        return "crash", "protocol"
    status, detail = payload["status"], payload["detail"]
    if returncode == 1 and status == "semantic" and detail:
        return "kill", detail
    if returncode == 0 and status == "accepted" and detail == "":
        return "survived", detail
    if returncode == 2 and status == "crash" and detail:
        return "crash", detail
    return "crash", "protocol"


def dispatch(job):
    oracle, section, mutation, injection = job
    flags = ["-I", "-B"]
    if sys.flags.optimize:
        flags.append("-O")
    if "error" in sys.warnoptions:
        flags += ["-W", "error"]
    command = [sys.executable, *flags, str(Path(__file__).resolve()), "--worker",
               str(oracle), section]
    if mutation is not None:
        command += ["--mutation", str(mutation)]
    if injection:
        command += ["--inject", injection]
    try:
        process = subprocess.run(command, capture_output=True, check=False, timeout=180)
    except (subprocess.TimeoutExpired, OSError):
        return "crash", "process"
    return classify(process.returncode, process.stdout, process.stderr)


def suite():
    identifiers = sorted(name for name, *_ in MUTATIONS)
    inventory_hash = hashlib.sha256("\n".join(identifiers).encode()).hexdigest()
    if (len(identifiers) != MUTANT_COUNT or len(set(identifiers)) != MUTANT_COUNT
            or inventory_hash != MUTANT_IDS_SHA256):
        print("mutation identifier inventory differs from the registered suite", file=sys.stderr)
        return 1
    controls = [(oracle, section, None, None) for oracle in range(len(TARGETS)) for section in SECTIONS]
    injected = [(oracle, "fano_core", None, exc)
                for oracle in range(len(TARGETS)) for exc in INJECTED]
    mutated = [(oracle, section, i, None) for oracle in range(len(TARGETS))
               for i, (_, section, *_) in enumerate(MUTATIONS)]
    if len(injected) != CRASH_CONTROL_COUNT or len(set(injected)) != CRASH_CONTROL_COUNT:
        print("injected control inventory differs from the registered suite", file=sys.stderr)
        return 1
    jobs = controls + injected + mutated
    with ThreadPoolExecutor(max_workers=4) as workers:
        results = dict(zip(jobs, workers.map(dispatch, jobs), strict=True))

    baseline_failures = sum(results[job][0] != "survived" for job in controls)
    crash_as_kill = sum(results[job][0] == "kill" for job in injected)
    injection_failures = sum(results[job] != ("crash", job[3]) for job in injected)
    counts = [Counter(results[job][0] for job in mutated if job[0] == oracle)
              for oracle in range(len(TARGETS))]
    untested = sum(MUTANT_COUNT - c["kill"] - c["survived"] - c["crash"] for c in counts)
    for job in mutated:
        oracle, _, i, _ = job
        status, detail = results[job]
        print(f"{TARGETS[oracle]} {MUTATIONS[i][0]} {status} {detail}")
    report = {
        "semantic_mutations": len(identifiers), "mutation_ids_sha256": inventory_hash,
        "primary_kills": counts[0]["kill"],
        "independent_kills": counts[1]["kill"], "mutant_crashes": sum(c["crash"] for c in counts),
        "survivors": sum(c["survived"] for c in counts), "baseline_failures": baseline_failures,
        "injected_crash_controls": len(injected), "injected_classification_failures": injection_failures,
        "crash_as_kill": crash_as_kill, "untested_mutants": untested,
    }
    print(json.dumps(report, sort_keys=True))
    good = (all(c == {"kill": MUTANT_COUNT} for c in counts)
            and not (baseline_failures or crash_as_kill or injection_failures or untested))
    return 0 if good else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--worker", nargs=2, metavar=("ORACLE", "SECTION"), help=argparse.SUPPRESS)
    parser.add_argument("--mutation", type=int, help=argparse.SUPPRESS)
    parser.add_argument("--inject", choices=INJECTED, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.worker:
        oracle, section = args.worker
        return worker(int(oracle), section, args.mutation, args.inject)
    return suite()


if __name__ == "__main__":
    sys.exit(main())
