#!/usr/bin/env python3
"""Run paired semantic checks and a live crash control in isolated processes."""

import argparse
from collections import Counter
import contextlib
import io
from pathlib import Path
import subprocess
import sys


CASES = {
    "ternary-systems": "ternary (4,5) systems and adjustments",
    "ternary-adjustments": "ternary (4,5) systems and adjustments",
    "two-term-target": "two-term target carry membership",
    "plus-inclusion": "444 total length-48 census",
    "third-leg-flip": "445 path endpoint parity",
    "mod-nine-relation": "mod-9 adjusted relation",
    "integer-coefficient": "integer identity modulo 4",
    "dual-coordinate": "dual tangent pairing",
}

EDITS = {
    "two-term-target": ("target_entries[q] += 2", "target_entries[q] += 0"),
    "plus-inclusion": ("(splits, len(seen) + splits)", "(splits, len(seen) + splits + len(start))"),
    "third-leg-flip": ("s[k] ^ t[k])", "s[k] | t[k])"),
    "mod-nine-relation": ("q - 3 * v for q, v in zip(s, delta[:r])",
                          "q + 3 * v for q, v in zip(s, delta[:r])"),
    "crash": ("    for s, t in steps:\n", "    1 // 0\n    for s, t in steps:\n"),
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def exercise(root, case, mutated):
    source = (root.joinpath("verify_flip_witt_cohomology.py")).read_text(encoding="utf-8")
    if mutated and case in EDITS:
        before, after = EDITS[case]
        require(source.count(before) == 1, f"mutation anchor {case}")
        source = source.replace(before, after, 1)
    replay = {"__name__": "replay"}
    exec(compile(source, "verify_flip_witt_cohomology.py", "exec"), replay)
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            if case.startswith("ternary-"):
                totals = Counter({3: 82064, -3: 7240, 4: 13053, -4: 2087})
                if mutated:
                    if case == "ternary-systems":
                        totals[4] -= 1
                    else:
                        totals[-4] -= 1
                replay["check_ternary_totals"](totals)
            elif case == "two-term-target":
                replay["small"]()
            elif case == "mod-nine-relation":
                equations = {}
                replay["insert3"](equations, replay["packed"]((1, 1)))
                replay["check_adjusted3"](((2,),), ((2,),), equations,
                                          [((1,), (1,), (1,))])
            else:
                replay["load_certificates"](root.joinpath("CERTIFICATES.json"))
                if case == "plus-inclusion":
                    T = tuple(map(tuple, replay["DATA"]["444"]))
                    d, M, C, B = replay["audit"]("444", T)
                    replay["cube"](T, d, M, C, B)
                elif case == "dual-coordinate":
                    if mutated:
                        support = replay["DET"]["444"]
                        support[0] = 0
                    replay["audit"]("444", tuple(map(tuple, replay["DATA"]["444"])))
                else:
                    if mutated and case == "integer-coefficient":
                        factor = replay["INTEGER_445"]["terms"][0][0]
                        factor[13] = -factor[13]
                    replay["explicit445"]()
    except replay["Rejected"] as error:
        print(f"REJECT {error}")
        return 42
    print(f"ACCEPT {case}")
    return 0


def score(result, case):
    if result.stderr:
        return "crash"
    if result.returncode == 0 and result.stdout == f"ACCEPT {case}\n".encode():
        return "accepted"
    reason = CASES.get(case)
    if reason and result.returncode == 42 and result.stdout == f"REJECT {reason}\n".encode():
        return "killed"
    return "unexpected"


def run(root):
    command = [sys.executable, "-I"]
    if sys.flags.optimize:
        command += ["-O"]
    command += ["-B"]
    if "error" in sys.warnoptions:
        command += ["-W", "error"]
    command += [str(Path(__file__).resolve()), "--root", str(root)]

    def invoke(case, mutated=False):
        return subprocess.run(command + ["--case", case] + (["--mutated"] if mutated else []),
                              capture_output=True, check=False)

    stats = Counter()
    for case in CASES:
        for mutated, expected in ((False, "accepted"), (True, "killed")):
            result = invoke(case, mutated)
            verdict = score(result, case)
            require(verdict == expected,
                    f"{case}: expected {expected}, got {verdict}, {result.stdout!r}, {result.stderr!r}")
            stats[verdict] += 1
    baseline = invoke("crash")
    require(score(baseline, "crash") == "accepted", "negative control baseline")
    failure = invoke("crash", mutated=True)
    result = score(failure, "crash")
    require(result == "crash" and failure.returncode != 0 and
            b"ZeroDivisionError" in failure.stderr and not failure.stdout, "live crash control")
    print(f"Mutation pairs={len(CASES)} baselines={stats['accepted']} semantic_kills={stats['killed']}")
    print(f"Negative control crashes=1 crash_as_kill={int(result == 'killed')}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--case", choices=[*CASES, "crash"])
    parser.add_argument("--mutated", action="store_true")
    args = parser.parse_args()
    if args.case:
        return exercise(args.root, args.case, args.mutated)
    require(not args.mutated, "mutation requires a case")
    run(args.root)
    return 0


if __name__ == "__main__":
    sys.exit(main())
