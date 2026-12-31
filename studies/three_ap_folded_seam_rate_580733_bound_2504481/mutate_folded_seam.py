#!/usr/bin/env python3
"""Replay each mathematical mutant against a paired unmodified run."""

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
import tempfile


PRIMARY = "verify_folded_seam.py"
ORACLE = "independent_oracle.py"
CERTIFICATE = "CERTIFICATES.json"
PROBE_SECONDS = 60

# The last field is the specific failed mathematical check. Editing the
# certificate here changes its mathematical data before either verifier runs.
EDITS = (
    ("rate", PRIMARY, "log", "F(580733,1000000)", "F(580734,1000000)", "rate gain"),
    ("missing low strips", PRIMARY, "strip", "for sheet in (0, 1):",
     "for sheet in ():", "strip coverage"),
    ("interval endpoint", CERTIFICATE, "ordinary", '"-659/1200",\n      "1091913468717/',
     '"-658/1200",\n      "1091913468717/', "ordinary claims"),
    ("cell margin", CERTIFICATE, "ordinary",
     '"106800752038500793/595360000000000000000000"',
     '"106800752038500794/595360000000000000000000"', "ordinary claims"),
    ("integer powers", PRIMARY, "log", "rate.denominator**denominator <",
     "rate.denominator**denominator >", "integer power inequality"),
    ("logarithm exponent", ORACLE, "exponent", "numerator * 8 * 10**12 <",
     "numerator * 8 * 10**12 >", "oracle exponent bound"),
    ("signed carry", PRIMARY, "finite", "else (-2,q,4*c-4*t)",
     "else (-1,q,4*c-4*t)", "finite carry exclusion"),
    ("angular memory", ORACLE, "recursion", "+bias+BETA*KAPPA*memory",
     "+bias+BETA*memory", "oracle angular memory"),
    ("tail memory", ORACLE, "recursion", "memory = sign*KAPPA**2*memory+",
     "memory = sign*KAPPA*memory+", "oracle seam tail memory"),
    ("seam floor", ORACLE, "polygon", "in upper_choice(region, floor0, floor1):",
     "in lower_choice(region, floor0, floor1):", "oracle negative strip empty"),
    ("terminal bypass", ORACLE, "recursion", "if VOL_START < phase < VOL_STOP:",
     "if 0 <= phase < 1:", "oracle terminal recursion"),
    ("terminal endpoint", ORACLE, "recursion", "if VOL_START < phase < VOL_STOP:",
     "if VOL_START <= phase < VOL_STOP:", "oracle terminal recursion"),
    ("ordinary width", ORACLE, "ranges", "width = cap_lower-upper",
     "width = cap_lower+upper", "oracle ordinary width"),
    ("volume bases", ORACLE, "ranges", "width**(depth-1)", "width**depth", "oracle base depths"),
    ("sheet Jacobian", PRIMARY, "enlarged", "(r-l)*(low+high)/(2*rate**2)",
     "(r-l)*(low+high)/rate**2", "enlarged claims"),
    ("restricted return", PRIMARY, "enlarged", "(h-l)*(restricted(H,b)-restricted(j,g))/rate",
     "(h-l)*(restricted(H,b)-restricted(j,g))", "enlarged margin"),
    ("ordinary tangent", PRIMARY, "ordinary", "R0(P, middle) + b*P",
     "R0(P, middle) - b*P", "ordinary margin"),
    ("diagonal shear", PRIMARY, "geometry", "2*x0+2*c0-2*c == -2*kap",
     "2*x0+2*c0-2*c == 2*kap", "angular shear"),
)


def ensure(condition, label):
    if not condition:
        raise RuntimeError(label)


def replay(folder, filename, probe, flags):
    try:
        result = subprocess.run(
            [sys.executable, "-I", *flags, "-B", str(folder/filename), "--root", str(folder),
             "--probe", probe], cwd=folder, capture_output=True, timeout=PROBE_SECONDS,
            check=False,
        )
        return result.returncode, result.stdout, result.stderr
    except subprocess.TimeoutExpired:
        return None, b"", b""


def classify(result, expected):
    status, output, errors = result
    if status in (0, 42) and not errors:
        try:
            payload = json.loads(output)
        except (ValueError, UnicodeError):
            return "crash"
        if status == 0:
            return "passed"
        if payload == {"rejected":expected}:
            return "mathematical"
        return "unexpected rejection"
    return "crash"


def verify(root, stage):
    contents = {name:(root/name).read_text(encoding="utf-8")
                for name in (PRIMARY,ORACLE,CERTIFICATE)}
    counts = Counter()
    for filename, contents_text in contents.items():
        (stage/filename).write_text(contents_text, encoding="utf-8")
    for label, edited, probe, original, replacement, reason in EDITS:
        unedited = contents[edited]
        ensure(unedited.count(original) == 1, f"mutation anchor: {label}")
        target = PRIMARY if edited == CERTIFICATE else edited
        path = stage/edited
        for flags in ((), ("-O",)):
            baseline = replay(stage,target,probe,flags)
            ensure(classify(baseline,reason) == "passed", f"mutation baseline: {label}")
            counts["semantic_baselines"] += 1
            path.write_text(unedited.replace(original,replacement,1), encoding="utf-8")
            try:
                result = replay(stage,target,probe,flags)
            finally:
                path.write_text(unedited, encoding="utf-8")
            verdict = classify(result,reason)
            ensure(verdict == "mathematical",
                   f"mutation {label}: {verdict}, status={result[0]}, output={result[1]!r}, errors={result[2]!r}")
            counts["semantic_mutants"] += 1

    # The wrong scorer treats any terminating failure as a mathematical kill.
    # Apply the real and the wrong scoring rules to the same crashes.
    crash_script = "exception_control.py"
    (stage/crash_script).write_text('raise RuntimeError("intentional crash control")\n', encoding="utf-8")
    counts["crash_as_kill"] = 0
    counts["wrong_scorer_crash_as_kill"] = 0
    for flags in ((), ("-O",)):
        control = replay(stage,crash_script,"log",flags)
        ensure(control[0] == 1 and b"RuntimeError: intentional crash control" in control[2],
               "wrong scorer control did not crash")
        for *_, reason in EDITS:
            verdict = classify(control,reason)
            ensure(verdict == "crash", "crash classifier")
            counts["crash_controls"] += 1
            counts["crash_as_kill"] += verdict == "mathematical"
            counts["wrong_scorer_crash_as_kill"] += control[0] not in (0,None)
    pairs = 2*len(EDITS)
    ensure(counts["crash_as_kill"] == 0 and counts["wrong_scorer_crash_as_kill"] == pairs,
           "wrong scorer negative control")
    counts["distinct_mutants"] = len(EDITS)
    return dict(counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    root = args.root.resolve()
    temporary_parent = Path(tempfile.gettempdir()).resolve()
    if temporary_parent.is_relative_to(root):
        temporary_parent = Path("/tmp").resolve()
    ensure(not temporary_parent.is_relative_to(root), "scratch directory inside study")
    with tempfile.TemporaryDirectory(prefix="folded-mutations-", dir=temporary_parent) as folder:
        result = verify(root,Path(folder))
    print(json.dumps(result,sort_keys=True,separators=(",",":")))


if __name__ == "__main__":
    main()
