"""Exercise one source substitution at a time against the committed transcript."""

from collections import defaultdict
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tests")]
from elliptic.models import require
from elliptic.catalogue import SECTIONS
import descent_edits
import finite_edits
import other_edits
import tate_edits


EDITS = {
    "models": other_edits.MODELS, "cm": other_edits.CM,
    "finite": finite_edits.EDITS, "tate": tate_edits.EDITS,
    "mordell": other_edits.MORDELL, "descent": descent_edits.EDITS,
}
BUILD = ROOT / "build"
TARGET = BUILD / "instrumented"
CERT = ROOT / "certificates/elliptic.cert"


def sites(kind, language):
    source = (ROOT / (f"elliptic/{kind}.py" if language == "py" else f"csrc/{kind}.h")).read_text()
    edits = EDITS[kind]
    distinct = set()
    for name, before, after, c_before, c_after in edits:
        if language == "c":
            before, after = c_before, c_after
        require(source.count(before) == 1 and before != after,
                f"{kind} {language} {name} ambiguous site {before!r}")
        distinct.add(source.replace(before, after))
        yield name, source, before, after
    require(len(distinct) == len(edits) == len({e[0] for e in edits}), "duplicate edit")


def prepare():
    # Mutant schema. The production compiler never sees the selector.
    TARGET.mkdir(parents=True, exist_ok=True)
    main = (ROOT / "csrc/elliptic_cert.c").read_text()
    main = "static int fault;\n" + main.replace("    compute();",
        '    fault = getenv("EDIT_ID") ? atoi(getenv("EDIT_ID")) : 0;\n    compute();')
    (TARGET / "elliptic_cert.c").write_text(main)
    index = 0
    for kind in EDITS:
        changes = defaultdict(list)
        for _, original, before, after in sites(kind, "c"):
            index += 1
            start = original.index(before)
            changes[start, start+len(before)].append((index, after))
        text = original
        end = len(text)
        for (lo, hi), choices in sorted(changes.items(), reverse=True):
            require(hi <= end, f"overlapping {kind} {text[lo:hi]}")
            expr = text[lo:hi]
            for i, replacement in choices:
                expr = f"(fault=={i} ? ({replacement}) : ({expr}))"
            text = text[:lo] + expr + text[hi:]
            end = lo
        (TARGET / f"{kind}.h").write_text(text)


def c_test(exe, index):
    run = subprocess.run([BUILD / exe, CERT], env={**os.environ, "EDIT_ID": str(index)},
                         capture_output=True, timeout=15)
    if run.returncode == 0 and run.stdout == b"verified\n" and not run.stderr:
        return False
    mismatch = run.stdout == b"rejected\n" and not run.stderr
    failure = (not run.stdout and run.stderr.startswith(b"rejected: ")
               and run.stderr.count(b"\n") == 1)
    require(run.returncode == 1 and (failure or mismatch),
            f"{exe} #{index} abnormal exit {run.returncode} {run.stderr!r}")
    return True


def py_test(kind, code, expected):
    scope = {"__package__": "elliptic", "__name__": "elliptic." + kind}
    exec(compile(code, kind, "exec"), scope)
    try:
        actual = list(scope["rows"]())
    except ValueError:
        return True
    return actual != expected


def run_tests():
    profiles = ("mutant", "mutant-san")
    for exe in profiles:
        require(not c_test(exe, 0), f"{exe} baseline")
    baseline = [list(module.rows()) for module in SECTIONS]
    require("".join(s+"\n" for group in baseline for s in group).encode("ascii")
            == CERT.read_bytes(), "Python baseline")
    index = 0
    for kind, expected in zip(EDITS, baseline, strict=True):
        for label, code, original, replacement in sites(kind, "py"):
            index += 1
            outcomes = [py_test(kind, code.replace(original, replacement), expected)]
            outcomes.extend(c_test(exe, index) for exe in profiles)
            require(all(outcomes), f"survivor #{index} {kind} {label} {outcomes}")
            if "--verbose" in sys.argv:
                print(f"{index} {kind} {label} killed")
        print(f"{kind} {len(EDITS[kind])} paired edits killed", flush=True)
    require(index >= 120, "insufficient source mutations")
    print(f"Python, optimized C and sanitized C killed {index}/{index} source mutants")


if __name__ == "__main__":
    if sys.argv[1:] == ["--prepare"]:
        prepare()
    else:
        run_tests()
