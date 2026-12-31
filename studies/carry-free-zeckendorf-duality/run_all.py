"""Build in a disposable directory. Only the canonical JSON goes to stdout."""

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
MODULE = "AntiPriorChartObstruction"


def run(args, cwd=ROOT):
    proc = subprocess.run(
        args,
        cwd=cwd,
        env=dict(os.environ, LEAN_NUM_THREADS="3"),
        stdout=subprocess.PIPE,
        check=True,
    )
    return proc.stdout


def build(directory):
    binary = directory / "blind"
    run(
        [
            "c++",
            "-std=c++17",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-O3",
            ROOT / "src/blind_chart_search.cpp",
            "-o",
            binary,
        ]
    )
    return binary


def proofs(directory):
    project = directory / "lean"
    shutil.copytree(ROOT / "lean", project, ignore=shutil.ignore_patterns(".lake"))
    source = (project / (MODULE + ".lean")).read_text(encoding="utf-8")
    names = re.findall(r"^theorem (\w+)", source, re.MULTILINE)
    if not names or len(names) != len(set(names)):
        raise ValueError("missing or duplicate theorem")
    if re.search(
        r"\b(?:axiom|sorry|admit|native_decide|Float)\b|#(?:eval|reduce)|Classical\.choice",
        source,
    ):
        raise ValueError("unapproved proof construct")
    run(["lake", "build"], project)
    commands = ["import " + MODULE] + ["#print axioms Carry." + name for name in names]
    (project / "Audit.lean").write_text("\n".join(commands) + "\n", encoding="utf-8")
    report = run(["lake", "env", "lean", "Audit.lean"], project).decode().splitlines()
    if len(report) != len(names):
        raise ValueError("unexpected axiom audit output")
    for name, line in zip(names, report, strict=True):
        start = "'Carry." + name + "' "
        if line == start + "does not depend on any axioms":
            continue
        if not line.startswith(start + "depends on axioms: [") or not line.endswith(
            "]"
        ):
            raise ValueError(line)
        if not set(line.split("[", 1)[1][:-1].split(", ")) <= {"propext", "Quot.sound"}:
            raise ValueError(line)
    print(
        f"Replaying {len(names)} audited theorems in a fresh environment",
        file=sys.stderr,
    )
    run(["lake", "env", "leanchecker", "--fresh", MODULE], project)


def check_equal(actual, expected, origin):
    if actual != expected:
        raise ValueError(f"JSON byte mismatch in {origin}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--audit",
        action="store_true",
        help="also check parity, the stored result and a clean proof build",
    )
    parser.add_argument("--blind", action="store_true", help="emit anonymous scores")
    parser.add_argument("--key", action="store_true", help="emit the chart key")
    args = parser.parse_args()
    if sum((args.audit, args.blind, args.key)) > 1:
        parser.error("select one mode")
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        binary = build(directory)
        harness = ROOT / "src/search.py"
        if args.blind or args.key:
            data = run(
                [
                    sys.executable,
                    *MODES[0],
                    harness,
                    binary,
                    "--blind" if args.blind else "--key",
                ]
            )
        else:
            flags = ["-I", "-B"]
            if sys.flags.optimize:
                flags.append("-O")
            if "error" in sys.warnoptions:
                flags.extend(["-W", "error"])
            choices = MODES if args.audit else (flags,)
            reference = (ROOT / "results.json").read_bytes() if args.audit else None
            for mode in choices:
                prefix = [sys.executable, *mode]
                data = run([*prefix, harness, binary])
                check_equal(run([*prefix, ROOT / "verify_exact_oracle.py"]), data, mode)
                if reference is not None:
                    check_equal(data, reference, "stored result")
            if args.audit:
                proofs(directory)
    sys.stdout.buffer.write(data)


if __name__ == "__main__":
    main()
