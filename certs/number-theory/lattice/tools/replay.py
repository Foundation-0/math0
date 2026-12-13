"""Rebuild the evidence in fresh directories and compare all execution modes."""

import argparse
import hashlib
import os
import resource
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
ENV = dict(os.environ, CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1", WEIGHTS="0",
           ASAN_OPTIONS="halt_on_error=1:detect_leaks=1",
           UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1")


def run(command, cwd):
    start = perf_counter_ns()
    result = subprocess.run(command, env=ENV, cwd=cwd, capture_output=True, check=False)
    elapsed = perf_counter_ns() - start
    if result.returncode or result.stderr:
        sys.stderr.buffer.write(result.stdout + result.stderr)
        raise RuntimeError(f"failed {command} with status {result.returncode}")
    return result.stdout, elapsed


def same(a, b, label):
    if a != b:
        raise RuntimeError(f"{label} disagreement")


def replay(bench):
    release = ROOT / "build/lattice_cert"
    sanitized = ROOT / "build/checked"
    times = {"python": [], "optimized": [], "sanitized": []}
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        mutants = work / "mutants"
        run([sys.executable, *MODES[-1], ROOT / "tests/source_mutants.py",
             "--build", mutants], work)
        for index, flags in enumerate(MODES):
            # Only copy source. Generation has no access through the default
            # paths to earlier runs, the checked-in input or the expected output.
            fresh = work / str(index)
            fresh.mkdir()
            shutil.copyfile(ROOT / "verify.py", fresh / "verify.py")
            shutil.copytree(ROOT / "lattice_certs", fresh / "lattice_certs",
                            ignore=shutil.ignore_patterns("__pycache__"))
            python = [sys.executable, *flags]
            cli = [*python, fresh / "verify.py"]
            witness, _ = run([*cli, "--generate"], work)
            evidence = fresh / "certificates"
            evidence.mkdir()
            (evidence / "witness.txt").write_bytes(witness)
            report, _ = run([*cli, "--details"], work)
            result, elapsed = run(cli, work)
            times["python"].append(elapsed)
            for label, binary in (("optimized", release), ("sanitized", sanitized)):
                output, elapsed = run([binary], fresh)
                times[label].append(elapsed)
                same(result, output, label)
            binary = sanitized if index == 1 else release
            corrupted, _ = run([*python, ROOT / "tests/witness_mutants.py", binary], work)
            source, _ = run([*python, ROOT / "tests/source_mutants.py",
                             mutants / "build" / binary.name], work)
            artifacts = (witness, report, result, corrupted, source)
            if index == 0:
                reference = artifacts
            else:
                same(artifacts, reference, "isolated replay")
        for name, blob in zip(("witness.txt", "report.json"), reference[:2], strict=True):
            same(blob, (ROOT / "certificates" / name).read_bytes(), name)
            print(name, hashlib.sha256(blob).hexdigest())
        for data in reference[2:]:
            print(data.decode("ascii"), end="")
    print("Three replays agree byte for byte.")
    if bench:
        for key, values in times.items():
            print(key, "median microseconds", sorted(values)[1] // 1000)
        print("peak child RSS (Linux KiB)", resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bench", action="store_true", help="include volatile host measurements")
    replay(parser.parse_args().bench)
