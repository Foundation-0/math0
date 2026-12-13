"""Replay the manifest in fresh directories and compare every result byte."""

import hashlib
import os
import resource
import subprocess
import sys
import tempfile
from pathlib import Path
from statistics import median
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
BINARIES = ("build/error_codes_cert", "build/sanitized",
            "build/mutants/fast", "build/mutants/sanitized")


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def stage(work):
    manifest = (ROOT / "SHA256SUMS").read_bytes()
    (work / "SHA256SUMS").write_bytes(manifest)
    for row in manifest.decode("ascii").splitlines():
        digest, name = row.split("  ", 1)
        path = Path(name)
        need(not path.is_absolute() and ".." not in path.parts, "manifest path")
        data = (ROOT / path).read_bytes()
        need(hashlib.sha256(data).hexdigest() == digest, f"invalid digest of {path}")
        (work / path).parent.mkdir(exist_ok=True, parents=True)
        (work / path).write_bytes(data)


def replay(work, flags):
    stage(work)
    env = dict(PATH=os.environ["PATH"], HOME=str(work), TMPDIR=str(work),
               LC_ALL="C", TZ="UTC", CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1",
               WEIGHTS="0", ASAN_OPTIONS="detect_leaks=1:halt_on_error=1",
               UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1")
    py = [sys.executable, *flags]
    fast, sanitized, mutated, checked = BINARIES
    times = {}

    def call(*args, label=None, reject=False):
        start = perf_counter_ns()
        result = subprocess.run(args, cwd=work, env=env, capture_output=True)
        elapsed = perf_counter_ns() - start
        if label:
            times[label] = elapsed
        if reject:
            need(result.returncode == 1 and not result.stdout
                 and result.stderr.startswith(b"REJECT ") and result.stderr.count(b"\n") == 1,
                 f"expected clean rejection from {args}: {result.stderr!r}")
        else:
            need(result.returncode == 0 and not result.stderr,
                 f"failed {args}: {result.stdout!r} {result.stderr!r}")
        return result.stdout

    call("make", "-s", "binaries", "PY=" + " ".join(py))
    artifacts = {path: (work / path).read_bytes() for path in BINARIES}
    artifacts["catalog"] = call(*py, "verify.py", "--generate")
    need(artifacts["catalog"] == (work / "certs/catalog.txt").read_bytes(), "generator drift")
    commands = {"python": (*py, "verify.py"), "optimized": (fast,), "sanitized": (sanitized,)}
    for name, command in commands.items():
        output = call(*command, label=name)
        need(output and artifacts.setdefault("report", output) == output, f"report {name}")
    lines = artifacts["catalog"].splitlines(keepends=True)
    # Ensure the complete CLI cannot be passed an incomplete, repeated,
    # reordered or overlong corpus, even if individual lines would verify.
    duplicate = b"".join([lines[0], lines[0], *lines[2:]])
    reordered = b"".join([lines[1], lines[0], *lines[2:]])
    for sample in (b"", b"".join(lines[1:]), duplicate, reordered, artifacts["catalog"] + b"\n"):
        (work / "bad.txt").write_bytes(sample)
        for command in commands.values():
            call(*command, "bad.txt", reject=True)
    artifacts["tests"] = b"".join((
        call(*py, "tests/algebra.py"),
        call(*py, "tests/pauli.py"),
        call(*py, "tests/inputs.py", fast, sanitized),
        call(*py, "tests/mutations.py", mutated, checked),
    ))
    return artifacts, times


def main():
    reference = None
    timings = []
    for flags in MODES:
        with tempfile.TemporaryDirectory(prefix="codes-") as directory:
            artifacts, measurements = replay(Path(directory), flags)
        if reference is None:
            reference = artifacts
        for key, content in reference.items():
            need(artifacts[key] == content, f"replay mismatch in {key}")
        timings.append(measurements)
        print("Passed " + " ".join(flags), flush=True)
    peak = max(resource.getrusage(who).ru_maxrss
               for who in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN))
    need(peak < 250 * 1024, f"process RSS reached {peak} KiB")
    out = ROOT / "build"
    out.mkdir(exist_ok=True)
    stats = [f"peak_process_KiB {peak}"]
    for label in timings[0]:
        values = [t[label] for t in timings]
        stats.append(f"{label}_ns {' '.join(map(str, values))} median {median(values)}")
    (out / "metrics.txt").write_text("\n".join(stats) + "\n")
    for name in ("report", "tests"):
        (out / (name + ".txt")).write_bytes(reference[name])
    print(reference["tests"].decode("ascii"), end="")
    print("Three identical replays. Report SHA-256",
          hashlib.sha256(reference["report"]).hexdigest())


if __name__ == "__main__":
    main()
