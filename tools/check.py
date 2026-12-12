"""Offline Linux release checks. Timing and memory figures go to stderr."""

from hashlib import sha256
import os
from pathlib import Path
import resource
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]
PYTHON = sys.executable
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
BUILDS = {
    "optimized": ["-O3"],
    "sanitized": ["-O1", "-g", "-fsanitize=address,undefined",
                  "-fno-sanitize-recover=all", "-fno-omit-frame-pointer", "-no-pie"],
}
COMMON = ["-std=c11", "-Wall", "-Wextra", "-Werror"]
LIMIT_KIB = 250 * 1024


def require(ok, description):
    if not ok:
        raise RuntimeError(description)


def peak_kib():
    return max(resource.getrusage(who).ru_maxrss
               for who in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN))


def run(cwd, command, data=None):
    proc = subprocess.run(command, cwd=cwd, input=data, capture_output=True)
    if proc.returncode or proc.stderr:
        sys.stderr.buffer.write(proc.stdout + proc.stderr)
        raise RuntimeError(f"failed command {command}")
    require(peak_kib() < LIMIT_KIB, "RSS ceiling exceeded")
    return proc.stdout


def median_ns(command, expected):
    samples = []
    for _ in range(11):
        start = perf_counter_ns()
        output = run(ROOT, command)
        samples.append(perf_counter_ns() - start)
        require(output == expected, "benchmark output changed")
    return sorted(samples)[5]


def replay(work, reference, binaries):
    reports = []
    for i, mode in enumerate(MODES):
        isolated = work / f"case-{i}"
        isolated.mkdir()
        for directory in ("modular_certs", "tests"):
            shutil.copytree(ROOT / directory, isolated / directory,
                            ignore=shutil.ignore_patterns("__pycache__"))
        shutil.copyfile(ROOT / "verify.py", isolated / "verify.py")
        python = [PYTHON, *mode]
        # Generate before the reference certificate exists in this tree.
        data = run(isolated, [*python, "verify.py", "--generate"])
        require(data == reference, f"regeneration drift in {mode}")
        (isolated / "certs").mkdir()
        (isolated / "certs/modular.txt").write_bytes(data)
        summary = run(isolated, [*python, "verify.py"])
        require(summary == b"verified 832 records\n", "bad summary")
        require(run(isolated, [*python, "verify.py", "-"], data) == summary, "stdin drift")
        for binary in binaries:
            require(run(isolated, [binary]) == summary, "C replay drift")
            require(run(isolated, [binary, "-"], data) == summary, "C stdin drift")
        units = run(isolated, [*python, "tests/run.py"])
        mutations = run(isolated, [*python, "tests/adversarial.py"])
        guards = run(isolated, [*python, "tests/guards.py"])
        reports.append((summary, units, mutations, guards))
    require(len(set(reports)) == 1, "Python mode disagreement")
    return reports[0]


def check(work, benchmark):
    reference = (ROOT / "certs/modular.txt").read_bytes()
    cc = shlex.split(os.environ.get("CC", "cc")) + COMMON
    binaries = {}
    for name, flags in BUILDS.items():
        binary = work / name
        limbs = work / (name + "-limbs")
        run(ROOT, [*cc, *flags, "csrc/modular_cert.c", "-o", binary])
        run(ROOT, [*cc, *flags, "tests/limbs.c", "-o", limbs])
        require(run(ROOT, [limbs]) == b"arithmetic boundaries verified\n",
                "arithmetic boundary test failed")
        binaries[name] = binary
    summary, units, mutations, guards = replay(work, reference, binaries.values())
    for name, binary in binaries.items():
        report = run(ROOT, [PYTHON, *MODES[-1], "tests/adversarial.py", binary,
                            *cc, *BUILDS[name]])
        require(report == mutations, f"{name} mutation disagreement")
        guard_report = run(ROOT, [PYTHON, *MODES[-1], "tests/guards.py", binary,
                                  *cc, *BUILDS[name]])
        require(guard_report == guards, f"{name} guard disagreement")
    result = (f"certificate {len(reference)} bytes {sha256(reference).hexdigest()}\n"
              "3 byte-identical isolated replays, 2 independent C builds\n").encode()
    result += summary + units + mutations + guards
    require(result == (ROOT / "certs/checks.txt").read_bytes(), "reference report drift")
    sys.stdout.buffer.write(result)
    if benchmark:
        python_ns = median_ns([PYTHON, *MODES[0], "verify.py"], summary)
        c_ns = median_ns([binaries["optimized"]], summary)
        print(f"median elapsed ns across 11 fresh processes: Python {python_ns}, C {c_ns}",
              file=sys.stderr)
        print(f"maximum process RSS including builds and tests: {peak_kib()} KiB",
              file=sys.stderr)


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--bench"]):
        sys.exit("usage: tools/check.py [--bench]")
    os.environ.update(CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1", WEIGHTS="0",
                      LC_ALL="C", ASAN_OPTIONS="detect_leaks=1:halt_on_error=1",
                      UBSAN_OPTIONS="halt_on_error=1")
    with TemporaryDirectory() as tmp:
        check(Path(tmp), "--bench" in sys.argv)
