"""Regenerate without any input certificate, then check valid and invalid bytes."""

from hashlib import sha256
from pathlib import Path
from resource import RUSAGE_CHILDREN, getrusage
import shutil
from subprocess import PIPE, run
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from polytope.core import require


MODES = {
    "Python": (sys.executable, "-I", "-B", "verify.py"),
    "optimized": (sys.executable, "-I", "-O", "-B", "verify.py"),
    "strict": (sys.executable, "-I", "-B", "-W", "error", "verify.py"),
    "both": (sys.executable, "-I", "-O", "-B", "-W", "error", "verify.py"),
    "C": ("./polytope_cert",),
    "sanitized": ("./sanitized",),
}


def invoke(cwd, cmd, args=(), payload=b"", invalid=False):
    start = perf_counter_ns()
    result = run([*cmd, *args], cwd=cwd, input=payload, stdout=PIPE, stderr=PIPE, timeout=60)
    elapsed = perf_counter_ns() - start
    require(result.returncode == int(invalid), f"{cmd} exit {result.returncode} {result.stderr!r}")
    require(result.stderr == (b"REJECT certificate\n" if invalid else b""), str(result.stderr))
    return result.stdout, elapsed


def replay(work, reference, timings):
    shutil.copytree(ROOT / "polytope", work / "polytope", ignore=shutil.ignore_patterns("__pycache__"))
    shutil.copy(ROOT / "verify.py", work)
    for binary in ("polytope_cert", "sanitized"):
        shutil.copy(ROOT / "build" / binary, work)
    for label, cmd in MODES.items():
        output, _ = invoke(work, cmd, ["--generate"])
        require(output == reference, f"{label} regeneration")
    (work / "certificates").mkdir()
    (work / "certificates/polytope.txt").write_bytes(reference)
    lines = reference.count(b"\n")
    success = f"OK {lines} records {len(reference)} bytes\n".encode()
    for label, cmd in MODES.items():
        output, elapsed = invoke(work, cmd)
        require(output == success, f"{label} valid")
        timings[label].append(elapsed)
        rejection, _ = invoke(work, cmd, ["-"], reference[:-1], invalid=True)
        require(rejection == b"", f"{label} incomplete input")
    require(not list(work.rglob("*.pyc")), "bytecode residue")


def main():
    reference = (ROOT / "certificates/polytope.txt").read_bytes()
    timings = {label: [] for label in MODES}
    for i in range(3):
        with TemporaryDirectory() as tmp:
            replay(Path(tmp), reference, timings)
        print("replay", i+1, sha256(reference).hexdigest(), flush=True)
    # Median elapsed time for the complete CLI, including process startup.
    medians = {label: sorted(times)[1] for label, times in timings.items()}
    for label, elapsed in medians.items():
        print(label, elapsed // 1000, "us")
    print("Python/C ratio in hundredths", 100 * medians["Python"] // medians["C"])
    peak = getrusage(RUSAGE_CHILDREN).ru_maxrss
    print("max child RSS", peak, "KiB")
    require(peak < 250 * 1024, "replay RSS")


if __name__ == "__main__":
    main()
