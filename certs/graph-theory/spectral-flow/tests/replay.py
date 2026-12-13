"""Regenerate isolated copies, check the theorems and compare all verifier rows."""

import argparse
from hashlib import sha256
from pathlib import Path
import resource
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tests")]
import families
import topology
from spectral_flow.core import require

MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"),
         ("-I", "-O", "-B", "-W", "error"))
BIN = ROOT / "build" / "spectral_flow_cert"
SAN = ROOT / "build" / "spectral_flow_san"


def run(args, cwd):
    proc = subprocess.run(args, cwd=cwd, capture_output=True, timeout=90)
    require(proc.returncode == 0 and not proc.stderr,
            f"failed {args[0]} ({proc.returncode}) {proc.stderr!r}")
    return proc.stdout


def contents(folder):
    return {p.name: p.read_bytes() for p in sorted(folder.glob("*.cert"))}


def fingerprint(files):
    digest = sha256()
    for key, data in sorted(files.items()):
        digest.update(key.encode("ascii") + b"\x00" + sha256(data).digest())
    return digest.hexdigest()


def parity(files):
    expected = None
    for flags in MODES:
        output = run([sys.executable, *flags, "verify.py"], ROOT)
        if expected is None:
            expected = output
        require(output == expected, f"Python mode {flags}")
    paths = [ROOT / "certs" / key for key in sorted(files)]
    for checker in (BIN, SAN):
        require(run([checker, *paths], ROOT) == expected, checker.name)
    require(len(expected.splitlines()) == len(files) == 36, "catalogue length")
    print("Four Python modes and both native builds agree on all 36 witnesses")
    return expected


def replay(files, results):
    for i, flags in enumerate(MODES[:3], 1):
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            shutil.copy2(ROOT / "verify.py", work)
            shutil.copytree(ROOT / "spectral_flow", work / "spectral_flow",
                            ignore=shutil.ignore_patterns("__pycache__"))
            command = [sys.executable, *flags, "verify.py"]
            run([*command, "--generate", "certs"], work)
            generated = contents(work / "certs")
            require(generated == files, f"regeneration {i}")
            require(run(command, work) == results, f"verified output {i}")
            print(f"Isolated replay {i}  {fingerprint(generated)}")


def benchmark(files):
    paths = [ROOT / "certs" / key for key in sorted(files)]
    samples = [[], []]
    expected = None
    for _ in range(5):
        for timings, args in zip(samples, ([sys.executable, "-I", "-B", "verify.py"], [BIN])):
            start = perf_counter_ns()
            out = run([*args, *paths], ROOT)
            timings.append(perf_counter_ns() - start)
            if expected is None:
                expected = out
            require(out == expected, "benchmark result mismatch")
    py, c = (sorted(x)[2] for x in samples)
    print("Median of five fresh verification processes per language, including I/O")
    print(f"Python {py} ns  C {c} ns  speed ratio {100*py//c}/100")
    print(f"Maximum child RSS {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} KiB")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--bench", action="store_true")
    mode.add_argument("--parity", action="store_true")
    args = parser.parse_args()
    files = contents(ROOT / "certs")
    if args.bench:
        benchmark(files)
        return
    results = parity(files)
    data = {Path(k).stem: v.decode("ascii") for k, v in files.items()}
    families.check(data)
    topology.check(data)
    print("Family formulas, torsion, Hodge residuals and orientation checks passed")
    if not args.parity:
        replay(files, results)


if __name__ == "__main__":
    main()
