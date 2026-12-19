"""Command line for constructing, checking and replaying transport witnesses."""

import argparse
import hashlib
import os
from pathlib import Path
import resource
import shutil
import statistics
import subprocess
import sys
import tempfile
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from transport_certs import Invalid, verify
from transport_certs.generate import examples
from transport_certs.verify import MAX_BYTES


def read(path):
    with path.open("rb") as stream:
        return stream.read(MAX_BYTES + 1)


def configure():
    os.environ.update(
        OMP_NUM_THREADS="1", CUDA_VISIBLE_DEVICES="", WEIGHTS="0",
        ASAN_OPTIONS="halt_on_error=1:detect_leaks=1",
        UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1",
    )


def replay():
    """Run fresh copies of all tests, including compilation, with isolated imports."""
    reference = None
    for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            for folder in ("transport_certs", "tests", "certificates", "csrc"):
                shutil.copytree(ROOT / folder, root / folder)
            shutil.copyfile(ROOT / "run.py", root / "run.py")
            result = subprocess.run([sys.executable, *flags, "run.py", "check"], cwd=root,
                                    capture_output=True, env={**os.environ, "TMPDIR": work})
            if result.returncode or result.stderr:
                sys.stderr.buffer.write(result.stdout + result.stderr)
                raise RuntimeError("replay failed")
            if reference is None:
                reference = result.stdout
            elif result.stdout != reference:
                raise RuntimeError("replay output differed")
    sys.stdout.buffer.write(reference)
    sys.stdout.buffer.flush()
    print("three identical replays, report sha256", hashlib.sha256(reference).hexdigest())
    if sys.platform.startswith("linux"):
        peak = max(resource.getrusage(who).ru_maxrss
                   for who in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN))
        print("largest process peak RSS (KiB)", peak)
        if peak >= 250 * 1024:
            raise RuntimeError("RSS limit exceeded")


def benchmark():
    """Report median wall time with complete file reads in both languages."""
    from tests.checks import compile_c
    paths = sorted((ROOT / "certificates").glob("*.ot"))
    docs = examples()
    if not paths or {p.stem: read(p) for p in paths} != docs:
        raise RuntimeError("corpus mismatch")
    repeat = 100
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work) / "transport_cert"
        compile_c(ROOT / "csrc" / "transport_cert.c", binary, "release")
        expected = [(verify(read(p)) + "\n").encode("ascii") for p in paths]
        times = {"Python": [], "C": []}
        for _ in range(3):
            start = perf_counter_ns()
            for _ in range(repeat):
                actual = [(verify(read(p)) + "\n").encode("ascii") for p in paths]
                if actual != expected:
                    raise RuntimeError("Python replay mismatch")
            times["Python"].append(perf_counter_ns() - start)
            start = perf_counter_ns()
            proc = subprocess.run([binary, "--repeat", str(repeat), *paths],
                                  check=True, capture_output=True)
            times["C"].append(perf_counter_ns() - start)
            if proc.stdout != b"".join(expected) or proc.stderr:
                raise RuntimeError("C replay mismatch")
    print("median of three batches,", repeat * len(paths), "documents per batch")
    for lang, samples in times.items():
        ns = statistics.median(samples)
        print(lang, ns, "ns per batch,", len(paths) * repeat * 10**9 // ns, "documents/s")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("verify").add_argument("files", type=Path, nargs="+")
    commands.add_parser("generate").add_argument("directory", type=Path)
    commands.add_parser("check")
    commands.add_parser("replay")
    commands.add_parser("bench")
    args = parser.parse_args()
    configure()
    if args.command == "verify":
        for path in args.files:
            try:
                print(verify(read(path)))
            except Invalid as exc:
                print(f"{path}: {exc}", file=sys.stderr)
                return 1
            except OSError as exc:
                print(exc, file=sys.stderr)
                return 2
    elif args.command == "generate":
        args.directory.mkdir(parents=True, exist_ok=True)
        for stem, data in examples().items():
            verify(data)
            (args.directory / (stem + ".ot")).write_bytes(data)
    elif args.command == "check":
        from tests.checks import check
        check()
    elif args.command == "replay":
        replay()
    else:
        benchmark()
    return 0


if __name__ == "__main__":
    sys.exit(main())
