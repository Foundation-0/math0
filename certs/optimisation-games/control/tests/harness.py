"""Common process checks. Diagnostics, unexpected exits and missing rows all fail."""
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
CFLAGS = ("-std=c11", "-Wall", "-Wextra", "-Werror")
BUILDS = {
    "release": ("-O3",),
    "san": ("-O1", "-g1", "-fno-omit-frame-pointer", "-no-pie",
            "-fsanitize=address,undefined", "-fno-sanitize-recover=all"),
}


def run(cmd, *, data=b"", status=0, diagnostics=b"", cwd=ROOT):
    child = subprocess.run(cmd, input=data, capture_output=True, cwd=cwd, check=False)
    if child.returncode != status or child.stderr != diagnostics:
        raise RuntimeError(f"{cmd} exit {child.returncode}, expected {status}. "
                           f"stderr: {child.stderr[-1200:]!r}")
    return child.stdout


def same(actual, expected, context):
    if actual != expected:
        i = next((k for k, (x, y) in enumerate(zip(actual, expected)) if x != y),
                 min(len(actual), len(expected)))
        raise RuntimeError(f"{context} mismatch on line {actual[:i].count(bytes([10]))+1}, "
                           f"got {actual[i:i+50]!r} expected {expected[i:i+50]!r}")


def compilers(src, destination):
    destination.mkdir(exist_ok=True)
    cc = os.environ.get("CC", "cc")
    # Tune front-end collection on compilers that support these parameters.
    gc = ["--param=ggc-min-expand=12", "--param=ggc-min-heapsize=4096"]
    if b"ggc-min-expand" not in subprocess.run(
        [cc, "--help=params"], capture_output=True, check=False
    ).stdout:
        gc = []
    for mode, flags in BUILDS.items():
        exe = destination / mode
        run([cc, *CFLAGS, *flags, *gc, src / "csrc/control_cert.c", "-o", exe])
        yield [exe]


def interpreters(script):
    for mode in MODES:
        yield [sys.executable, *mode, script]


def configure():
    os.environ.update(CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1", WEIGHTS="0",
                      ASAN_OPTIONS="detect_leaks=1:halt_on_error=1:quarantine_size_mb=16",
                      UBSAN_OPTIONS="halt_on_error=1")
