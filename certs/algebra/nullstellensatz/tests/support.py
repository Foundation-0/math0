"""Process-level tests. Every invocation checks the status and diagnostics."""

from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys

os.environ.update(OMP_NUM_THREADS="1", CUDA_VISIBLE_DEVICES="",
                  TMPDIR=str(Path("build").resolve()),
                  ASAN_OPTIONS="detect_leaks=1:halt_on_error=1",
                  UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1")
CORPUS = Path("corpus/certificates.txt")
DATA = CORPUS.read_bytes()
PY = [sys.executable, "-I", "-B"]
PY_CHECK = PY + ["-O", "-W", "error", "python/verify.py"]
NATIVE = [["build/verify"], ["build/verify-san"]]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def expected(data):
    return f"verified {data.count(b'@ ')} {sha256(data).hexdigest()}\n".encode()


def run(command, code=0, output=None):
    proc = subprocess.run(command, capture_output=True, timeout=60)
    require(proc.returncode == code and (output is None or proc.stdout == output),
            f"{command}, expected exit {code}: {proc.returncode}, "
            f"stdout {proc.stdout[:240]!r}, stderr {proc.stderr[:600]!r}")
    if code:
        require(proc.stderr.startswith((b"invalid certificate", b"arithmetic check failed"))
                and b"Sanitizer" not in proc.stderr and b"runtime error:" not in proc.stderr
                and b"Traceback" not in proc.stderr, f"uncontrolled rejection {proc.stderr!r}")
    else:
        require(not proc.stderr, f"unexpected diagnostic {proc.stderr!r}")
    return proc.stdout
