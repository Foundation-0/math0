"""Run isolated processes in series. Report Linux peak RSS separately."""
import hashlib
import os
from pathlib import Path
import resource
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["ASAN_OPTIONS"] = "detect_leaks=1:halt_on_error=1"
os.environ["UBSAN_OPTIONS"] = "halt_on_error=1:print_stacktrace=1"
subprocess.run(["make", "-s", "-B", "-j1", "build/verify", "build/sanitize"], check=True)
baseline = None
for mode, binary in (
    (["-I", "-B"], "verify"),
    (["-I", "-O", "-B"], "verify"),
    (["-I", "-B", "-W", "error"], "verify"),
    (["-I", "-B", "-W", "error"], "sanitize"),
):
    output = subprocess.check_output([sys.executable, *mode, "tests/run.py", "build/" + binary])
    if baseline is None:
        baseline = output
    if not output or output != baseline:
        sys.exit("stdout mismatch")
sys.stdout.write(baseline.decode("ascii"))
print("three isolated modes and sanitizer replay agree", hashlib.sha256(baseline).hexdigest())
peak = max(resource.getrusage(kind).ru_maxrss
           for kind in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN))
if sys.platform.startswith("linux"):
    print(f"peak process RSS including builds {peak} KiB", file=sys.stderr)
    if peak >= 250 * 1024:
        sys.exit("RSS limit exceeded")
