"""Wall-clock medians in integer microseconds, including process startup and I/O."""

from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from elliptic.models import require


def median(cmd):
    times = []
    for _ in range(7):
        start = perf_counter_ns()
        p = subprocess.run([*cmd, "certificates/elliptic.cert"], cwd=ROOT,
                           capture_output=True, check=True, timeout=30)
        times.append(perf_counter_ns()-start)
        require(p.stdout == b"verified\n" and not p.stderr, "unexpected verdict")
    return sorted(times)[3] // 1000


py = median([sys.executable, "-I", "-B", "run.py"])
cc = median(["build/verify"])
san = median(["build/verify-san"])
print(f"Median of 7 CLI runs in microseconds, Python {py}, C {cc}, sanitized C {san}")
print(f"Python / C time ratio in hundredths {100*py//cc}")
