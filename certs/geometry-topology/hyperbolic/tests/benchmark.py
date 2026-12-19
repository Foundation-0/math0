"""Three interleaved end-to-end runs. Report wall times outside the transcript."""

import resource
import subprocess
import sys
from pathlib import Path
from time import perf_counter_ns

root = Path(__file__).resolve().parents[1]
dataset = (root / "data/catalog.txt").read_bytes()
commands = {
    "python": [sys.executable, "-I", "-B", root / "run.py"],
    "optimized": [root / "build/hyperbolic_cert"],
    "sanitized": [root / "build/sanitized"],
}
times = {name: [] for name in commands}
output = None
for _ in range(3):
    for name, command in commands.items():
        start = perf_counter_ns()
        result = subprocess.run(command, input=dataset, capture_output=True, check=True)
        times[name].append(perf_counter_ns()-start)
        if result.stderr or (output is not None and result.stdout != output):
            raise RuntimeError(name + " parity failure")
        output = result.stdout
median = {name: sorted(values)[1] for name, values in times.items()}
for name, ns in median.items():
    print(name, "median_us", ns//1000, "samples_us", *(x//1000 for x in times[name]))
print("speed ratio x100", median["python"]*100//median["optimized"])
print("verifier peak KiB", resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
