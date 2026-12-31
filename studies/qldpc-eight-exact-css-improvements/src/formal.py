"""Run kernel checks in sequence. Also report Linux cgroup v2 accounting if capped."""
import os
from pathlib import Path
import resource
import subprocess
import sys
import time


def group_path():
    f = Path("/proc/self/cgroup")
    if f.exists():
        for line in f.read_text().splitlines():
            if line.startswith("0::/"):
                return Path("/sys/fs/cgroup") / line[4:]
    return None


def run(*args):
    t = time.monotonic()
    proc = subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output, _ = proc.communicate()
    log = output.decode()
    print(log, end="")
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(Path(args[0]).name, *(Path(a).name if a.startswith("/") else a for a in args[1:]), f"RC={proc.returncode}",
          f"elapsed_s={time.monotonic()-t:.2f}", f"max_child_RSS_to_date_KiB={peak}", flush=True)
    if proc.returncode or "sorryAx" in log or "ofReduceBool" in log:
        raise SystemExit(proc.returncode or 1)
    return log


if __name__ == "__main__":
    os.chdir(Path(__file__).resolve().parents[1] / "lean")
    os.environ.update(LEAN_NUM_THREADS="1", OMP_NUM_THREADS="2", CUDA_VISIBLE_DEVICES="")
    if hasattr(os, "sched_getaffinity"):
        os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:2])
    c = group_path()
    if c and (c / "memory.max").exists():
        print("memory.max bytes", (c / "memory.max").read_text().strip())
    if "version 4.37.1," not in run("lean", "--version"):
        sys.exit("Lean version mismatch")
    run("lean", "-j1", "Astra.lean")
    run("lake", "build", "--wfail")
    run("lake", "env", str(Path.home() / ".local/bin/leanchecker"), "--fresh", "-v", "Astra")
    if c and (c / "memory.peak").exists():
        print("memory.peak bytes", (c / "memory.peak").read_text().strip())
