#!/usr/bin/env python3
"""Run a command, or time every module on its own: wall seconds and peak RSS.

  python3 -I dev/measure.py cmd  COMMAND...
  python3 -I dev/measure.py modules [JOBS]      (needs a finished build)
"""
import os, pathlib, resource, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parent.parent

def one(cmd, quiet):
    t = time.monotonic()
    out = subprocess.DEVNULL if quiet else None
    p = subprocess.Popen(cmd, cwd=ROOT, stdout=out)
    _, st, ru = os.wait4(p.pid, 0)
    return os.waitstatus_to_exitcode(st), time.monotonic() - t, ru.ru_maxrss / 1024

if sys.argv[1] == "cmd":
    rc, w, m = one(sys.argv[2:], False)
    print("RC=%d wall=%.2fs peak_rss=%.0fMiB" % (rc, w, m))
    sys.exit(rc)
jobs = int(sys.argv[2]) if len(sys.argv) > 2 else 4
env = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, capture_output=True, text=True)
os.environ["LEAN_PATH"] = env.stdout.strip()
lean = subprocess.run(["lake", "env", "which", "lean"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
files = sorted(p.relative_to(ROOT) for p in (ROOT / "CliffordT").rglob("*.lean")) + [pathlib.Path("CliffordT.lean")]
with ThreadPoolExecutor(jobs) as ex:
    res = list(ex.map(lambda f: one([lean, str(f)], True), files))
print("| module | RC | wall (s) | peak RSS (MiB) |\n|---|---:|---:|---:|")
for f, (rc, w, m) in zip(files, res):
    print("| `%s` | %d | %.2f | %.0f |" % (f, rc, w, m))
print("| maximum | %d | %.2f | %.0f |" % (max(r[0] for r in res), max(r[1] for r in res), max(r[2] for r in res)))
