"""Mutation suite for verify_ski_diff_rings.py.

Each semantic mutant is a single exact string replacement in the verifier
source.  Every mutant run is paired with a control run of the pristine
verifier under the same interpreter mode, so a kill is attributable to
the mutation and not to the environment.  Mutants run under both
-I -B and -I -O -B; because the verifier raises RuntimeError instead of
using assert, kills must occur under -O as well.

Classification per run:
  killed        exit nonzero with the expected RuntimeError check label
  crash_as_kill exit nonzero without that label (a crash, not a check)
  wrong_scorer  exit zero (the mutant survived; the scorer missed it)

The suite exits nonzero unless every mutant is killed under both modes
with crash_as_kill = 0 and wrong_scorer = 0.  Output is deterministic.
"""

import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
VERIFIER = os.path.join(HERE, "verify_ski_diff_rings.py")

MODES = [("-I", "-B"), ("-I", "-O", "-B")]

# (id, old, new, expected check label).  Each old string must occur
# exactly once in the verifier source.
MUTATIONS = [
    ("m01-census",
     '16896, 109824)[n - 1], "census")',
     '16896, 109825)[n - 1], "census")',
     "census"),
    ("m02-pure-count",
     'check(len(pure) == catalan(7) == 429, "pure count")',
     'check(len(pure) == catalan(7) == 428, "pure count")',
     "pure count"),
    ("m03-pure-edges",
     'check(edges8 == 210, "pure edges 8")',
     'check(edges8 == 211, "pure edges 8")',
     "pure edges 8"),
    ("m04-split",
     '== (429, 109374, 21), "8 split")',
     '== (429, 109375, 21), "8 split")',
     "8 split"),
    ("m05-right-delta",
     '== 2 - xs, "right delta 2-|x|")',
     '== ys + 2, "right delta 2-|x|")',
     "right delta 2-|x|"),
    ("m06-depth-delta",
     '== -xs, "depth delta -|x|")',
     '== -1, "depth delta -|x|")',
     "depth delta -|x|"),
    ("m07-bound-b",
     'return max(int(n == 4), n - 4)',
     'return max(int(n == 4), n - 3)',
     "bound B"),
    ("m08-w-loop",
     "check(loops == ['WWW'], \"unique W loop\")",
     "check(loops == ['WW'], \"unique W loop\")",
     "unique W loop"),
    ("m09-nine-cycle",
     'v = advance(t, 2)',
     'v = advance(t, 1)',
     "9 cycle"),
    ("m10-legendre",
     'vp_legendre(x, p) == x // p, "legendre range")',
     'vp_legendre(x, p) == (x + 1) // p, "legendre range")',
     "legendre range"),
    ("m11-factors",
     '== (m, n * m),',
     '== (m, n * m + 1),',
     "invariant factors"),
    ("m12-z4",
     'len(diff) == 64, "Z4")',
     'len(diff) == 63, "Z4")',
     "Z4"),
    ("m13-witt",
     'check(good == 1 + n * (p - 1), "Witt count")',
     'check(good == 1 + n * p, "Witt count")',
     "Witt count"),
]


def fail(label):
    raise RuntimeError(label)


def run_python(flags, script, cwd):
    return subprocess.run([sys.executable] + list(flags) + [script],
                          capture_output=True, cwd=cwd)


def classify(proc, label):
    if proc.returncode == 0:
        return "wrong_scorer"
    err = proc.stderr
    if b"RuntimeError" in err and label.encode() in err:
        return "killed"
    return "crash_as_kill"


def main():
    with open(VERIFIER, "r", encoding="utf-8") as fh:
        source = fh.read()
    for mid, old, new, label in MUTATIONS:
        if source.count(old) != 1:
            fail("mutation anchor not unique: " + mid)
        if old == new:
            fail("mutation is a no-op: " + mid)
    workers = min(8, os.cpu_count() or 1)
    results = {}
    controls = {}
    with tempfile.TemporaryDirectory() as tmp:
        jobs = []
        with ThreadPoolExecutor(max_workers=workers) as pool:
            for mode in MODES:
                tag = " ".join(mode)
                jobs.append((tag, "control", None,
                             pool.submit(run_python, mode, VERIFIER, tmp)))
                for mid, old, new, label in MUTATIONS:
                    path = os.path.join(tmp, mid + ".py")
                    with open(path, "w", encoding="utf-8") as fh:
                        fh.write(source.replace(old, new))
                    jobs.append((tag, mid, label,
                                 pool.submit(run_python, mode, path, tmp)))
            for tag, mid, label, fut in jobs:
                proc = fut.result()
                if mid == "control":
                    ok = (proc.returncode == 0 and proc.stderr == b""
                          and proc.stdout.endswith(b"OK\n"))
                    controls[tag] = ok
                    print("MUTATION control [%s] %s"
                          % (tag, "ok" if ok else "FAILED"))
                else:
                    results[(tag, mid)] = classify(proc, label)
    killed_runs = 0
    crash = 0
    wrong = 0
    per_mutant = {}
    for mode in MODES:
        tag = " ".join(mode)
        if not controls.get(tag):
            fail("control run failed under " + tag)
        for mid, old, new, label in MUTATIONS:
            status = results[(tag, mid)]
            print("M [%s] %s %s %s" % (tag, mid, status, label))
            per_mutant.setdefault(mid, []).append(status)
            if status == "killed":
                killed_runs += 1
            elif status == "crash_as_kill":
                crash += 1
            else:
                wrong += 1
    killed = sum(1 for st in per_mutant.values()
                 if all(s == "killed" for s in st))
    pairs = len(MODES) * len(MUTATIONS)
    print("MUTATION mutants=%d killed=%d killed_runs=%d crash_as_kill=%d"
          " wrong_scorer=%d modes=%d pairs=%d"
          % (len(MUTATIONS), killed, killed_runs, crash, wrong,
             len(MODES), pairs))
    if crash or wrong or killed != len(MUTATIONS):
        fail("mutation suite incomplete")
    print("MUTATION OK")


if __name__ == "__main__":
    main()
