#!/usr/bin/env python3
"""run_r4.py -- 3x R4 parity for the KP599 release scripts.

Every script is run under the three modes (-I -B), (-I -O -B), (-I -B -W error), sequentially.
PASS requires: exit 0, zero stderr bytes, byte-identical stdout across the three modes (per script).
Writes R4.json and R4_logs/<script>.<mode>.{out,err}.  Exit 0 iff 9/9 runs pass with parity.
"""
import hashlib
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPTS = ["verify_kp599.py", "independent_recheck.py", "mutate_kp599.py"]
MODES = [("IB", ["-I", "-B"]), ("IOB", ["-I", "-O", "-B"]), ("IBWerror", ["-I", "-B", "-W", "error"])]


def main():
    logd = os.path.join(HERE, "R4_logs")
    os.makedirs(logd, exist_ok=True)
    env = {"TMPDIR": HERE, "PYTHONHASHSEED": "0", "LC_ALL": "C", "PYTHONDONTWRITEBYTECODE": "1", "PATH": os.environ.get("PATH", "")}
    runs = []
    ok_all = True
    parity_all = True
    for s in SCRIPTS:
        shas = []
        for tag, flags in MODES:
            p = subprocess.run([sys.executable] + flags + [os.path.join(HERE, s)], cwd=HERE,
                               capture_output=True, env=env)
            base = os.path.join(logd, "%s.%s" % (s[:-3], tag))
            with open(base + ".out", "wb") as fh:
                fh.write(p.stdout)
            with open(base + ".err", "wb") as fh:
                fh.write(p.stderr)
            sha = hashlib.sha256(p.stdout).hexdigest()
            shas.append(sha)
            good = (p.returncode == 0 and len(p.stderr) == 0)
            ok_all = ok_all and good
            runs.append({"script": s, "mode": " ".join(flags), "exit": p.returncode,
                         "stderr_bytes": len(p.stderr), "stdout_sha256": sha})
            print("%-24s %-16s exit=%d stderr_bytes=%d stdout_sha256=%s" %
                  (s, " ".join(flags), p.returncode, len(p.stderr), sha))
        if len(set(shas)) != 1:
            parity_all = False
    passed = sum(1 for r in runs if r["exit"] == 0 and r["stderr_bytes"] == 0)
    rep = {"python": sys.version.split()[0], "runs": runs, "passed": passed, "total": len(runs),
           "stdout_parity": parity_all}
    with open(os.path.join(HERE, "R4.json"), "w") as fh:
        fh.write(json.dumps(rep, indent=1, sort_keys=True) + "\n")
    print("R4: %d/%d runs exit 0 with empty stderr; stdout parity per script: %s" %
          (passed, len(runs), "YES" if parity_all else "NO"))
    return 0 if (ok_all and parity_all) else 1


if __name__ == "__main__":
    sys.exit(main())
