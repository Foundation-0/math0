#!/usr/bin/env python3
"""mutate_jung_lew_3657.py -- adversarial mutation harness.

Each mutant is a single textual change to verify_jung_lew_3657.py or independent_recheck.py
(witness data, rank targets, certificate formulas, rules, primes, expected tables, digests).
A mutant is KILLED iff the mutated script exits with status 1 and prints its FAIL verdict line.
A mutant that exits 0 SURVIVES; any other exit (traceback) is a CRASH.  Target: 100% killed,
0 survivors, 0 crashes.  Mutants run in a private temporary directory with `python3 -I -B`.
"""
import os
import sys
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
V = "verify_jung_lew_3657.py"
R = "independent_recheck.py"

# (id, file, old, new, dmax)
MUTANTS = [
    ("V01-prime-composite", V, "PRIME = (1 << 61) - 1", "PRIME = (1 << 61) + 1", 6),
    ("V02-witness-degenerate", V, "next(g) % 1000 + 1 for _ in range(m)", "next(g) % 1 + 1 for _ in range(m)", 6),
    ("V03-rank-target", V, "return rank_mod(rows, PRIME) == len(rows)", "return rank_mod(rows, PRIME) == len(rows) + 1", 6),
    ("V04-overlap-weakened", V, "g = max(g, comb(max(0, a + min(j, m) - m) + 1, 2))", "g = max(g, comb(max(0, a + min(j, m) - m), 2))", 6),
    ("V05-overlap-strengthened", V, "tot += comb(a + 1, 2)", "tot += comb(a, 2)", 6),
    ("V06-no-merge-preds", V, "        x = [ns[l] for l in range(len(ns)) if l not in (i, j)] + [ns[i] + ns[j]]\n        out.add(", "        x = [ns[l] for l in range(len(ns)) if l not in (i, j)] + [ns[i] + ns[j]]\n        0 and out.add(", 8),
    ("V07-maxwell-strict", V, "return sum(comb(x, 2) for x in ns) <= comb(sum(ns) - d, 2)", "return sum(comb(x, 2) for x in ns) < comb(sum(ns) - d, 2)", 6),
    ("V08-window-shrunk", V, "return comb(d + 2, 2) if d >= 3 else 7", "return comb(d + 2, 2) - 1 if d >= 3 else 7", 6),
    ("V09-coning-wrong-dim", V, "return status(d - 1, ns[:-1])", "return status(d, ns[:-1])", 6),
    ("V10-expected-count", V, "6: (2744, 36, 11)", "6: (2744, 37, 11)", 6),
    ("V11-digest", V, "6: \"19faea5adc", "6: \"19faea5adb", 6),
    ("V12-gale-identity", V, "return rR, d * N - comb(d + 1, 2) - c + rG, m", "return rR, d * N - comb(d + 1, 2) - c + rG + 1, m", 6),
    ("V13-sym-asymmetric", V, "out.append(x[a] * y[a] if a == b else x[a] * y[b] + x[b] * y[a])", "out.append(x[a] * y[a] if a == b else x[a] * y[b])", 6),
    ("V14-formula-pair-strict", V, "if dij >= 1 and t[i] + t[j] < comb(dij + 2, 2):", "if dij >= 1 and t[i] + t[j] <= comb(dij + 2, 2):", 6),
    ("V15-bolker-roth-strict", V, "return a >= d + 1 and b >= d + 1 and a + b >= comb(d + 2, 2)", "return a >= d + 1 and b >= d + 1 and a + b > comb(d + 2, 2)", 6),
    ("V16-exception-dropped", V, "EXCEPTIONS = {(8, (10, 6, 4))}", "EXCEPTIONS = set()", 8),
    ("V17-cert-pairs-only", V, "def overlap_cert(ns, m, tmax=3):", "def overlap_cert(ns, m, tmax=2):", 8),
    ("V18-small-graph-rule", V, "        return all(x == 1 for x in ns)                      # R0", "        return True                      # R0", 6),
    ("R01-prime-composite", R, "Q = 2147483647", "Q = 2147483649", 6),
    ("R02-primal-degenerate", R, "coords = [[next(gen) % 997 - 498", "coords = [[next(gen) % 1 - 0", 6),
    ("R03-quadric-antisym", R, "return lu1 * lv2 + lv1 * lu2", "return lu1 * lv2 - lv1 * lu2", 6),
    ("R04-exception-dropped", R, "if dd == 8 and sorted(rest) == [4, 6, 10]:", "if dd == 8 and sorted(rest) == [4, 6, 11]:", 8),
    ("R05-bolker-roth-weak", R, "return min(a, b) >= d + 1 and a + b >= comb(d + 2, 2)", "return min(a, b) >= d and a + b >= comb(d + 2, 2)", 6),
    ("R06-expected-count", R, "5: (503, 12)", "5: (503, 13)", 6),
    ("R07-target", R, "return d * n - comb(d + 1, 2) if n >= d + 1 else comb(n, 2)", "return d * n - comb(d + 1, 2) + 1 if n >= d + 1 else comb(n, 2)", 6),
    ("R08-maxwell", R, "return edges >= d * n - comb(d + 1, 2)", "return edges > d * n - comb(d + 1, 2)", 6),
    ("R09-split-cap", R, "if s1 <= m - 1 and n - s1 <= m - 1:", "if s1 <= m and n - s1 <= m:", 6),
    ("R10-annihilator-sign", R, "x[c] = -rows[i][free[0]]", "x[c] = rows[i][free[0]]", 6),
    ("R11-br-boundary-target", R, "good = any(primal_rank_mod_q((a, b), d, 31337 * d + s) == rigid_target(a + b, d)", "good = any(primal_rank_mod_q((a, b), d, 31337 * d + s) == rigid_target(a + b, d) + 1", 6),
    ("V19-formula-patched-d9", V, "EXCEPTIONS = {(8, (10, 6, 4))}", "EXCEPTIONS = {(8, (10, 6, 4)), (9, (12, 6, 5))}", 6),
]


def run_mutant(mut):
    mid, fname, old, new, dmax = mut
    with open(os.path.join(HERE, fname), encoding="utf-8") as fh:
        src = fh.read()
    hits = src.count(old)
    if hits != 1:
        return mid, "BADPATTERN(%d)" % hits
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, fname)
        with open(path, "w", encoding="utf-8") as fh:
            fh.write(src.replace(old, new))
        proc = subprocess.run([sys.executable, "-I", "-B", path, "--dmax", str(dmax)],
                              capture_output=True, text=True, cwd=tmp, timeout=600)
    verdict_fail = ("RESULT: FAIL" in proc.stdout) or ("RECHECK: FAIL" in proc.stdout)
    if proc.returncode == 1 and verdict_fail:
        return mid, "KILLED"
    if proc.returncode == 0:
        return mid, "SURVIVED"
    return mid, "CRASH(rc=%d)" % proc.returncode


def main():
    # baseline: unmutated scripts must pass at the dmax values used
    for fname in (V, R):
        for dmax in sorted(set(m[4] for m in MUTANTS)):
            proc = subprocess.run([sys.executable, "-I", "-B", os.path.join(HERE, fname), "--dmax", str(dmax)],
                                  capture_output=True, text=True, timeout=600)
            ok = proc.returncode == 0 and ("RESULT: PASS" in proc.stdout or "RECHECK: PASS" in proc.stdout)
            print("baseline %s dmax=%d: %s" % (fname, dmax, "PASS" if ok else "FAIL"))
            if not ok:
                print("MUTATION: ABORT (baseline failed)")
                raise SystemExit(1)
    with ThreadPoolExecutor(max_workers=8) as ex:
        results = list(ex.map(run_mutant, MUTANTS))
    killed = sum(1 for _, r in results if r == "KILLED")
    for mid, r in results:
        print("%-28s %s" % (mid, r))
    print("mutants: %d killed: %d survived: %d crashed/other: %d" % (
        len(results), killed, sum(1 for _, r in results if r == "SURVIVED"),
        len(results) - killed - sum(1 for _, r in results if r == "SURVIVED")))
    if killed != len(results):
        print("MUTATION: FAIL")
        raise SystemExit(1)
    print("MUTATION: PASS (100% kill)")


if __name__ == "__main__":
    main()
