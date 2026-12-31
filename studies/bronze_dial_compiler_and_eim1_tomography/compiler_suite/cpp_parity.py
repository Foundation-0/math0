#!/usr/bin/env python3
"""Compare the compiled dial_verifier.hpp with Python: every value, not a digest.   cpp_parity.py PATH_TO_test_dial_verifier"""
import os, subprocess, sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from suite_common import FREE, LCG, Checks
from dial_compiler import regression_machines, run_in_order, synthesize, violations
from compute_multipliers import lead_and_buffers


def dump(exe, mode, width, data=None):
    out = subprocess.run([exe, mode], input=data, capture_output=True, check=True).stdout
    return np.frombuffer(out, np.int32).reshape(-1, width) if data is None else out


def grid_reference():
    """Step-by-step recurrences for 115,200 machines. They share no formula with the closed forms in the header."""
    out = []
    for B in range(1, 13):
        for a in range(1, 7):
            for b in range(1, 6):
                R, W, simple = [], [], []                    # simple order, free ports
                for i in range(40):
                    R.append(max(W[i - 1] if i else 0, W[i - B] + b if i >= B else 0))
                    W.append(R[i] + a)
                    simple.append(W[i] + b)
                for P in range(1, 9):
                    r = []                                   # separate ports, every read as early as possible
                    for i in range(40):
                        r.append(max(r[i - 1] if i else 0, r[i - P] + 1 if i >= P else 0, r[i - B] + a + b if i >= B else 0))
                    out += [(s, x + a + b) for s, x in zip(simple, r)]
    return np.array(out, np.int32)


def stream_reference():
    g, out = LCG(3), []
    for _ in range(5000):
        n, t, need = 2 + g(12), g(8), []
        for _ in range(n):
            t += g(5)
            need.append(t)
        B, L, P = 1 + g(5), 1 + g(6), (1, 2, FREE)[g(3)]
        s, stall = [], -1
        for i, d in enumerate(need):
            t = max(0, s[-1] if s else 0, s[i - P] + 1 if i >= P else 0, need[i - B] + 1 if i >= B else 0)
            if t + L > d:
                stall = i
                break
            s.append(t)
        margin = all(need[i + B] - need[i] >= L + 1 for i in range(n - B))
        out.append((stall, margin, *lead_and_buffers(need, L, P)))
    return np.array(out, np.int32)


def main(exe):
    ck = Checks("PARITY dial_verifier.hpp against Python")
    c, p = dump(exe, "--grid", 2), grid_reference()
    ck("P1 t_simple and t_optimal, every machine", len(p) == 115200 and np.array_equal(c, p), f"{len(p)} machines, {p.size} values")
    c, p = dump(exe, "--streams", 4), stream_reference()
    only = int(((p[:, 0] >= 0) & (p[:, 1] == 1)).sum())
    ck("P2 irregular streams: first stall, margin test, lead-in and buffer count", len(p) == 5000 and np.array_equal(c, p) and only == 542, f"{len(p)} streams, {p.size} values, {only} margin-only stalls")
    g, lines, want = LCG(31), [], []
    sep, sha = regression_machines()
    for k, m in enumerate(sep + sha):
        _, r, w = run_in_order(m, synthesize(m).order)
        for damaged in (False, True):
            r2, w2 = list(r), list(w)
            if damaged:
                x, i = (r2, w2)[g(2)], g(m.n)
                x[i] += (-1, 1)[g(2)]
                if r2 != sorted(r2) or w2 != sorted(w2):     # the C++ verifier is for tile-order schedules only
                    continue
            lines.append(" ".join(map(str, (m.n, m.buffers, m.read_lat, m.write_lat, m.read_ports, m.write_ports, m.shared_ports, *r2, *w2))))
            want.append(not violations(m, r2, w2))
    got = [x == b"0" for x in dump(exe, "--schedules", 0, "\n".join(lines).encode()).split()]
    ck("P3 verify() accepts and rejects the same schedules, shared ports included", got == want and 0 < sum(want) < len(want), f"{len(want)} schedules, {len(want) - sum(want)} rejected")
    return ck.done()


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
