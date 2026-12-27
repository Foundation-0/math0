"""Optional independent stabilizer check of the ideal measurement instruments.

Use Stim 1.16. A maximally entangled reference tests arbitrary encoded
information and every stabilizer sector in a single symbolic calculation.
"""


class VerificationError(Exception):
    """Raised when an exact verification check fails."""

from pathlib import Path
import sys
import stim

sys.path.insert(0, str(Path(__file__).resolve().parent))
from codes import LIFTS, make, bits, mask, quotient
from protection import plan
from verify_qldpc_codes import compact


def bell_test(a, scheme):
    n = a["n"]
    rows = a["X"] + a["Z"]
    nx = len(a["X"])
    ref = scheme["total_qubits"]
    b = len(scheme["legs"])
    e = len(scheme["probe_edges"])
    bases = [n + i * (e + b) for i in range(len(rows))]
    c = stim.Circuit()
    c.append("H", list(range(n)))
    c.append("CX", [v for i in range(n) for v in (i, ref + i)])
    for i, off in enumerate(bases):
        qubits = (
            list(range(off, off + b)) if i < nx else list(range(off + b, off + b + e))
        )
        if qubits:
            c.append("H", qubits)
    c.append("TICK")
    future = {}
    for t, layer in enumerate(scheme["gates"]):
        c.append("CX", [q for pair in layer for q in pair])
        c.append("TICK")
        for u, v in layer:
            if min(u, v) < n:
                future.setdefault(min(u, v), []).append((t, max(u, v)))

    def rec(j):
        return stim.target_rec(j - c.num_measurements)

    parities = []

    def check(indices):
        parities.append(indices)
        c.append("DETECTOR", [rec(j) for j in indices])

    # Probe outcomes specify known Pauli byproducts. Record-controlled
    # Pauli corrections here stand for classical frame updates.
    if e:
        for i, off in enumerate(bases):
            start = c.num_measurements
            c.append("M" if i < nx else "MX", list(range(off + b, off + b + e)))
            for cycle in scheme["cycles"]:
                check([start + j for j in bits(cycle)])
            for h, f in enumerate(scheme["frame"]):
                for j in bits(f):
                    for q, uses in future.items():
                        for t, v in uses:
                            if v != off + h:
                                continue
                            gate = "CX" if i < nx else "CZ"
                            c.append(gate, [rec(start + j), q])
                            for u, r in uses:
                                if u > t and (r < bases[nx]) != (i < nx):
                                    c.append(gate, [rec(start + j), r])

    def observe(row, s, offset):
        targets = []
        for q in row:
            if targets:
                targets.append(stim.target_combiner())
            targets.append((stim.target_x if s == "X" else stim.target_z)(offset + q))
        c.append("MPP", targets)
        return c.num_measurements - 1

    for i, (off, row) in enumerate(zip(bases, rows)):
        s = "X" if i < nx else "Z"
        j = c.num_measurements
        c.append("MX" if i < nx else "M", list(range(off, off + b)))
        for offset in (0, ref):
            check([*range(j, j + b), observe(row, s, offset)])
    # Logical Bell correlations are joint observables. Measuring one side
    # alone here would destroy correlation in the conjugate basis.
    for s in "XZ":
        h = a["Z" if s == "X" else "X"]
        for v in quotient(list(map(mask, h)), list(map(mask, a[s])), n):
            r = list(bits(v))
            check([observe(r + [q + ref for q in r], s, 0)])
    c.detector_error_model(allow_gauge_detectors=False)
    sample = c.reference_sample()
    if not (all(sum(int(sample[j]) for j in q) % 2 == 0 for q in parities)):
        raise VerificationError("stim_check.py:96: all(sum(int(sample[j]) for j in q) % 2 == 0 for q in parities)")
    return c


if __name__ == "__main__":
    for name in LIFTS:
        a = make(name)
        for style, scheme in [
            ("compact", compact(a)),
            ("protected", plan(a, "flag" if name == "P14" else "split")),
        ]:
            c = bell_test(a, scheme)
            print(name, style, c.num_detectors, "deterministic even parities")
