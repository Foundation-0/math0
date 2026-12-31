"""Matched-seed memory simulation. Only a C++17 compiler is required."""


class VerificationError(Exception):
    """Raised when an exact verification check fails."""

import argparse
import csv
import math
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from codes import ROOT, LIFTS, bits, make, audit
from circuits import columns
from protection import plan, protected_columns

GRID = [0.001, 0.002, 0.003, 0.005, 0.007, 0.01, 0.015, 0.02, 0.03, 0.04, 0.05]
EXTRA = {
    0: [
        0.011,
        0.012,
        0.013,
        0.014,
        0.016,
        0.017,
        0.018,
        0.019,
        0.021,
        0.022,
        0.023,
        0.024,
        0.025,
        0.026,
        0.027,
        0.028,
        0.029,
        0.032,
        0.034,
        0.036,
        0.038,
    ],
    3: [0.00125, 0.0015, 0.00175, 0.0025, 0.0035, 0.004, 0.0045, 0.006],
}
NAMES = [*LIFTS, "Gross", "S9", "S10", "S11", "S12"]


def wilson(f, n):
    z = 1.959963984540054
    p = f / n
    r = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n))
    return 0.0 if f == 0 else max(
        0, (p + z * z / (2 * n) - r) / (1 + z * z / n)
    ), 1.0 if f == n else min(1, (p + z * z / (2 * n) + r) / (1 + z * z / n))


def channel(a, r, design=None):
    msg = []
    for s in "XZ":
        events, m = protected_columns(a, s, r, design) if design else columns(a, s, r)
        msg.append(f"{len(events)} {m}")
        for v, label, mul in events:
            if not (v or not label): raise VerificationError("bench_qldpc_decoder.py:62: v or not label")
            msg.append(" ".join(map(str, [mul, label, v.bit_count(), *bits(v)])))
    return "\n".join(msg) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--capacity", type=int, default=100000)
    parser.add_argument("--circuit", type=int, default=5000)
    parser.add_argument("--protected", type=int, default=3000)
    parser.add_argument("--grid", choices=["all", "base", "fine"], default="all")
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--output", default="benchmark.csv")
    args = parser.parse_args()
    jobs = []
    for name in NAMES:
        a = make(name)
        audit(a)
        for r, shots, mode in [
            (0, args.capacity, "capacity"),
            (3, args.circuit, "compact"),
            (3, args.protected if name in LIFTS else 0, "protected"),
        ]:
            if not shots:
                continue
            design = (
                plan(a, "flag" if name == "P14" else "split")
                if mode == "protected"
                else None
            )
            cost = (
                design["total_qubits"]
                if design
                else a["n"] + (len(a["X"]) + len(a["Z"]) if r else 0)
            )
            body = channel(a, r, design)
            for i, p in enumerate(GRID + EXTRA[r]):
                if (
                    args.grid == "base"
                    and p not in GRID
                    or args.grid == "fine"
                    and p in GRID
                ):
                    continue
                jobs.append(
                    (
                        name,
                        mode,
                        cost,
                        r,
                        p,
                        shots,
                        body,
                        810000000 + 10000000 * r + 200000 * i,
                    )
                )
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "decoder"
        subprocess.run(
            ["g++", "-std=c++17", "-O3", str(ROOT / "minsum.cpp"), "-o", str(exe)],
            check=True,
        )

        def simulate(job):
            name, mode, cost, r, p, n, body, seed = job
            iters = 20 if r == 0 else 10
            result = subprocess.check_output(
                [str(exe)], text=True, input=f"{p} {n} {iters} {seed}\n" + body
            )
            fail, fx, fz, ox, oz = map(int, result.split())
            lo, hi = wilson(fail, n)
            a = make(name)
            return dict(
                code=name,
                mode=mode,
                rounds=r,
                p=p,
                seed=seed,
                trials=n,
                failures=fail,
                fail_X=fx,
                fail_Z=fz,
                osd_X=ox,
                osd_Z=oz,
                block=fail / n,
                low=lo,
                high=hi,
                physical=cost,
                k=a["k"],
                per_physical=fail / n / cost,
                low_per_physical=lo / cost,
                high_per_physical=hi / cost,
                per_logical_equivalent=1 - (1 - fail / n) ** (1 / a["k"]),
            )

        with (
            ThreadPoolExecutor(args.jobs) as pool,
            open(args.output, "w", newline="") as out,
        ):
            writer = None
            for row in pool.map(simulate, jobs):
                if not writer:
                    writer = csv.DictWriter(out, row.keys(), lineterminator="\n")
                    writer.writeheader()
                writer.writerow(row)
                out.flush()
                if (
                    row["p"]
                    == (GRID if args.grid == "base" else EXTRA[row["rounds"]])[-1]
                ):
                    print(row["code"], row["mode"], "complete", flush=True)


if __name__ == "__main__":
    main()
