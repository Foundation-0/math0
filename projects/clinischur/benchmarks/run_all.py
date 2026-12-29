"""Run the benchmarks and write one JSON file per benchmark.

    python -I -B benchmarks/run_all.py --out results --workers 8 [--only 1 2 3] [--timing]

The JSON files depend only on the seeds, not on the worker count. ``--timing`` prints triage latency,
which is not reproducible and is therefore never written to them.
"""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common  # noqa: E402

import argparse  # noqa: E402

import bench1_liquid_biopsy  # noqa: E402
import bench2_icu_triage  # noqa: E402
import bench3_grounding_audit  # noqa: E402

BENCHMARKS = {1: ("bench1_liquid_biopsy", bench1_liquid_biopsy), 2: ("bench2_icu_triage", bench2_icu_triage),
              3: ("bench3_grounding_audit", bench3_grounding_audit)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=os.path.join(common.ROOT, "results"))
    ap.add_argument("--workers", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    ap.add_argument("--only", type=int, nargs="*", choices=(1, 2, 3), default=(1, 2, 3))
    ap.add_argument("--timing", action="store_true")
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)
    for n in args.only:
        name, module = BENCHMARKS[n]
        common.dump(module.run(args.workers), os.path.join(args.out, name + ".json"))
        print(f"{name}: written")
    if args.timing:
        print("triage latency", bench2_icu_triage.latency())


if __name__ == "__main__":
    main()
