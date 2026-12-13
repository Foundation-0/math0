"""End-to-end median process time on the full valid corpus, including I/O."""
import resource
import sys
from pathlib import Path
from statistics import median
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parent))

from harness import ROOT, configure, run, same


def main():
    configure()
    data = b"".join((ROOT / "certificates" / name).read_bytes()
                    for name in ("examples.cert", "grid.cert"))
    expected = b"OK\n"*3265
    programs = {"Python": [sys.executable, "-I", "-B", ROOT / "verify.py"],
                "C11": [ROOT / "build/release"], "instrumented": [ROOT / "build/san"]}
    measurements = {key: [] for key in programs}
    for _ in range(5):
        for name, cmd in programs.items():
            start = perf_counter_ns()
            output = run(cmd, data=data)
            measurements[name].append(perf_counter_ns() - start)
            same(output, expected, name)
    for name, samples in measurements.items():
        print(name, "median ns", median(samples), "runs", *samples)
    ratio = median(measurements["Python"]) * 100 // median(measurements["C11"])
    print(f"C speed ratio {ratio // 100}.{ratio % 100:02d}x")
    print("Peak verifier RSS (KiB)", resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)


if __name__ == "__main__":
    main()
