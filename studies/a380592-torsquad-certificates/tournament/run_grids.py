"""Build and regenerate independent finite-field bins, with bounded concurrency."""

import os
from pathlib import Path
from subprocess import run
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
import sys

ROOT = Path(__file__).resolve().parent
os.environ.update(CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1")


def main():
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "grids.txt"
    jobs = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    if jobs not in range(1, 7):
        raise ValueError("jobs must be in 1..6")
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "grid"
        run(
            [
                "gcc",
                "-O3",
                "-std=c11",
                "-march=native",
                "-Wall",
                "-Wextra",
                str(ROOT / "grid.c"),
                "-o",
                str(exe),
            ],
            check=True,
        )

        def grid(i):
            return run(
                [exe, str(i // 4), str(1 + i % 4), "11"],
                capture_output=True,
                check=True,
            )

        start = time.monotonic_ns()
        with ThreadPoolExecutor(max_workers=jobs) as pool, out.open("wb") as handle:
            for item in pool.map(grid, range(24)):
                handle.write(item.stdout)
                handle.flush()
                print(item.stderr.decode().strip(), flush=True)
        print("jobs", jobs, "elapsed_ns", time.monotonic_ns() - start)


if __name__ == "__main__":
    main()
