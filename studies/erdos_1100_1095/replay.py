"""Compile and run the exhaustive search, returning its deterministic transcript."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile


def search(*, scalar=False):
    source = Path(__file__).resolve().with_name("chambers.cpp")
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "chambers"
        flags = ["-DSCALAR"] if scalar else ["-march=native"]
        subprocess.run([os.environ.get("CXX", "g++"), "-std=c++17", "-O3",
                        "-fopenmp", *flags, source, "-o", binary], check=True)
        env = os.environ.copy()
        env.setdefault("OMP_NUM_THREADS", "8")
        return subprocess.check_output([binary], env=env)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--scalar", action="store_true", help="compile the scalar recurrence")
    args = parser.parse_args()
    print(search(scalar=args.scalar).decode("ascii"), end="")
