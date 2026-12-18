"""Compile and run the exhaustive search, returning its deterministic transcript."""

import os
from pathlib import Path
import subprocess
import tempfile


def search():
    source = Path(__file__).resolve().with_name("chambers.cpp")
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "chambers"
        subprocess.run([os.environ.get("CXX", "g++"), "-std=c++17", "-O3",
                        "-fopenmp", "-march=native", source, "-o", binary], check=True)
        env = os.environ.copy()
        env.setdefault("OMP_NUM_THREADS", "8")
        return subprocess.check_output([binary], env=env)


if __name__ == "__main__":
    print(search().decode("ascii"), end="")
