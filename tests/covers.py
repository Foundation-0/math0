"""Enumerate every simple regular cover by nonempty subsets on 2, 3, 4 points."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "python"))
from cones import _cover_record


def suite():
    # Entry k-1 is the expected number of covers of multiplicity k.
    histograms = {2: [2, 1], 3: [5, 8, 5, 1], 4: [15, 80, 205, 278, 205, 80, 15, 1]}
    lines = []
    for n, expected in histograms.items():
        subsets = range(1, 1 << n)
        # Each vertex has an incidence mask among the 2^n - 1 possible sets.
        incidence = [sum(1 << (s-1) for s in subsets if s & (1 << i)) for i in range(n)]
        histogram = [0] * len(expected)
        for mask in range(1, 1 << len(subsets)):
            k = (mask & incidence[0]).bit_count()
            if k == 0 or any((mask & x).bit_count() != k for x in incidence[1:]):
                continue
            histogram[k-1] += 1
            sets = [s for s in subsets if mask & (1 << (s-1))]
            record = _cover_record(f"t{n}_{mask:05d}", n, 3, sets)
            lines.append(" ".join(map(str, record)))
        if histogram != expected:
            raise ValueError(f"unexpected multiplicity counts for n={n}, got {histogram}")
    return (f"ITC1 {len(lines)}\n" + "\n".join(lines) + "\n").encode("ascii")


def main():
    data = suite()
    path = ROOT / "build" / "covers.itc"
    path.write_bytes(data)
    expected = sha256(data).hexdigest()
    commands = (
        [sys.executable, "-I", "-B", "-W", "error", ROOT / "python" / "verify.py"],
        [ROOT / "build" / "verify"],
        [ROOT / "build" / "verify-san"],
    )
    for command in commands:
        run = subprocess.run([*command, path], capture_output=True, check=True)
        if run.stderr or run.stdout != f"{expected}\n".encode("ascii"):
            raise ValueError(f"cover suite verification mismatch for {command[0]}")
    print(f"901 simple regular covers passed, SHA-256 {expected}")


if __name__ == "__main__":
    main()
