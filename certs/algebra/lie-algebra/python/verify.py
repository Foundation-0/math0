"""Reconstruct the canonical certificate stream and compare every record."""

import hashlib
import sys
from pathlib import Path

# Isolated Python intentionally omits the script directory.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from cartan import CATALOG, classification, require
from geometry import SYSTEMS, geometry
from reps import representations


def dihedral(m, x, y, row):
    """Test a unit-length-ratio pair with Cartan entry x + y phi, phi^2=phi+1."""
    def subtract(u, v):
        return (u[0] - v[0], u[1] - v[1])

    def scale(u):
        a, b = u
        return (x * a + y * b, y * a + (x + y) * b)

    zero, one = (0, 0), (1, 0)
    basis = ((one, zero), (zero, one))
    images = basis
    for i in range(1, m + 1):
        new = []
        for a, b in images:
            b = subtract(subtract(zero, b), scale(a))
            a = subtract(subtract(zero, a), scale(b))
            new.append((a, b))
        images = tuple(new)
        require((images == basis) == (i == m), "dihedral order")
    require((y == 0) == (m == 3), "dihedral integrality")
    row("PAIR", m, x, y, int(y == 0))


class Stream:
    def __init__(self, source):
        self.source = source
        self.digest = hashlib.sha256()
        self.count = 0
        self.theorems = 0

    def row(self, tag, *fields):
        self.count += 1
        if tag in {"TYPE", "SYSTEM", "TRIALITY", "KISSING", "BRAID",
                   "DIM", "TABLE", "TENSOR", "PAIR"}:
            self.theorems += 1
        line = (" ".join(map(str, (tag, *fields))) + "\n").encode("ascii")
        if self.source is None:
            sys.stdout.buffer.write(line)
        else:
            raw = self.source.read(len(line))
            if raw != line:
                raise ValueError(f"record {self.count} ({tag}) differs")
            self.digest.update(raw)


def certify(source):
    stream = Stream(source)
    row = stream.row
    row("LIE", 1)
    dihedral(3, -1, 0, row)
    dihedral(5, 0, -1, row)
    for name in CATALOG:
        system = classification(name, row)
        if name in SYSTEMS:
            geometry(system, row)
            representations(system, row)
    row("END", stream.theorems, stream.count + 1)
    if source is not None:
        require(not source.read(1), "trailing data")
        print(stream.digest.hexdigest())


def main():
    if len(sys.argv) != 2:
        raise ValueError("usage: verify.py FILE | --generate")
    if sys.argv[1] == "--generate":
        certify(None)
    else:
        with open(sys.argv[1], "rb") as source:
            certify(source)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        sys.exit(f"reject: {error}")
