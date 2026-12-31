"""Count cycles via the three perfect matchings on each four-set."""
from itertools import combinations
from pathlib import Path
import re
import sys


def verify(path):
    rows = path.read_bytes().split(b"\n")
    if len(rows) != 37 or rows.pop() != b"":
        raise SystemExit("malformed rows")
    for i, line in enumerate(rows):
        if len(line) != 36 or line[i] != ord("-"):
            raise SystemExit("malformed length or diagonal")
        for j, value in enumerate(line):
            if i != j and value not in b"0123":
                raise SystemExit("malformed colour")
            if j < i and value != rows[j][i]:
                raise SystemExit("malformed symmetry")

    total = 0
    bad = [0] * 4
    for a, b, c, d in combinations(range(36), 4):
        total += 1
        matches = (bytes((rows[a][b], rows[c][d])),
                   bytes((rows[a][c], rows[b][d])),
                   bytes((rows[a][d], rows[b][c])))
        for k in range(3):
            uniform = matches.count(bytes([48 + k]) * 2)
            bad[k] += uniform * (uniform - 1) // 2
        bad[3] += matches == (b"33",) * 3
    if total != 58905:
        raise SystemExit("incomplete enumeration")
    if any(bad):
        raise SystemExit("forbidden counts " + " ".join(map(str, bad)))

    proof = Path(__file__).with_name("SquareClique.lean").read_text(encoding="utf-8")
    if "def size : Nat := 36\n" not in proof:
        raise SystemExit("different order")
    counts = []
    for number, name in enumerate(("red", "green", "blue", "black")):
        bits = sum(1 << (36 * x + y) for x, line in enumerate(rows)
                   for y, value in enumerate(line) if value == 48 + number)
        found = re.findall(r"^  \| \." + name + r" => (0x[0-9a-f]+)$", proof, re.M)
        if found != [hex(bits)]:
            raise SystemExit("different witness in " + name)
        counts.append(bits.bit_count() // 2)
    print("edges", *counts, "violations", *bad)


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("expected at most one path")
    verify(Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("colouring.txt"))
