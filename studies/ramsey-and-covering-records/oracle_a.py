"""Check the six edge labels of each four-set and bind them to the Lean data."""

import itertools
import pathlib
import sys


def parse(path):
    text = path.read_bytes().decode("ascii")
    lines = text.split("\n")
    if len(lines) != 36 or lines.pop() != "":
        raise ValueError("expected 35 terminated lines")
    for i, row in enumerate(lines):
        if len(row) != 35 or row[i] != "-":
            raise ValueError("bad row length or diagonal")
        for j, label in enumerate(row):
            if i != j and (label not in "0123" or lines[j][i] != label):
                raise ValueError("bad undirected edge")
    return lines


def census(rows):
    squares = cliques = sets = 0
    for i, j, k, l in itertools.combinations(range(35), 4):
        sets += 1
        # A cycle consists of two of the three perfect matchings.
        a, b = rows[i][j], rows[k][l]
        c, d = rows[i][k], rows[j][l]
        e, f = rows[i][l], rows[j][k]
        squares += a == b == c == d != "3"
        squares += a == b == e == f != "3"
        squares += c == d == e == f != "3"
        cliques += a == b == c == d == e == f == "3"
    return sets, squares, cliques


def lean_copy(rows, source):
    raw = source.read_text(encoding="utf-8").splitlines()
    first = raw.index("def board : Colour → Nat") + 1
    cells = "".join(rows)
    for k, name in enumerate(("red", "green", "blue", "black")):
        bits = "".join("1" if c == str(k) else "0" for c in reversed(cells))
        if raw[first + k] != f"  | .{name} => 0x{int(bits, 2):x}":
            raise ValueError("matrix and formal certificate differ")


def main():
    root = pathlib.Path(__file__).resolve().parent
    if len(sys.argv) > 2:
        raise ValueError("expected at most one matrix path")
    data = pathlib.Path(sys.argv[1]) if len(sys.argv) == 2 else root / "colouring.txt"
    rows = parse(data)
    count, cycles, cliques = census(rows)
    if count != 52360 or cycles or cliques:
        raise ValueError(f"found {cycles} forbidden cycles and {cliques} black cliques")
    lean_copy(rows, root / "Quadrilateral.lean")
    for colour, expected in (("0", (52360, 3, 0)), ("3", (52360, 0, 71))):
        altered = rows.copy()
        altered[0] = "-" + colour + rows[0][2:]
        altered[1] = colour + rows[1][1:]
        if census(altered) != expected:
            raise RuntimeError("edge mutation failed its negative control")
    totals = [sum(row.count(c) for row in rows) // 2 for c in "0123"]
    print("vertices", len(rows), "edges", *totals)
    print("four-sets", count, "forbidden cycles", cycles, "black cliques", cliques)
    print("Lean masks match and both edge mutations rejected")


if __name__ == "__main__":
    main()
