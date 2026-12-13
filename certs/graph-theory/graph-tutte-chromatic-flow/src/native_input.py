"""Deterministic, decimal interchange and end-to-end native corruption tests."""

from hashlib import shake_256
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from algebra import colour_errors, evaluate, flow_errors, require
from certificates import polynomial


# Put wide products first so even the widest vectors cover them.
GRID = list(product((-100, 100), repeat=2)) + list(product(range(-8, 9), repeat=2))
ROWS = 259


def vectors(row, sample, fives):
    n, edges, k = row["n"], row["edges"], sample["k"]
    m = len(edges)
    for index in range(ROWS):
        seed = f"{row['name']}/{k}/{index}".encode("ascii")
        raw = shake_256(seed).digest(n+m)
        colours = [a % k for a in raw[:n]]
        flows = [a % k for a in raw[n:]]
        if index == 0:
            colours, flows = [0] * n, [0] * m
        elif index == 1:
            colours, flows = [k-1] * n, [k-1] * m
        elif index in (2, 3, ROWS-1):
            if sample["colours"] is not None:
                colours = sample["colours"].copy()
                if index == 3 and edges:
                    u, v = edges[0]
                    colours[u] = colours[v]
            if sample["flow"] is not None:
                flows = sample["flow"].copy()
                if index == 3 and edges:
                    flows[0] = 0
        if row["name"] == "Petersen" and k == 5 and 4 <= index < 4 + len(fives):
            flows = fives[index-4]
        yield [*colours, colour_errors(edges, colours), *flows, flow_errors(n, edges, k, flows)]


def export(path, rows, pairs, fives):
    indices = {name: i for i, name in enumerate(rows)}
    with path.open("w", encoding="ascii", newline="\n") as file:
        def line(*values):
            file.write(" ".join(map(str, values)) + "\n")

        line(1, len(rows), len(pairs), len(GRID), ROWS)
        for x, y in GRID:
            line(x, y)
        for pair in pairs:
            line(indices[pair["primal"]], indices[pair["dual"]])
        for row in rows.values():
            t = polynomial(row)
            nx = 1 + max(i for i, _ in t)
            ny = 1 + max(j for _, j in t)
            line(row["n"], len(row["edges"]), nx, ny)
            for edge in row["edges"]:
                line(*edge)
            line(*(t.get((i, j), 0) for i in range(nx) for j in range(ny)))
            line(*(evaluate(t, x, y) for x, y in GRID))
            for sample in row["samples"][1:]:
                for vector in vectors(row, sample, fives):
                    line(*vector)


def corruption_tests(binary, path):
    data = path.read_bytes()
    lines = data.splitlines(keepends=True)
    first_pair = 1 + len(GRID)
    # The first graph is a single isolated vertex. Locate the next block
    # after its header, constant coefficient, grid values and label rows.
    first = first_pair + int(lines[0].split()[2])
    second = first + 3 + 4 * ROWS

    def change(i, replacement):
        return b"".join(lines[:i] + [replacement + b"\n"] + lines[i+1:])

    # x^24 fits at (2,2) but overflows at (-100,-100).
    unsafe = (b"".join(lines[:first]) + b"2 24 25 1\n" + b"0 1\n"*24 +
              b"0 "*24 + b"1\n" + b"0 "*len(GRID))
    cases = [
        (b"", "missing or malformed"),
        (b"1x", "malformed token"),
        (b"9223372036854775808", "integer overflow"),
        (b"1 129", "out of range"),
        (unsafe, "unsafe Horner"),
        (change(first+1, b"0"), "T(2,2) mismatch"),
        (change(first+2, b"0 " * len(GRID)), "Tutte or dual mismatch"),
        (change(first+3, b"2 0 0"), "out of range"),
        (change(first+3, b"0 0 1"), "flow count mismatch"),
        (change(second+1, b"0 2"), "out of range"),
        (change(second+5, b"0 0 1 0 0 2"), "colour count mismatch"),
        (change(second+5, b"0 0 2 2 0 2"), "out of range"),
        (change(first_pair, b"0 1"), "dual coefficient mismatch"),
        (data + b" 9", "trailing data"),
        (data[:len(data)//2], "missing or malformed"),
    ]
    with TemporaryDirectory() as directory:
        file = Path(directory) / "damaged.txt"
        for damaged, reason in cases:
            file.write_bytes(damaged)
            result = run([binary, file], capture_output=True, timeout=20, check=False)
            diagnostic = result.stderr.decode("ascii", errors="replace").strip()
            require(result.returncode == 1 and diagnostic.startswith("native: ") and
                    reason in diagnostic, f"expected rejection for {reason}, got {diagnostic}")
    return len(cases)
