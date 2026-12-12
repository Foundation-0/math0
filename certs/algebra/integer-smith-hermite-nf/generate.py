"""Reproduce the integer certificate corpus byte for byte."""

import hashlib
import json
from itertools import accumulate, combinations
from operator import mul
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

from forms import column_hermite, row_hermite, smith, solve
from pitfalls import examples


def projective_plane():
    """Oriented boundary from the ten increasing faces on six vertices."""
    faces = ("123", "134", "145", "156", "126", "235", "346", "245", "356", "246")
    edges = list(combinations("123456", 2))
    columns = [{(a, b): 1, (b, c): 1, (a, c): -1} for a, b, c in faces]
    return [[col.get(edge, 0) for col in columns] for edge in edges]


def matrices():
    yield "zero", [[0]]
    yield "negative", [[-12]]
    yield "zero-wide", [[0] * 5 for _ in range(3)]
    yield "parity", [[2, 4]]
    yield "wide-integers", [[2, 2**40], [0, 1]]
    yield "two-obstructions", [[2, 0], [0, 0]]
    yield "primitive", [[-6, 15, 10]]
    yield "tall", [[-6], [10], [-14]]
    yield "dependent", [[2, -4, 6], [3, -6, 9], [0, 0, 0]]
    yield "skipped-pivots", [[0, 0, 0], [0, -5, 10], [0, 0, 0], [0, 7, 6]]
    yield "nonchain", [[6, 0, 0], [0, 10, 0], [0, 0, 15]]
    yield "mixed-torsion", [[4, 6, 0], [2, 6, 12], [0, 0, -24]]
    yield "lattice", [[12, 6, 4], [3, 9, 6], [2, 16, 14]]
    yield "d4", [[1, 0, 0, 0], [-1, 1, 0, 0], [0, -1, 1, 1], [0, 0, -1, 1]]
    yield "vandermonde", [[i**j for j in range(6)] for i in range(-2, 4)]
    yield "cycle-laplacian", [
        [2 * (i == j) - int((i - j) % 7 in (1, 6)) for j in range(7)]
        for i in range(7)]
    yield "rp2", projective_plane()
    yield from examples().items()

    # The recurrence fixes all bytes independently of random library versions.
    state = 142857
    for m in range(1, 6):
        for n in range(1, 6):
            for trial in range(3):
                A = []
                for i in range(m):
                    row = []
                    for _ in range(n):
                        state = (1664525 * state + 1013904223) % 2**32
                        row.append(((state >> 16) % 13 - 6) * (trial + 1))
                    A.append(row)
                if trial == 2 and m > 1:
                    A[-1] = [-2 * a for a in A[0]]
                yield f"grid-{m}-{n}-{trial}", A


def certificate(name, A):
    s = smith(A)
    d = s["d"]
    return dict(name=name, A=A, smith=s, column=column_hermite(A),
                row=row_hermite(A), delta=list(accumulate(d, mul)),
                quotient=dict(free=len(A) - len(d), cyclic=[p for p in d if p > 1]))


def right_sides(form):
    A, s = form["A"], form["smith"]
    d = s["d"]
    # In Smith coordinates, perturb an image point in each obstructed direction.
    base = [sum((-1)**j * (j + 1) * x for j, x in enumerate(row)) for row in A]
    yield base
    for i, p in enumerate(d + [0] * (len(A) - len(d))):
        if p != 1:
            yield [b + row[i] for b, row in zip(base, s["Ui"])]
    if form["name"] == "parity":
        yield [1]
    if form["name"] == "two-obstructions":
        yield [1, 1]


def render():
    forms = [certificate(name, A) for name, A in matrices()]
    systems = [dict(name=f["name"], b=b, answer=solve(f["A"], b))
               for f in forms for b in right_sides(f)]
    files = {}
    for name, records in (("forms", forms), ("systems", systems)):
        lines = (json.dumps(r, sort_keys=True, separators=(",", ":")) for r in records)
        files[f"data/{name}.jsonl"] = "".join(line + "\n" for line in lines).encode()
    files["SHA256SUMS"] = "".join(
        f"{hashlib.sha256(content).hexdigest()}  {name}\n"
        for name, content in files.items()).encode()
    return files


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--check"]):
        raise SystemExit("usage: generate.py [--check]")
    for path, blob in render().items():
        if sys.argv[1:]:
            if (ROOT / path).read_bytes() != blob:
                raise SystemExit(f"regeneration differs for {path}")
        else:
            (ROOT / path).write_bytes(blob)
    print("deterministic regeneration OK" if sys.argv[1:] else "wrote corpus and SHA256SUMS")
