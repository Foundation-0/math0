"""Exercise the producer on tableaux outside the published catalogue."""

from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
api = runpy.run_path(str(ROOT / "generate.py"))


def stability(matrix, weights):
    A, b, _ = api["tableau"](matrix, weights)
    return api["stability"](A, b)


def check_reconstruction(s, seed):
    A = [[F((13*i + seed*j + 17*i*j - 2) % 9 - 4, 1 + i + j)
          for j in range(s)] for i in range(s)]
    b = [F((11*i + 13*seed) % 5 - 2, i + 1) for i in range(s)]
    p, q = stability(A, b)
    if q[0] != 1 or max(len(p), len(q)) > s + 1 or not p[-1] or not q[-1]:
        raise ValueError("invalid reconstruction degrees or normalization")
    # Use row powers b^T A^k and continue beyond the 2s coefficients used to fit Q.
    series = [F(1)]
    row = b
    for k in range(1, 3*s + 4):
        series.append(sum(row))
        row = [sum(x*y for x, y in zip(row, col)) for col in zip(*A)]
        coefficient = sum(x * series[k-j] for j, x in enumerate(q[:k+1]))
        if coefficient != (p[k] if k < len(p) else 0):
            raise ValueError(f"reconstruction failed for {s=}, {seed=}, {k=}")


def check_cancellations():
    # b^T A = b^T eliminates one factor of (1-z)^2 from the denominator.
    b = [F(1, 2)] * 2
    if stability([[2, 1], [-1, 0]], b) != ([1], [1, -1]):
        raise ValueError("repeated denominator factor survived")
    # b^T A = 0 eliminates the entire denominator 1-z.
    if stability([[2, 1], [-2, -1]], b) != ([1, 1], [1]):
        raise ValueError("removable pole survived")


def check_tableaux():
    weights = api["elementary_weights"]
    phi = weights([[0, 0], [F(2, 3), 0]], [F(1, 4), F(3, 4)], [0, F(2, 3)], 3)
    if phi != {"()": 1, "(())": F(1, 2), "((()))": 0, "(()())": F(1, 3)}:
        raise ValueError("incorrect weights for Ralston's two-stage method")
    if any(type(x) is not F for x in phi.values()):
        raise TypeError("expected Fraction weights")

    invalid = [
        (ValueError, [], [], [], 1),
        (ValueError, [[1]], [1, 0], [1], 1),
        (ValueError, [[1, 2]], [1], [3], 1),
        (ValueError, [[1, 0], [0]], [1, 0], [1, 0], 1),
        (ValueError, [[1]], [1], [], 1),
        (ValueError, [[1]], [1], [0], 1),
        (ValueError, [[1]], [1], [1], 0),
        (ValueError, [[1]], [1], [1], True),
        (TypeError, [[1.0]], [1], [1], 1),
        (TypeError, [[1]], [1.0], [1], 1),
        (TypeError, [[1]], [1], [1.0], 1),
        (TypeError, [[1]], [True], [1], 1),
        (TypeError, [["1"]], [1], [1], 1),
    ]
    for index, (error, *args) in enumerate(invalid):
        try:
            weights(*args)
        except error:
            continue
        raise ValueError(f"invalid input accepted in case {index}")
    return len(invalid)


def generate(output, *flags):
    argv = ["generate.py", "--output", str(output), *flags]
    with patch.object(sys, "argv", argv), redirect_stdout(StringIO()):
        api["main"]()


def check_files():
    with TemporaryDirectory() as tmp:
        generate(tmp)
        generate(tmp, "--check")
        mutations = [("trees.jsonl", b'"gamma":1', b'"gamma":2'),
                     ("methods.jsonl", b'"p":1', b'"p":2')]
        for name, old, new in mutations:
            path = Path(tmp) / name
            payload = path.read_bytes()
            if payload != (ROOT / "data" / name).read_bytes():
                raise ValueError(f"nonreproducible {name}")
            damaged = payload.replace(old, new, 1)
            path.write_bytes(damaged)
            try:
                generate(tmp, "--check")
            except SystemExit as exc:
                if exc.code != f"missing or stale {name}" or path.read_bytes() != damaged:
                    raise ValueError(f"unexpected corruption handling for {name}") from exc
            else:
                raise ValueError(f"corruption accepted in {name}")
            path.write_bytes(payload)


def main():
    invalid = check_tableaux()
    check_cancellations()
    cases = [(s, seed) for s in range(1, 7) for seed in range(4)]
    for s, seed in cases:
        check_reconstruction(s, seed)
    check_files()
    print(f"producer external=1 reconstructions={len(cases)} cancellations=2"
          f" invalid_rejected={invalid} corruptions_rejected=2")


if __name__ == "__main__":
    main()
