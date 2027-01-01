#!/usr/bin/env python3
"""Generate H_X, H_Z (42 x 126 binary) for the [[126,42,8]] CSS code
directly from the 16 cyclic exponents in F_2[C_21].

Construction (coupled quasi-cyclic 2x3 group-algebra lift, group C_21):

    H_X = [ A(P) | B(P) ]
    H_Z = [ B*(P) | A*(P) ]

where P is the 21x21 cyclic shift matrix, (P^s)_{i,j} = 1 iff
j = i + s (mod 21), and f*(x) = f(x^{-1}) negates every exponent.

Row (r, t) of H_X, for block row r in {0,1} and shift t in 0..20:
  block columns 0..2 carry A[r][j] with column index 21*j + (t+s) mod 21
  block columns 3..5 carry B[r][j] with column index 21*(3+j) + (t+s) mod 21
Row (r, t) of H_Z uses B in block columns 0..2 and A in block columns 3..5,
with every shift negated: column index 21*j + (t-s) mod 21.

Outputs (this directory):
  exponents.json      the 16 exponents (complete compact specification)
  logicals.json       the explicit weight-8 logical operators
  HX.txt, HZ.txt      42 lines each, 126 characters of '0'/'1' per line
"""
import json
import os

P = 21
N = 126

A = [[[17, 19], [7], [5]],
     [[9], [3, 6], [8]]]

B = [[[7, 20], [10], [3]],
     [[15], [1, 16], [18]]]

LOGICAL_X = [0, 1, 33, 39, 60, 85, 97, 122]
LOGICAL_Z = [0, 2, 4, 57, 62, 64, 116, 118]


def build(first, second, sign):
    """42 rows; `first` occupies block columns 0..2, `second` 3..5.
    sign=+1 for H_X, sign=-1 for H_Z (involution)."""
    rows = []
    for r in range(2):
        for t in range(P):
            row = [0] * N
            for j in range(3):
                for s in first[r][j]:
                    row[P * j + (t + sign * s) % P] = 1
                for s in second[r][j]:
                    row[P * (3 + j) + (t + sign * s) % P] = 1
            rows.append(row)
    return rows


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    hx = build(A, B, +1)
    hz = build(B, A, -1)

    assert len(hx) == len(hz) == 42
    assert all(len(row) == N for row in hx + hz)

    with open(os.path.join(here, "HX.txt"), "w") as f:
        for row in hx:
            f.write("".join(str(b) for b in row) + "\n")
    with open(os.path.join(here, "HZ.txt"), "w") as f:
        for row in hz:
            f.write("".join(str(b) for b in row) + "\n")

    with open(os.path.join(here, "exponents.json"), "w") as f:
        json.dump({"group": "C_21", "n": N, "A": A, "B": B,
                   "H_X": "[A(P) | B(P)]", "H_Z": "[B*(P) | A*(P)]"},
                  f, indent=2)
        f.write("\n")
    with open(os.path.join(here, "logicals.json"), "w") as f:
        json.dump({"L_X": LOGICAL_X, "L_Z": LOGICAL_Z,
                   "note": "zero-based column indices, weight 8 each"},
                  f, indent=2)
        f.write("\n")

    # Self-check: orthogonality and weights straight from the matrices.
    for x in hx:
        for z in hz:
            assert sum(a & b for a, b in zip(x, z)) % 2 == 0
    assert all(sum(row) == 8 for row in hx + hz)
    for mat in (hx, hz):
        colw = [sum(row[j] for row in mat) for j in range(N)]
        assert max(colw) == 3 and min(colw) == 2
    print("matrices written: HX.txt HZ.txt exponents.json logicals.json")
    print("self-check: orthogonality OK, row weight 8, col weights {2,3}")


if __name__ == "__main__":
    main()
