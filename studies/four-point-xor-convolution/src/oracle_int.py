"""Read literal 4 x 8 factors and multiply sparse integer polynomials."""
from pathlib import Path
from itertools import product

def matrix(name):
    values = [list(map(int, row.split())) for row in
              (Path("certificates") / (name + ".txt")).read_text().splitlines()]
    if not (len(values) == 4 and all(len(row) == 8 for row in values)):
        raise ValueError("failed check: len(values) == 4 and all(len(row) == 8 for row in values)")
    return values

U, V, W = (matrix(n) for n in "UVW")
polys = [{} for _ in range(4)]
for r in range(8):
    for i, j in product(range(4), repeat=2):
        coeff = U[i][r] * V[j][r]
        if coeff:
            for k, poly in enumerate(polys):
                poly[i, j] = poly.get((i, j), 0) + W[k][r] * coeff

def compare(output):
    errors = []
    for k, poly in enumerate(output):
        for i, j in product(range(4), repeat=2):
            delta = poly.get((i,j), 0) - (i ^ j == k)
            errors.append(delta)
    if not (len(errors) == 64):
        raise ValueError("failed check: len(errors) == 64")
    return sum(x != 0 for x in errors), sum(x % 2 for x in errors)

print("integer monomials=64 mismatches_Z=%d mismatches_F2=%d" % compare(polys))
if not (compare(polys) == (0, 0)):
    raise ValueError("failed check: compare(polys) == (0, 0)")
if not (sum(abs(c) for p in polys for c in p.values()) == 16):
    raise ValueError("failed check: sum(abs(c) for p in polys for c in p.values()) == 16")

# Also check the recorded random-walk endpoint, independently of the lift.
masks = [tuple(map(int, s.split())) for s in
         Path("logs/flip.log").read_text().splitlines()[1:]]
if not (len(masks) == 8):
    raise ValueError("failed check: len(masks) == 8")
walk = [{} for _ in range(4)]
for l, r, w in masks:
    for i,j,k in product(range(4), repeat=3):
        if ((l >> i) & (r >> j) & (w >> k) & 1):
            walk[k][i,j] = 1 ^ walk[k].get((i,j), 0)
if not (compare(walk) == (0,0)):
    raise ValueError("failed check: compare(walk) == (0,0)")
print("flip endpoint entries=64 mismatches_F2=0")
