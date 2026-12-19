"""Exact restricted LP for the unit-distance increment, with outward rounding."""
from collections import defaultdict
import gzip
import json
from pathlib import Path
import sys

from flint import arb, ctx, fmpz_mat

ctx.prec = 160
SCALE = 10**12


def upper(ball):
    return int((SCALE * ball).upper().ceil().unique_fmpz())


def base(data):
    weights = defaultdict(int)
    for p in data["probes"]:
        for i, j, w in p["pairs"]:
            a, b, c, d = [x-y for x, y in zip(p["coords"][i], p["coords"][j])]
            weights[a*a+33*b*b+3*c*c+99*d*d, 2*a*b+6*c*d] += w
    return [((a+b*arb(33).sqrt()).sqrt()/36, w) for (a, b), w in weights.items()]


def auxiliary(row):
    b, den = row["b_vec"], row["den"]
    if row["kind"] == "tri7_hm":
        x, y = row["r1"], row["r2"]
        if b != [1, -1, -1, -1, 1, 1, 1]:
            raise ValueError("unexpected signs")
        squares = [x*x, y*y, 3*x*x, 3*y*y, (x-y)**2, x*x+x*y+y*y]
        return [(arb(s).sqrt()/den, w) for s, w in zip(squares, [3, -3, -3, -3, 3, 6])]
    if row["pts"] != [[i, 0] for i in range(len(b))]:
        raise ValueError("expected a progression")
    return [(arb(i)/den, -sum(x*y for x, y in zip(b, b[i:])))
            for i in range(1, len(b))]


def solve(source, patch):
    initial = base(source)
    cols = [auxiliary(a) for a in patch["aux_ineqs"]] + [[(arb(1), 1)]]
    # For each nonnegative variable round its cost up. Round the RHS down.
    matrix, rhs = [], []
    for cut in patch["cuts"]:
        t = arb(cut)/10**9

        def cost(column):
            return upper(sum(w*(1-(r*t).bessel_j(0)) for r, w in column))

        matrix.append([cost(c) for c in cols])
        rhs.append([-cost(initial)])

    def tail(column):
        return upper(sum(w+abs(w)/(8192*r).sqrt() for r, w in column))

    matrix.append([tail(c) for c in cols[:-1]] + [1013*SCALE//1000])
    rhs.append([-tail(initial)-30000000*SCALE])
    # The selected unit column uses a slightly larger tail charge.
    if matrix[-1][-1] < tail(cols[-1]):
        raise ValueError("tail charge")
    m = fmpz_mat(matrix)
    b = fmpz_mat(rhs)
    obj = fmpz_mat([[0]]*(len(cols)-1) + [[1]])
    x, y = m.solve(b), m.transpose().solve(obj)
    if min(x.entries()+y.entries()) <= 0 or m*x != b or m.transpose()*y != obj:
        raise ValueError("bad basis")
    if obj.transpose()*x != b.transpose()*y:
        raise ValueError("duality gap")
    return [int(v.floor()) for v in x.entries()]


if __name__ == "__main__":
    with gzip.open(sys.argv[1]) as f:
        source = json.load(f)
    patch = json.loads(Path(__file__).with_name("patch.json").read_bytes())
    result = solve(source, patch)
    if result[:-1] != [r["lam"] for r in patch["aux_ineqs"]]:
        raise ValueError("auxiliary weights")
    if result[-1] < 61899000:
        raise ValueError("insufficient unit increment")
    print("Exact restricted primal and dual agree. Rounded unit increment", result[-1])
