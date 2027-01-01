"""Expand a cyclic factor and its square hypergraph product."""
import json
import sys
from fractions import Fraction
from pathlib import Path


def write_product(receipt, target):
    tag, *fields = Path(receipt).read_text().splitlines()[-1].split()
    w, p, g, d, sign, seed = map(int, fields)
    if tag != "minimum" or sign not in (-1, 1) or w not in (6, 8):
        raise ValueError("invalid enumerator result")
    layers = p // 2
    size = p * layers
    n = 2 * size**2
    k = 2 * (p - int(w == 6))**2
    shifts = [pow(g, i, p) for i in range(layers)]
    factor = []
    for i, a in enumerate(shifts):
        for j in range(p):
            row = [((i + 1) % layers) * p + j]
            row += [i * p + (j + v) % p for v in (-a, a)]
            if w == 8:
                row.append(i * p + j)
            factor.append(sorted(row))
    dual = [[] for _ in factor]
    for i, row in enumerate(factor):
        for j in row:
            dual[j].append(i)

    active = {j for j in range(p) if (seed >> j) & 1}
    support = []
    for t in range(layers):
        i = t if sign == 1 else layers - 1 - t
        support.extend(i * p + j for j in active)
        a = shifts[i]
        active = ({(j + a) % p for j in active} ^ {(j - a) % p for j in active}
                  ^ (active if w == 8 else set()))
    if len(support) != d or sum(1 << j for j in active) != seed:
        raise ValueError("invalid seed")
    b = min(support)
    first = sorted(y * size + b for y in support)
    second = sorted(b * size + y for y in support)
    if sign < 0:
        first, second = ([size**2 + q for q in row] for row in (second, first))
    meta = dict(n=n, k=k, w=w, rank_X=(n-k)//2, rank_Z=(n-k)//2,
                d_X=d, d_Z=d, upper_X=d, upper_Z=d, status="d_exact", score=str(Fraction(k*d*d, n)),
                period=p, multiplier=g, logical_witnesses=dict(X=second, Z=first))
    with Path(target).open("w") as out:
        out.write(json.dumps(meta, indent=1).rstrip("}") + ",")
        for name in ("H_X", "H_Z"):
            out.write('\n"' + name + '":[\n')
            for i, row in enumerate(factor):
                for j, col in enumerate(dual):
                    if i or j:
                        out.write(",\n")
                    if name == "H_X":
                        left = [x * size + j for x in row]
                        right = [size**2 + i * size + y for y in col]
                    else:
                        left = [j * size + x for x in row]
                        right = [size**2 + y * size + i for y in col]
                    out.write("[" + ",".join(map(str, left + right)) + "]")
            out.write("\n]" + ("," if name == "H_X" else "}\n"))


if __name__ == "__main__":
    write_product(*sys.argv[1:])
