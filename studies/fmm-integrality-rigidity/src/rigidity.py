"""Find unimodular bases of each matrix algebra among words of length one and two."""

import json
import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def multiply(a, b):
    return [
        sum(a[4 * i + k] * b[4 * k + j] for k in range(4))
        for i, j in product(range(4), repeat=2)
    ]


def prove(d):
    if d["shape"] != [4] * 3 or d["rank"] != 48:
        raise ValueError("expected 4 by 4 with 48 terms")
    terms = [
        tuple([F(x) for x in row] for row in triple)
        for triple in zip(*map(d.get, "UVW"))
    ]
    good = []
    for i, term in enumerate(terms):
        if all((x * y * z).denominator == 1 for x, y, z in product(*term)):
            good.append(i)
    bad = sorted(set(range(48)) - set(good))
    if len(bad) != 16:
        raise ValueError("unexpected content")
    edges = []
    for i, j in product(good, bad):
        for a, b in product((i, j), repeat=2):
            indices = [i, a, b, j, i + j - a, i + j - b]
            m = terms[i][0]
            for k, r in enumerate(indices[1:], 1):
                m = multiply(m, terms[r][k % 3])
            val = sum(m[::5])
            if val.denominator % 2 == 0:
                edges.append([i, j, a, b, str(val)])
                break
    left = [sum(e[0] == i for e in edges) for i in good]
    right = [sum(e[1] == j for e in edges) for j in bad]
    if max(left) >= min(right):
        raise ValueError("insufficient expansion")
    proofs = []
    for k in range(3):
        gen = {}
        for i in good:
            a, b, c = terms[i][k:] + terms[i][:k]
            gen[i,] = multiply(multiply(a, b), c)
        for i, j in product(good, repeat=2):
            gen[i, j] = multiply(gen[i,], gen[j,])
        basis = {}
        pivots = []
        det = 1
        for word, row in gen.items():
            for pivot, vec in basis.items():
                if row[pivot]:
                    row = [a - row[pivot] * b for a, b in zip(row, vec)]
            if any(row):
                pivot = next(j for j, x in enumerate(row) if x)
                det *= row[pivot]
                basis[pivot] = [x / row[pivot] for x in row]
                pivots.append(word)
                if len(basis) == 16:
                    break
        if len(basis) != 16:
            raise ValueError("incomplete span")
        proofs.append(dict(words=pivots, abs_det=str(abs(det))))
    return dict(
        integral=good, fractional=bad, left=left, right=right, edges=edges, bases=proofs
    )


if __name__ == "__main__":
    for path in sys.argv[1:]:
        print(
            json.dumps(
                dict(file=Path(path).stem, **prove(json.loads(Path(path).read_text())))
            )
        )
