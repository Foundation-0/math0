"""Compute integer row lattices by gcd elimination on cyclic products."""

from math import prod
from itertools import product
import sys
import json
from pathlib import Path


def mul(x, y, a, b, c):
    return [
        sum(x[i * b + h] * y[h * c + j] for h in range(b))
        for i, j in product(range(a), range(c))
    ]


def lattice(rows):
    base = {}
    for r in rows:
        r = r[:]
        for i in range(len(r)):
            if not r[i]:
                continue
            if i not in base:
                base[i] = r
                break
            while r[i]:
                a = base[i]
                q = a[i] // r[i]
                base[i], r = r, [x - q * y for x, y in zip(a, r)]
        if len(base) == len(r) and all(abs(v[i]) == 1 for i, v in base.items()):
            break
    return len(base), prod(abs(v[i]) for i, v in base.items())


def run(d):
    res = []
    for k in range(3):
        a, b, c = d["shape"][k:] + d["shape"][:k]
        gen = []
        for t in zip(*map(d.get, "UVW")):
            x, y, z = t[k:] + t[:k]
            gen.append(mul(mul(x, y, a, b, c), z, a, c, a))

        def words():
            yield from gen
            for v, w in product(gen, repeat=2):
                yield mul(v, w, a, a, a)

        res.append(lattice(words()))
    return res


if __name__ == "__main__":
    for path in sys.argv[1:]:
        print(Path(path).stem, run(json.loads(Path(path).read_text())))
