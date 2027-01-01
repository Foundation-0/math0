"""Exact first lift and independently checkable left-nullspace witnesses."""

import json
import sys
import random
import runpy
from pathlib import Path
from itertools import product

verify = runpy.run_path(str(Path(__file__).with_name("verify.py")))["check"]


def pack(d):
    return [
        tuple(sum((x % 2) << j for j, x in enumerate(row)) for row in term)
        for term in zip(*map(d.get, "UVW"))
    ]


def unpack(terms):
    return dict(
        shape=[4, 4, 4],
        rank=len(terms),
        ring="F2",
        **{
            k: [[(t[a] >> i) & 1 for i in range(16)] for t in terms]
            for a, k in enumerate("UVW")
        },
    )


def ones(x):
    while x:
        y = x & -x
        yield y.bit_length() - 1
        x -= y


def tensor(x, y, z, b, c):
    yz = sum(z << (c * j) for j in ones(y))
    return sum(yz << (b * c * i) for i in ones(x))


def solve(d):
    n, m, p = d["shape"]
    a, b, c = n * m, m * p, p * n
    # Subtract the target modulo four, as two bit planes.
    lo = sum(
        1 << (((i * m + j) * b + j * p + l) * c + l * n + i)
        for i, j, l in product(range(n), range(m), range(p))
    )
    hi = lo
    basis = {}
    for term in pack(d):
        v = tensor(*term, b, c)
        hi ^= lo & v
        lo ^= v
        for mode, w in enumerate((a, b, c)):
            t = list(term)
            for j in range(w):
                t[mode] = 1 << j
                col = tensor(*t, b, c)
                while col:
                    pivot = col.bit_length() - 1
                    if pivot not in basis:
                        basis[pivot] = col
                        break
                    col ^= basis[pivot]
    if lo:
        raise ValueError("failed binary identity")
    r = hi
    while r:
        pivot = r.bit_length() - 1
        if pivot not in basis:
            # Extend this free dual coordinate to annihilate every pivot column.
            witness = 1 << pivot
            for j in sorted(basis):
                if (witness & basis[j]).bit_count() % 2:
                    witness |= 1 << j
            if (hi & witness).bit_count() % 2 != 1:
                raise ValueError("dual mismatch")
            return len(basis), hex(witness)
        r ^= basis[pivot]
    return len(basis), None


def variants(seed, count):
    rng = random.Random(44191)
    seen = set()
    for attempt in range(2000):
        s = list(pack(seed))
        i, j = rng.sample(range(len(s)), 2)
        k = rng.randrange(3)
        a, b = (k + 1) % 3, (k + 2) % 3
        x, y = list(s[i]), list(s[j])
        z = x.copy()
        z[k] = y[k]
        x[k] ^= y[k]
        y[a] ^= x[a]
        z[b] ^= y[b]
        if 0 in x + y + z:
            continue
        s[i], s[j] = tuple(x), tuple(y)
        s.append(tuple(z))
        for _ in range(rng.randrange(15)):
            pairs = [
                (i, j, k)
                for i, t in enumerate(s)
                for j, u in enumerate(s[:i])
                for k in range(3)
                if u[k] == t[k]
                and u[(k + 1) % 3] != t[(k + 1) % 3]
                and u[(k + 2) % 3] != t[(k + 2) % 3]
            ]
            if not pairs:
                break
            i, j, k = rng.choice(pairs)
            if rng.randrange(2):
                i, j = j, i
            x, y = list(s[i]), list(s[j])
            x[(k + 1) % 3] ^= y[(k + 1) % 3]
            y[(k + 2) % 3] ^= x[(k + 2) % 3]
            s[i], s[j] = tuple(x), tuple(y)
        key = tuple(sorted(s))
        if key not in seen:
            seen.add(key)
            yield unpack(key)
            if len(seen) == count:
                return
    raise ValueError("variant budget exhausted")


def emit(label, d):
    v = verify(d)
    dim, dual = solve(d)
    result = dict(name=label, **v, jacobian_rank=dim, mu_zero=dual is None, dual=dual)
    if d["rank"] == 48:
        result["masks"] = pack(d)
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    for path in sorted(Path("schemes").glob("b_*.json")):
        seed = json.loads(path.read_text())
        emit(path.stem, seed)
        if seed["rank"] == 47:
            for i, d in enumerate(variants(seed, int(sys.argv[1]))):
                emit(path.stem + "_" + str(i), d)
    for name in ("t444", "t445", "t245"):
        d = json.loads(Path("schemes", name + ".json").read_text())
        d["ring"] = "F2"
        for k in "UVW":
            d[k] = [[x % 2 for x in row] for row in d[k]]
        emit(name, d)
