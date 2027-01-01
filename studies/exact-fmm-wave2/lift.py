"""One fixed-support Hensel step. No signed input or rational division is used."""

from collections import Counter
from itertools import product
from pathlib import Path
import csv, gzip, json, math

ROOT = Path(__file__).resolve().parent


def lift(key, terms):
    a, b, c = map(int, key[:3])
    residual = Counter(
        {
            (i * b + j, j * c + k, k * a + i): -1
            for i, j, k in product(range(a), range(b), range(c))
        }
    )
    jac = {}
    names = {}
    for t, (u, v, w) in enumerate(terms):
        active = []
        for e, z in enumerate((u, v, w)):
            indices = [i for i, x in enumerate(z) if x % 2]
            active.append(indices)
            for i in indices:
                names[t, e, i] = len(names) + 1
        for pos in product(*active):
            residual[pos] += 1
            jac[pos] = jac.get(pos, 0) ^ sum(
                1 << names[t, e, i] for e, i in enumerate(pos)
            )
    if any(x % 2 for x in residual.values()):
        raise ValueError("not a binary scheme")
    basis = {}
    for pos, r in residual.items():
        eq = jac.get(pos, 0) | ((r // 2) & 1)
        while eq > 1 and eq.bit_length() - 1 in basis:
            eq ^= basis[eq.bit_length() - 1]
        if eq == 1:
            return None, [len(names), len(basis), "inconsistent mod 4", ""]
        if eq:
            basis[eq.bit_length() - 1] = eq
    sol = 1
    for k, row in sorted(basis.items()):
        if (row & sol).bit_count() & 1:
            sol |= 1 << k
    result = []
    for t, tri in enumerate(terms):
        active = []
        out = []
        for e, z in enumerate(tri):
            y = [
                1 - 2 * ((sol >> names[t, e, i]) & 1) if x % 2 else 0
                for i, x in enumerate(z)
            ]
            active.append([i for i, v in enumerate(y) if v])
            out.append(y)
        for pos in product(*active):
            residual[pos] += math.prod(y[i] for y, i in zip(out, pos)) - 1
        result.append(out)
    if any(x % 4 for x in residual.values()):
        raise ValueError("lifting equation failed")
    ok = not any(residual.values())
    return result if ok else None, [
        len(names),
        len(basis),
        "exact T" if ok else "mod 4 only",
        max(map(abs, residual.values())),
    ]


def main():
    blocks = json.loads(gzip.decompress((ROOT / "data/blocks.json.gz").read_bytes()))
    out = {}
    with (ROOT / "results/lifts.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(
            [
                "block",
                "variables",
                "pivots_seen",
                "result",
                "max_abs_residual_if_solved",
            ]
        )
        for key in (
            "224T",
            "233T",
            "234T",
            "244T",
            "345T",
            "348G",
            "444F",
            "445F",
            "455F",
            "456F",
        ):
            terms, info = lift(key, blocks[key])
            w.writerow([key, *info])
            if terms:
                out[key] = terms
    raw = (json.dumps(out, sort_keys=True, separators=(",", ":")) + "\n").encode()
    (ROOT / "results/lifted.json.gz").write_bytes(
        gzip.compress(raw, compresslevel=9, mtime=0)
    )


if __name__ == "__main__":
    main()
