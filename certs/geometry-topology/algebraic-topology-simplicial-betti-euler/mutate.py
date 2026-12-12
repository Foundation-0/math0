"""Negative controls on decoded certificates, independent of file digests."""

from collections import Counter
from copy import deepcopy
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import algebra
import smith
import verify
import verify_spaces
import verify_spectral

kills = Counter()


def reject(category, check, *args):
    try:
        check(*args)
    except ValueError:
        kills[category] += 1
    else:
        raise RuntimeError(f"undetected mutation in {category} ({check.__name__})")


def facet_tests(record):
    name = record["complex"]
    facets = set(map(tuple, record["facets"]))
    for old in sorted(facets):
        for v in old:
            for u in sorted(set(range(record["f"][0])) - set(old)):
                replacement = tuple(sorted((set(old) - {v}) | {u}))
                changed = sorted((facets - {old}) | {replacement})
                reject("facet", verify_spaces.verify, name, changed)


def matrix_tests(record):
    maps = record["maps"]
    f = [0] + record["f"] + [0]
    for k, cert in enumerate(maps):
        m, n = f[k:k+2]
        for side in ("left", "right"):
            if cert[side]:
                bad = deepcopy(cert)
                # Scale a null row or column when possible. The product alone
                # cannot always detect a non-unimodular change of basis.
                if side == "left":
                    bad[side][-1] = [2*x for x in bad[side][-1]]
                else:
                    for row in bad[side]:
                        row[-1] *= 2
                reject("smith", algebra.check_smith, bad, m, n)
        if cert["diagonal"]:
            bad = deepcopy(cert)
            bad["left"][0] = [-x for x in bad["left"][0]]
            reject("smith", algebra.check_smith, bad, m, n)
            for delta in (0, -1, 2):
                bad = deepcopy(cert)
                bad["diagonal"][-1] *= delta
                reject("smith", algebra.check_smith, bad, m, n)

        # Exercise d² directly, even though a canonical-incidence check would
        # reject a corrupted input before multiplication in the full verifier.
        for j, column in enumerate(zip(*cert["boundary"])):
            if k < 2:
                continue
            lower = maps[k-1]["boundary"]
            reverse = [[-x] for x in column]
            algebra.check_chain(lower, reverse)
            for i, x in enumerate(column):
                if x:
                    broken = [[y] for y in column]
                    broken[i][0] *= -1
                    reject("chain", algebra.check_chain, lower, broken)
        # Changing a basis vector also changes its row in the next map.
        if 0 < k < len(maps) - 1:
            a, b = deepcopy(cert["boundary"]), deepcopy(maps[k+1]["boundary"])
            for row in a:
                row[0] *= -1
            b[0] = [-x for x in b[0]]
            algebra.check_chain(a, b)


def homology_tests(record):
    spec = verify_spaces.expected()[record["complex"]]
    bad = dict(record, chi=record["chi"] + 1)
    reject("homology", verify.check_invariants, bad, *spec)
    for field in ("q", "mod2", "mod3"):
        for key in ("betti_" + field, "rank_" + field):
            bad = dict(record, **{key: record[key][:]})
            bad[key][-1] += 1
            reject("homology", verify.check_invariants, bad, *spec)
    reject("schema", verify.check_complex, dict(record, torsion={}))
    for witness in record["torsion"]:
        k = witness["degree"]
        a, b = record["maps"][k:k+2]
        index = b["diagonal"].index(witness["order"])
        for key in witness:
            obj = deepcopy(witness)
            if isinstance(obj[key], list):
                obj[key][0] += 1
            else:
                obj[key] += 1
            reject("order", algebra.check_cycle, obj, k, index, a["boundary"], b)


def sign_tests(rows, index):
    for row in rows:
        name, j = row["complex"], row["triangle"]
        a, b = [entry["boundary"] for entry in index[name]["maps"][1:3]]
        for key in ("unsigned", "reversed"):
            bad = deepcopy(row)
            bad[key][0] += 1
            reject("sign", verify.check_signs, bad, name, j, a, b)
        for i, item in enumerate(row["defects"]):
            bad = deepcopy(row)
            bad["defects"][i]["residual"] = [0] * len(item["residual"])
            reject("sign", verify.check_signs, bad, name, j, a, b)


def spectral_tests(rows):
    for i, row in enumerate(rows):
        for key in row:
            bad = deepcopy(rows)
            obj = bad[i]
            while isinstance(obj[key], list):
                obj, key = obj[key], 0
            obj[key] += 1 if type(obj[key]) is int else "x"
            reject("spectral", verify_spectral.verify, bad)


def reduction_tests():
    # Non-unit pivots, rectangular, singular and non-dividing cases exercise
    # paths not forced by the small simplicial incidence matrices.
    for matrix, expected in (
        ([[2, 0], [0, 3]], [1, 6]),
        ([[0, 6, 4], [0, -9, -6]], [1]),
        ([[0, 2], [6, 0], [0, -4]], [2, 6]),
        ([[-6, 0], [0, 10]], [2, 30]),
        ([[0, 0, 0]], []),
    ):
        n = len(matrix[0])
        form = smith.smith(matrix, n)
        got = algebra.check_smith(dict(form, boundary=matrix), len(matrix), n)
        algebra.require(got == expected, "Smith regression")
    # This is a genuine diagonalisation with unimodular transformations,
    # but its two pivots do not form a divisibility chain.
    bad = dict(boundary=[[2, 0], [0, 3]], left=smith.identity(2),
               right=smith.identity(2), diagonal=[2, 3])
    reject("smith", algebra.check_smith, bad, 2, 2)


def main():
    data = verify.read_data(ROOT)
    verify.verify(data)
    for raw in (b'', b'{}', b'[]\n', b'{"a":1,"a":1}\n', b'{"a":false}\n',
                b'{"x":null}\n', b'{"x":0.0}\n', b'{"x":NaN}\n', b'{"n":1e4}\n'):
        reject("schema", verify.parse, raw)
    for key in data:
        reject("schema", verify.verify, dict(data, **{key: data[key][:-1]}))
    index = {r["complex"]: r for r in data["complexes"]}
    for name, other in (("dunce_hat", "moore_3"), ("moore_3", "dunce_hat")):
        reject("facet", verify_spaces.verify, name, list(map(tuple, index[other]["facets"])))
    for r in data["complexes"]:
        facet_tests(r)
        matrix_tests(r)
        homology_tests(r)
    sign_tests(data["signs"], index)
    spectral_tests(data["spectral"])
    reduction_tests()
    total = sum(kills.values())
    print(f"Python mutations {total}/{total} killed", " ".join(f"{k}={v}" for k, v in sorted(kills.items())))


if __name__ == "__main__":
    main()
