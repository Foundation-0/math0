"""Construct the certificates. Use --check to compare every byte in memory."""

import argparse
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import spaces
import spectral
from smith import smith


def incidence(lower, upper):
    index = {s: i for i, s in enumerate(lower)}
    matrix = [[0] * len(upper) for _ in lower]
    if lower:
        for j, simplex in enumerate(upper):
            for i in range(len(simplex)):
                matrix[index[simplex[:i] + simplex[i+1:]]][j] = (-1)**i
    return matrix


def cycle_proofs(boundary, form, degree):
    for j, q in enumerate(form["diagonal"]):
        if q > 1:
            w = [row[j] for row in form["right"]]
            z = [sum(a*b for a, b in zip(row, w)) // q for row in boundary]
            yield {"degree": degree, "order": q, "cycle": z, "filling": w,
                   "functional": form["left"][j]}


def sign_proofs(name, d1, d2):
    """Record the result on each face, including every single-sign defect."""
    for j, col in enumerate(zip(*d2)):
        support = [i for i, entry in enumerate(col) if entry]

        def product(vector, unsigned=False):
            return [sum((abs(row[i]) if unsigned else row[i]) * vector[i]
                        for i in support) for row in d1]

        errors = []
        for edge in support:
            changed = list(col)
            changed[edge] *= -1
            errors.append({"edge": edge, "residual": product(changed)})
        yield {"complex": name, "triangle": j, "defects": errors,
               "reversed": product([-e for e in col]),
               "unsigned": product([abs(e) for e in col], True)}


def construct(name, facets):
    levels = [sorted({s for f in facets for s in combinations(f, k)})
              for k in range(1, max(map(len, facets)) + 1)]
    maps = []
    torsion = []
    for k, (lower, upper) in enumerate(zip([[]] + levels, levels + [[]])):
        matrix = incidence(lower, upper)
        form = smith(matrix, len(upper))
        maps.append({"boundary": matrix, **form})
        torsion.extend(cycle_proofs(matrix, form, k-1))

    f = list(map(len, levels))
    record = {"complex": name, "facets": facets, "f": f, "maps": maps,
              "chi": sum(f[::2]) - sum(f[1::2]), "torsion": torsion}
    for p, suffix in ((0, "q"), (2, "mod2"), (3, "mod3")):
        # Rank survives change of basis over every field.
        ranks = [sum(1 for d in a["diagonal"] if not p or d % p) for a in maps]
        record["rank_" + suffix] = ranks[:-1]
        record["betti_" + suffix] = [n - r - s for n, r, s in zip(f, ranks, ranks[1:])]
    signs = [] if len(f) < 3 else list(sign_proofs(name, maps[1]["boundary"],
                                                    maps[2]["boundary"]))
    return record, signs


def produce():
    complexes, signs = [], []
    for name, facets in sorted(spaces.catalogue().items()):
        record, tests = construct(name, facets)
        complexes.append(record)
        signs.extend(tests)
    return {"complexes": complexes, "signs": signs, "spectral": spectral.records()}


def encode(rows):
    return b"".join((json.dumps(row, sort_keys=True, separators=(",", ":"),
                                allow_nan=False) + "\n").encode("ascii") for row in rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    checking = parser.parse_args().check
    files = {f"data/{name}.jsonl": encode(rows) for name, rows in produce().items()}
    files["SHA256SUMS"] = "".join(
        f"{sha256(data).hexdigest()}  {name}\n" for name, data in files.items()
    ).encode("ascii")
    if not checking:
        (ROOT / "data").mkdir(exist_ok=True)
    for name, data in files.items():
        target = ROOT / name
        if checking:
            if target.read_bytes() != data:
                raise ValueError(f"regeneration mismatch in {name}")
        else:
            target.write_bytes(data)
    print("Byte-for-byte regeneration passed" if checking else "Certificates written")


if __name__ == "__main__":
    main()
