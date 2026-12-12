"""Check file integrity, simplicial geometry, factorisations and obstructions."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import corpus
import verify_spaces
import verify_spectral
from algebra import check_chain, check_cycle, check_smith, field_rank, require

FILES = ("complexes", "signs", "spectral")
FIELDS = ((0, "q"), (2, "mod2"), (3, "mod3"))


def invalid_number(_):
    raise ValueError("non-integral JSON number")


def validate_types(obj):
    if isinstance(obj, list):
        for x in obj:
            validate_types(x)
    elif isinstance(obj, dict):
        for x in obj.values():
            validate_types(x)
    else:
        require(type(obj) in (str, int), "unexpected JSON type")


def parse(raw):
    require(raw and raw.endswith(b"\n"), "missing record or final newline")
    records = []
    for line in raw[:-1].split(b"\n"):
        row = json.loads(line.decode("ascii"), parse_float=invalid_number,
                         parse_constant=invalid_number)
        require(isinstance(row, dict), "object required")
        validate_types(row)
        encoded = json.dumps(row, sort_keys=True, separators=(",", ":")).encode("ascii")
        require(encoded == line, "noncanonical encoding or duplicate key")
        records.append(row)
    return records


def read_data(root):
    directory = root / "data"
    names = [key + ".jsonl" for key in FILES]
    require(sorted(p.name for p in directory.iterdir()) == names, "data inventory")
    data, manifest = {}, []
    for name in names:
        path = directory / name
        require(path.is_file() and not path.is_symlink(), "invalid data file")
        raw = path.read_bytes()
        manifest.append(f"{sha256(raw).hexdigest()}  data/{name}\n")
        data[path.stem] = parse(raw)
    require((root / "SHA256SUMS").read_bytes() == "".join(manifest).encode("ascii"),
            "manifest mismatch")
    return data


def closure(facets):
    # Work downwards from the facets, removing one vertex at a time.
    by_size = [facets]
    while len(by_size[0][0]) > 1:
        faces = {tuple(v for v in s if v != omitted) for s in by_size[0] for omitted in s}
        by_size.insert(0, sorted(faces))
    return by_size


def check_boundary(matrix, lower, upper):
    def coefficient(face, simplex):
        missing = set(simplex).difference(face)
        if len(missing) != 1:
            return 0
        return 1 if simplex.index(missing.pop()) % 2 == 0 else -1

    require(matrix == [[coefficient(f, s) for s in upper] for f in lower],
            "incorrect oriented incidence")


def alternating(values):
    return sum((-1)**k * n for k, n in enumerate(values))


def check_invariants(record, f, expected_betti, expected_torsion):
    maps = record["maps"]
    require(record["f"] == list(f) and record["chi"] == alternating(f), "face counts or Euler")
    torsion = tuple(tuple(d for d in a["diagonal"] if d > 1) for a in maps[1:])
    require(torsion == expected_torsion, "integral torsion")
    for p, suffix in FIELDS:
        ranks = [field_rank(a["boundary"], p) for a in maps]
        require(ranks == [sum(1 for d in a["diagonal"] if p == 0 or d % p) for a in maps],
                "independent elimination")
        beta = [f[k] - ranks[k] - ranks[k+1] for k in range(len(f))]
        require(record["rank_" + suffix] == ranks[:-1], "rank")
        require(record["betti_" + suffix] == beta and min(beta) >= 0, "Betti numbers")
        require(record["chi"] == alternating(beta), "Euler–Poincaré")
        if p:
            # Tensor and Tor terms see the p-divisible factors in degrees k and k-1.
            counts = [0] + [sum(d % p == 0 for d in t) for t in torsion]
            require(beta == [b + counts[k] + counts[k+1]
                             for k, b in enumerate(expected_betti)], "universal coefficients")
        else:
            require(tuple(beta) == expected_betti, "integral free ranks")


def check_complex(record):
    fields = {"complex", "facets", "f", "maps", "torsion", "chi"}
    fields.update(key + suffix for _, suffix in FIELDS for key in ("rank_", "betti_"))
    require(record.keys() == fields, "complex fields")
    name = record["complex"]
    facets = [tuple(s) for s in record["facets"]]
    verify_spaces.verify(name, facets)
    spec = verify_spaces.expected()[name]
    levels = closure(facets)
    require(tuple(map(len, levels)) == spec[0], "closure counts")
    maps = record["maps"]
    require(len(maps) == len(levels) + 1, "missing end map")
    witnesses = []
    for k, cert in enumerate(maps):
        lower = levels[k-1] if k else []
        upper = levels[k] if k < len(levels) else []
        check_boundary(cert["boundary"], lower, upper)
        diag = check_smith(cert, len(lower), len(upper))
        if k:
            check_chain(maps[k-1]["boundary"], cert["boundary"])
            witnesses.extend((k-1, j) for j, d in enumerate(diag) if d > 1)
    require(isinstance(record["torsion"], list) and len(witnesses) == len(record["torsion"]),
            "torsion witness count")
    for witness, (k, j) in zip(record["torsion"], witnesses):
        check_cycle(witness, k, j, maps[k]["boundary"], maps[k+1])
    check_invariants(record, *spec)


def check_signs(row, name, j, d1, d2):
    require(row.keys() == {"complex", "triangle", "reversed", "unsigned", "defects"}
            and (row["complex"], row["triangle"]) == (name, j), "triangle labels")
    column = [r[j] for r in d2]
    reverse = [sum(-x*y for x, y in zip(r, column)) for r in d1]
    require(row["reversed"] == reverse and not any(reverse), "whole face reversal")
    unsigned = [sum(abs(x*y) for x, y in zip(r, column)) for r in d1]
    require(row["unsigned"] == unsigned and sorted(x for x in unsigned if x) == [2]*3,
            "unsigned incidence")
    support = [i for i, x in enumerate(column) if x]
    require(len(row["defects"]) == len(support) == 3, "missing sign change")
    for item, edge in zip(row["defects"], support):
        # Since d1 times the original column vanishes, only the change remains.
        residual = [-2 * column[edge] * r[edge] for r in d1]
        require(item == {"edge": edge, "residual": residual}
                and sorted(x for x in residual if x) == [-2, 2], "single incidence defect")


def verify(data):
    complexes = data["complexes"]
    require([r["complex"] for r in complexes] == sorted(verify_spaces.expected()),
            "catalogue coverage")
    position = 0
    for r in complexes:
        check_complex(r)
        if len(r["f"]) >= 3:
            d1, d2 = [a["boundary"] for a in r["maps"][1:3]]
            for j in range(r["f"][2]):
                require(position < len(data["signs"]), "short sign table")
                check_signs(data["signs"][position], r["complex"], j, d1, d2)
                position += 1
    require(position == len(data["signs"]), "extra sign records")
    verify_spectral.verify(data["spectral"])
    index = {r["complex"]: r for r in complexes}
    for test in data["spectral"]:
        source = index[test["complex"]]
        require(source["maps"][2]["diagonal"] == test["smith"]
                and source["f"][1:] == test["shape"]
                and source["rank_mod2"][2] == test["rank_f2"]
                and source["rank_q"][2] == test["rank_exact"], "spectral provenance")


def report(data):
    records, signs = data["complexes"], data["signs"]
    maps = sum(len(r["maps"]) for r in records)
    degrees = sum(len(r["f"]) for r in records)
    interior = sum(max(len(r["f"])-2, 0) for r in records)
    print(f"PASS {len(records)} complexes, {degrees} degrees, {maps} Smith products,"
          f" {degrees} chain products ({interior} interior), {len(FIELDS)*len(records)} Euler equalities")
    print("PASS exact-order cycles", sum(len(r["torsion"]) for r in records),
          "whole reversals", len(signs), "single-sign errors", sum(len(t["defects"]) for t in signs),
          "unsigned errors", len(signs), "binary32 rank drops", len(data["spectral"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, help="export the native differential test suite")
    args = parser.parse_args()
    data = read_data(ROOT)
    verify(data)
    report(data)
    if args.native:
        corpus.write(data["complexes"], args.native)


if __name__ == "__main__":
    main()
