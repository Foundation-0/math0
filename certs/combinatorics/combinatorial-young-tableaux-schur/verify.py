"""Rebuild all certificates, replay fault tests and compare canonical files."""

import argparse
from hashlib import sha256
import json
from math import factorial
from pathlib import Path
import sys
from unittest.mock import patch

# Isolated mode omits the script directory. Resolve the sibling modules explicitly.
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import hooks
import rsk
import schur


def certificates():
    tables = {name: [] for name in ("hooks", "totals", "rsk", "kostka", "schur")}
    # Independent partition counts from the truncated product of geometric series.
    counts = [1] + [0] * 12
    for part in range(1, 13):
        for degree in range(part, 13):
            counts[degree] += counts[degree - part]
    for n in range(1, 13):
        shapes = list(hooks.partitions(n))
        if len(shapes) != counts[n] or len(set(shapes)) != counts[n]:
            raise ValueError(f"partition coverage for n={n}")
        if any(sum(s) != n or min(s) < 1 or tuple(sorted(s, reverse=True)) != s
               for s in shapes):
            raise ValueError("invalid partition")
        tableaux = {s: set() for s in shapes} if n <= 7 else {}
        records = [hooks.shape_record(s, tableaux.get(s)) for s in shapes]
        totals = hooks.totals(n, records)
        tables["hooks"].extend(records)
        tables["totals"].append(totals)
        if n <= 7:
            pairs = list(rsk.records(n, tableaux))
            diagonals = sum(row["P"] == row["Q"] for row in pairs)
            if len(pairs) != factorial(n) or diagonals != totals["involutions_enumerated"]:
                raise ValueError(f"RSK cardinality mismatch for n={n}")
            tables["rsk"].extend(pairs)
            totals["diagonal_pairs"] = diagonals
            evaluations = list(schur.schur_records(shapes))
            points = {(r["shape"], r["x"]) for r in evaluations}
            if len(points) != counts[n] * len(schur.POINTS) or len(evaluations) != len(points):
                raise ValueError("Schur evaluation coverage")
            tables["schur"].extend(evaluations)
        if n <= 6:
            cases = list(schur.kostka_records(shapes))
            keys = {(r["shape"], r["content"]) for r in cases}
            if len(keys) != counts[n]**2 or len(cases) != len(keys):
                raise ValueError("Kostka pair coverage")
            for row in cases:
                if row["content"] == (1,) * n and row["kostka"] != len(tableaux[row["shape"]]):
                    raise ValueError("standard content count mismatch")
            tables["kostka"].extend(cases)
    tables["binary64"] = list(hooks.binary64_records())
    return tables


def encode(records):
    return b"".join((json.dumps(row, sort_keys=True, separators=(",", ":"), allow_nan=False)
                     + "\n").encode("ascii") for row in records)


def manifest(files):
    return "".join(f"{sha256(data).hexdigest()}  {path}\n"
                   for path, data in sorted(files.items())).encode("ascii")


def compare(expected, actual, hashes):
    if expected.keys() != actual.keys():
        raise ValueError("unexpected or missing dataset")
    for path in expected:
        if expected[path] != actual[path]:
            raise ValueError(f"certificate mismatch in {path}")
    if hashes != manifest(actual):
        raise ValueError("SHA256SUMS mismatch")


def check_files(tables, write):
    files = {f"data/{name}.jsonl": encode(records) for name, records in tables.items()}
    sums = ROOT / "SHA256SUMS"
    folder = ROOT / "data"
    if write:
        folder.mkdir(exist_ok=True)
        for path, data in files.items():
            (ROOT / path).write_bytes(data)
        sums.write_bytes(manifest(files))
    actual = {f"data/{path.name}": path.read_bytes() for path in folder.glob("*.jsonl")}
    compare(files, actual, sums.read_bytes())


def reject(reason, operation, *args):
    try:
        operation(*args)
    except ValueError as error:
        if not str(error).startswith(reason):
            raise
        return
    raise RuntimeError(f"accepted mutation: {reason}")


def corrupt(value):
    """Change just one leaf of a JSON field."""
    if isinstance(value, (list, tuple)):
        return [corrupt(value[0]), *value[1:]]
    if isinstance(value, str):
        return value + "0"
    return 1 if value is None else value + 1


def mutations(tables):
    shape = (2, 1)
    t = ((1, 2), (3,))
    faults = [
        ("hook_rows", ((4, 1), (1,)), "invalid hook quotient"),
        ("hook_rows", ((1, 1), (1,)), "dimension mismatch"),
        ("hook_rows", ((1, 3), (1,)), "hook matrix mismatch"),
        ("conjugate", (3,), "conjugation failed"),
        ("standard_tableaux", [t], "dimension mismatch"),
        ("standard_tableaux", [t, t], "duplicate tableau"),
        ("standard_tableaux", [t, ((1, 2), (2,))], "invalid standard labels"),
        ("standard_tableaux", [t, ((2, 1), (3,))], "invalid standard row"),
        ("standard_tableaux", [t, ((2, 3), (1,))], "invalid standard column"),
        ("branching", 3, "dimension mismatch"),
    ]
    for name, bad, reason in faults:
        with patch.object(hooks, name, return_value=bad):
            reject(reason, hooks.shape_record, shape)
    reject("dimension sums failed", hooks.totals, 2, [{"f": 2}])
    with patch.object(hooks, "branching", return_value=0):
        reject("witness dimension mismatch", next, hooks.binary64_records())

    # Rehash each changed file too. Hash verification alone would accept it.
    fields = 0
    for name, rows in tables.items():
        row = rows[0]
        expected = {name: encode([row])}
        for key, value in row.items():
            altered = {name: encode([{**row, key: corrupt(value)}])}
            reject("certificate mismatch", compare, expected, altered, manifest(altered))
            fields += 1
    reject("unexpected or missing", compare, {"a": b""}, {}, b"")
    reject("SHA256SUMS mismatch", compare, {"a": b""}, {"a": b""}, b"")
    return len(faults) + 4 + fields + rsk.mutations() + schur.mutations()


def summary(tables, rejected):
    standard = sum(r["enumerated"] for r in tables["hooks"])
    diagonals = sum(r.get("diagonal_pairs", 0) for r in tables["totals"])
    budgets = sum(r["n"] for r in tables["rsk"])
    positive = sum(r["kostka"] > 0 for r in tables["kostka"])
    zeros = {(r["shape"], r["content"]) for r in tables["kostka"] if r["kostka"] == 0}
    incomparable = sum((b, a) in zeros for a, b in zeros) // 2
    terms = sum(r["tableaux"] for r in tables["schur"])
    print(f"hooks: {len(tables['hooks'])} partitions, {standard} SYT, 12 sizes with both dimension identities")
    print(f"RSK: {len(tables['rsk'])} permutations, {diagonals} involutions, 0 collisions")
    print(f"Greene: {budgets} increasing and {budgets} decreasing maxima")
    print(f"Kostka: {positive} positive, {len(zeros)} zero, {incomparable} incomparable pairs")
    print(f"Schur: {len(tables['schur'])} evaluations, {terms} SSYT terms")
    print(f"binary64: {len(tables['binary64'])} witnesses")
    print(f"PASS: 0 discrepancies, {rejected} Python mutations rejected, {len(tables)} datasets")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate data and SHA256SUMS")
    parser.add_argument("--native", action="store_true", help="cross-check native batches")
    args = parser.parse_args()
    tables = certificates()
    rejected = mutations(tables)
    check_files(tables, args.write)
    if args.native:
        import crosscheck
        crosscheck.replay(ROOT / "build/libtableaux.so", tables)
    summary(tables, rejected)


if __name__ == "__main__":
    main()
