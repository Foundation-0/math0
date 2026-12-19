"""Rebuild every exact certificate, exercise faults and compare canonical bytes."""

import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from math import comb, prod
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import bases
import matrices
import paths
import roots
import schur
import symmetric


def batch():
    """Replicate native input selection, recompute the expected results in Z."""
    rows = []
    state = 1
    special = [[-6] * 8, [6] * 8, [-6, -2, 2, 6] * 2, [0] * 8, [-6, 6] * 4]
    for i in range(4099):
        x = []
        for _ in range(8):
            state = (1664525 * state + 1013904223) % (2 ** 32)
            u = state // 256
            x.append(1 + u % 6 if i % 2 else u % 13 - 6)
        if i < len(special):
            x = special[i]
        e, h, p = symmetric.formal(x, 12)
        symmetric.identities(e, h, p, 8)
        gaps, _ = symmetric.means(x, e)
        scaled = [v * comb(8, k) ** 2 * k * (8 - k) for k, v in enumerate(gaps, 1)]
        if any(v.denominator != 1 for v in scaled):
            raise ValueError("noninteger scaled gap")
        discs = [prod((a - b) ** 2 for a, b in combinations(x[:n], 2)) for n in (3, 4)]
        rows.append(dict(x=x, e=e, h=[a % 2 ** 32 for a in h],
                         p=[a % 2 ** 32 for a in p[1:]], gap=list(map(int, scaled)), disc=discs))
    return rows


def compare_native(lines, rows):
    if len(lines) != len(rows):
        raise ValueError("native batch length")
    for index, (line, row) in enumerate(zip(lines, rows)):
        target = row["x"] + row["e"] + row["h"] + row["p"] + row["gap"] + row["disc"]
        if list(map(int, line.split())) != target:
            raise ValueError(f"native batch mismatch at row {index}")


def exact(value):
    if isinstance(value, Fraction):
        return str(value)
    raise TypeError(f"unsupported value {type(value)}")


def encode(rows):
    return b"".join((json.dumps(row, sort_keys=True, separators=(",", ":"), default=exact,
                               allow_nan=False) + "\n").encode("ascii") for row in rows)


def files(datasets):
    out = {f"data/{name}.jsonl": encode(rows) for name, rows in datasets.items()}
    out["SHA256SUMS"] = "".join(f"{sha256(out[name]).hexdigest()}  {name}\n"
                               for name in sorted(out)).encode("ascii")
    return out


def save(base, contents):
    (base / "data").mkdir(exist_ok=True)
    for name, data in contents.items():
        (base / name).write_bytes(data)


def verify_files(base, contents):
    found = {p.relative_to(base).as_posix() for p in (base / "data").iterdir()}
    if found != set(contents) - {"SHA256SUMS"}:
        raise ValueError("dataset inventory mismatch")
    for name, data in contents.items():
        if (base / name).read_bytes() != data:
            raise ValueError(f"canonical bytes differ in {name}")


def integrity_faults(first):
    sample = files({"mini": [{"k": 1}]})
    count = 0
    with TemporaryDirectory() as work:
        base = Path(work)
        save(base, sample)
        verify_files(base, sample)
        for name in [*sample, "data/extra.jsonl"]:
            path = base / name
            path.write_bytes(sample.get(name, b"") + b" ")
            try:
                verify_files(base, sample)
            except ValueError:
                count += 1
            else:
                raise ValueError("undetected data mutation")
            path.unlink()
            save(base, sample)
    values = [x for key in ("x", "e", "h", "p", "gap", "disc") for x in first[key]]
    compare_native([" ".join(map(str, values))], [first])
    for j in range(len(values)):
        changed = values[:]
        changed[j] ^= 1
        try:
            compare_native([" ".join(map(str, changed))], [first])
        except ValueError:
            count += 1
        else:
            raise ValueError(f"undetected native field mutation {j}")
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="rewrite the datasets and manifest")
    parser.add_argument("--native", type=Path, help="compare output of the C verifier's --dump")
    args = parser.parse_args()
    datasets = {}
    faults = {}
    for module in (symmetric, bases, matrices, schur, paths, roots):
        group = module.certificates()
        if datasets.keys() & group.keys():
            raise ValueError("duplicate dataset")
        datasets.update(group)
        faults[module.__name__] = module.mutations()
    datasets["native"] = batch()
    faults["integrity"] = integrity_faults(datasets["native"][0])
    if args.native:
        compare_native(args.native.read_text(encoding="ascii").splitlines(), datasets["native"])
    contents = files(datasets)
    if args.generate:
        save(ROOT, contents)
    verify_files(ROOT, contents)
    print("rows", " ".join(f"{name}={len(rows)}" for name, rows in sorted(datasets.items())))
    print("mutations", " ".join(f"{k}={v}" for k, v in faults.items()))
    print("PASS", f"rows={sum(map(len, datasets.values()))}", f"faults={sum(faults.values())}",
          f"native_rows={len(datasets['native']) if args.native else 0}")


if __name__ == "__main__":
    main()
