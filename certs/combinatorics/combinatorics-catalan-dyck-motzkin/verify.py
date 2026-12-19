"""Recompute every certificate, run the fault suite, then compare canonical bytes."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))  # Isolated mode omits the script directory.
from certs import hankel, objects, paths, sequences


def mask(word):
    return sum(1 << i for i, step in enumerate(word) if step == "U")


def check_counts(n, row, catalan):
    for key in ("dyck", "trees", "triangulations", "noncrossing"):
        if row[key] != catalan:
            raise ValueError(f"{key} differs from Segner at {n}")
    if row["crossing"] != row["bell"] - catalan:
        raise ValueError(f"Bell deficit at {n}")


def certificates():
    cat, mot, moments = sequences.moments()
    counts, occupation, pairs, peaks = [], [], [], []
    for n, coefficients in enumerate(sequences.peak_rows(40)):
        words = None
        if n <= 9:
            words, summary = objects.enumerate_size(n)
            check_counts(n, summary, cat[n])
            counts.append(dict(n=n, segner=cat[n], **summary))
            row, images = paths.reflection(n, words, cat[n])
            occupation.append(row)
            pairs.extend(sorted([n, mask(src), hit, mask(dst)]
                                for dst, (src, hit) in images.items()))
        sequences.check_peaks(n, coefficients, cat[n], words)
        peaks.append(dict(n=n, first_power=int(n > 0), coefficients=coefficients))
    return {
        "ballots": list(paths.ballots()),
        "hankel": hankel.certificates(cat, mot),
        "moments": moments,
        "narayana": peaks,
        "objects": counts,
        "occupation": occupation,
        "reflection": pairs,
    }


def encode(tables):
    return {f"data/{name}.jsonl": b"".join(
        json.dumps(row, separators=(",", ":"), sort_keys=True, allow_nan=False).encode("ascii")
        + b"\n" for row in rows) for name, rows in tables.items()}


def manifest(files):
    return "".join(f"{sha256(data).hexdigest()}  {name}\n"
                   for name, data in sorted(files.items())).encode("ascii")


def check_files(expected, found, sums):
    if expected.keys() != found.keys():
        raise ValueError("missing or extra dataset")
    if sums != manifest(found):
        raise ValueError("incorrect SHA256SUMS")
    for name, data in expected.items():
        if data != found[name]:
            raise ValueError(f"{name} differs from independent recomputation")


def mutations(tables, files):
    killed = sum(module.mutations() for module in (objects, paths, sequences, hankel))
    row = tables["objects"][9]
    for field in ("dyck", "trees", "triangulations", "noncrossing", "crossing", "bell"):
        try:
            check_counts(9, {**row, field: row[field] + 1}, row["segner"])
        except ValueError:
            killed += 1
        else:
            raise RuntimeError(f"surviving count mutation {field}")
    # Also try a forged manifest consistent with each corrupted file.
    sums = manifest(files)
    damaged = [(files, sums[:-1]), ({}, sums), ({**files, "extra": b""}, sums)]
    for name, payload in files.items():
        changed = {**files, name: payload[:-1]}
        damaged.extend([(changed, sums), (changed, manifest(changed))])
    for corrupt, seal in damaged:
        try:
            check_files(files, corrupt, seal)
        except ValueError:
            killed += 1
        else:
            raise RuntimeError("surviving file mutation")
    return killed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate datasets and SHA256SUMS")
    args = parser.parse_args()
    tables = certificates()
    files = encode(tables)
    killed = mutations(tables, files)
    sums = ROOT / "SHA256SUMS"
    if args.write:
        (ROOT / "data").mkdir(exist_ok=True)
        for name, data in files.items():
            (ROOT / name).write_bytes(data)
        sums.write_bytes(manifest(files))
    found = {p.relative_to(ROOT).as_posix(): p.read_bytes()
             for p in (ROOT / "data").iterdir()}
    check_files(files, found, sums.read_bytes())
    print(f"PASS {len(files)} datasets, {sum(map(len, tables.values()))} rows, "
          f"{len(tables['reflection'])} reflections, {len(tables['hankel'])} Hankel matrices, "
          f"{killed} Python mutations rejected")


if __name__ == "__main__":
    main()
