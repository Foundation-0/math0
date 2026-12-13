"""Verify committed proof objects without loading either producer."""

import argparse
import hashlib
import json
import runpy
from collections import Counter
from pathlib import Path
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parent


def verifier(group):
    return SimpleNamespace(**runpy.run_path(str(ROOT / (group + "_verify.py"))))


def corpus():
    files = ["data/multivariate.jsonl", "data/univariate.jsonl"]
    if sorted(p.relative_to(ROOT).as_posix() for p in (ROOT / "data").glob("*.jsonl")) != files:
        raise ValueError("unexpected corpus files")
    manifest = bytearray()
    tables = []
    for name in files:
        data = (ROOT / name).read_bytes()
        manifest.extend(f"{hashlib.sha256(data).hexdigest()}  {name}\n".encode("ascii"))
        rows = []
        for line in data.splitlines(keepends=True):
            row = json.loads(line)
            canonical = json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n"
            if line != canonical.encode("ascii"):
                raise ValueError(f"noncanonical JSON in {name}")
            rows.append(row)
        if len({r["id"] for r in rows}) != len(rows):
            raise ValueError(f"duplicate certificate in {name}")
        tables.append(rows)
    if manifest != (ROOT / "SHA256SUMS").read_bytes():
        raise ValueError("SHA256SUMS mismatch")
    return tables


def reject_faults(checker, rows):
    count = 0
    for name, bad in checker.mutations(rows):
        try:
            checker.check(bad)
        except ValueError:
            count += 1
        else:
            raise ValueError(f"accepted fault {name}")
    if count < len(rows):
        raise ValueError("incomplete fault suite")
    return count


def verify_univariate(uni, rows):
    counts = Counter()
    for row in rows:
        uni.check(row)
        counts[row["kind"]] += 1
    if counts != {"multiplicative": 165, "discriminant": 270, "binary64": 5}:
        raise ValueError("missing univariate family")
    counts["coprime"] = sum(r["res"] != 0 for r in rows)
    counts["common_factor"] = len(rows) - counts["coprime"]
    counts["repeated"] = sum(r.get("delta") == 0 for r in rows)
    return counts


def report(label, counts):
    print(label, " ".join(f"{key}={value}" for key, value in counts.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, help="also check the output of this C executable")
    args = parser.parse_args()
    multi, uni = verifier("multi"), verifier("uni")
    systems, pairs = corpus()
    report("univariate", verify_univariate(uni, pairs))
    report("multivariate", multi.check_all(systems))
    report("faults rejected", {"univariate": reject_faults(uni, pairs),
                               "multivariate": reject_faults(multi, systems)})
    if args.native:
        verifier("native").check(args.native.resolve(), uni, multi)
    print("PASS")


if __name__ == "__main__":
    main()
