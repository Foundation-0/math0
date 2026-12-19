"""Regenerate all records and the reproducible report without reading past results."""

import hashlib
import json
import sys
import unittest
from collections import Counter
from pathlib import Path

sys.path[:0] = [str(Path(__file__).resolve().parents[1]), str(Path(__file__).resolve().parent)]

from controls import groups
from corpus import encode, examples, grid
from harness import ROOT
from control_certs import verify_line


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main(destination):
    destination.mkdir(exist_ok=True)
    tests = unittest.defaultTestLoader.discover(str(ROOT / "tests"))
    count = tests.countTestCases()
    outcome = unittest.TestResult()
    tests.run(outcome)
    if (not outcome.wasSuccessful() or outcome.skipped or outcome.expectedFailures
            or outcome.testsRun != count or count < 13):
        raise RuntimeError((outcome.failures, outcome.errors, outcome.skipped, count))

    families = {"examples": list(examples()), "grid": list(grid())}
    records = []
    report = {"unit_tests": count, "corpora": {}}
    for name, lines in families.items():
        data = encode(lines)
        for row in data.splitlines(keepends=True):
            verify_line(row)
        (destination / f"{name}.cert").write_bytes(data)
        report["corpora"][name] = {"records": len(lines), "sha256": digest(data)}
        records.extend(lines)
    report["schemas"] = Counter(x.split()[0] for x in records)
    report["stability"] = {}
    for tag in ("CT", "DT"):
        selected = [s for s in records if s.startswith(tag+" ")]
        stable = sum(int(s[-1]) for s in selected)
        report["stability"][tag] = {"strict": stable, "non_strict_or_unstable": len(selected)-stable}
    report["negative_controls"] = {}
    bad = []
    for name, lines in groups():
        data = encode(lines)
        report["negative_controls"][name] = {"records": len(lines), "sha256": digest(data)}
        bad.extend(lines)
    if (len(records), len(bad)) != (3265, 4140):
        raise RuntimeError("corpus size drift")
    (destination / "negative.txt").write_bytes(encode(bad))
    output = json.dumps(report, indent=2, sort_keys=True, ensure_ascii=True) + "\n"
    (destination / "report.json").write_bytes(output.encode())
    print(digest(output.encode()))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
