"""Audit a QEC Challenge checkout, or replay the saved numeric slice."""


class VerificationError(Exception):
    """Raised when an exact verification check fails."""

import csv
import json
import sys
from pathlib import Path
from subprocess import check_output

sys.path.insert(0, str(Path(__file__).resolve().parent))
from codes import ROOT, LIFTS, make

COMMIT = "0ca43ef02667d2c2b3642d8f4990c5445e5c8a29"
TABLE = ROOT / "comparison.csv"


def extract(path):
    if not (check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
        == COMMIT):
        raise VerificationError("prior_art.py:17: check_output([\"git\", \"-C\", path, \"rev-parse\", \"HEAD\"], text=True).str...")
    data = []
    for f in sorted((path / "codes").glob("*.json")):
        a = json.loads(f.read_text())
        if a.get("code_type") != "CSS" or a["n"] > 600:
            continue
        d = a["distance"].get("d")
        if not d or d < 9:
            continue
        w = max(len(r) for rows in a["checks"].values() for r in rows)
        if w <= 8:
            data.append((a["n"], a["k"], d, w, f.name))
    with TABLE.open("w", newline="") as fd:
        writer = csv.writer(fd, lineterminator="\n")
        writer.writerow(["n", "k", "listed_distance", "max_row", "file"])
        writer.writerows(sorted(data))


def compare():
    with TABLE.open() as fd:
        rows = [
            (int(n), int(k), int(d), int(w), f)
            for n, k, d, w, f in list(csv.reader(fd))[1:]
        ]
    result = {}
    for name in LIFTS:
        a = make(name)
        N, K, D, W = a["n"], a["k"], a["target"], len(a["X"][0])
        valid = [r for r in rows if r[2] >= D and r[3] <= W]
        short = [r for r in valid if r[0] <= N]
        best = max(r[1] for r in short)
        least = min(r[0] for r in valid if r[1] >= K)
        dp = [0]
        for b in range(1, N + 1):
            dp.append(max([dp[-1]] + [dp[b - n] + k for n, k, *_ in short if n <= b]))
        result[name] = dict(
            max_k=best,
            examples=[f for n, k, d, w, f in short if k == best],
            min_n=least,
            nearest=[f for n, k, d, w, f in valid if k >= K and n == least],
            side_by_side_max_k=dp[-1],
            tuple=[f for n, k, d, w, f in rows if (n, k, d) == (N, K, D)],
        )
    return result


if __name__ == "__main__":
    if len(sys.argv) == 2:
        extract(Path(sys.argv[1]))
    print(json.dumps(compare(), indent=2))
