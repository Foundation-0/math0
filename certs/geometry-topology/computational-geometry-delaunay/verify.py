"""Verify a JSON Lines file and print aggregate exact counts."""

from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "src"))

from delaunay_cert.records import load


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path, nargs="?", default=ROOT / "data" / "certificates.jsonl")
    args = parser.parse_args()
    kinds, totals = Counter(), Counter()
    try:
        for record in load(args.path):
            kind = record["kind"]
            kinds[kind] += 1
            if kind == "mesh":
                proof = record["proof"]
                totals.update({k: proof[k] for k in ("local", "local_ties", "global", "global_ties")})
                totals["triangles"] += len(record["final"])
                totals["flips"] += len(record["flips"])
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    print(f"Verified {sum(kinds.values())} records")
    for group in (kinds, totals):
        if group:
            print(" ".join(f"{k}={v}" for k, v in sorted(group.items())))


if __name__ == "__main__":
    main()
