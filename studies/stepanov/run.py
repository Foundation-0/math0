"""Reproduce the comparison tables or emit the complete witness stream."""

import argparse
import json
import sys
import unittest
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
if __name__ == "__main__":
    sys.path.insert(0, str(HERE))

import frontier


def _denominator(c):
    d = Fraction(c).denominator
    e = 0
    while d % 10 == 0:
        d //= 10
        e += 1
    return f"{d} × 10^{e}" if e else str(d)


def report(result):
    lines = [
        "# Exact comparisons",
        "",
        "Regenerate with `python3 -I -B run.py --table`. See [the proof](README.md) for conventions.",
        "",
        "## Binomial roots",
        "",
        "For a root of degree k of r, the lower bound is C / q^μ. The last two columns",
        "show the Wronskian and consecutive determinant at the indicated seed, order 4.",
        "",
        "| k | r | Seed | μ | 1/C | W | Δ |",
        "|---|---|---|---|---|---|---|",
    ]
    for r in result["measures"]:
        lines.append(f"| {r['k']} | {r['radicand']} | {r['seed']} | {r['mu']} | "
                     f"{_denominator(r['C'])} | {r['W']} | {r['det']} |")
    lines.extend(["", "| k | Sign | Strict target | First N before rounding | First N on grid |",
                  "|---|---|---|---|---|"])
    for k, sign, target, exact, first in result["thresholds"]:
        lines.append(f"| {k} | {sign} | {target} | {exact} | {first} |")

    lines.extend([
        "", "## Projective curves", "",
        "H denotes y² = x^(2g+1) − x over a prime field. A denotes y^p − y = x² over its quadratic extension.",
        "Intervals include infinity. HW and S are the integer Hasse–Weil and Serre intervals.",
        "I and O are the Ihara and Oesterlé upper bounds. The ratios compare optimized width with HW and S.",
        "Gain is the width saved against the raw and unshifted intervals respectively.",
        "Parameters give the primary witness’s coefficient degree and requested multiplicity.",
        "Full coefficients, twists and attained orders appear in `run.py --json`.",
        "",
        "| Curve | q | g | Count | Raw | Unshifted | Optimized | Gain | A,M | HW | S | I | O | Width/HW | Width/S |",
        "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|",
    ])
    for row in result["curves"]:
        name = "H" if row["kind"] == "square" else "A"
        w = row["best"][0]
        width = row["optimized"][1] - row["optimized"][0]
        gains = [row[key][1] - row[key][0] - width for key in ("baseline", "unshifted")]
        cells = [name, row["q"], row["g"], row["count"], row["baseline"], row["unshifted"],
                 row["optimized"], f"{gains[0]}, {gains[1]}", f"{w['deg_A']}, {w['M']}",
                 row["weil"], row["serre"], row["ihara"], row["oesterle"], *row["width_ratios"]]
        lines.append("| " + " | ".join(map(str, cells)) + " |")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--json", action="store_true", help="print all verified witnesses")
    mode.add_argument("--table", action="store_true", help="print the Markdown tables")
    mode.add_argument("--check", action="store_true", help="run tests and compare the tables")
    args = parser.parse_args()
    if args.check:
        suite = unittest.defaultTestLoader.discover(str(HERE))
        if not unittest.TextTestRunner().run(suite).wasSuccessful():
            raise SystemExit(1)
    result = frontier.checked_sweep()
    if args.table:
        print(report(result), end="")
    else:
        if args.check and report(result) != (HERE / "RESULTS.md").read_text(encoding="utf-8"):
            raise SystemExit("RESULTS.md differs from the regenerated tables")
        print(json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
