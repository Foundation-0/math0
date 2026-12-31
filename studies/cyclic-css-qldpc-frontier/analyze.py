"""Compute empirical comparisons using integer counts, and render the curves."""


class VerificationError(Exception):
    """Raised when an exact verification check fails."""

import csv
import json
import math
import sys
from fractions import Fraction
from itertools import pairwise
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from bench_qldpc_decoder import GRID, EXTRA, NAMES, wilson
from codes import ROOT, LIFTS, make


def rows():
    out = {}
    for r in csv.DictReader((ROOT / "benchmark.csv").open()):
        code, mode = r["code"], r["mode"]
        n, f = int(r["trials"]), int(r["failures"])
        k, t = int(r["k"]), int(r["physical"])
        lo, hi = wilson(f, n)
        if not ((lo, hi) == (float(r["low"]), float(r["high"]))):
            raise VerificationError("analyze.py:23: (lo, hi) == (float(r[\"low\"]), float(r[\"high\"]))")
        if not (max(int(r["fail_X"]), int(r["fail_Z"]))
            <= f
            <= int(r["fail_X"]) + int(r["fail_Z"])):
            raise VerificationError("analyze.py:24: max(int(r[\"fail_X\"]), int(r[\"fail_Z\"])) <= f <= int(r[\"fail_X\"]) + in...")
        if not (f / n == float(r["block"]) and f / n / t == float(r["per_physical"])):
            raise VerificationError("analyze.py:29: f / n == float(r[\"block\"]) and f / n / t == float(r[\"per_physical\"])")
        p = float(r["p"])
        dest = out.setdefault((mode, code), {})
        if not (p not in dest): raise VerificationError("analyze.py:32: p not in dest")
        dest[p] = dict(
            block=Fraction(f, n),
            per_physical=Fraction(f, n * t),
            low=lo / t,
            high=hi / t,
            equivalent=1 - (1 - f / n) ** (1 / k),
            seed=int(r["seed"]),
        )
    for m in ("capacity", "compact", "protected"):
        for c in LIFTS if m == "protected" else NAMES:
            if not (sorted(out[m, c]) == sorted(
                GRID + EXTRA[0 if m == "capacity" else 3]
            )):
                raise VerificationError("analyze.py:43: sorted(out[m, c]) == sorted( GRID + EXTRA[0 if m == \"capacity\" else 3] )")
    return out


def changes(margins):
    points = sorted(margins)
    return [[p, q] for p, q in pairwise(points) if margins[p] * margins[q] < 0]


def comparisons(out):
    results = []
    summary = {}
    for (m, c), v in out.items():
        r = 1 if m == "capacity" else 3
        # A block-equivalent logical qubit vs a bare wire with r storage steps
        delta = {
            p: q["equivalent"] - (1 - ((1 + (1 - 2 * p) ** r) / 2) ** 2)
            for p, q in v.items()
        }
        summary[m + " " + c] = dict(bare_storage_sign_changes=changes(delta))
        if c not in LIFTS:
            continue
        for target in ("Gross", "S" + str(make(c)["target"])):
            ref = out["compact" if m == "protected" else m, target]
            diff = {}
            separated = []
            for p in sorted(v):
                a, b = v[p], ref[p]
                if not (a["seed"] == b["seed"]):
                    raise VerificationError("analyze.py:73: a[\"seed\"] == b[\"seed\"]")
                margin = a["per_physical"] - b["per_physical"]
                diff[p] = margin
                if a["high"] < b["low"]:
                    separated.append(p)
                results.append(
                    dict(
                        code=c,
                        mode=m,
                        reference=target,
                        p=p,
                        exact_observed_difference=str(margin),
                        below=margin < 0,
                        upper_below_reference_lower=a["high"] < b["low"],
                        block_below=a["block"] < b["block"],
                        equivalent_below=a["equivalent"] < b["equivalent"],
                    )
                )
            summary[m + " " + c][target] = dict(
                per_physical_sign_changes=changes(diff),
                exact_observed_ties=[p for p in sorted(diff) if diff[p] == 0],
                separated_lower_grid_points=separated,
            )
    with (ROOT / "comparisons.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, results[0].keys(), lineterminator="\n")
        w.writeheader()
        w.writerows(results)
    (ROOT / "crossings.json").write_text(json.dumps(summary, indent=2) + "\n")


def plot(out):
    colors = {
        "P14": "#087f71",
        "P17": "#3155b0",
        "P24": "#842ab0",
        "Q20": "#cc5b1e",
        "Gross": "#17283a",
        "S10": "#7b8897",
    }
    data = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1100" height="480" viewBox="0 0 1100 480">',
        '<rect width="100%" height="100%" fill="white"/>',
        '<g font-family="sans-serif" fill="#162840">',
    ]

    def txt(x, y, s, z=13, anchor="start"):
        data.append(
            f'<text x="{x}" y="{y}" font-size="{z}" text-anchor="{anchor}">{s}</text>'
        )

    def line(x, y, u, v, c, w=1):
        data.append(
            f'<path d="M{x:.2f},{y:.2f} L{u:.2f},{v:.2f}" fill="none" stroke="{c}" stroke-width="{w}"/>'
        )

    txt(22, 28, "Probability of any logical failure", 21)
    for j, (name, color) in enumerate(colors.items()):
        x = 460 + j * 103
        line(x, 22, x + 22, 22, color, 3)
        txt(x + 26, 26, name)
    for j, (mode, title) in enumerate(
        [
            ("capacity", "Perfect checks"),
            ("compact", "Three compact rounds"),
            ("protected", "Three protected rounds"),
        ]
    ):
        x0 = 62 + j * 363
        lo, hi = (0.005, 0.05) if not j else (0.001, 0.01)
        ymin = -5 if not j else -4
        x = lambda p: x0 + 282 * math.log10(p / lo)
        y = lambda v: 87 + 298 * math.log10(max(v, 10**ymin)) / ymin
        txt(x0, 66, title, 17)
        for b in range(ymin, 1):
            line(x0, y(10**b), x0 + 282, y(10**b), "#e3e9ef")
            txt(x0 - 7, y(10**b) + 4, ("1" if not b else f"1e{b}"), 12, "end")
        for p in [lo, lo * 2, lo * 5, hi]:
            txt(x(p), 407, f"{100 * p:g}%", 12, "middle")
        for name, color in colors.items():
            key = ("compact" if j == 2 and name not in LIFTS else mode, name)
            last = None
            for p, r in sorted(out[key].items()):
                v = float(r["block"])
                if not lo <= p <= hi or v == 0:
                    last = None
                    continue
                point = x(p), y(v)
                if last:
                    line(*last, *point, color, 2)
                data.append(
                    f'<circle cx="{point[0]:.2f}" cy="{point[1]:.2f}" r="2.4" fill="{color}"/>'
                )
                last = point
    txt(
        22,
        440,
        "Horizontal axis gives the independent flip probability per Pauli component. Both axes use log scales. Zero counts are omitted.",
    )
    txt(
        22,
        462,
        "Gross and S10 use compact circuits in both noisy panels. S10 is one rotated distance-10 patch. Full intervals are in benchmark.csv.",
    )
    data += ["</g>", "</svg>"]
    (ROOT / "curves.svg").write_text("\n".join(data) + "\n")


if __name__ == "__main__":
    table = rows()
    comparisons(table)
    plot(table)
