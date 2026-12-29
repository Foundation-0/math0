"""Re-run cost selection with restricted frames. These are search comparisons."""

import csv, json, gzip, runpy
from pathlib import Path

ROOT = Path(__file__).resolve().parent
R = ROOT / "results"
search = runpy.run_path(str(ROOT / "refine.py"))["search"]


def load(s):
    return json.loads(gzip.decompress((R / (s + ".json.gz")).read_bytes()))


def key(p):
    return p["format"], p["field"]


def main():
    axis = {key(z): z["estimate"] for z in search(False, False)}
    inner = {key(z): z["estimate"] for z in search(False, True)}
    raw = {key(z): z["rank"] for z in load("scan")}
    plans = load("plans")
    with (R / "ablation.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(
            [
                "file",
                "search",
                "no_holes",
                "axis_only",
                "local_GL",
                "both",
                "actual",
                "frame_shears",
                "local_shears",
                "pretrim",
            ]
        )
        for r in plans:
            p = r["plan"]
            k = key(p)
            w.writerow(
                [
                    r["file"],
                    k[1],
                    raw.get(k),
                    axis.get(k),
                    inner.get(k),
                    p["estimate"],
                    r["rank"],
                    p["shears"],
                    sum(n for h, v, n in r["groups"]),
                    p["rank"],
                ]
            )


if __name__ == "__main__":
    main()
