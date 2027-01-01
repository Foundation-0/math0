"""Audit strict field-specific claims, including recursive closure with all new files."""

import csv, gzip, json, math, runpy
from pathlib import Path
from collections import Counter, defaultdict

ROOT = Path(__file__).resolve().parent
R = ROOT / "results"
cmp = runpy.run_path(str(ROOT / "comparison.py"))
shape, label, read, close, moves, FMT, implies = (
    cmp[k] for k in ("shape", "label", "read", "close", "moves", "FMT", "IMPLIES")
)
fields = ["F2", "Z", "T", "Q"]


def main():
    old = {shape(r["format"]): r for r in read("results/baseline.csv")}
    portal = {tuple(int(r[k]) for k in "mnp"): r for r in read("audit/ranks.csv")}
    previous = defaultdict(dict)
    old_hash = set()
    old_shapes = set()
    for r in read("data/pr457_baseline.csv"):
        old_hash.add(r["sha256"])
        if r["status"] == "improvement":
            old_shapes.add(shape(r["format"]))
        v = previous[shape(r["format"])]
        for f in implies[r["field"]].split():
            v[f] = min(v.get(f, 10**6), int(r["rank"]))
    stats = {
        r["file"]: r
        for r in read("results/verification.csv")
        if r["file"].startswith("schemes/")
    }
    source = {
        r["file"]: r
        for r in json.loads(gzip.decompress((R / "plans.json.gz").read_bytes()))
    }
    extra = {r["file"]: r for r in json.loads((R / "stitch.json").read_bytes())}
    if set(stats) != set(source) | set(extra):
        raise ValueError("mismatched files")
    new = defaultdict(dict)
    for path, r in stats.items():
        if r["sha256"] in old_hash:
            raise ValueError("PR 457 duplicate")
        s = shape(Path(path).name.split("_")[0])
        for f in implies[r["domain"]].split():
            if int(r["rank"]) < int(old[s][f]):
                new[s][f] = min(new[s].get(f, (10**6, "")), (int(r["rank"]), path))
    seen = set()
    winners = Counter()
    report = []
    for f in fields:
        d = {s: int(old[s][f]) if s[0] > 1 else math.prod(s) for s in FMT}
        for s, m in new.items():
            if f in m:
                d[s] = m[f][0]
        augmented = close(d.copy())
        for s, m in new.items():
            if f not in m:
                continue
            v, path = m[f]
            seen.add(path)
            winners[f] += 1
            if v != augmented[s]:
                raise ValueError(("dominated", s, f, v, augmented[s]))
            a, b, _ = moves(s)
            cut = min(augmented[x] + augmented[y] for x, y in a)
            mul = min((augmented[x] * augmented[y] for x, y in b), default="")
            p = portal[s]
            prev = previous[s].get(f, "")
            pre = int(old[s][f])
            hurdle = min(pre, int(old[s]["Q"])) if max(s) > 16 else pre
            if v >= hurdle or (prev and v >= prev):
                raise ValueError(("no gain", s, f, v, pre))
            if (min(cut, mul or v + 1) <= v) != (path in extra):
                raise ValueError(("composition", path, f, cut, mul))
            r = stats[path]
            observation = [
                p[k]
                for k in [
                    "perminov_ZT",
                    "perminov_Z",
                    "perminov_Q",
                    "odd_F2",
                    "he_Q",
                    "lille",
                    "digest",
                    "pr1",
                    "pr2",
                    "pr3",
                ]
            ]
            report.append(
                [
                    label(s),
                    f,
                    pre,
                    hurdle,
                    v,
                    pre - v,
                    hurdle - v,
                    "N1",
                    path,
                    r["domain"],
                    prev,
                    *observation,
                    cut,
                    mul,
                    "split" if path in extra else "grouped",
                ]
            )
    if seen != set(stats):
        raise ValueError(("redundant", set(stats) - seen))
    report.sort(key=lambda r: (shape(r[0]), fields.index(r[1])))
    with (R / "scorecard.csv").open("w") as h:
        w = csv.writer(h, lineterminator="\n")
        w.writerow(
            "format field previous_closed hurdle rank vs_closed vs_hurdle label file stored_field pr457 perminov_T perminov_Z perminov_Q perminov_odd_F2 he_Q lille digest pr1 pr2 pr3 split_including_wave2 product_including_wave2 method".split()
        )
        w.writerows(report)

    def fmt(v):
        return str(v or "-")

    def multi(row, keys):
        vals = [fmt(row.get(k)) for k in keys]
        return "/".join(vals) if len(set(vals)) > 1 else vals[0]

    rows = []
    for s in sorted(new):
        cells = []
        for f in fields:
            if f not in new[s]:
                cells.append("-")
                continue
            v, path = new[s][f]
            cells.append(f"{old[s][f]}→[{v}]({path})")
        p = portal[s]
        sed = min(int(p[k]) for k in ("lille", "digest", "pr1", "pr2", "pr3") if p[k])
        rows.append(
            "| "
            + " | ".join(
                [
                    label(s),
                    multi(p, ["perminov_ZT", "perminov_Z", "perminov_Q"]),
                    fmt(p["he_Q"]),
                    str(sed),
                    multi(previous[s], ["Z", "Q"]),
                    *cells,
                ]
            )
            + " |"
        )
    body = "\n".join(rows)
    title = "| Format | P | H | S | PR457 | F2 | Z | T | Q |\n|---|---:|---:|---:|---:|---:|---:|---:|---:|\n"
    (R / "rows.md").write_text(title + body.replace("](schemes/","](../schemes/") + "\n")
    print(
        "scores",
        len(report),
        winners,
        "files",
        len(stats),
        Counter(r["domain"] for r in stats.values()),
    )
    print(
        "shapes",
        len(new),
        "outside the 32 earlier winning shapes",
        len(set(new) - old_shapes),
        "12,16,larger",
        Counter(12 if max(s) <= 12 else 16 if max(s) <= 16 else 24 for s in new),
    )
    print(
        "entries",
        sum(int(r["entries"]) for r in stats.values()),
        "prior claims",
        Counter(row[1] for row in report if row[10]),
    )
    print("only T", [s for s, d in new.items() if list(d) == ["T"]])
    print(
        "best margins",
        [(f, max((r[6], r[0]) for r in report if r[1] == f)) for f in fields],
    )
    print(
        "formats whose smallest new count also beats the numerical minimum across fields",
        sum(
            int(old[s]["Q"]) > v and int(old[s]["F2"]) > v
            for s, m in new.items()
            for v, path in [min(m.values())]
        ),
    )


if __name__ == "__main__":
    main()
