"""Join independently measured costs and cited comparison tables offline."""

import csv
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
CONDITIONAL = {"cycle_17_3", "mod_adder_1048576"}


def read(file):
    with (HERE / file).open(encoding="utf8") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def keyed(file):
    rows = read(file)
    result = {r["name"]: r for r in rows}
    if len(result) != len(rows):
        raise ValueError(file)
    return result


def emit(file, rows):
    with (HERE / file).open("w", encoding="utf8") as f:
        w = csv.DictWriter(
            f, fieldnames=list(rows[0]), delimiter="\t", lineterminator="\n"
        )
        w.writeheader()
        w.writerows(rows)


def main():
    measured = keyed("metrics.tsv")
    other = keyed("prior/baselines.tsv")
    earlier = keyed("prior/previous.tsv")
    points = defaultdict(lambda: defaultdict(set))
    for row in read("prior/frontier.tsv"):
        points[row["name"]][int(row["T"]), int(row["D"])].update(
            row["sources"].split(",")
        )
    if (
        measured.keys() != other.keys()
        or not earlier.keys() <= measured.keys()
        or len(measured) != 45
    ):
        raise ValueError("coverage")
    score, frontier = [], []
    for name, new in measured.items():
        base = other[name]
        prev = earlier.get(name, {})
        if (base["width"], base["raw_T"]) != (new["width"], new["raw_T"]) or prev.get(
            "width", new["width"]
        ) != new["width"]:
            raise ValueError(name)
        t, d = int(new["T"]), int(new["depth"])
        pairs = points[name]
        if prev:
            pairs[int(prev["T"]), int(prev["D"])].add("previous")
        thresholds = [int(base["best_T"])] + [u for u, v in pairs]
        if base["tower_derived"] != "-":
            thresholds.append(int(base["tower_derived"]))
        cutoff = min(thresholds)
        # Lower depth at no greater T than an actual, previously supplied pair.
        # No depth is assigned to a standalone count or to a derived bound.
        status = "N0"
        if name in CONDITIONAL:
            status = "N0 conditional"
        elif t < cutoff:
            status = "N1 T"
        elif t == cutoff and pairs and d < min(pairs)[1]:
            status = "N1 D"
        if name.startswith("gf2^") and d != -(-t // int(new["width"])):
            raise ValueError("width bound " + name)
        score.append(
            dict(
                **new,
                **{
                    k: base[k]
                    for k in (
                        "paper_T",
                        "paper_source",
                        "paper_url",
                        "best_T",
                        "source",
                        "url",
                        "paired_T",
                        "paired_D",
                        "paired_source",
                        "tower_derived",
                    )
                },
                previous_T=prev.get("T", "-"),
                previous_D=prev.get("D", "-"),
                count_threshold=cutoff,
                tag=status,
            )
        )
        pairs[t, d].add("wave2")
        best_depth = float("inf")
        for (u, v), sources in sorted(pairs.items()):
            if v < best_depth:
                best_depth = v
                frontier.append(
                    dict(
                        name=name,
                        T=u,
                        D=v,
                        sources=",".join(sorted(sources)),
                        conditional=int(name in CONDITIONAL),
                    )
                )
    emit("scorecard.tsv", score)
    emit("frontier.tsv", frontier)
    print("Rows", len(score), "tags", dict(Counter(r["tag"] for r in score)))
    print("Surviving pairs", len(frontier))
    print(
        "Previous pairs strictly dominated",
        sum(
            int(measured[n]["T"]) <= int(row["T"])
            and int(measured[n]["depth"]) < int(row["D"])
            for n, row in earlier.items()
        ),
    )
    print(
        "Strict count gains over earlier outputs",
        sum(int(measured[n]["T"]) < int(r["T"]) for n, r in earlier.items()),
    )
    files = [r for r in score if r["paired_T"] != "-" and r["name"] not in CONDITIONAL]
    print(
        "Depth gains without count increase over best measured file by count then depth",
        sum(
            int(r["T"]) <= int(r["paired_T"]) and int(r["depth"]) < int(r["paired_D"])
            for r in files
        ),
        "of",
        len(files),
    )


if __name__ == "__main__":
    main()
