"""Generate distinct falsified certificates and reject each at the wire boundary."""

from collections import Counter
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from common import Invalid, encode
from verify import CORPUS, read


def _edit(r, field, index, value):
    row = deepcopy(r)
    row[field][index] = value
    return row


def _without(items, index):
    return items[:index] + items[index + 1:]


def _bump(x):
    return encode(Fraction(x) + Fraction(1, 101))


def _flow(r):
    kind = r["kind"]
    if kind == "augmentation":
        yield dict(r, total=_bump(r["total"]))
        for i in (0, 1, len(r["amounts"]) - 1):
            yield _edit(r, "amounts", i, _bump(r["amounts"][i]))
        for i, path in enumerate(r["cycle"]):
            yield _edit(r, "cycle", i, path[::-1])
        return
    if kind == "hoffman":
        yield dict(r, S=r["T"], T=r["S"])
        yield dict(r, incoming=r["outgoing"])
        yield dict(r, outgoing=r["incoming"])
        lower = r["lower"][:-1] + [r["outgoing"]]
        yield dict(r, lower=lower, incoming=r["outgoing"])
        return
    if kind == "drift":
        yield dict(r, fault="gap" if r["fault"] == "conservation" else "conservation")
    if kind != "circulation":
        yield dict(r, value=_bump(r["value"]))
        yield dict(r, S=[v for v in r["S"] if v != r["s"]])
        yield dict(r, S=r["S"] + [r["t"]], T=[v for v in r["T"] if v != r["t"]])
    for i, f in enumerate(r["flow"][:8]):
        yield _edit(r, "flow", i, _bump(f))
        if kind == "circulation":
            yield _edit(r, "lower", i, _bump(f))
        else:
            shortfall = 1 / (1 + Fraction(r["capacities"][i]))
            yield _edit(r, "capacities", i, encode(Fraction(f) - shortfall))


def _matching(r):
    kind = r["kind"]
    if kind == "hall_obstruction":
        yield dict(r, subset=[], neighbors=[])
        for i in range(len(r["neighbors"])):
            yield dict(r, neighbors=_without(r["neighbors"], i))
        yield dict(r, neighbors=r["neighbors"] + [r["left"][0]])
        return
    for i in range(len(r["matching"])):
        yield dict(r, matching=_without(r["matching"], i))
    if kind == "konig":
        for i in range(len(r["cover"])):
            yield dict(r, cover=_without(r["cover"], i))
    if kind in ("tutte_berge", "fractional"):
        for key in ("odd", "even"):
            for i, group in enumerate(r[key]):
                yield _edit(r, key, i, group[1:])
        yield dict(r, even=r["odd"], odd=r["even"])
    if kind == "fractional":
        for i in range(r["n"]):
            yield _edit(r, "weights", i, "2/3")
            yield _edit(r, "prices", i, "1/3")


def _connectivity(r):
    if r["kind"] == "gomory_hu":
        for i, value in enumerate(r["values"]):
            yield _edit(r, "values", i, _bump(value))
        for i, weight in enumerate(r["weights"]):
            yield _edit(r, "weights", i, _bump(weight))
            row = r["flows"][i]
            yield _edit(r, "flows", i, [_bump(row[0])] + row[1:])
    else:
        for i, path in enumerate(r["paths"]):
            yield _edit(r, "paths", i, path[::-1])
            yield dict(r, separator=_without(r["separator"], i))
            if len(r["paths"]) > 1:
                yield _edit(r, "paths", i, r["paths"][i - 1])


def corruptions(record):
    if record["kind"] in ("menger_vertex", "menger_edge", "gomory_hu"):
        yield from _connectivity(record)
    elif "matching" in record or "neighbors" in record:
        yield from _matching(record)
    else:
        yield from _flow(record)


def main():
    seen = set()
    counts = Counter()
    for line in CORPUS.read_bytes().splitlines():
        base = read(line)
        for forged in corruptions(base):
            wire = json.dumps(forged, sort_keys=True, separators=(",", ":")).encode()
            if wire in seen:
                raise RuntimeError("duplicate corruption")
            seen.add(wire)
            try:
                read(wire)
            except Invalid:
                counts[base["kind"]] += 1
            else:
                raise RuntimeError(f"accepted forgery {forged}")
    if sum(counts.values()) < 500 or len(counts) != 13:
        raise RuntimeError("insufficient corruption coverage")
    print(json.dumps({"rejected": len(seen), "counts": counts}, sort_keys=True))


if __name__ == "__main__":
    main()
