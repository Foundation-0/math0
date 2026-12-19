"""Require semantic rejection of distinct, well-formed alterations to valid records."""

from collections import Counter
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from generate import DATA
from verify import verify_line


CLAIMS = {
    "tree": "hit max2 terminal terminal2",
    "azuma": "tail upper",
    "ruin": "hit duration block_tail stopped_hit stopped_ruin stopped_time",
    "doubling": "loss loss_prob win_prob mean tail_mass",
    "kelly": "star gap zero_lo zero_hi",
    "rounding": "exact rounded mass tenths",
    "obstruction": "stopped",
}


def perturb(s):
    x = Fraction(s)
    return str(x - Fraction(1, 997) if x >= 1 else x + Fraction(1, 997))


def alterations(r):
    for name in CLAIMS[r["kind"]].split():
        yield {**r, name: perturb(r[name])}
    if "law" in r:
        for name in ("law", "process", "noise", "drift"):
            if name in r:
                bad = deepcopy(r)
                row = bad[name] if name == "law" else bad[name][-1]
                if name == "process" and r["kind"] == "azuma":
                    # The first path already attains the negative increment bound.
                    row[0] = str(Fraction(row[0]) - Fraction(1, 997))
                else:
                    row[0] = perturb(row[0])
                yield bad
        if "stop" in r:
            bad = deepcopy(r)
            bad["stop"][0] = int(not bad["stop"][0])
            yield bad
        if r["kind"] == "tree" and "stopped" in r:
            yield {**r, "stopped": perturb(r["stopped"])}
        if r["kind"] == "azuma":
            yield {**r, "bounds": ["0"] * len(r["bounds"])}
    if r["kind"] == "kelly":
        yield {**r, "sign": -r["sign"]}


def run():
    counts = Counter()
    seen = set()
    for line in DATA.read_text(encoding="ascii").splitlines():
        kind = verify_line(line)
        for altered in alterations(json.loads(line)):
            wire = json.dumps(altered, sort_keys=True, separators=(",", ":"))
            if wire in seen or wire == line:
                raise RuntimeError("duplicate or unchanged corruption")
            seen.add(wire)
            try:
                verify_line(wire)
            except ValueError:
                counts[kind] += 1
            else:
                raise RuntimeError(f"accepted corruption {wire}")
    if len(seen) < 500 or set(counts) != set(CLAIMS):
        raise RuntimeError("insufficient coverage")
    print(f"rejected {sum(counts.values())}/{len(seen)} corruptions", dict(sorted(counts.items())))


if __name__ == "__main__":
    run()
