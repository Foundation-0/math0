"""Produce an inspectable certificate using insertion losses on occupied lines."""

import json
import sys
from collections import Counter
from math import gcd
from pathlib import Path


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def certificate():
    s = json.loads(Path(__file__).with_name("seeds.json").read_text())["new"]
    pts = sorted((x, y, z) for z in [-1, 0, 1] for x, y in s["B" if z == 0 else "A"])
    loss = Counter()
    pairs = Counter()
    for i, (x, y, z) in enumerate(pts):
        seen = set()
        for a, b, c in pts[:i]:
            d = gcd(x - a, y - b, z - c)
            ray = ((x - a) // d, (y - b) // d, (z - c) // d)
            pairs[ray] += 1
            seen.add(ray)
        # Exactly one loss for this new point if any earlier point lies on its line.
        loss.update(seen)
    require(len(loss) == 145 and sum(pairs.values()) == 561, 'len(loss) == 145 and sum(pairs.values()) == 561')
    yield "dx\tdy\tdz\tpairs\tloss\toccupied"
    for u in sorted(loss):
        n = len(pts) - loss[u]
        require(n % 2 == 0, 'n % 2 == 0')
        yield "\t".join(map(str, [*u, pairs[u], loss[u], n]))


if __name__ == "__main__":
    text = "\n".join(certificate()) + "\n"
    if sys.argv[1:] == ["--emit"]:
        sys.stdout.write(text)
    else:
        require(text == Path(__file__).with_name("directions.tsv").read_text(), 'text == Path(__file__).with_name("directions.tsv").read_text()')
        print("All 145 rows of directions.tsv matched point insertion counts")
