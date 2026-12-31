"""Use bilinear extrema and an exact Hamming shell calculation."""
import csv
import json
import sys
from collections import Counter
from fractions import Fraction
from math import ceil, comb
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_section(q, line, slab, target):
    # With at most t centres through the vertex, both degrees are in [0,t].
    # A function affine in each variable is maximal at a rectangle corner.
    # The three distinct corner values are 0, 3*s*t and 6*s*t - 4*t*t.
    restrictions = []
    for s in range(q + 1):
        extra = max(
            max(0, 3*s*t, 6*s*t - 4*t*t) - 2*line*t
            for t in range(s + 1)
        )
        e = ceil(Fraction(extra, 2))
        require(e == max(0, 3*s-line)**2 // 8, "slack inconsistent with certificate")
        restrictions.append(s**3 - s*e + (q-s)*slab)
    require(min(restrictions) == target > 0, "incorrect local lower bound")


def verify(table, snapshot):
    # If k triangle edges are marked, their k(k-1)/2 pairs share vertices.
    for k in range(4):
        value = 6*k - 4*comb(k, 2)
        require(value >= 6*int(k > 0), "triple inequality")
    sources = json.loads(Path(snapshot).read_text(encoding="ascii"))
    levels = Counter()
    with Path(table).open(encoding="ascii", newline="") as handle:
        reader = csv.reader(handle, delimiter="\t", strict=True)
        require(next(reader) == "q n R previous lower L H D".split(), "header")
        last = (0, 0, 0)
        for row, src in zip(reader, sources, strict=True):
            require(all(x.isdecimal() and x == str(int(x)) for x in row), "invalid integer")
            q, n, r, baseline, bound, line, slab, target = map(int, row)
            key = (q, n, r)
            require(last < key == (src["q"], src["n"], src["R"]), "parameter mismatch")
            last = key
            require(5 <= q <= 21 and 2 <= r <= 5 and r+3 <= n <= 11, key)
            citations = [src["keri"]]
            for name in ("leaps", "marosi", "gijswijt_polak", "haas_et_al",
                         "post_keri", "formal_table"):
                if name in src:
                    citations.append(src[name])
            require(bound > baseline == src["baseline"] == max(citations), "comparison")
            check_section(q, line, slab, target)
            m = n - 3
            volume = sum(comb(m, i) * (q-1)**i * (1, line, slab, target)[min(3, r-i)]
                         for i in range(min(m, r)+1))
            ratio = Fraction(q**m * target, volume)
            require(ceil(ratio) == bound, f"wrong ceiling for {key}")
            levels[r] += 1
    require(levels == {2: 61, 3: 40, 4: 14, 5: 1}, "incomplete parameter set")
    print("Python PASS ", sum(levels.values()), "strict bounds. Counts by radius", dict(sorted(levels.items())))


if __name__ == "__main__":
    verify(*sys.argv[1:])
