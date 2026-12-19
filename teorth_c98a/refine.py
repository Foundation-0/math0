"""Local experiments. The global certificate is checked separately by both replays."""
from fractions import Fraction as Q
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from urllib.request import urlopen
from zipfile import ZipFile
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check as a

ARCHIVE = ("https://raw.githubusercontent.com/d3lefts/d3lefts/"
           "7573062e87a1ffc93d0eda4b496ea5ffb09b6691/"
           "research/optimization-constants/2026-12-17/replays-j/98a.zip")


def predecessor(rows, clocks):
    if len(sys.argv) == 2:
        raw = Path(sys.argv[1]).read_bytes()
    else:
        with urlopen(ARCHIVE, timeout=60) as response:
            raw = response.read()
    a.require(sha256(raw).hexdigest() ==
              "f6bce99053efc38fdbb5fda4d4d328e1a33f5f9b16d13dbb9a31adb6a92aa85a", "archive")
    with ZipFile(BytesIO(raw)) as package:
        old = json.loads(package.read("candidate.json"))
    groups = old["groups"]
    a.require(old["G"] == 32 and old["orientation"] == clocks and
              [r[:4] for r in rows] == [r[:4] for r in groups], "changed geometry")
    total = sum((1 + ((i, x) != (j, y)))*e for i, j, x, y, e in groups)
    a.require(total == 8716661 and a.S * (a.v.LAM*Q(1445165795, 921600000) +
              Q(total, 10**5 * 3072**2)) == a.PREVIOUS, "starting mass")
    print("Changed heights", sum(r != s for r, s in zip(groups, rows)))
    return groups


def reweight(old, new):
    """An integer path between the two verified angular witnesses."""
    multiplicity = [1 + ((i, x) != (j, y)) for i, j, x, y, _ in old]
    start = [r[4] for r in old]
    delta = [r[4]-e for r, e in zip(new, start)]
    steps = 2048
    gains = []
    previous = start
    for t in range(1, steps+1):
        # Round below the convex interpolation of the two densities.
        current = [e+t*d//steps for e, d in zip(start, delta)]
        a.require(all(0 < v and 0 <= (e-v)*steps+t*d < steps
                      for e, v, d in zip(start, current, delta)), "interpolation")
        gain = sum(w*(u-v) for w, u, v in zip(multiplicity, current, previous))
        a.require(gain > 0, "non-increasing mass")
        gains.append(gain)
        previous = current
    a.require(previous == [r[4] for r in new] and sum(gains) == 410119, "endpoint")
    print(steps, "integer steps, gains from", min(gains), "to", max(gains))


def main():
    rows, clocks, cover = a.read(HERE / "certificate.json")
    old = predecessor(rows, clocks)
    reweight(old, rows)
    parent = [1, 0, 4]
    children = [[x, y, 8] for x in (2, 3) for y in (0, 1)]
    a.require(all(q in cover[61] for q in children), "children")
    for description, weights, nodes in (
        ("Old parent", old, [parent]), ("New parent", rows, [parent]),
        ("New children", rows, children)
    ):
        value = max(a.bounds(weights, 61, clocks[61], nodes))[0]
        print(description, a.v.fmt_frac(value, 18), "truncated")
        a.require((value >= 1) == (description == "New parent"), "subdivision")

    # Test the inherited scale and its immediate neighbour on the original grid.
    K = max(Q(x, n*10**12) for n, x in a.v.EXT)
    a.require(3*K*(a.S*a.v.LAM)**2 < a.PI**2 and
              3*K*((a.S + Q(1, 10**14))*a.v.LAM)**2 > a.PI_HI**2, "scale")
    print("Largest common scale on the original grid under the exterior test", a.S)

    # Repeat the final integer coordinate moves on the active boxes. No
    # monotonicity or optimality assumption enters either global verifier.
    probes = {105: [(105, [0, 2, 8]), (106, [31, 31, 32]), (106, [31, 0, 32])],
              106: [(106, [31, 31, 32]), (106, [31, 0, 32]), (106, [0, 0, 32])]}
    target = [rows[i][4] for i in (105, 106)]
    rows[105][4], rows[106][4] = 133504, 29191
    for k, high in ((105, 134500), (106, 29700)):
        low = rows[k][4]
        while high > low + 1:
            test = (high+low)//2
            rows[k][4] = test
            peak = max(next(a.bounds(rows, i, clocks[i], [leaf]))[0]
                       for i, leaf in probes[k])
            if peak < 1 - Q(1, 10**8):
                low = test
            else:
                high = test
        rows[k][4] = low
        print("Group", k, "excess", low)
    a.require([rows[i][4] for i in (105, 106)] == target, "endpoint")


if __name__ == "__main__":
    main()
