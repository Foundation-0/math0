"""Small independent replay and checks on the full-run records. Standard library."""
from collections import Counter
from itertools import combinations, product
from math import gcd
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
LOG = ROOT / "logs"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def directions(points):
    result = set()
    for p, q in combinations(points, 2):
        dx, dy = p[0]-q[0], p[1]-q[1]
        g = gcd(dx, dy)
        if dx < 0 or (not dx and dy < 0):
            g = -g
        result.add((dx//g, dy//g))
    return result


def even_xy(a, b, c):
    for u, v in directions(a) | directions(b) | directions(c):
        if sum(len({u*y-v*x for x, y in layer}) for layer in (a, b, c)) % 2:
            return False
    return True


def affine_solutions(rows, n):
    # The RHS is bit zero. Pivot from the high end and enumerate low to high.
    piv = {}
    for row in rows:
        while row:
            i = row.bit_length()-1
            if not i:
                return
            if i not in piv:
                piv[i] = row
                break
            row ^= piv[i]

    def extend(i, x):
        if i > n:
            yield x >> 1
        elif i in piv:
            yield from extend(i+1, x | (((piv[i] & x).bit_count() % 2) << i))
        else:
            yield from extend(i+1, x)
            yield from extend(i+1, x | (1 << i))

    yield from extend(1, 1)


def intercepts(a, c, sites):
    # h=2. Build projected outer unions, with no triple correction formula.
    index = {v: 2 << i for i, v in enumerate(sites)}
    slopes = {((x-u)//2, (y-v)//2) for x, y in c for u, v in a}
    slopes.update((x-u, y-v) for x, y in sites for u, v in a)
    slopes.update((u-x, v-y) for x, y in sites for u, v in c)
    total = (len(a)+len(c)) % 2
    yield (2 << len(sites))-2+total
    for dx, dy in sorted(slopes):
        lines = {(x+dx, y+dy) for x, y in a} | {(x-dx, y-dy) for x, y in c}
        yield sum(index.get(v, 0) for v in lines) + (len(lines)+total) % 2


def replay():
    # All 4095 mirrored caps including translates, no geometric pruning.
    cap = list(product(range(0, 7, 2), range(0, 5, 2)))
    sites = list(product(range(-1, 8), range(-1, 6)))
    counts = Counter()
    for m in range(1, 1 << len(cap)):
        a = [p for i, p in enumerate(cap) if m & (1 << i)]
        for s in affine_solutions(intercepts(a, a, sites), len(sites)):
            counts["solutions"] += 1
            n = 2*len(a)+s.bit_count()
            if n <= 34:
                b = [p for j, p in enumerate(sites) if s & (1 << j)]
                if even_xy(a, b, a):
                    counts[n] += 1
    require(counts == Counter({"solutions": 9992, 34: 2}), "positive replay")
    print("Independent intercept enumeration: 4095 mirrored caps, 9992 solutions, 2 hits of size 34")
    # All ordered, nonempty caps on 3 by 2, also without width or symmetry pruning.
    cap = list(product(range(0, 5, 2), range(0, 3, 2)))
    sites = list(product(range(-1, 6), range(-1, 4)))
    masks = [[p for i, p in enumerate(cap) if m & (1 << i)] for m in range(1, 64)]
    total = 0
    for a, c in product(masks, repeat=2):
        for s in affine_solutions(intercepts(a, c, sites), len(sites)):
            total += 1
            b = [p for j, p in enumerate(sites) if s & (1 << j)]
            require(not even_xy(a, b, c), "small asymmetric hit")
    print(f"Independent intercept enumeration: 3969 ordered cap pairs, {total} solutions, 0 hits")


def record(line):
    return {key: int(val) for key, val in re.findall(r"([a-z_]+)=(\d+)", line)}


def check_logs(out):
    control = {tuple(map(int, t.split())) for t in (ROOT / "control34.txt").read_text().splitlines()}
    variants = [control, {(y, x, z) for x, y, z in control},
                {(2*y, x, z) for x, y, z in control},
                {(x+4-y, y, z) for x, y, z in control}]
    k = 0
    for dim in ("5x4", "6x3"):
        for h in range(2, 6):
            raw = (LOG / f"layers_{dim}_{h}.log").read_text()
            lines = raw.splitlines()
            require(lines[0] == f"caps {dim} h={h} margin=2 cutoff=34", "parameters")
            stats = [record(t) for t in lines if "systems=" in t]
            require(len(stats) == (2 if h == 2 else 1), "system classes")
            parts = record(next(t for t in lines if "canonical=" in t))
            require(parts["canonical"] == sum(s["systems"] for s in stats) +
                    sum(v for key, v in parts.items() if key not in ("width_ok", "visited", "canonical")),
                    "cap accounting")
            hist = [re.findall(r"(\d+)x(\d+)", t) for t in lines if t.startswith("free:")]
            require(len(hist) == len(stats), "histograms")
            for freq, s in zip(hist, stats):
                require(sum(int(v) for _, v in freq) == s["consistent"] and
                        sum(int(v) << int(d) for d, v in freq) == s["solutions"], "nullity")
            hits = re.findall(r"WITNESS (\d+)\n(.*?)END\n", raw, re.S)
            require(len(hits) == sum(s["spanning"] for s in stats), "witness count")
            require(len(hits) == ((3 if dim == "5x4" else 2) if h == 2 else 0), "record")
            if h > 2:
                require(stats[0]["consistent"] == 0 and parts["over_budget"] == 0, "unequal")
            for n, data in hits:
                pts = {tuple(map(int, row.split())) for row in data.splitlines()}
                require(n == "34" and len(pts) == 34 and pts in variants, "affine image")
                k += 1
                (out / f"hit{k}.txt").write_text(data)
    print(f"Cap logs balanced. All {k} representatives are affine copies of the control.")
    variants.append({(x, 4-y, z) for x, y, z in control})
    for logfile, expected in (("wide", 1), ("fixed", 2)):
        raw = (LOG / f"{logfile}.log").read_text()
        hits = re.findall(r"WITNESS (\d+)\n(.*?)END\n", raw, re.S)
        require(len(hits) == expected, "direct or wide run")
        if logfile == "fixed":
            groups = [record(row) for row in raw.splitlines() if "systems=" in row]
            require(len(groups) == 2 and sum(g["systems"] for g in groups) == 4095**2 and
                    sum(g["solutions"] for g in groups) == 110824 and
                    all(g["cost_ok"] == g["solutions"] for g in groups), "fixed domain")
        for n, data in hits:
            pts = {tuple(map(int, row.split())) for row in data.splitlines()}
            require(n == "34" and len(pts) == 34 and pts in variants, logfile)
            k += 1
            (out / f"hit{k}.txt").write_text(data)
    print(f"Also checked the fixed and wide runs. Extracted {k} hits in total.")
    for g in (2, 3, 4):
        r = record((LOG / f"cube_{g}.log").read_text())
        require(r["outer"] == 4211743 and r["span"] == g and r["spanning"] == 0, "cube")
    left = record((LOG / "cross_box.log").read_text())
    right = record((LOG / "cross_four.log").read_text())
    for field in ("outer", "pairs", "canonical", "candidates", "horizontal", "all", "spanning"):
        require(left[field] == right[field], f"four-height cross-check {field}")
    print("Four-height solvers agree. All three cube logs report zero spanning hits.")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        replay()
    else:
        check_logs(Path(sys.argv[1]))
