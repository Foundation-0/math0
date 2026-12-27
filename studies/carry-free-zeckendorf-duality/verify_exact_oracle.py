"""Independent checker. No search executable, adapter, or generated code is read."""

from fractions import Fraction
from itertools import combinations, product
import json
from math import gcd, isqrt
from pathlib import Path
import sys


def ensure(condition, message):
    if not condition:
        raise ValueError(message)


# Enumerate admissible strings in increasing lexicographic order, high
# place first. The rank is the integer. No greedy division or weight list.
def legal(c, w):
    if c == "pell":
        return w[-1] < 2 and all(x < 2 or y == 0 for x, y in zip(w, w[1:]))
    if c == "tribonacci":
        return all(sum(w[i : i + 3]) <= 2 for i in range(len(w) - 2))
    if c in ("zeckendorf", "lucas", "plastic"):
        distance = 5 if c == "plastic" else 2
        if c == "lucas" and sum(w[-3:]) > 1:
            return False
        return all(sum(w[i : i + distance]) <= 1 for i in range(len(w)))
    return True


def language(c):
    radix = int(c[4:]) if c.startswith("base") else 3 if c == "pell" else 2
    words = [()]
    while len(words) < 256:
        words = [(d,) + u for d in range(radix) for u in words if legal(c, (d,) + u)]
    rows = []
    for x in words[:128]:
        row = 0
        for j, y in enumerate(words[:128]):
            z = tuple(a + b for a, b in zip(x, y))
            if max(z) < radix and legal(c, z):
                row |= 1 << j
        rows.append(row)
    return rows


def floors(c):
    if c.startswith("base"):
        return [i * int(c[4:]) for i in range(256)]
    if c in ("lucas", "zeckendorf"):
        return [(i + isqrt(5 * i * i)) // 2 for i in range(256)]
    if c == "pell":
        return [i + isqrt(2 * i * i) for i in range(256)]
    lo, hi = Fraction(1), Fraction(2)
    for _ in range(48):
        x = (lo + hi) / 2
        if x**3 > x + 1 + (x**2 if c == "tribonacci" else 0):
            hi = x
        else:
            lo = x
    lower = [int(i * lo) for i in range(256)]
    ensure(lower == [int(i * hi) for i in range(256)], "unresolved cubic floor")
    return lower


def indices(mask):
    while mask:
        last = mask & -mask
        yield last.bit_length() - 1
        mask -= last


def rectangles(graph):
    """Close-by-One on the left side with a lectic canonicity test."""
    n = len(graph)
    all_bits = (1 << n) - 1
    # For a right set R, take the complement of the union of
    # non-neighbours of its elements, using symmetry and 8-bit chunks.
    lut = []
    for start in range(0, n, 8):
        table = [all_bits]
        for row in graph[start : start + 8]:
            table += [x & row for x in table]
        lut.append(table)

    def closure(intent):
        extent = all_bits
        for table in lut:
            extent &= table[intent & 255]
            intent >>= 8
            if not intent:
                break
        return extent

    stack = [(closure(all_bits), all_bits, 0)]
    total = best = ties = balanced = 0
    witness = [[], []]
    pairs = set()
    while stack:
        extent, intent, start = stack.pop()
        total += 1
        a, b = extent.bit_count(), intent.bit_count()
        if min(a, b) >= 2:
            pairs.add((a, b))
            balanced = max(balanced, min(a, b))
            if a * b > best:
                best, ties, least = a * b, 0, all_bits + 1
            if a * b == best:
                ties += 1
                if intent < least:
                    least = intent
                    witness = [list(indices(extent)), list(indices(intent))]
        # Repeated rows have identical children. Only the first can pass.
        children = set()
        for i in range(start, n):
            new = intent & graph[i]
            if new != intent and new not in children:
                children.add(new)
                candidate = closure(new)
                if (candidate ^ extent) & ((1 << i) - 1) == 0:
                    stack.append((candidate, new, i + 1))
    frontier = [
        [a, b]
        for a, b in sorted(pairs, reverse=True)
        if not any(u >= a and v >= b and u + v > a + b for u, v in pairs)
    ]
    return dict(
        edges=sum(row.bit_count() for row in graph),
        closed=total,
        product=best,
        ties=ties,
        balanced=balanced,
        witness=witness,
        frontier=frontier,
    )


def restrict(graph, values):
    modified = []
    first = [-1, -1]
    for a, row in enumerate(graph):
        for b in indices(row):
            if values[a + b] != values[a] + values[b]:
                row -= 1 << b
                if first[0] < 0:
                    first = [a, b]
        modified.append(row)
    return {"first": first, "score": rectangles(modified)}


def ap_catalogues(graphs):
    # Enumerate all AP-free sets first, then test pairwise compatibility.
    tables = {c: {} for c in [*graphs, "unrestricted"]}
    for n in range(5, 20):
        triples = {
            tuple(sorted((x, (x + d) % n, (x + 2 * d) % n)))
            for x in range(n)
            for d in range(1, n)
            if 2 * d % n
        }
        blockers = [[] for _ in range(n)]
        for x, y, z in triples:
            blockers[z].append((1 << x) | (1 << y))
        pool = [0]
        for z, pairs in enumerate(blockers):
            pool.extend(
                [s + (1 << z) for s in pool if all((s & p) != p for p in pairs)]
            )
        pool.sort(key=lambda s: (-s.bit_count(), s))
        for c, by_size in tables.items():
            winners = []
            for s in pool:
                if winners and s.bit_count() < winners[0].bit_count():
                    break
                if c == "unrestricted" or all(
                    (graphs[c][i] >> j) & 1 for i, j in combinations(indices(s), 2)
                ):
                    winners.append(s)
            by_size[str(n)] = [winners[0].bit_count(), len(winners), winners[0]]
    return tables


def reflected():
    # Ascending reflected rows, walking columns backwards from zero.
    result = {}
    previous = [[0]]
    for width in range(1, 9):
        n = 2**width
        t = [list(range(n))]
        for a in range(1, n):
            row = [0] * n
            for b in range(n - 1, 0, -1):
                row[b] = t[row[(b + 1) % n]][a - 1]
            t.append(row)
        rank, maximal, idem, masks, failures = [], [], [], [], []
        for w in range(n):
            row = t[(w + 1) % n]
            d = next(2**k for k in range(width + 1) if row == row[: 2**k] * (n // 2**k))
            rank.append(d.bit_length() - 1)
            if set(row) == {i for i in range(n) if (i | w) == w}:
                maximal.append(w)
        for a, row in enumerate(t):
            ensure(row[-1] == (a - 1) % n, "generator")
            if all(row[x] == x for x in row):
                idem.append(a)
            failure = next(
                (
                    [a, i, j]
                    for i in range(n)
                    for j in range(n)
                    if t[a & i][a & j] != a & t[i][j]
                ),
                None,
            )
            if failure:
                failures.append(failure)
            else:
                masks.append(a)
            for b, other in enumerate(t):
                ensure(
                    row[b] % (n // 2) == previous[a % (n // 2)][b % (n // 2)],
                    "reduction",
                )
                compose = [row[x] for x in other]
                ensure(compose == [t[row[b]][y] for y in row], "distributivity")
                ensure(compose == t[(compose[-1] + 1) % n], "composition")
        ensure(masks == [2**i - 1 for i in range(width + 1)], "endomask list")
        ensure(idem == [0] + [2**i for i in range(width)], "idempotent list")
        result[str(n)] = dict(
            rank=rank,
            maximal=maximal,
            idempotents=idem,
            endomasks=masks,
            failures=failures,
        )
        previous = t
    return result


# Compute powers of X in Z[X]/f in ascending monomial coordinates.
# For a companion the full matrix content can be read on a cyclic vector.
relations = {
    "base2": (2,),
    "base3": (3,),
    "base10": (10,),
    "zeckendorf": (1, 1),
    "pell": (1, 2),
    "tribonacci": (1, 1, 1),
    "plastic": (1, 1, 0),
}


def quotient(c, beatty):
    f = relations[c]

    def multiply(x, y, modulus=None):
        values = [0] * (2 * len(f) - 1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                values[i + j] += a * b
        while len(values) > len(f):
            h = values.pop()
            for i, a in enumerate(f):
                values[len(values) - len(f) + i] += a * h
        return tuple(x % modulus if modulus else x for x in values)

    unit = (1,) + (0,) * (len(f) - 1)
    generator = f if len(f) == 1 else (0, 1) + (0,) * (len(f) - 2)
    powers = [unit]
    contents = []
    for i in range(1, 19):
        x = multiply(powers[-1], generator)
        powers.append(x)
        z = gcd(*x[1:])
        contents.append([gcd(z, x[0] - 1), gcd(z, x[0] + 1), z])
    towers = []
    for p in [2, 3, 5, 7]:
        prev = []
        for h in range(1, 4):
            q = p**h
            period = scalar = 0
            if f[0] % p:
                # Follow the unit orbit until its first repeat.
                x = unit
                visited = set()
                while x not in visited:
                    visited.add(x)
                    x = multiply(x, generator, q)
                    if not any(x[1:]) and not scalar:
                        scalar = len(visited)
                ensure(x == unit, "unit did not return")
                period = len(visited)
            roots = [
                a
                for a in range(q)
                if (a ** len(f) - sum(v * a**j for j, v in enumerate(f))) % q == 0
            ]
            dead = sorted(set(prev) - {b % (q // p) for b in roots})
            prev = roots
            histogram = []
            if len(f) == 2:
                histogram = [0] * q
                for a, b in product(range(q), repeat=2):
                    conjugate = (a + f[1] * b, -b)
                    norm = multiply((a, b), conjugate, q)
                    ensure(norm[1] == 0, "non-scalar norm")
                    histogram[norm[0]] += 1
            towers.append([q, period, scalar, roots, dead, histogram])
    return dict(
        content=contents,
        towers=towers,
        differences=[y - x for x, y in zip(beatty, beatty[1:129])],
    )


def check_diagram(n, k, size, total, cells):
    """Reconstruct the saturated pattern of each cell of the peak."""
    labels = [w for w in range(1 << k) if not (w & (w >> 1))][:n]
    ensure(len(labels) == n and labels[-1] >= 1 << (k - 1), "window width")
    full = (1 << n) - 1

    def neighbors(side):
        permitted = full
        for i in indices(side):
            permitted &= cells[i]
        return permitted

    def supported(sites):
        return sum(1 << i for i, w in enumerate(labels) if not w & ~sites)

    seen = set()
    for low in labels[:size]:
        for start in (0, 1):
            # Read high to low, changing colour after each blank.
            places = [0, 0]
            color = start
            for i in reversed(range(k)):
                if (low << 1) & (1 << i):
                    color = 1 - color
                else:
                    places[color] |= 1 << i
            left, right = map(supported, places)
            ensure(
                neighbors(left) == right and neighbors(right) == left, "open rectangle"
            )
            seen.add((left, right))
    ensure(len(seen) == total == 2 * size, "pattern correspondence")


def check_formulas(results, cells):
    fib = [0, 1]
    for _ in range(18):
        fib.append(fib[-1] + fib[-2])
    for key, entry in results["rectangles"]["zeckendorf"].items():
        n, r = int(key), entry["plain"]
        k = next(j for j in range(2, 15) if n <= fib[j + 2])
        check_diagram(n, k, fib[k], r["closed"], cells)
        left, right = r["witness"]
        sums = {x + y for x in left for y in right}
        ensure(
            len(sums) == r["product"] and all(z < fib[k + 2] for z in sums),
            "sumset cardinality or overflow",
        )
        if k >= 3:
            ensure(r["product"] == r["closed"], "prefix extremum")
            ensure(
                r["ties"] == (2 if k == 3 or n < fib[k + 2] - (2 - k % 2) else 4),
                "endpoint multiplicity",
            )
        if n == fib[k + 2]:
            corners = [[fib[a + 1], fib[k + 2 - a]] for a in range(k - 1, 1, -1)]
            ensure(r["frontier"] == corners, "full-window frontier")
            ensure(
                r["balanced"] == (fib[(k + 1) // 2 + 1] if k >= 3 else 0), "balanced"
            )
            for a in range(2, k):
                ensure(
                    2 * fib[k] - fib[a + 1] * fib[k + 2 - a]
                    == fib[a - 2] * fib[k - 1 - a],
                    "corner deficit",
                )
        if "beatty" in entry:
            for name in ("beatty", "laver"):
                ensure(entry[name]["first"] == [1, 3], "first failed transfer")
    ensure(results["towers"]["zeckendorf"]["towers"][7][4] == [3], "ramified lift")


def compute():
    rows = reflected()
    systems = [*relations, "lucas"]
    graphs = {name: language(name) for name in systems}
    ap = ap_catalogues(graphs)
    data = dict(rows=rows, rectangles={}, progression_free=ap, towers={}, hits={})
    for name, cells in graphs.items():
        beta = floors(name)
        if name in relations:
            data["towers"][name] = quotient(name, beta)
        records = {}
        for n in range(3, 129):
            graph = [r % (1 << n) for r in cells[:n]]
            item = {"plain": rectangles(graph)}
            if str(n) in rows:
                item["beatty"] = restrict(graph, beta)
                item["laver"] = restrict(graph, rows[str(n)]["rank"] * 2)
            records[str(n)] = item
        data["rectangles"][name] = records
        grid = [records[str(i)] for i in range(4, 129)]
        data["hits"][name] = [
            sum(z["plain"]["closed"] == z["plain"]["product"] for z in grid)
        ]
        for k in ("beatty", "laver"):
            data["hits"][name].append(
                sum(
                    z[k]["score"]["product"] == z["plain"]["product"]
                    for z in grid
                    if k in z
                )
            )
    check_formulas(data, graphs["zeckendorf"])
    return data


if __name__ == "__main__":
    raw = (json.dumps(compute(), sort_keys=True, separators=(",", ":")) + "\n").encode()
    if "--check" in sys.argv:
        ensure(
            Path(__file__).with_name("results.json").read_bytes() == raw,
            "stored result differs from independent enumeration",
        )
    sys.stdout.buffer.write(raw)
