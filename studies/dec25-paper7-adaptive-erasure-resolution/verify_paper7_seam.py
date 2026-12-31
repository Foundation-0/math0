"""Exact finite checks of the erasure and score calculations. Writes JSON to stdout."""

from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
import json


def require(condition, context):
    if not condition:
        raise RuntimeError(context)


def read_sources():
    root = Path(__file__).resolve().parent
    result = {}
    for file, fingerprint in (
        ("source_lines.txt", "6267f7c6af6b832077aa5ecba5a6c4409f7e6e704e77607ffc4b9167c16293df"),
        ("references.tsv", "37528fca275c199a27ad151b4401046c52018d46f388f57b4932362e6dbce52a"),
    ):
        data = (root / file).read_bytes()
        require(sha256(data).hexdigest() == fingerprint, "source mismatch: " + file)
        result[file] = fingerprint
    return result


def primes(count):
    ps = []
    n = 2
    while len(ps) < count:
        if all(n % p for p in ps if p * p <= n):
            ps.append(n)
        n += 1
    return ps


def rank(rows):
    pivots = {}
    for row in rows:
        values = list(map(Q, row))
        for j, r in pivots.items():
            if values[j]:
                values = [v - values[j] * a for v, a in zip(values, r)]
        if any(values):
            j = next(i for i, x in enumerate(values) if x)
            pivots[j] = [x / values[j] for x in values]
    return len(pivots)


def block_rows(nodes, red, k):
    zeros = [0] * k
    for i, p in enumerate(nodes):
        short = [p**j for j in range(k)]
        yield short + zeros if i in red else zeros + short


def defect(k, r, b, copies):
    # One red/blue block, the remaining copies use all powers through 2k-1.
    d = 2 * k
    cap = min(d, r + b)
    got = (copies - 1) * cap + min(k, r) + min(k, b)
    return Q(copies * cap - got, copies * d)


def check_small():
    k = 2
    d = 2 * k
    nodes = primes(2 * d)
    full = [[p**j for j in range(d)] for p in nodes]
    mats = []
    for a, b in product(combinations(range(d), k), repeat=2):
        red = set(a).union(i + d for i in b)
        mats.append((red, list(block_rows(nodes, red, k))))
    peak = Q(0)
    count = 0
    for size in range(2 * d + 1):
        for chosen in combinations(range(2 * d), size):
            cap = rank(full[j] for j in chosen)
            require(cap == min(d, size), "full powers")
            total = 0
            for red, rows in mats:
                got = rank(rows[j] for j in chosen)
                r = len(red.intersection(chosen))
                total += cap - got
                for copies in (1, 2):
                    require(
                        Q(cap - got, d * copies) == defect(k, r, size - r, copies),
                        "rank formula on exhaustive sample",
                    )
                count += 1
            peak = max(peak, Q(total, d * len(mats)))
    return count, peak


def fixed_maximum(k):
    # At total size 2k, the second selection has the complement size of the first.
    d = 2 * k
    best = Q(0)
    where = []
    for a in range(d + 1):
        low, high = max(0, a - k), min(a, k)
        weights = {i: comb(k, i) * comb(k, a - i) for i in range(low, high + 1)}
        den = comb(d, a)
        require(sum(weights.values()) == den, "sample count")
        first = second = 0
        for i, wi in weights.items():
            for j, wj in weights.items():
                # The omitted red count in the other list is j.
                first += wi * wj * abs(i - j)
                second += wi * wj * (i - j) ** 2
        avg = Q(first, den**2 * d)
        moment = Q(second, den**2 * d**2)
        require(moment == Q(a * (d - a), 2 * (d - 1) * d * d), "sampling variance")
        require(avg**2 <= moment <= Q(1, 8 * (d - 1)), "fixed-cut estimate")
        if avg > best:
            best, where = avg, []
        if avg == best:
            where.append(a)
    return best, where


def median_split(weights, costs):
    order = sorted(range(len(weights)), key=lambda j: costs[j] / weights[j])
    remaining = sum(weights) / 2
    cheap = Q(0)
    split = 0
    for i in order:
        portion = min(weights[i], remaining)
        median = costs[i] / weights[i]
        cheap += portion * median
        remaining -= portion
        if remaining == 0:
            split = int(portion < weights[i])
            break
    dev = sum(abs(v - w * median) for w, v in zip(weights, costs))
    require(2 * cheap == sum(costs) - dev, "median identity")
    return cheap, dev, split


def marginals(k, copies, N):
    d = 2 * k
    total_dim = copies * d
    red = {j for j in range(2 * d) if j % 2 == 0}
    weights = [Q(1, d)] * (2 * d)
    # Activate the red source first, then a whole source.
    base = k
    whole = Q(total_dim - base, total_dim * N)
    edges = [Q(copies - int(j in red), total_dim * N) for j in range(2 * d)]
    kept = sorted(range(2 * d), key=lambda j: edges[j] / weights[j])[:d]
    require(set(kept) == red, "which edges are cheap")
    cheap, dev, split = median_split(weights, edges)
    require(not split and sum(edges) == 2 * whole, "cost conservation")
    l1 = sum(abs(cost - w * whole) for w, cost in zip(weights, edges))
    require(dev == l1 == Q(1, copies * N), "marginal dispersion")
    loss = defect(k, d, 0, copies)
    require(whole - cheap == loss / N, "exchange sharpness")
    return l1, kept


def signal(k, copies, weak, kept):
    # Uniformly omit two of the first five out of six, then one of three pairs.
    initial = list(combinations(range(5), 2))
    final = [(0, 1), (2, 3), (4, 5)]

    def norm(law):
        return sum(Q(sum(i not in cut for cut in law), len(law)) ** 2 for i in range(6)) / 4

    # Every other coordinate stays fixed, and pulling back gives identical
    # kernel scores under both laws. The whole blue block is killed.
    blue = k
    common = 2 * k * copies
    before = (norm(initial) - norm(final)) * Q(blue, common)
    surviving_blue = rank(weak[j][k:] for j in kept)
    after = (norm(initial) - norm(final)) * Q(surviving_blue, common)
    return before, after


def scaling(m, N=3, sigma=Q(1, 2), gamma=Q(1, 4)):
    k = m * m + 1
    d = 2 * k
    eps = Q(1, 4 * m)
    best, where = fixed_maximum(k)
    require(best <= eps and Q(1, 8 * (d - 1)) <= eps**2, "small fixed error")
    nodes = primes(2 * d)
    require(len(set(nodes)) == 2 * d, "distinct evaluation points")
    weak = list(block_rows(nodes, set(range(0, 2 * d, 2)), k))
    if m <= 3:
        require(
            rank(weak[:d]) == rank(weak[d:]) == d and rank(weak[::2]) == k,
            "two bases, dependent union of their red halves",
        )
    gap = sigma * (1 / (N - gamma / sigma) - Q(1, N))
    # A direct sum signal with a changing mean only in the blue summand.
    require(gap == Q(1, 30), "signal parameters")
    cases = []
    for copies in (1, 2 * m):
        worst = max(defect(k, a, b, copies) for a in range(d + 1) for b in range(d + 1))
        require(worst == defect(k, d, 0, copies) == Q(1, 2 * copies), "adaptive maximum")
        l1, kept = marginals(k, copies, N)
        before, after = signal(k, copies, weak, kept)
        require(before == worst * gap and after == 0, "blue signal")
        cases.append(
            dict(
                copies=copies,
                lost=worst,
                ratio=worst / eps,
                l1=l1,
                energy_before=before,
                energy_after=after,
            )
        )
    require(cases[1]["lost"] == eps, "sharp repaired bound")
    return dict(m=m, k=k, eps=eps, fixed_max=best, argmax=where, cases=cases)


def toy_observation(t, w):
    hist = Counter()
    for v, x, y in product(range(5), repeat=3):
        m = v * pow(t, -1, 5) % 5
        hist[(x - m) % 5, (y - w * m) % 5] += 1
    require(len(hist) == 25 and set(hist.values()) == {5}, "fiber size")
    return t % 5, 1, w


def envelope(ds):
    # Integrate max_j(d_j-j*t) exactly over [0,1] by intersecting all lines.
    points = {Q(0), Q(1)}
    for i, j in combinations(range(4), 2):
        x = (ds[j] - ds[i]) / (j - i)
        if 0 < x < 1:
            points.add(x)

    def value(x):
        return max(y - i * x for i, y in enumerate(ds))

    p = sorted(points)
    return sum((v - u) * (value(u) + value(v)) for u, v in zip(p, p[1:]))


def projective_test():
    labels = (1, -1, 2, -2)
    ps = (11, 31, 19, 29)
    require(all(p % 5 == t * t % 5 for p, t in zip(ps, labels)), "prime labels")
    require(
        sum(t * (p % 5) for p, t in zip(ps, labels)) == 0 and sum(t * t for t in labels) == 10,
        "signed sums",
    )
    vectors = list(product(range(5), repeat=3))
    lines = [x for x in vectors if next((z for z in x if z), 0) == 1]
    planes = {x: {u for u in lines if sum(v * w for v, w in zip(x, u)) % 5 == 0} for x in lines}
    require(
        len(planes) == len(lines) == 31 and all(len(p) == 6 for p in planes.values()),
        "projective plane",
    )

    def normalize(v):
        c = pow(next(z for z in v if z), -1, 5)
        return tuple((z * c) % 5 for z in v)

    observed = {(t, w): normalize(toy_observation(t, w)) for t in labels for w in range(5)}
    demo, counts = {}, {}
    for n in (3, 4):
        totals = Counter()
        for values in product(range(5), repeat=n):
            normals = [observed[t, w] for t, w in zip(labels, values)]
            p = [planes[u] for u in normals]
            hits = max(sum(u in a for a in p) for u in lines)
            pairs = max(sum(1 + int(a == z) for a in p) for z in planes.values())
            ds = [Q(0), Q(hits, n), Q(pairs, n), Q(2)]
            e = envelope(ds)
            require(e == Q(4, 3) + Q(3, 2) * max(0, Q(hits, n) - Q(2, 3)) ** 2, "slope formula")
            totals[str(e)] += 1
            if n == 3:
                for name, val in [
                    ("zero", (0, 0, 0)),
                    ("quadratic", (1, 1, 4)),
                    ("linear", (1, 4, 2)),
                ]:
                    if val == values:
                        demo[name] = dict(profile=ds, energy=e)
        counts[str(n)] = dict(totals)
    require(
        demo["zero"] == demo["linear"]
        and demo["zero"]["energy"] - demo["quadratic"]["energy"] == Q(1, 6),
        "toy gap",
    )
    return dict(example=demo, counts=counts, cells=25, fiber_size=5, signed=[0, 10])


def visibility(n, b, N, f, W):
    x, y = Q(b, f), Q(1, N)

    def slope(u):
        return (W(1 - u) - W(Q(1))) / u

    return Q(b, n) * (slope(x) - slope(y))


def weights():
    laws = dict(
        square=lambda z: z * z,
        linear=lambda z: z,
        cubic=lambda z: z**3,
        active_hinge=lambda z: max(Q(0), Q(3, 4) - z),
        flat_hinge=lambda z: max(Q(0), Q(1, 2) - z),
    )
    rows = []
    for n, b, N, f in [(4, 2, 3, 5), (8, 4, 4, 12), (10, 3, 5, 11), (9, 3, 6, 13), (2, 1, 3, 2)]:
        s, g = Q(b, n), Q(N * b - f, n)
        x, y = Q(b, f), Q(1, N)
        gaps = {name: visibility(n, b, N, f, W) for name, W in laws.items()}
        require(gaps["square"] == g / (N * (N - g / s)) > 0 and gaps["linear"] == 0, "surplus")
        low, rem = divmod(N * b, f)
        flat = [low] * (f - rem) + [low + 1] * rem
        grid = {}
        for name, W in laws.items():
            vals = [W(1 - Q(j, N)) for j in range(N + 1)]
            require(all(a + c >= 2 * z for a, z, c in zip(vals, vals[1:], vals[2:])), "convexity")
            baseline = N * b * vals[1] - (N * b - f) * vals[0]
            grid[name] = (sum(vals[i] for i in flat) - baseline) / n
            require(grid[name] >= gaps[name] >= 0, "Jensen lower bound")
            require((gaps[name] > 0) == (y * (W(1 - x) - W(1)) > x * (W(1 - y) - W(1))), "secant")
            require(
                (grid[name] > 0)
                == any(
                    vals[i] - vals[0] > i * (vals[1] - vals[0]) for i in range(2, max(flat) + 1)
                ),
                "grid boundary",
            )
        require(grid["square"] - gaps["square"] == Q(rem * (f - rem), n * f * N * N), "rounding")
        rows.append(dict(n=n, b=b, N=N, F=f, continuous=gaps, grid=grid))
    # Every discrete convex profile is affine plus a nonnegative sum of hinges.
    checked = 0
    for N in range(2, 6):
        for b in (1, 2):
            for f in range(b, N * b + 1):
                floor_count, r = divmod(N * b, f)
                for seq in combinations_with_replacement(range(N + 1), f):
                    if sum(seq) != N * b:
                        continue
                    for t in range(1, N):
                        require(
                            sum(max(0, j - t) for j in seq)
                            >= (f - r) * max(0, floor_count - t) + r * max(0, floor_count + 1 - t),
                            "discrete hinge minimum",
                        )
                    mean = Q(N * b, f)
                    require(
                        sum((Q(j) - mean) ** 2 for j in seq)
                        == sum(j * j for j in seq) - f * mean**2,
                        "defect",
                    )
                    checked += 1
    return rows, checked


def reject(operation, name):
    try:
        operation()
    except RuntimeError:
        return name
    raise RuntimeError("accepted tampering: " + name)


def main():
    docs = read_sources()
    count, peak = check_small()
    table = [scaling(m) for m in (1, 2, 3, 4, 6, 8)]
    require(table[0]["fixed_max"] == peak, "exhaustive comparison")
    splits = sum(
        median_split([Q(i) for i in (1, 2, 3, 4)], list(map(Q, v)))[2]
        for v in product(range(4), repeat=4)
    )
    toy = projective_test()
    laws, checked = weights()
    bad_rows = [[1, p, p * p, p**3] for p in (2, 3, 3, 7)]
    controls = [
        reject(lambda: require(rank(bad_rows) == 4, "duplicate"), "duplicate evaluation point"),
        reject(
            lambda: require(
                table[-1]["cases"][0]["lost"] <= table[-1]["eps"], "adaptive substitution"
            ),
            "fixed mean passed off as uniform",
        ),
        reject(
            lambda: require(defect(5, 10, 0, 3) <= Q(1, 8), "too few copies"), "undersized repair"
        ),
        reject(
            lambda: require(toy["example"]["linear"]["energy"] == Q(4, 3), "linear"),
            "affine labels passed off as independent",
        ),
        reject(
            lambda: require(visibility(4, 2, 3, 5, lambda t: t) == Q(1, 30), "no surplus"),
            "linear visibility passed off as quadratic",
        ),
        reject(
            lambda: require(
                laws[0]["grid"]["square"] == laws[0]["continuous"]["square"], "integer rounding"
            ),
            "fractional minimum passed off as attainable",
        ),
    ]
    out = dict(
        sources=docs,
        scope="uniform in text; fixed mean only in weakened example",
        fixed_enumeration=count,
        scaling=table,
        profiles=laws,
        histogram_checks=checked,
        toy=toy,
        median_trials=256,
        fractional_splits=splits,
        rejected=controls,
    )
    print(json.dumps(out, default=str, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
