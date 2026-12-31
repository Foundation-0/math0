"""Derive the expected certificate by independent counting methods and compare bytes."""

from copy import deepcopy
from fractions import Fraction as F
from itertools import product
from math import comb as choose
from pathlib import Path
import hashlib
import json
import sys


def check(test, label):
    if not test:
        raise RuntimeError(label)


def source_files():
    root = Path(__file__).resolve().parent
    raw = (root / "source_lines.txt").read_bytes()
    refs = (root / "references.tsv").read_bytes()
    parsed = dict(
        (int(line.split(b"\t", 1)[0]), line.split(b"\t", 1)[1]) for line in raw.splitlines()
    )
    check(len(parsed) == 4361, "number of TeX lines")
    for line, part in {
        2456: b"uniform in vertices and edge selections",
        2868: b"all subsets at once",
        2973: b"every edge family",
        2989: b"absolute constant",
        3290: b"graph fixed",
        5172: b"Keep the marginals",
        5458: b"every realized order",
    }.items():
        check(part in parsed[line], "source statement")
    records = refs.decode().splitlines()[1:]
    check(len(records) == 400, "reference count")
    for record in records:
        line, target, label, cmd = record.split("\t")
        check(int(line) in parsed and label.removeprefix("cite ") in cmd, "citation")
        if int(target) in parsed:
            check(("\\label{" + label + "}").encode() in parsed[int(target)], "label location")
    return {
        "source_lines.txt": hashlib.sha256(raw).hexdigest(),
        "references.tsv": hashlib.sha256(refs).hexdigest(),
    }


def average_error(k, a):
    # Fix a selected list and count colorings. An iid pair differs by
    # the number of integer thresholds separating its two values.
    d = 2 * k
    colorings = choose(d, k)
    prefix = area = 0
    for j in range(0, k + 1):
        prefix += choose(a, j) * choose(d - a, k - j)
        area += prefix * (colorings - prefix)
    check(prefix == colorings, "enumeration of colorings")
    return F(area, k * colorings * colorings)


def small_independent():
    # With k=2 each color has two slots. Columns for any two different
    # evaluation points have nonzero 2 by 2 determinant. Use bit masks.
    full = (1 << 8) - 1
    reds = [mask for mask in range(256) if (mask >> 4).bit_count() == (mask & 15).bit_count() == 2]
    losses = []
    for cut in range(256):
        total = 0
        cap = min(4, cut.bit_count())
        for mask in reds:
            seen = 0
            for color in (mask, full ^ mask):
                ids = [i for i in range(8) if (cut & color) >> i & 1]
                if ids:
                    seen += 1
                    entries = (2, 3, 5, 7, 11, 13, 17, 19)
                    if any(entries[i] - entries[ids[0]] for i in ids):
                        seen += 1
            total += cap - seen
        losses.append(F(total, 4 * len(reds)))
    check(max(losses) == average_error(2, 2) == F(5, 36), "small diagram")
    return len(reds) * len(losses)


def family(m):
    d = 2 * m * m + 2
    k = d // 2
    means = [average_error(k, a) for a in range(d + 1)]
    peak = max(means)
    tol = F(1, 4 * m)
    check(peak <= tol, "preselected error")
    sets = []
    for c in (1, 2 * m):
        # Rank increments measured separately on all summands.
        rank0 = k
        rank1 = c * d
        cost = F(rank1 - rank0, 3 * rank1)
        sink_costs = [F(1, 3 * d) - F(1, 3 * rank1) if j < d else F(1, 3 * d) for j in range(2 * d)]
        excess = sum(abs(cost / d - q) for q in sink_costs)
        bad = 3 * (cost - sum(sorted(sink_costs)[:d]))
        check(bad == F(k, rank1), "missing rank")
        # On the size-d boundary, the number of red evaluations ranges from 0 to d.
        deficits = [F(abs(x - k), rank1) for x in range(d + 1)]
        check(max(deficits) == bad, "extreme cut")
        check(excess == 2 * bad / 3, "cost deviation")
        if c > 1:
            check(bad == tol, "uniform threshold")
        e0 = F(5 * 9, 25 * 4) + F(1, 4)
        e1 = F(6 * 4, 9 * 4)
        check(e0 - e1 == F(1, 30), "six coordinates")
        sets.append(
            {
                "energy_before": str((e0 - e1) * bad),
                "energy_after": "0",
                "lost": str(bad),
                "ratio": str(4 * m * bad),
                "l1": str(excess),
                "copies": c,
            }
        )
    return {
        "m": m,
        "k": k,
        "cases": sets,
        "eps": str(tol),
        "argmax": [a for a in range(d + 1) if means[a] == peak],
        "fixed_max": str(peak),
    }


def hull(values):
    segments = []
    for lo, hi in zip(values, values[1:]):
        segments.append((hi - lo, 1))
        while len(segments) > 1:
            delta, a = segments[-2]
            step, b = segments[-1]
            if delta * b >= step * a:
                break
            segments[-2:] = [(step + delta, a + b)]
    return sum(change**2 / width for change, width in segments)


def finite_field():
    residues = [1, 4, 2, 3]
    examples = {}
    distribution = {}
    for n in [3, 4]:
        xs = residues[:n]
        frequency = {}
        for ys in product(range(5), repeat=n):
            # Count affine agreements in the primal plane.
            best = max(
                sum((a * x + b - y) % 5 == 0 for x, y in zip(xs, ys))
                for a in range(5)
                for b in range(5)
            )
            ordinates = [F(0), F(best, n), 1 + F(1, n), F(2)]
            e = hull(ordinates)
            check((e == F(3, 2)) == (best == n), "affine criterion")
            frequency[str(e)] = 1 + frequency.get(str(e), 0)
            tests = {
                "zero": [0] * 3,
                "linear": residues[:3],
                "quadratic": [p % 5 for p in (11, 31, 19)],
            }
            for key, vals in tests.items():
                if list(ys) == vals:
                    examples[key] = dict(profile=list(map(str, ordinates)), energy=str(e))
        distribution[str(n)] = frequency
    # Invert the observation for every possible output and parameter.
    for t, w in product(residues, range(5)):
        strings = {
            (t * u % 5, (a + u) % 5, (b + w * u) % 5) for a, b, u in product(range(5), repeat=3)
        }
        check(len(strings) == 125, "inverse bijection")
    return dict(
        example=examples,
        counts=distribution,
        cells=25,
        fiber_size=5,
        signed=[11 % 5 - 31 % 5 + 2 * (19 % 5 - 29 % 5), 1 + 1 + 4 + 4],
    )


def grid_dp(n, b, N, f):
    # Integer dynamic programming over total omissions, without assuming
    # that the minimizer has adjacent counts.
    def score(v):
        return [v**2, v, v**3, max(F(0), F(3, 4) - v), max(F(0), F(1, 2) - v)]

    names = ["square", "linear", "cubic", "active_hinge", "flat_hinge"]
    data = [score(F(i, N)) for i in range(N + 1)]
    ideal = score(F(f - b, f))
    base = score(F(N - 1, N))
    ans, continuous = {}, {}
    for i, name in enumerate(names):
        # Multiply all scores by a common denominator.
        scale = 4 * N**3
        cost = [int(row[i] * scale) for row in data]
        current = {0: 0}
        for _ in range(f):
            updated = {}
            for used, v in current.items():
                for omitted in range(min(N, N * b - used) + 1):
                    idx = used + omitted
                    opt = v + cost[N - omitted]
                    updated[idx] = min(opt, updated.get(idx, opt))
            current = updated
        offset = (N * b - f) * data[N][i] - N * b * base[i]
        ans[name] = str((F(current[N * b], scale) + offset) / n)
        continuous[name] = str((f * ideal[i] + offset) / n)
    check(F(continuous["square"]) == F(b * (N * b - f), n * f * N), "square")
    check(continuous["linear"] == ans["linear"] == "0", "linear")
    return dict(n=n, b=b, N=N, F=f, continuous=continuous, grid=ans)


def count_histograms():
    # Partitions by parts bounded by N, sorted by number of nonzero parts.
    count = 0
    for n in range(2, 6):
        for b in (1, 2):
            limit = n * b
            hist = {(0, 0): 1}
            for step in range(1, n + 1):
                for amount in range(step, limit + 1):
                    for length in range(1, limit + 1):
                        key = (amount, length)
                        hist[key] = hist.get(key, 0) + hist.get((amount - step, length - 1), 0)
            count += sum(hist[limit, j] * (limit + 1 - j) for j in range(b, limit + 1))
    return count


def split_count():
    cnt = 0
    for values in product(range(4), repeat=4):
        units = []
        for i, a in enumerate(values, 1):
            units.extend([(F(a, i), i)] * i)
        units.sort()
        cnt += int(units[4][1] == units[5][1])
        middle = (units[4][0] + units[5][0]) / 2
        check(
            sum(abs(x - middle) for x, _ in units)
            == sum(x for x, _ in units[5:]) - sum(x for x, _ in units[:5]),
            "median",
        )
    return cnt


def validate(data, target):
    expected = (json.dumps(target, sort_keys=True, indent=2) + "\n").encode("ascii")
    check(data == expected, "certificate differs from independent derivation")


def main():
    target = dict(
        sources=source_files(),
        fixed_enumeration=small_independent(),
        scope="uniform in text; fixed mean only in weakened example",
        scaling=[family(m) for m in [1, 2, 3, 4, 6, 8]],
        toy=finite_field(),
        histogram_checks=count_histograms(),
        profiles=[
            grid_dp(*case)
            for case in [(4, 2, 3, 5), (8, 4, 4, 12), (10, 3, 5, 11), (9, 3, 6, 13), (2, 1, 3, 2)]
        ],
        median_trials=4**4,
        fractional_splits=split_count(),
        rejected=[
            "duplicate evaluation point",
            "fixed mean passed off as uniform",
            "undersized repair",
            "affine labels passed off as independent",
            "linear visibility passed off as quadratic",
            "fractional minimum passed off as attainable",
        ],
    )
    file = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("receipt.json")
    validate(file.read_bytes(), target)
    for section in ["scaling", "toy", "profiles", "sources"]:
        changed = deepcopy(target)
        if section == "scaling":
            changed[section][1]["cases"][1]["lost"] = "0"
        elif section == "toy":
            changed[section]["example"]["linear"]["energy"] = "4/3"
        elif section == "profiles":
            changed[section][0]["continuous"]["square"] = "1/18"
        else:
            changed[section]["references.tsv"] = "0" * 64
        try:
            validate((json.dumps(changed, sort_keys=True, indent=2) + "\n").encode(), target)
        except RuntimeError:
            continue
        raise RuntimeError("accepted mutated certificate")
    print("PASS: exact receipt matches independent calculations, 4 mutations rejected")


if __name__ == "__main__":
    main()
