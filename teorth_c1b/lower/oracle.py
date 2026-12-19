"""Independent lower bound replay from the harmonic data, using Python integers."""

from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import ceil, factorial, lcm
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import json
import sys


D = 10**15
T = [314 * D // 100, 25 * D, 30 * D, 55 * D // 2, 23 * D, 143 * D // 4]
CAP = Q(380685, 10**6)
EPS = Q(77, 10**6)
ETA = Q(4, 10**6)
N = 12000
DOM = [(384 * D // 1000, 395 * D // 1000)] + [(-3 * D // 4, 3 * D // 4)] * 5


def check(ok, what):
    if not ok:
        raise ValueError(what)


def reject(x):
    raise ValueError(x)


def read(raw):
    return json.loads(raw, parse_constant=reject, parse_float=reject)


def integers(x):
    if isinstance(x, list):
        return all(map(integers, x))
    if isinstance(x, dict):
        return all(map(integers, x.values()))
    return type(x) is int


def add_corners(ledger, box, sign):
    # A lower orthant prefix sum of these atoms is exactly the indicator
    # of the half-open box, times sign. Closing the finite union gives
    # a cover of the closed domain as well.
    check(len(box) == 6 and integers(box), "bad dimension")
    for (a, b), (l, r) in zip(box, DOM):
        check(l <= a < b <= r, "invalid span")
    for corner in product(*box):
        parity = sum(y == b for y, (_, b) in zip(corner, box))
        ledger[corner] += -sign if parity & 1 else sign


def partition(grid, receipt):
    axes = grid["axes"]
    check(len(axes) == 6 and integers(axes), "bad axes")
    for (a, b), blocks in zip(DOM, axes):
        for l, r in blocks:
            check(l == a < r, "grid gap or overlap")
            a = r
        check(a == b, "grid end")
    missing = set(product(*(range(len(x)) for x in axes)))
    roots = []
    for name, cells in grid["certificates"].items():
        for cell in cells:
            check(integers(cell) and tuple(cell) in missing, "repeated or invalid cell")
            missing.remove(tuple(cell))
            roots.append(([ax[j] for ax, j in zip(axes, cell)], name))
    ledger = Counter()
    for cell in missing:
        add_corners(ledger, [ax[j] for ax, j in zip(axes, cell)], -1)
    for box, (tag, data) in receipt:
        if type(tag) is str:
            check(data == box, "inconsistent receipt")
            leaves = [(box, tag)]
        else:
            check(type(tag) is int and 0 <= tag < 6, "invalid axis")
            leaves = [
                (box[:tag] + [[a, b]] + box[tag + 1 :], key) for a, b, key in data
            ]
        for child, name in leaves:
            add_corners(ledger, child, 1)
            roots.append((child, name))
    check(not any(ledger.values()), "coverage defect")
    check(len(roots) == 59041, "unexpected root count")
    return roots


def descend(box, tree):
    if type(tree) is str:
        yield box, tree
    else:
        check(isinstance(tree, list) and len(tree) == 4, "bad subtree")
        j, x, left, right = tree
        check(type(j) is int and 0 <= j < 6 and type(x) is int, "cut format")
        a, b = box[j]
        check(a < x < b, "non-interior cut")
        yield from descend(box[:j] + [[a, x]] + box[j + 1 :], left)
        yield from descend(box[:j] + [[x, b]] + box[j + 1 :], right)


def slack(box, row):
    threshold, chords = row

    def gain(x, terms):
        return sum(
            (x - l) * ((h - x) * p + q * D) + (h - x) * r * D for l, h, p, q, r in terms
        )

    # On each axis the sum of retargeted terms is concave.
    return (
        sum(min(gain(a, ts), gain(b, ts)) for (a, b), ts in zip(box, chords) if ts)
        - threshold
    )


def cover(roots, patch, bounds):
    check(
        isinstance(patch, dict) and set(patch) <= set(map(str, range(len(roots)))),
        "unknown root",
    )
    count = 0
    minimum = None
    for i, (box, name) in enumerate(roots):
        for subbox, key in descend(box, patch.get(str(i), name)):
            delta = slack(subbox, bounds[key])
            check(delta > 0, ("failed leaf", i, key, delta))
            minimum = delta if minimum is None else min(minimum, delta)
            count += 1
    print(
        f"Verified {count} leaves, no gaps. Each margin exceeds {(minimum - 1)}/{D**3}."
    )


R = 1 << 74
ERR = Q(2, R)
WIDTH = 30
BIAS = 1 << (8 * WIDTH - 1)


@lru_cache(maxsize=540)
def basis(t, n):
    # Rotate in 106 fractional bits. Taylor remainder for each component
    # is < 1 ulp. Including flooring, the complex step error is < 3 ulps.
    # With accumulated error <= 1 the next error grows by at most 8 ulps.
    u = Q(t, n * D)
    P = 1 << 106
    check(0 < u <= Q(1, 20) and u**23 * P < factorial(23), "Taylor tail")
    check(16 * n * R < P, "rotation error")
    c = s = Q(0)
    for j in range(23, -1, -1):
        c, s = Q(1) - u * s / (j + 1), u * c / (j + 1)
    a, b = c * P // 1, s * P // 1
    x, y = P, 0
    samples = []
    for j in range(2 * n + 1):
        samples.append(((x >> 32) + 2 * R).to_bytes(WIDTH, "little"))
        if j == n:
            sine = Q(abs(y), P)
        x, y = (a * x - b * y) >> 106, (b * x + a * y) >> 106
    return sine, int.from_bytes(b"".join(samples), "little")


@lru_cache(maxsize=16)
def ones(m):
    return int.from_bytes((1).to_bytes(WIDTH, "little") * m, "little")


def harmonic(terms, n, m):
    # All m lanes of the dot product are computed by integer linearity.
    # Removing the translation 2R and adding BIAS gives true radix digits
    # by |approximate cos| <= 2 and the l1 check. Reduce modulo radix**m.
    check(2 * R * sum(abs(q) for _, q in terms) < BIAS, "lane overflow")
    offset = BIAS - 2 * R * sum(q for _, q in terms)
    mask = (1 << (8 * WIDTH * m)) - 1
    y = offset * ones(m) + sum(q * (basis(t, n)[1] & mask) for t, q in terms if q)
    buf = (y & mask).to_bytes(WIDTH * m, "little")
    return [
        int.from_bytes(buf[i : i + WIDTH], "little") - BIAS
        for i in range(0, len(buf), WIDTH)
    ]


def control(y, j, offset=0):
    # Four Bernstein coefficients, scaled by 18. Multiply each endpoint
    # derivative by 6 (one-sided stencils at the outermost intervals).
    if j == 0:
        a, b, c, d = y[:4]
        lo = -11 * a + 18 * b - 9 * c + 2 * d
        hi = -2 * a - 3 * b + 6 * c - d
    elif j == len(y) - 2:
        a, b, c, d = y[-4:]
        lo = a - 6 * b + 3 * c + 2 * d
        hi = -2 * a + 9 * b - 18 * c + 11 * d
    else:
        a, b, c, d = y[j - 1 : j + 3]
        lo = -2 * a - 3 * b + 6 * c - d
        hi = a - 6 * b + 3 * c + 2 * d
    u, v = 18 * (y[j] + offset), 18 * (y[j + 1] + offset)
    return u, u + lo, v - hi, v


def errors(terms, n, unit, polynomial=0):
    noise = ERR * sum(abs(q) for _, q in terms) / unit
    second = polynomial + Q(sum(t * t * abs(q) for t, q in terms), unit * D**2)
    fourth = Q(sum(t**4 * abs(q) for t, q in terms), unit * D**4)
    # For x in [0,3], |x(x-1)(x-2)(x-3)| = |(x*x-3*x+1)^2-1| <= 1.
    # Each Bernstein stencil has absolute coefficient sum at most four.
    return (
        noise + second / (12 * n * n),
        noise + second / (8 * n * n),
        4 * noise + fourth / (24 * n**4),
    )


def evaluate(row, interval, guard):
    check(integers(row), "nonintegral harmonic data")
    n, d = row["n"], row["d"]
    check(n >= 3 and d > 0 and n % d == 0, "subadditivity grid")
    a, c, h, b = row["abcd"]
    check(c <= 0, "moment curvature")
    left = min((a + c * (Q(2, 3) + m * m / 2) + b * m) / D for m in interval)
    xw, ww, zw = [], [], []
    for t, w, u, v in row["waves"]:
        check(w >= 0, "negative tangent")
        xw.append((t, -2 * w))
        ww.append((t, -4 * w * u))
        zw.append((t, -4 * w * v * t))
        s = basis(t, n)[0] + ERR
        left -= Q(w, D) * ((s * D / t) ** 2 + Q(u * u + v * v, D * D))
    for t, l, r, radius, p, q, z in row["chords"]:
        check(l <= r and min(radius, p, q, z) >= 0 and t in T, "invalid chord")
        xw.append((t, 2 * p))
        ww.append((t, 2 * (p * (l + r) + (q - z) * D)))
        s = max(Q(0), basis(t, n)[0] - ERR)
        left += Q(p, D) * ((s * D / t) ** 2 + Q(l * r - radius**2, D * D)) + Q(
            q * l - z * r, D * D
        )
    for t, radius, weight in row["goals"]:
        check(weight >= 0, "negative goal multiplier")
        zw.append((t, 2 * weight * t * D))
        left += Q(weight * radius, D * D)

    sx, sw, sz = 60 * n * n * D * R, D**2 * R, D**3 * R
    X = [
        60 * n * n * (v + 2 * a * R) + 120 * c * R * j * j
        for j, v in enumerate(harmonic(xw, n, 2 * n + 1))
    ]
    W = [v + h * D * R for v in harmonic(ww, n, n + 1)]
    Z = [v + 4 * b * D * D * R for v in harmonic(zw, n, n + 1)]
    tx, gx, bx = errors(xw, n, D, Q(-4 * c, D))
    tw, _, bw = errors(ww, n, D**2)
    tz = errors(zw, n, D**3)[0]

    # Integrate the correction exactly as a step function. Multipliers
    # act on j/d..(j+1)/d and on its dilation by k.
    offsets = [0] * (2 * n)
    jump = n // d
    for k, j, w in row["sub"]:
        check(
            2 <= k <= 6 and j >= 0 and k * (j + 1) <= 2 * d and w >= 0, "bad dilation"
        )
        unit = 120 * n * n * R * w
        for i in range(j * jump, (j + 1) * jump):
            offsets[i] += k * unit
            for v in range(i * k, (i + 1) * k):
                offsets[v] -= unit // k

    error = ceil(gx * sx)

    def minimum(j):
        u, v = X[j] + offsets[j], X[j + 1] + offsets[j]
        return max(0, min(u, v) - error, -max(u, v) - error)

    G = [minimum(i) + minimum(2 * n - i - 1) for i in range(n)]
    if guard:
        check(b == 0 and not row["goals"] and not any(Z), "odd guard")
        # H(x,y,0) = max(0,x) + max(0,y).
        ih = sum(max(0, v) for i, w in enumerate(offsets) for v in control(X, i, w))
        iw = sum(abs(v) for i in range(n) for v in control(W, i))
        upper = Q(ih, 72 * n * sx) + 2 * bx
        cost = Q(iw, 144 * n * sw) + bw / 2
    else:
        ih = iw = 0
        for i in range(n):
            for j in (i, i + 1):
                x = (X[j] + offsets[i]) * sz
                y = (X[2 * n - j] + offsets[2 * n - i - 1]) * sz
                z = Z[n - j] * sx
                ih += x + y + max(abs(x) + abs(y), abs(z))
                iw += abs(W[n - j])
        upper = Q(ih, 4 * n * sx * sz) + 2 * tx + tz
        cost = Q(iw, 4 * n * sw) + tw / 2
    check(upper > 0, "invalid denominator")
    return left - cost, upper, G, sx


def positive(waves, atoms, B):
    # On the positive-weight support this is congruent to I - AA^T,
    # where A_ij = B_ij / D * sqrt(rho_i / w_j).
    weights = [w for _, w, _, _ in waves]
    active = [(r, b) for (_, r), b in zip(atoms, B) if r]
    scale = lcm(*weights, *(r for r, _ in active))
    divisors = [scale // w for w in weights]
    M = []
    for i, (rho, b) in enumerate(active):
        row = [-sum(u * v * m for u, v, m in zip(b, c, divisors)) for _, c in active]
        row[i] += D**2 * (scale // rho)
        M.append(row)
    # Fraction-free symmetric elimination. Pivots are leading minors.
    prev = 1
    while M:
        pivot = M[0][0]
        check(pivot > 0, "nonpositive principal minor")
        next_matrix = []
        for r in M[1:]:
            row = []
            for u, v in zip(r[1:], M[0][1:]):
                q, t = divmod(pivot * u - r[0] * v, prev)
                check(t == 0, "inexact division")
                row.append(q)
            next_matrix.append(row)
        M, prev = next_matrix, pivot


def charge(row, G0, G, sx):
    # Weighted Frobenius norm bounds the square of the operator norm.
    waves = row["waves"]
    check(all(w > 0 and v == 0 for _, w, _, v in waves), "comparison waves")
    atoms = []
    for t, _, _, radius, p, _, _ in row["chords"]:
        check(radius == 0, "residual radius")
        atoms.append((t, p))
    atoms.append((0, (-row["abcd"][1] + 1) // 2))
    B = row["B"]
    check(len(B) == len(atoms) and all(len(b) == len(waves) for b in B), "matrix shape")
    positive(waves, atoms, B)
    norm = sum(
        Q(rho * q * q, w * D * D)
        for (_, rho), b in zip(atoms, B)
        for (_, w, _, _), q in zip(waves, b)
    )
    safety = Q((1 - norm) * 10**24 // 1, 10**24)
    check(safety > 0, "comparison norm")
    squares = [0] * N
    scale = R * D * D
    for (t, rho), b in zip(atoms, B):
        if rho == 0:
            continue
        pairs = [(f, -2 * f * q) for (f, _, _, _), q in zip(waves, b) if q]
        if t:
            pairs.append((t, 2 * t * D))
        vals = harmonic(pairs, N, N + 1)
        const = 0 if t else 4 * scale
        err = ceil(errors(pairs, N, D**2)[1] * scale)
        for i, (v, w) in enumerate(zip(vals, vals[1:])):
            squares[N - 1 - i] += rho * (max(abs(v + const), abs(w + const)) + err) ** 2

    # Every comparison uses the full common budget, with upward lift
    # rounding followed by an explicit pointwise check.
    ratio = EPS * sx * sx / (safety * D * scale * scale)
    e0 = ETA * sx // 1
    total = peak = 0
    for i, sq in enumerate(squares):
        lhs, factor = sq * ratio.numerator, (G0[i] + e0) * ratio.denominator
        lift = max(0, -(-lhs // factor) - G[i])
        check(lhs <= factor * (G[i] + lift), "residual lift")
        total += lift * min((i + 1) * CAP.denominator, N * CAP.numerator)
        peak = max(peak, lift)
    return min(
        Q(total, 2 * N * N * CAP.denominator * sx), Q(peak, sx) * (CAP - Q(1, 4))
    )


def prepare(row, margin):
    terms = [[] for _ in T]
    for t, l, h, _, p, q, r in row["chords"]:
        terms[T.index(t)].append((l, h, p, q, r))
    return (-margin * D**3 // 1, terms)


def prelim(cases):
    m, r = Q(45, 10000), 63 * D // 10000
    prelims = {}
    for key in ["odd1", "odd2", "V3", "low", "high", "pre"]:
        row = cases[key]
        interval = (-m, m)
        if key in ("odd1", "odd2"):
            interval = (m, Q(1, 20)) if key == "odd1" else (Q(1, 20), Q(1))
            check(not row["goals"] and not row["chords"], "moment case")
        elif key == "V3":
            ((t, v, _),) = row["goals"]
            check(t == T[0] and 0 <= v <= r and not row["chords"], "imaginary case")
        else:
            small, big = DOM[0]
            a, b = dict(low=(0, small), high=(big, D), pre=(small, big))[key]
            check(not row["goals"], "unexpected goal")
            for t, l, h, radius, *_ in row["chords"]:
                check(t == T[0] and l <= a and b <= h and r <= radius, "central chord")
        A, U, G, sx = evaluate(row, interval, False)
        if key == "pre":
            check(
                row["n"] == N
                and row["abcd"][3] == 0
                and all(w[3] == 0 for w in row["waves"]),
                "budget symmetry",
            )
            check(CAP * (U + ETA / 2) - A < EPS, "shared budget")
        else:
            check(A > CAP * U, ("preliminary inequality", key))
            if key in ("low", "high"):
                prelims[key] = (A, U)
    return prelims, G


def init(g0):
    global shared
    shared = g0


def run_guard(item):
    key, data = item
    row = data["row"]
    check(row["n"] == N and key not in ("low", "high"), "guard metadata")
    a, b, G, sx = evaluate(row, (Q(0),), True)
    M = charge(row, shared, G, sx)
    return key, (a - M, b)


def controls(grid, receipt):
    # Mutations bypass the archive digest so each rejection exercises its
    # intended mathematical check. Require the specific failure reason.
    passed = 0

    def trial(reason, fn, *args):
        nonlocal passed
        try:
            fn(*args)
        except ValueError as e:
            check(str(e).startswith(reason), ("wrong rejection", reason, e))
            passed += 1
        else:
            raise ArithmeticError(("accepted mutation", reason))

    # A four-node interpolant reproduces a cubic, including one-sided
    # cells. A sample with both signs checks the packed lane convention.
    for j in range(6):
        expected = (j**3, j * j * (j + 1), j * (j + 1) ** 2, (j + 1) ** 3)
        check(
            control([i**3 for i in range(7)], j) == tuple(18 * x for x in expected),
            "cubic test",
        )
    check(harmonic([(D, -3), (2 * D, 2)], 50, 1) == [-R], "lane test")
    single = [[D, D, 0, 0]]
    positive(single, [(D, D)], [[D - 1]])
    trial("nonpositive principal minor", positive, single, [(D, D)], [[D]])
    trial(
        "nonpositive principal minor",
        positive,
        single,
        [(D, D), (D, D)],
        [[D - 1], [D - 1]],
    )
    trial("Taylor tail", basis, -D, N)
    trial("Taylor tail", basis, 601 * D, N)
    trial("lane overflow", harmonic, [(D, BIAS)], 50, 1)
    trial("grid end", partition, dict(grid, axes=[[]] + grid["axes"][1:]), receipt)
    trial("coverage defect", partition, grid, receipt[1:])
    trial("coverage defect", partition, grid, receipt + receipt[:1])
    name, cells = next(iter(grid["certificates"].items()))
    ids = dict(grid["certificates"])
    ids[name] = cells + cells[:1]
    trial("repeated or invalid cell", partition, dict(grid, certificates=ids), receipt)
    trial("unknown root", cover, [], {"0": "unused"}, {})
    trial("non-interior cut", lambda: list(descend(DOM, [0, DOM[0][0], "a", "a"])))
    trial("cut format", lambda: list(descend(DOM, [-1, 0, "a", "a"])))
    trial("('failed leaf'", cover, [(DOM, "a")], {}, {"a": (0, [[]] * 6)})
    dummy = dict(n=10, d=1, abcd=[D, 0, 0, 0], waves=[], sub=[], chords=[], goals=[])
    bad = [
        ("nonintegral harmonic data", dict(n=True)),
        ("subadditivity grid", dict(d=3)),
        ("moment curvature", dict(abcd=[0, 1, 0, 0])),
        ("negative tangent", dict(waves=[[D, -1, 0, 0]])),
        ("invalid chord", dict(chords=[[D, 0, 1, 0, 1, 0, 0]])),
        ("negative goal multiplier", dict(goals=[[D, 0, -1]])),
        ("bad dilation", dict(sub=[[2, 1, 1]])),
    ]
    for reason, change in bad:
        trial(reason, evaluate, dict(dummy, **change), (Q(0),), True)
    check(passed == 20, "control count")
    print("Rejected 20/20 negative controls.", flush=True)


def main(data, target, overlay=None):
    check(
        sha256(Path(data).read_bytes()).hexdigest()
        == "03793bd85456e22db47a2938a85085bf9899ffb1c9a415df9ca8eb97ad2b588b",
        "archive digest",
    )
    with ZipFile(data) as source:
        cert = read(source.read("certificate.json"))
        entries = read(source.read("guard_rows.json"))
        grid = read(source.read("global_main685_grid.json"))
        receipt = read(source.read("whole_coverage_receipt.json"))
        controls(grid, receipt)
        roots = partition(grid, receipt)
        initial = read(source.read("overlay.json"))
    check(cert["scale"] == D and len(entries) == 149, "scale or guard count")
    scores, G0 = prelim(cert["cases"])
    print("Verified preliminary cases, budget and partition.", flush=True)
    with ProcessPoolExecutor(max_workers=3, initializer=init, initargs=(G0,)) as pool:
        scores.update(pool.map(run_guard, entries.items(), chunksize=5))
    target = Q(input().strip() if target == "-" else target)
    check(0 < target < CAP, "target")
    patch = read(Path(overlay).read_bytes()) if overlay else initial
    rows = {k: e["row"] for k, e in entries.items()}
    rows.update({k: cert["cases"][k] for k in ("low", "high")})
    bounds = {k: prepare(rows[k], a - target * b) for k, (a, b) in scores.items()}
    print(
        f"Recomputed {len(entries)} guard rows at {target}, all LDL tests passed.",
        flush=True,
    )
    cover(roots, patch, bounds)


if __name__ == "__main__":
    main(*sys.argv[1:])
