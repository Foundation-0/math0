"""Independent replay using local truth tables and exact squared distances."""

import gzip
import json
import subprocess
import sys
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def reject(token):
    raise ValueError(f"unexpected numeric token {token}")


def distinct_keys(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate key")
    return result


def read(path):
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        return json.load(stream, parse_float=reject, parse_constant=reject,
                         object_pairs_hook=distinct_keys)


def check_types(x):
    if isinstance(x, dict):
        for name, v in x.items():
            if name in ("format", "name", "kind", "family"):
                require(type(v) is str, "bad label")
            elif name == "bessel_radii":
                for tag, a, b in v:
                    require(type(tag) is str, "bad radius label")
                    check_types([a, b])
            else:
                check_types(v)
    elif isinstance(x, list):
        for v in x:
            check_types(v)
    else:
        require(type(x) is int, "expected integers")


# Keys encode the coefficients of 1 and sqrt(33) in the squared radius.
def distance(p, q):
    a, b, c, d = (s - t for s, t in zip(p, q, strict=True))
    return (Fraction(a*a + 33*b*b + 3*c*c + 99*d*d, 1296),
            Fraction(a*b + 3*c*d, 648))


def squared_radius(tag, x, y):
    if tag == "q33":
        return Fraction(x, 1296), Fraction(y, 1296)
    require(x > 0 and y > 0, "nonpositive rational radius")
    require(tag in ("rat", "sqrt_rat"), "unknown radius")
    return Fraction(x, y) ** (2 if tag == "rat" else 1), 0


def auxiliary(row, weights):
    b = row["b_vec"]
    den = row["den"]
    lam = row["lam"]
    require(lam > 0 and den > 0 and sum(b) == 1 and set(b) == {-1, 1}, "bad hypermetric parameters")
    if row["kind"] == "tri7_hm":
        # Two concentric equilateral triangles in the basis (1, exp(2 pi i/3)).
        xy = [[0, 0]]
        for u in (row["r1"], row["r2"]):
            xy.extend([[u, 0], [0, u], [-u, -u]])
        cross = -1
    else:
        require(row["kind"] == "grid2d_hm", "unknown hypermetric geometry")
        xy = row["pts"]
        cross = 0
    n = len(b)
    require(0 < n <= 20 and len(xy) == n, "bad hypermetric size")
    linear = [u * (1-u) // 2 for u in b]
    quadratic = []
    for i, j in combinations(range(n), 2):
        x, y = (s - t for s, t in zip(xy[i], xy[j], strict=True))
        d = Fraction(x*x + cross*x*y + y*y, den*den)
        require(d > 0, "coincident auxiliary points")
        coeff = -b[i] * b[j]
        weights[d, 0] += lam * coeff
        quadratic.append(((1 << i) | (1 << j), coeff))
    for mask in range(1 << n):
        s = sum(t for i, t in enumerate(b) if (mask >> i) & 1)
        total = sum(t for i, t in enumerate(linear) if (mask >> i) & 1)
        total += sum(t for edge, t in quadratic if mask & edge == edge)
        require(2 * total == s * (1-s) <= 0, "invalid auxiliary score")
    return lam * sum(linear)


def geometry(probe, weights, tables):
    xy = probe["coords"]
    n = probe["n"]
    dims = [probe[k] for k in ("nC", "nL", "nR")]
    require(sum(dims) == n == len(xy) == len(probe["sing"]), "bad dimensions")
    require(all(0 <= w <= 16 for w in dims), "block too wide")
    dm = [[distance(p, q) for p in xy] for q in xy]
    require(all(dm[i][j] != (0, 0) for i, j in combinations(range(n), 2)),
            "coincident probe points")
    triangles = [(1 << i) | (1 << j) | (1 << k)
                 for i, j, k in combinations(range(n), 3)
                 if dm[i][j] == dm[j][k] == dm[k][i] == (1, 0)]
    for i, t in enumerate(probe["sing"]):
        tables.append(([i], [0, t]))
    for i, j, t in probe["pairs"]:
        require(0 <= i < n and 0 <= j < n and i != j, "bad pair")
        weights[dm[i][j]] += t
        tables.append(([i, j], [0, 0, 0, t]))
    return dm, triangles


def transfer(row, matrices, tables):
    u, v = row["u_list"], row["v_list"]
    left, right = row["w_u"], row["w_v"]
    require(u and v and left > 0 and right > 0 and left * len(u) == right * len(v),
            "unbalanced transfer")
    n = len(u[0])
    require(1 <= n <= 16, "bad transfer width")
    entries = dict(row["entries"])
    require(len(entries) == len(row["entries"]), "repeated transfer index")
    require(all(0 <= i < 1 << n for i in entries), "invalid pattern index")
    reference = None
    for probe, copies, factor in ((row["pa"], u, left), (row["pb"], v, -right)):
        require(0 <= probe < len(matrices), "invalid probe index")
        dm = matrices[probe]
        values = [factor * entries.get(m, 0) for m in range(1 << n)]
        for copy in copies:
            require(len(set(copy)) == len(copy) == n, "bad transfer vertices")
            require(all(0 <= i < len(dm) for i in copy), "bad transfer index")
            shape = [dm[i][j] for i, j in combinations(copy, 2)]
            if reference is None:
                reference = shape
            require(shape == reference, "incongruent ordered transfer")
            tables[probe].append((copy, values))


def witness(probe, triangles, tables, mask, target):
    require(0 <= mask < 1 << probe["n"], "out-of-range mask")
    require(all(mask & t != t for t in triangles), "forbidden triangle")
    score = 0
    for vertices, values in tables:
        index = sum(((mask >> i) & 1) << j for j, i in enumerate(vertices))
        score += values[index]
    require(score == target, "witness score mismatch")


def maximum(binary, probe, triangles, tables):
    dims = [probe[k] for k in ("nC", "nL", "nR")]
    data = [*dims, len(triangles), len(tables), *triangles]
    for vertices, values in tables:
        data.append(len(vertices))
        data.extend(vertices)
        data.extend(values)
    return int(subprocess.check_output([binary], input=" ".join(map(str, data)),
                                       text=True))


def prepare(c):
    check_types(c)
    probes = c["probes"]
    totals = c["exact_totals"]
    masks, maxima = totals["argmax_masks"], totals["B_per_probe"]
    require(len(probes) == len(masks) == len(maxima) == 3, "wrong probe count")
    tables = [[] for _ in probes]
    weights = defaultdict(int)
    matrices, triangles = zip(*(geometry(p, weights, t)
                                for p, t in zip(probes, tables)))
    require(len(c["transfers"]) == 360, "wrong transfer count")
    for row in c["transfers"]:
        transfer(row, matrices, tables)
    for args in zip(probes, triangles, tables, masks, maxima):
        witness(*args)

    require(list(map(len, triangles)) == [48, 46, 38], "triangle census")
    k = sum(sum(p["sing"]) for p in probes)
    k += sum(auxiliary(row, weights) for row in c["aux_ineqs"])
    supplied = defaultdict(int)
    for radius, value in zip(c["bessel_radii"], c["bessel_weights"], strict=True):
        d = squared_radius(*radius)
        require(d in weights, "unknown squared radius")
        supplied[d] += value
    require({d: v for d, v in weights.items() if v}
            == {d: v for d, v in supplied.items() if v}, "wrong radial coefficients")
    g, b = sum(weights.values()), sum(maxima)
    require((k, g, b) == (totals["K"], totals["G"], totals["B"]), "wrong totals")
    a = totals["A"]
    require(a <= g and k+a > 0 and totals["T0"] > 0, "invalid floor parameters")
    require(0 < c["bound_num"] < c["bound_den"], "invalid fraction")
    q = Fraction(c["bound_num"], c["bound_den"])
    margin = (g-a)*q*q + (k+a)*q - b
    require(margin > 0, "insufficient margin")
    require(q < Fraction(51089706654, 93483544013), "no improvement")
    return probes, triangles, tables, maxima, margin


def finite(c):
    probes, triangles, tables, maxima, margin = prepare(c)
    totals = c["exact_totals"]
    k, g, b, a = (totals[key] for key in ("K", "G", "B", "A"))
    q = Fraction(c["bound_num"], c["bound_den"])
    print(f"Triangles {list(map(len, triangles))}, transfers {len(c['transfers'])}, "
          f"auxiliaries {len(c['aux_ineqs'])}")
    print(f"K={k}, G={g}, B={b}, A={a}, margin at {q} is {margin}")
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / "exhaust"
        source = Path(__file__).with_suffix(".cpp")
        subprocess.run(["c++", "-std=c++17", "-O3", str(source), "-o", str(binary)],
                       check=True)
        for probe, tri, rows, target in zip(probes, triangles, tables, maxima):
            actual = maximum(binary, probe, tri, rows)
            require(actual == target, "incorrect maximum")
            print(f"{probe['name']} maximum {actual}")


def spectral(c):
    """Arb endpoint enclosures and a local bound on the interpolation error."""
    from flint import arb, ctx
    ctx.prec = 144
    limit = c["exact_totals"]["T0"]
    floor = c["exact_totals"]["A"]
    pairs = []
    for r, w in zip(c["bessel_radii"], c["bessel_weights"], strict=True):
        x, y = squared_radius(*r)
        d = arb(x.numerator)/x.denominator + arb(33).sqrt()*y.numerator/y.denominator
        require(d > 0, "nonpositive squared radius")
        pairs.append((d.sqrt(), w))

    # For u = sqrt(x) J0(x), the energy u'^2 + (1+1/(4x^2)) u^2
    # decreases. Certify its initial value at x = 1.
    j = arb(1).bessel_j(0)
    energy = (j/2-arb(1).bessel_j(1))**2 + 5*j*j/4
    require(energy < 1, "tail energy")
    require(all(limit*r >= 1 for r, _ in pairs), "tail starts too early")
    tail = -sum(abs(w)/(limit*r).sqrt() for r, w in pairs)
    require(tail > floor, "tail below floor")
    print("Tail lower bound", tail.lower())

    def endpoint(t):
        value = sum(w*(r*t).bessel_j(0) for r, w in pairs)
        require(value > floor, "endpoint below floor")
        return value.lower()

    def curvature(a):
        total = arb(0)
        for r, w in pairs:
            x = a*r
            bound = arb(1)/2
            if x > 1:
                local = 1/x.sqrt()+1/x
                if local < bound:
                    bound = local
            total += abs(w)*r*r*bound
        return total.upper()

    count = 0
    worst = None
    a = 0
    left = endpoint(0)
    while a < limit:
        b = min(limit, max(1, 2*a))
        right = endpoint(b)
        bound = curvature(a)
        stack = [(arb(a), arb(b), left, right, 0)]
        while stack:
            u, v, l, h, depth = stack.pop()
            lower = (min(l, h)-bound*(v-u)**2/8).lower()
            if lower > floor:
                count += 1
                if worst is None or lower < worst:
                    worst = lower
            else:
                require(depth < 40, "unresolved secant")
                mid = (u+v)/2
                f = endpoint(mid)
                stack.extend([(mid, v, f, h, depth+1), (u, mid, l, f, depth+1)])
        left, a = right, b
    print(f"{count} intervals cover [0,{limit}], minimum secant bound {worst}")


if __name__ == "__main__":
    certificate = read(sys.argv[1])
    finite(certificate)
    spectral(certificate)
