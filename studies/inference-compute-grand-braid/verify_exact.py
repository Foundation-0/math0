"""Exact, deterministic replay. All numeric operations use integers or rationals."""
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, prod
from hashlib import sha256
from pathlib import Path
import ast
import json

ROOT = Path(__file__).resolve().parent
BOOK_DIGEST = "df5179324cfda06ab7e2e83410d7d1e3198b7ce385c6650b59544c3d831192c3"
REJECTED = Counter()
EQUIVALENT = Counter()


class Invalid(ValueError):
    pass


def require(ok, why):
    if not ok:
        raise Invalid(why)


def rejects(family, action):
    try:
        action()
    except Invalid:
        REJECTED[family] += 1
        return
    raise Invalid("surviving mutation in " + family)


def bad_number(_):
    raise Invalid("noninteger JSON number")


def distinct(pairs):
    require(len(pairs) == len(dict(pairs)), "duplicate field")
    return dict(pairs)


def scalar(x):
    if type(x) is int:
        return x
    require(type(x) is str and "/" in x, "scalar")
    z = Q(x)
    require(str(z) == x and z.denominator > 1, "canonical rational")
    return z


def multiply(x, y, shape):
    a, b, c = shape
    require(len(x) == a*b and len(y) == b*c, "matrix shape")
    return [sum(x[i*b+j]*y[j*c+k] for j in range(b)) for i in range(a) for k in range(c)]


def signed_sum(a, x, b, y):
    return tuple(a*u + b*v for u, v in zip(x, y))


def reference(i, limit):
    require(type(i) is int and 0 <= i < limit, "forward or illegal reference")


def expand(stage, n, goals, ternary):
    """Symbolic forward pass and exact output sensitivities for each wire."""
    require(set(stage) == {"g", "o"} and len(stage["o"]) == len(goals), "ports")
    wires = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    scales = 0

    def edge(s, i):
        nonlocal scales
        s = scalar(s)
        reference(i, len(wires))
        require(s and (abs(s) == 1 or not ternary), "edge alphabet")
        scales += int(abs(s) != 1)
        return s, i

    edges = []
    for a, i, b, j in stage["g"]:
        a, i = edge(a, i)
        b, j = edge(b, j)
        wires.append(signed_sum(a, wires[i], b, wires[j]))
        edges.append((a, i, b, j))
    ports = [edge(*p) for p in stage["o"]]
    actual = [tuple(a*z for z in wires[i]) for a, i in ports]
    require(actual == goals, "linear map")
    reverse = [[0]*len(goals) for _ in wires]
    for j, (s, i) in enumerate(ports):
        reverse[i][j] += s
    for offset in reversed(range(len(edges))):
        a, i, b, j = edges[offset]
        for weight, ref in ((a, i), (b, j)):
            for col, val in enumerate(reverse[n+offset]):
                if val:
                    reverse[ref][col] += weight*val
    require(all(any(v) for v in reverse), "dead gate")
    require(all(any(v) for v in wires), "degenerate wire")
    require(list(zip(*reverse[:n])) == goals, "transpose mismatch")
    return (edges, ports), scales, wires, reverse, actual


def run(stage, inputs):
    values = list(inputs)
    edges, ports = stage
    for a, i, b, j in edges:
        values.append(a*values[i] + b*values[j])
    return [s*values[i] for s, i in ports]


def circuit_mm(stages, x, y):
    u, v, w = stages
    return run(w, [a*b for a, b in zip(run(u, x), run(v, y), strict=True)])


def edge_faults(stage, n, wires, reverse):
    # Semantic equality and exact wiring identity are distinct contracts.
    def pinned(candidate):
        require(candidate == stage, "different wiring")

    # A single edge change adds the outer product of its wire delta and
    # the downstream sensitivity. One nonzero coordinate refutes equality.
    def check_change(x, y, influence):
        i = next((i for i, (a, b) in enumerate(zip(x, y)) if a != b), None)
        require(i is None or not any(influence), "changed transfer")

    edges, ports = stage
    for k, (a, i, b, j) in enumerate(edges, n):
        for pos, ref in ((1, i), (3, j)):
            rejects("cycle", lambda: reference(k, k))
            rejects("gate_sign", lambda: check_change(wires[ref], tuple(-z for z in wires[ref]), reverse[k]))
            for new in range(k):
                if new != ref and wires[new] == wires[ref]:
                    EQUIVALENT["gate_ref"] += 1
                    altered = list(edges)
                    e = list(altered[k-n])
                    e[pos] = new
                    altered[k-n] = tuple(e)
                    rejects("identity_only", lambda: pinned((altered, ports)))
                elif new != ref:
                    rejects("gate_ref", lambda: check_change(wires[ref], wires[new], reverse[k]))
    for port, (weight, ref) in enumerate(ports):
        rejects("output_sign", lambda: check_change(wires[ref], tuple(-z for z in wires[ref]), (1,)))
        for new in range(len(wires)):
            if new != ref and wires[new] == wires[ref]:
                EQUIVALENT["output_ref"] += 1
                altered = list(ports)
                altered[port] = weight, new
                rejects("identity_only", lambda: pinned((edges, altered)))
            elif new != ref:
                rejects("output_ref", lambda: check_change(wires[ref], wires[new], (1,)))


def factor_faults(terms, maps):
    for r, row in enumerate(terms):
        # Dropping a term subtracts a nonzero rank-one tensor.
        xyz = [next(x for x in v if x) for v in row]
        rejects("drop_term", lambda: require(prod(xyz) == 0, "missing coefficient"))
        for mode, v in enumerate(row):
            for j, z in enumerate(v):
                expected = maps[mode][r][j] if mode < 2 else maps[mode][j][r]
                for new in sorted({0, 1, -1, -z} - {z}):
                    rejects("factor", lambda: require(new == expected, "factor mismatch"))


def scheme(s, mutate=False):
    require(set(s) == {"kind", "shape", "field", "rank", "nnz", "naive", "adds",
                       "scales", "height", "terms", "circuits"}, "scheme fields")
    require(s["kind"] == "mm" and s["field"] in ("ZT", "Q"), "product type")
    require(s["shape"] in ([3, 3, 5], [4, 4, 4]), "format")
    a, b, c = s["shape"]
    dims = (a*b, b*c, a*c)
    r = len(s["terms"])
    terms = [[tuple(map(scalar, v)) for v in t] for t in s["terms"]]
    require(r == s["rank"] and all(tuple(map(len, t)) == dims for t in terms), "tensor shape")
    require(all(any(v) for t in terms for v in t), "zero form")
    nz = [z for t in terms for v in t for z in v if z]
    height = max(max(abs(z.numerator), z.denominator) for z in nz)
    require(height == s["height"] and (s["field"] != "ZT" or height == 1), "height")
    require(len(nz) == s["nnz"] and len(nz)-2*r-a*c == s["naive"], "support")
    # Independently contract all three factors. Every unspecified coordinate is zero.
    tensor = [0]*prod(dims)
    for t in terms:
        u, v, w = [[(i, z) for i, z in enumerate(row) if z] for row in t]
        for (i, x), (j, y), (k, z) in product(u, v, w):
            tensor[(i*b*c+j)*a*c+k] += x*y*z
    for i, j, k in product(range(a), range(b), range(c)):
        tensor[((i*b+j)*b*c+j*c+k)*a*c+i*c+k] -= 1
    require(not any(tensor), "tensor identity")
    left, right, out = zip(*terms)
    stages, maps, bounds = [], [], []
    scales = 0
    for stage, n, goals in zip(s["circuits"], (a*b, b*c, r),
                               (list(left), list(right), list(zip(*out))), strict=True):
        st, q, wires, reverse, actual = expand(stage, n, goals, s["field"] == "ZT")
        stages.append(st)
        maps.append(actual)
        bounds.append(max(sum(map(abs, w)) for w in wires + actual))
        scales += q
        if mutate:
            edge_faults(st, n, wires, reverse)
    require([len(g) for g, _ in stages] == s["adds"] and scales == s["scales"], "cost")
    if mutate:
        factor_faults(terms, maps)
    return stages, bounds


def fold_proportional(s):
    """Reuse earlier proportional wires, including their signs and scale factors."""
    def pack(z):
        return int(z) if z.denominator == 1 else str(z)

    def fold(stage, n):
        wires = [tuple(int(i == j) for j in range(n)) for i in range(n)]
        refs = [(1, i) for i in range(n)]
        gates = []
        keys = {w: (1, i) for i, w in enumerate(wires)}

        def resolve(a, i):
            k, j = refs[i]
            return scalar(a)*k, j

        for a, i, b, j in stage["g"]:
            a, i = resolve(a, i)
            b, j = resolve(b, j)
            w = signed_sum(a, wires[i], b, wires[j])
            pivot = next(x for x in w if x)
            key = tuple(Q(x, pivot) if x else 0 for x in w)
            if key in keys:
                z, k = keys[key]
                refs.append((Q(pivot, z), k))
            else:
                keys[key] = pivot, len(wires)
                refs.append((1, len(wires)))
                wires.append(w)
                gates.append([pack(a), i, pack(b), j])
        out = [[pack(a), j] for a, j in (resolve(*p) for p in stage["o"])]
        return {"g": gates, "o": out}

    stages = [fold(g, n) for g, n in zip(s["circuits"], (16, 16, 48), strict=True)]
    scales = sum(abs(scalar(a)) != 1 for g in stages for row in g["g"]+g["o"] for a in row[::2])
    return {**s, "circuits": stages, "adds": [len(g["g"]) for g in stages], "scales": scales}


def check_circuits():
    blob = ROOT.joinpath("circuits.json").read_bytes()
    require(sha256(blob).hexdigest() == BOOK_DIGEST, "inventory digest")
    book = json.loads(blob, object_pairs_hook=distinct,
                      parse_float=bad_number, parse_constant=bad_number)
    # Independent expected data for the two cost objectives.
    expected = {
        "cse_3x3x5": (36, 315, 228, 107, 0),
        "sparse_3x3x5": (36, 259, 172, 116, 0),
        "prior_sparse_3x3x5": (36, 265, 178, 111, 0),
        "cse_4x4x4": (49, 572, 458, 155, 0),
        "sparse_4x4x4": (49, 432, 318, 198, 0),
        "q_4x4x4": (48, 681, 569, 317, 188),
        "prior_q_4x4x4": (48, 1072, 960, 389, 122),
    }
    require(book.keys() == expected.keys(), "inventory")
    circuits = {}
    for name, s in book.items():
        stages, bounds = scheme(s, True)
        circuits[name] = stages
        shape = s["shape"]
        a, b, c = shape
        require(name.endswith("x".join(map(str, shape))) and
                (s["field"] == "Q") == ("q_" in name), "format name")
        cost = s["rank"], s["nnz"], s["naive"], sum(s["adds"]), s["scales"]
        require(cost == expected[name] and cost[3] < cost[2], "addition comparison")
        for h in range(5):
            x = [Q((7*i+h)%13-6, i+1) for i in range(a*b)]
            y = [Q((3*i-h)%11-5, i+2) for i in range(b*c)]
            require(circuit_mm(stages, x, y) == multiply(x, y, shape), "rational product")
        print(name, "rank/support/direct/gates/scales", *cost, "wire norms", *bounds)
        for key in ("height", "rank", "nnz", "naive", "scales"):
            rejects("metadata", lambda: scheme({**s, key: s[key]+1}))
        for stage in s["circuits"]:
            for row, pos, new in ((stage["g"][0], 1, -1), (stage["o"][0], 0, 0),
                                  (stage["g"][0], 0, -scalar(stage["g"][0][0]))):
                old = row[pos]
                row[pos] = new if type(new) is int else str(new)
                rejects("file_edge", lambda: scheme(s))
                row[pos] = old
        for v in s["terms"][0]:
            old = v[0]
            v[0] = int(not old)
            rejects("file_tensor", lambda: scheme(s))
            v[0] = old
    short = fold_proportional(book["q_4x4x4"])
    stages, bounds = scheme(short, True)
    circuits["folded"] = stages
    require(short["adds"] == [103, 85, 122] and short["scales"] == 183, "fold cost")
    require(sum(EQUIVALENT.values()) == REJECTED["identity_only"] == 3, "equivalent changes")
    print("folded rational gates", *short["adds"], "scales", short["scales"], "wire norms", *bounds)
    return circuits


def block_product(stages, shape, t):
    """Run a single level over ordered t-by-t blocks and count executed scalar operations."""
    a, b, c = shape
    left = [(i*i+17*i+19) % 101 - 50 for i in range(a*b*t*t)]
    right = [(i*i*i+11*i+13) % 103 - 51 for i in range(b*c*t*t)]
    mul_count = add_count = 0

    def split(matrix, rows, cols):
        return [[matrix[(i*t+p)*cols*t+j*t+q] for p in range(t) for q in range(t)]
                for i in range(rows) for j in range(cols)]

    def linear(stage, inputs):
        nonlocal add_count
        gates, ports = stage
        wires = list(inputs)
        for u, i, v, j in gates:
            require(abs(u) == abs(v) == 1, "ternary gate")
            wires.append(signed_sum(u, wires[i], v, wires[j]))
            add_count += t*t
        return [[u*z for z in wires[i]] for u, i in ports]

    u = linear(stages[0], split(left, a, b))
    v = linear(stages[1], split(right, b, c))
    products = []
    for x, y in zip(u, v, strict=True):
        block = []
        for i, j in product(range(t), repeat=2):
            val = x[i*t]*y[j]
            mul_count += 1
            for k in range(1, t):
                val += x[i*t+k]*y[k*t+j]
                mul_count += 1
                add_count += 1
            block.append(val)
        products.append(block)
    require(products[0] != multiply(v[0], u[0], (t, t, t)), "ordered operands")
    out = linear(stages[2], products)
    ref = multiply(left, right, (a*t, b*t, c*t))
    require(out == split(ref, a, c), "block parity")
    r, g = len(products), sum(len(stage[0]) for stage in stages)
    require(mul_count == r*t**3 and add_count == (r*(t-1)+g)*t*t, "block counts")
    direct_m = a*b*c*t**3
    direct_a = direct_m-a*c*t*t
    print("blocked", a, b, c, "side", t, "products", mul_count, direct_m, "adds", add_count, direct_a)
    return add_count < direct_a and mul_count < direct_m


def block_checks(circuits):
    for shape, first in (((3, 3, 5), 10), ((4, 4, 4), 9)):
        stages = circuits["cse_"+"x".join(map(str, shape))]
        require(not block_product(stages, shape, first-1), "premature crossover")
        require(block_product(stages, shape, first), "missing crossover")


HALF = Q(1, 2)
X = (2, 3, 0, -1, 0, 2, -1, 2, 3)


def medium(xs, a=HALF):
    out = []
    for x in xs:
        out.append(x + a*(out[-1] if out else 0))
    return tuple(out)


def pull(ys, a=HALF):
    return tuple(y-a*p for p, y in zip((0,)+ys, ys))


def mean(u, v):
    return tuple((x+y)*HALF for x, y in zip(u, v, strict=True))


def energy(x):
    return sum(t*t for t in x)


def error(x, y):
    return energy([a-b for a, b in zip(x, y, strict=True)])


def observe():
    h = medium(X)
    e = tuple((-1)**i for i in range(len(X)))
    plus = tuple(x+y for x, y in zip(h, e))
    minus = tuple(x-y for x, y in zip(h, e))
    clean = mean(pull(plus), pull(minus))
    require(clean == X and pull(h) == X, "causal inverse")
    require(error(pull(plus), X) == energy(pull(e)), "noise floor")
    # Same observations, common-mode residual. Precision gain is finite here.
    common = tuple(Q(x, 4) for x in e)
    m = tuple(x+y for x, y in zip(h, common))
    raw, corrected = error(m, X), error(pull(m), X)
    require(raw > corrected == energy(pull(common)) > 0, "paired SNR")
    print("signal", energy(X), "raw and corrected SSE", raw, corrected,
          "SNR ratio", Q(raw, corrected), "single sensor SSE", error(pull(plus), X),
          "paired SSE", error(clean, X))
    require(energy(pull((1, -1))) == Q(13, 4), "inverse amplification")
    require(tuple(map(int, h)) == h and max(h) == 4 and max(X) == 3, "signed width")
    for a in (0, -HALF, 1):
        rejects("observer", lambda: require(pull(h, a) == X, "wrong pole"))
    for y in (plus, minus[1:]+minus[:1]):
        rejects("consensus", lambda: require(mean(pull(plus), pull(y)) == X,
                                               "unmatched noise"))
    # Independent, equiprobable signs in contrast to a matched null.
    risks = [error(mean(pull(u), pull(v)), X) for u, v in product((plus, minus), repeat=2)]
    require(sum(risks)*Q(1, 4) == energy(pull(e))*HALF, "independent risk")
    # Exact two-agent inertial update. Zero initial momentum preserves the mean.
    x, prev = (Q(3), Q(-1)), (Q(3), Q(-1))
    for _ in range(8):
        nxt = tuple(x[i] - Q(1, 4)*(x[i]-x[1-i]) + Q(1, 4)*(x[i]-prev[i]) for i in range(2))
        require(sum(nxt) == 2, "flock mass")
        prev, x = x, nxt
    require(abs(x[0]-x[1]) < Q(1, 32), "settling witness")
    return tuple(int(z) for z in plus+minus)


def queue(arrivals):
    q, log = 0, []
    for a in arrivals:
        require(type(a) is int and 0 <= a <= 2, "arrival")
        d = q+a-1
        q = max(0, d)
        log.append((int(d >= 0), abs(d)))
    return tuple(log), q


def restore(log):
    q, xs = 0, []
    for dot, size in log:
        require(dot in (0, 1) and type(size) is int and size >= 0 and (dot or size == 1), "beat")
        d = size if dot else -size
        a = d+1-q
        require(0 <= a <= 2, "invalid history")
        xs.append(a)
        q = max(0, d)
    require(q == 0, "undrained")
    return tuple(xs)


def transport(payload):
    # Three base-three digits per signed value and fixed space to drain.
    require(all(-5 <= x <= 5 for x in payload), "packet bounds")
    digits = tuple(((x+5)//p) % 3 for x in payload for p in (1, 3, 9))
    log, q = queue(digits+(0,)*len(digits))
    require(q == 0, "flush")
    recv = restore(log)
    return tuple(recv[i]+3*recv[i+1]+9*recv[i+2]-5 for i in range(0, len(digits), 3))


def golden_nonnegative(a, b):
    # Sign of a+b*phi, using twice the value = 2a+b + b*sqrt(5).
    c = 2*a+b
    if b >= 0:
        return c >= 0 or 5*b*b >= c*c
    return c >= 0 and c*c >= 5*b*b


def clock(p, q, n):
    a, b, digits = p, 0, []
    for _ in range(n):
        a, b = b, a+b
        d = int(golden_nonnegative(a-q, b))
        a -= d*q
        require(golden_nonnegative(a, b) and not golden_nonnegative(a-q, b), "clock range")
        digits.append(d)
    return (a, b) == (p, 0) and digits[-1] == 0, digits.count(0)


def timing():
    count = 0
    for xs in product(range(3), repeat=7):
        log, q = queue(xs)
        if not q:
            require(restore(log) == xs, "joint log")
            count += 1
    require(tuple(z[0] for z in queue((2, 0))[0]) == tuple(z[0] for z in queue((1, 1))[0]),
            "dot collision")
    beats = [1, 1]
    for i in range(2, 9):
        beats.append(beats[-1]+beats[-2])
    require(beats[8] == 34 and 2**((8-1)//2) == 8, "alternating and paired beats")
    require(tuple(z[1] for z in queue((0, 1))[0]) == tuple(z[1] for z in queue((2, 0))[0]),
            "magnitude collision")
    for log in (((0, 0),), ((1, 2),), ((1, 1),)):
        rejects("queue", lambda: restore(log))
    # Drained dot runs aggregated over lengths. T=1+y(T+T^2).
    series = [1]
    for k in range(1, 13):
        series.append(series[-1]+sum(series[i]*series[k-1-i] for i in range(k)))
    paths = Counter({0: 1})
    for k in range(1, 13):
        step = Counter()
        for i, ways in paths.items():
            for a in (1, 2):
                for j in range(i+a):
                    step[j] += ways
        paths = step
        require(paths[0] == series[k], "run count")
    # lambda = 3 + 2 sqrt(2) satisfies lambda^2 - 6 lambda + 1 = 0.
    require((3*3+2*2*2-6*3+1, 2*3*2-6*2) == (0, 0), "rate polynomial")
    u, v = 0, 1
    for _ in range(23):
        u, v = v, u+v
    require(gcd(v, u-1) == 144, "return grid")
    for p in range(288):
        returned, zeros = clock(p, 288, 24)
        require(returned == (p % 2 == 0), "half-grid")
    require(clock(13, 16, 24) == clock(137, 144, 24) == (True, 16), "letter count")
    print("drained words length 7", count, "runs at 12 bursts", series[-1], "grid", gcd(v, u-1))


def qmul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g, a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def action(u, x):
    return qmul(qmul(u, x), (u[0], -u[1], -u[2], -u[3]))


I, J, K = (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)


def posterior():
    require(qmul(I, J) == K and qmul(J, I) == tuple(-z for z in K), "word order")
    require(action(K, I) == action(qmul(J, I), I) and action(K, I) != I, "sign loss")
    p, m, matrix = Q(0), (0, 0, 0, 0), [1, 0, 0, 1]
    history = []
    for t, unit in enumerate((I, J, K, I), 1):
        rho, q, r = HALF, Q(t, 3), Q(2, t)
        f = rho*rho
        v = f*p+q
        trust, retain = Q(v, v+r), Q(r, v+r)
        p = v*retain
        leaf = [r*f, r*q, f, q+r]
        matrix = multiply(leaf, matrix, (2, 2, 2))
        require(matrix[3] > 0 and Q(matrix[1], matrix[3]) == p, "projective scan")
        a = tuple(rho*retain*x for x in unit)
        offset = tuple(trust*x for x in I)
        history.append((a, offset))
        m = signed_sum(1, qmul(a, m), 1, offset)
        require(energy(a) < 1, "retention")
    def compose(later, earlier):
        a, b = later
        c, d = earlier
        return qmul(a, c), signed_sum(1, qmul(a, d), 1, b)
    block = compose(compose(history[3], history[2]), compose(history[1], history[0]))
    require(block[1] == m, "affine scan")
    print("posterior", p, "signed mean", *m)
    return m


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def loss(y):
    return (y-1)**2


def grow(x, z):
    w = tuple(Q((-1)**i, i+1) for i in range(len(x)))
    old = dot(w, x)
    new = dot(w+(0,)*len(z), tuple(x)+tuple(z))
    require(old == new and loss(new)-loss(old) == 0, "shock")
    require(dot(tuple(x)+(0,)*len(z), w+(0,)*len(z)) == dot(x, w), "tangent metric")
    return new


def growth_checks():
    for x in product((-HALF, 0, 1), repeat=3):
        for z in product((-1, HALF), repeat=2):
            grow(x, z)
    for j in range(3):
        w = [0]*3
        w[j] = 1
        rejects("readout", lambda: require(dot(w, (1, 2, 3)) == 0, "leak"))
    # An isolated active readout on loss (w*z-1)^2/2 wakes at w=0.
    def train(steps):
        w = Q(0)
        for v in steps:
            w -= v*(w-1)
        return 1-w
    require(train([Q(1, 8)]*3) == Q(343, 512) and train([HALF]*3) == Q(1, 8), "reset")
    require(train([3]*3) == -8 and dot((1, -1), (1, 1)) == 0, "bad reset")
    # First loss derivative of a live unit feature at w=0 and a dead one.
    require(dot((-1,), (1,)) == -1 and dot((-1,), (0,)) == 0, "wake up")
    # Keep old adaptive stopping prefix. A pooled gate would fire too early.
    def settle(rule):
        return next(k for k in range(10) if rule(HALF**k) <= Q(1, 8))
    require(settle(lambda x: x) == settle(lambda x: 2*(x*HALF)) == 3 and
            settle(lambda x: x*HALF) == 2, "settling gate")
    print("birth tests", 216, "task loss jump", 0, "tail/reset residuals", train([Q(1, 8)]*3),
          train([HALF]*3))


# The six independent directed edges use a fixed canonical order.
PAIRS = tuple((i, j) for i in range(3) for j in range(3) if i != j)


def parse(wire):
    require(type(wire) is bytes and len(wire) == 6 and wire[:2] == b"RG", "frame")
    epoch, mask, s, t = wire[2:]
    require(mask < 64 and s < 3 and t < 3, "fields")
    return epoch, {e for i, e in enumerate(PAIRS) if (mask >> i) & 1}, s, t


def solve(edges, s, t):
    seen = {s}
    queue_ = deque([(s, ())])
    while queue_:
        v, path = queue_.popleft()
        if v == t:
            return True, path
        for j in range(3):
            if (v, j) in edges and j not in seen:
                seen.add(j)
                queue_.append((j, path+(j,)))
    return False, frozenset(seen)


def guarded(wire, claim, interval, evidence):
    epoch, edges, s, t = parse(wire)
    lo, hi = interval
    require(epoch == claim and 0 < lo <= hi, "abstention")
    yes, witness = evidence
    require(type(yes) is bool, "answer type")
    if yes:
        require(type(witness) is tuple, "path type")
        u = s
        for v in witness:
            require((u, v) in edges, "path edge")
            u = v
        require(u == t, "endpoint")
    else:
        require(type(witness) is frozenset and s in witness and t not in witness, "cut boundary")
        require(all(v in witness for u, v in edges if u in witness), "open cut")
    return yes


def closure(mask, s, t):
    # Independent oracle from bits, without parsing or calling the solver.
    r = [[i == j for j in range(3)] for i in range(3)]
    for i in range(3):
        for j in range(3):
            if i != j:
                r[i][j] = bool(mask & (1 << (2*i+j-int(j > i))))
    for k, i, j in product(range(3), repeat=3):
        r[i][j] |= r[i][k] and r[k][j]
    return r[s][t]


def graph_checks():
    wrong = errors = trials = 0
    for mask, s, t in product(range(64), range(3), range(3)):
        wire = b"RG"+bytes((7, mask, s, t))
        epoch, graph, u, v = parse(wire)
        expected = closure(mask, s, t)
        evidence = solve(graph, u, v)
        got = guarded(wire, 7, (HALF, 1), evidence)
        wrong += int(got != expected)
        guess = s == t or (s, t) in graph
        errors += sum((guess if coin < 3 else not guess) != expected for coin in range(4))
        trials += 1
        for claimed, box in ((epoch-1, (1, 1)), (epoch, (0, 2)), (epoch, (2, 1))):
            rejects("guard", lambda: guarded(wire, claimed, box, evidence))
        bogus = (False, frozenset({s})) if expected else (True, (t,))
        rejects("evidence", lambda: guarded(wire, epoch, (1, 1), bogus))
        rejects("framing", lambda: parse(wire+b"!"))
    for malformed in (b"", b"XX"+bytes(4), b"RG"+bytes([7, 64, 0, 1]), b"RG"+bytes([7, 1, 0, 3])):
        rejects("framing", lambda: parse(malformed))
    require(wrong == 0 and trials == 576 and errors == 672, "risk accounting")
    print("graph errors", wrong, "of", trials, "baseline errors", errors, "of", 4*trials,
          "risk", Q(errors, 4*trials))


def fetch(bank, key, epoch):
    found = [value for tag, address, value in bank if tag == epoch and address == key]
    require(len(found) == 1, "ambiguous or stale cartridge")
    return found[0]


def affine_box(form):
    radius = sum(abs(x) for x in form[1:])
    return form[0]-radius, form[0]+radius


def score_interval(first, second, coupled):
    # A common uncertain amplitude in [-1,1] enters with opposite coefficients.
    # The conservative interpreter forgets correlation.
    u = (first, 2, 0)
    v = (second, -2, 0) if coupled else (second, 0, -2)
    combined = signed_sum(HALF, u, HALF, v)
    box = affine_box(combined)
    for a, b in product((-1, 0, 1), repeat=2):
        value = dot(combined, (1, a, b))
        require(box[0] <= value <= box[1], "abstract enclosure")
    return box


def pipeline(flags, packet, circuits, state, order):
    """One joined request. A positive certificate permits an early terminal answer."""
    data = transport(packet) if "E" in flags else packet
    left, right = data[:9], data[9:]
    # First two samples have equal calibration and zero prehistory.
    lo, hi = score_interval(left[0], right[0], "A" in flags)
    if "A" in flags:
        x = mean(pull(left), pull(right))
        require(lo == x[0] == hi, "guarded recovery")
    if order == 0:
        lo, hi = lo+2, hi+2
    mask = 9 if order == 0 else 1
    wire = b"RG"+bytes((7, mask, 0, 2))
    if order < 2 and "B" in flags and lo > 0:
        epoch, graph, u, v = parse(wire)
        return guarded(wire, epoch, (lo, hi), solve(graph, u, v)), True
    if "A" not in flags:
        # Generic lower triangular solve on the slow path.
        recovered = []
        for i, y in enumerate(mean(left, right)):
            recovered.append(y-sum(HALF**(i-j)*z for j, z in enumerate(recovered)))
        x = tuple(recovered)
    w = [(7*i+order)%11-5 for i in range(15)]
    direct = multiply(x, w, (3, 3, 5))
    if "C" in flags:
        intermediate = circuit_mm(circuits["cse_3x3x5"], x, w)
        require(intermediate == direct, "first block")
    else:
        intermediate = direct
    address = qmul(I, J) if order % 2 == 0 else qmul(J, I)
    kernel = tuple((5*i+order)%7-3 for i in range(16))
    bank = ((6, address, (0,)*16), (7, K, kernel), (7, qmul(J, I), tuple(-z for z in kernel)))
    if "D" in flags:
        weight = fetch(bank, address, 7)
    else:
        weight = tuple((1 if order % 2 == 0 else -1)*z for z in kernel)
    values = intermediate+[state[0]]
    if "C" in flags:
        result = circuit_mm(circuits["cse_4x4x4"], values, weight)
        require(circuit_mm(circuits["folded"], values, weight) == result, "rational replay")
    else:
        result = multiply(values, weight, (4, 4, 4))
    if "D" in flags:
        value = grow(result, state)
    else:
        w_full = tuple(Q((-1)**i, i+1) for i in range(16))+(0,)*4
        value = dot(w_full, tuple(result)+state)
    return (closure(mask, 0, 2) if order < 2 else value), False


def subgroups(s):
    for size in range(len(s)+1):
        for t in combinations(s, size):
            yield "".join(t)


def stream_time(fetches, writes):
    """Two alternating slots, released only on write completion."""
    last, finish = 0, [0, 0]
    for f, w in zip(fetches, writes, strict=True):
        last = max(last, finish[-2])+f
        finish.append(max(finish[-1], last)+w)
    return finish[-1]


def pair_traps():
    # Each adversarial predicate is true exactly when the illustrated shortcut fails.
    traps = {}
    traps["AB"] = pull((1, 0))[1] < 0 < pull((-1, 0))[1]
    traps["AC"] = energy(pull((1, -1))) > energy((1, -1))
    traps["AD"] = HALF**2*HALF <= Q(1, 8) < HALF**2
    traps["AE"] = pull((2, 4))[1] != 4-HALF*0
    traps["BC"] = action(K, I) == action(qmul(J, I), I) and K != qmul(J, I)
    traps["BD"] = closure(1, 0, 2) != closure(9, 0, 2)
    traps["BE"] = queue((1, 1))[0] != queue((2, 0))[0] and all(
        z[0] for arrivals in ((1, 1), (2, 0)) for z in queue(arrivals)[0])
    traps["CD"] = (3+0)*HALF != 3
    traps["CE"] = qmul(I, J) != qmul(J, I)
    traps["DE"] = (1, 0) != (1, 1) and dot((1, 1), (2, 3)) != dot((1, 0), (2, 3))
    require(set(traps) == {s for s in subgroups("ABCDE") if len(s) == 2}, "pair inventory")
    for pair, fails in traps.items():
        rejects("unguarded_pair", lambda: require(not fails, pair))
    rejects("cartridge", lambda: fetch(((5, K, 1),), K, 6))
    rejects("cartridge", lambda: fetch(((6, K, 1), (6, K, 2)), K, 6))
    require(stream_time([1, 1, 1], [3, 1, 1]) == 6, "two slots")
    require(stream_time([1, 1, 4], [3, 1, 1]) == 9, "slot hazard")


# Count vector per bundle of four independent requests.
# M and A are scalar products and adds, S counts special operations,
# I counts comparisons and bookkeeping, B counts streamed bytes.
def core(c, d, ordinary=False, wide=False):
    l, n, v, b = 2, 256, 64, 4
    h, f = d//16, 2*d
    if not c:
        p = 4*d*d+2*d*f
        m = b*(l*(p+2*n*d)+d*v)
        add = m-b*(l*(6*d+f+h*n)+v)
        m += b*l*2*h*n
        add += b*l*(2*d+h*(2*n-1))
        special = b*l*h*(n+1)
        control = b*l*(h*(n-1)+f)
        size = 2*(l*p+d*v)+b*4*l*d*n
    else:
        heads = b*l*(d//4)
        m = b*l*2*d*d+29*heads
        add = b*l*(2*d*(d-1)+2*d)+18*heads
        special, control = heads, b*l*f
        size = 4*l*d*d + 40*heads + 32*l*(d//4)
        for out, inner in [(f, d), (d, f)]*l+[(v, d)]:
            tiles = (out//4)*(inner//4)
            m += (64 if ordinary else 49)*tiles
            add += (48 if ordinary else 155)*tiles + b*out*(inner//4-1)
            size += 2*out*inner if wide else (out*inner)//2
    return m, add, special, control, size


def costs(flags, routes, ordinary=False, wide=False, shrink=True, overlap=False):
    totals = [0]*5
    time = 0
    for exit_now in routes:
        counts = [0, 0, 0, 0, 0] if exit_now else list(core("C" in flags, 32 if shrink and "D" in flags else 64, ordinary, wide))
        # Synthetic, disclosed engineering budgets. No measured device rates.
        if "A" in flags:
            counts[0] += 64
            counts[1] += 64
            counts[4] += 128
        if "B" in flags:
            counts[3] += 128 + 2048*int(exit_now)
            counts[4] += 64 + 1024*int(exit_now)
        if "D" in flags and not exit_now:
            counts[3] += 256
            counts[4] += 2048
        if "E" in flags:
            counts[3] += 64
            counts[4] += 32
        m, a, s, i, size = counts
        f = Q(size, 16)
        w = Q(8*m+a+12*s+i, 256)
        if "E" in flags or overlap:
            duration = stream_time([f]*4, [w]*4)
            require(duration == f+w+3*max(f, w), "finite pipeline")
        else:
            duration = 4*(f+w)
        time += duration
        totals = [x+4*y for x, y in zip(totals, counts)]
    m, a, s, i, size = totals
    return tuple(totals)+(8*m+a+12*s+i+4*size, time)


def stress_margin(flags):
    # A synthetic sum of signed biases. Each active error is exactly -1.
    bias = {
        "A": pull((2, 1), 1)[1] - pull((2, 1))[1],
        "B": 0-1,                  # one false negative indicator
        "C": 2*(0-HALF),           # tie to zero followed by gain two
        "D": dot((1, -1), (0, 1)), # stale minus current
        "E": (2-1)-2,               # one missing increment
    }
    margin = len(flags)-HALF
    for t in subgroups(flags):
        scored = margin+sum(bias[f] for f in t)
        require((scored > 0) == (t != flags), "joint score")
        if t == flags:
            rejects("joint_margin", lambda: require(scored > 0, "wrong sign"))


def factorial(circuits, packet, state):
    all_sets = list(subgroups("ABCDE"))
    reference = [pipeline("", packet, circuits, state, i)[0] for i in range(4)]
    require(reference[:2] == [True, False] and reference[2] != reference[3], "trace")
    print("request results", *reference)
    result, interactions = {}, {}
    print("switches exits M A S I bytes energy ticks speed interaction")
    for flags in all_sets:
        out, routes = zip(*(pipeline(flags, packet, circuits, state, i) for i in range(4)))
        require(all(type(x) is type(y) and x == y for x, y in zip(out, reference)), "service parity")
        require(routes == ("B" in flags, "A" in flags and "B" in flags, False, False), "dispatch")
        if len(flags) >= 2:
            # A shared link can fail for the first time at any order.
            stress_margin(flags)
            demand = Q(2, 2*len(flags)-1)
            require(all(len(t)*demand < 1 for t in subgroups(flags) if t != flags), "proper subset")
            rejects("joint_overload", lambda: require(len(flags)*demand <= 1, "missed deadline"))
        result[flags] = costs(flags, routes)
        t = result[flags][-1]
        lower = prod(interactions[s] for s in subgroups(flags) if s != flags)
        interactions[flags] = Q(t, lower)
        ratio = prod(result[s][-1]**((-1)**(len(flags)-len(s))) for s in subgroups(flags))
        require(interactions[flags] == ratio, "interaction inversion")
        print(flags or "-", sum(routes), *result[flags], Q(result[""][-1], t), ratio)
    require(len(result) == 32 and REJECTED["joint_overload"] == 26, "coverage")
    baseline, full = result[""], result["ABCDE"]
    print("baseline / full M, A, special, control, bytes, energy, time",
          *(Q(x, y) for x, y in zip(baseline, full)))
    print("scalar arithmetic ratio", Q(sum(baseline[:2]), sum(full[:2])))
    matched = costs("", [False]*4, overlap=True)
    print("dense with free overlap", matched[-1], "ratio", Q(matched[-1], full[-1]))
    for label, options in (("ordinary", {"ordinary": True}), ("wide", {"wide": True}),
                           ("no shrink", {"shrink": False})):
        alt = costs("ABCDE", routes, **options)
        print(label, *alt, "overlap ratio", Q(matched[-1], alt[-1]))
    no_exit = costs("ABCDE", [False]*4, shrink=False, ordinary=True, wide=True)
    print("no exit, no shrink, ordinary wide", *no_exit, "overlap ratio", Q(matched[-1], no_exit[-1]))
    require(full == (397824, 1008640, 512, 25600, 159232, 4859904, 19386), "full cost regression")
    require(baseline == (8912896, 8728064, 131584, 146944, 10616832, 124224512, 982916), "reference cost")


def main():
    for node in ast.walk(ast.parse(Path(__file__).read_text(encoding="utf-8"))):
        require(not isinstance(node, ast.Assert), "optimization-sensitive test")
        require(not isinstance(node, ast.Div), "implicit division")
        if isinstance(node, ast.Constant):
            require(type(node.value) in (type(None), int, bool, str, bytes), "inexact literal")
    circuits = check_circuits()
    block_checks(circuits)
    packet = observe()
    timing()
    state = posterior()
    growth_checks()
    graph_checks()
    pair_traps()
    factorial(circuits, packet, state)
    print("equivalent substitutions", dict(sorted(EQUIVALENT.items())))
    print("rejected", dict(sorted(REJECTED.items())))
    require(sum(REJECTED.values()) == 362963, "mutation coverage")
    print("PASS", sum(REJECTED.values()), "rejections including", REJECTED["identity_only"], "identity only")


if __name__ == "__main__":
    main()
