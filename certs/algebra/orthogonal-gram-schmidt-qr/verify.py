"""Check exact certificates by identities, independently of both generators."""

import json
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from itertools import permutations
from math import isqrt, lcm, prod
from pathlib import Path

DATA = Path(__file__).resolve().parent / "data"


class Rejected(ValueError):
    """A certificate failed an explicit obligation."""


def require(ok, obligation):
    if not ok:
        raise Rejected(obligation)


def fields(obj, names):
    require(type(obj) is dict and set(obj) == set(names.split()), "field set")


def integer(x):
    require(type(x) is int, "integer field")
    return x


def rational(x):
    require(type(x) is str, "rational field")
    try:
        q = Fraction(x)
    except (ZeroDivisionError, ValueError) as exc:
        raise Rejected("invalid rational") from exc
    require(str(q) == x, "noncanonical rational")
    return q


def vector(raw, n, parse=rational):
    require(type(raw) is list and len(raw) == n, "vector size")
    return [parse(x) for x in raw]


def matrix(raw, m, n, parse=rational):
    return vector(raw, m, lambda row: vector(row, n, parse))


def transpose(a):
    return [list(row) for row in zip(*a, strict=True)]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def squared(x):
    return dot(x, x)


def difference(x, y):
    return [a-b for a, b in zip(x, y, strict=True)]


def apply(a, x):
    return [dot(row, x) for row in a]


def matmul(a, b):
    return transpose([apply(a, col) for col in transpose(b)])


def gram(a):
    return matmul(transpose(a), a)


def diagonal(d):
    return [[v if i == j else 0 for j in range(len(d))] for i, v in enumerate(d)]


def identity(m):
    return diagonal([1]*m)


def det(a):
    """Leibniz expansion after clearing each row. Orders are at most six."""
    scale = [lcm(*(x.denominator for x in row)) for row in a]
    z = [[int(s*x) for x in row] for s, row in zip(scale, a)]
    total = 0
    for p in permutations(range(len(z))):
        parity = sum(i > j for k, i in enumerate(p) for j in p[k+1:]) % 2
        total += (-1 if parity else 1)*prod(row[j] for row, j in zip(z, p))
    return Fraction(total, prod(scale))


def lauchli(e):
    return [[1]*3, *diagonal([e]*3)]


def check_polynomial():
    # Each determinant term has degree <= 6. Seven distinct roots of the
    # difference certify the polynomial, including its singular value at zero.
    for t in range(-3, 4):
        require(det(gram(lauchli(t))) == t**4*(3+t*t), "Läuchli polynomial")


def check_cleared(c, a, q, r, d):
    m, n = len(a), len(d)
    s = integer(c["scale"])
    rows = [*a, *q, *r, d]
    require(s == lcm(*(x.denominator for row in rows for x in row)), "least scale")
    b = matrix(c["a_int"], m, n, integer)
    u = matrix(c["q_int"], m, n, integer)
    v = matrix(c["r_int"], n, n, integer)
    w = vector(c["d_int"], n, integer)
    require([*b, *u, *v, w] == [[s*x for x in row] for row in rows], "clearing")
    require(matmul(u, v) == [[s*x for x in row] for row in b], "integer QR")
    require(gram(u) == diagonal([s*x for x in w]), "integer Gram")


def check_ls(c, a):
    m, n = len(a), len(a[0])
    b = vector(c["b"], m)
    sol = vector(c["xstar"], n)
    trial = vector(c["x"], n)
    res = difference(b, apply(a, sol))
    require(res == vector(c["residual"], m), "least-squares residual")
    # Vanishing of every linear coefficient proves the identity for ALL trials.
    require(apply(transpose(a), res) == [0]*n, "normal equations")
    error = squared(difference(apply(a, trial), b))
    require(error == rational(c["error2"]), "trial error")
    gap = squared(apply(a, difference(trial, sol)))
    require(error == squared(res) + gap, "Pythagorean identity")
    require((gap == 0) == (sol == trial), "unique minimiser")


def check_gs(c, a):
    names = ("kind a cgs mgs d scale a_int q_int r_int d_int det bound "
             "b xstar x residual error2")
    special = c["kind"] == "lauchli"
    fields(c, names + (" eps" if special else ""))
    m, n = len(a), len(a[0])
    d = vector(c["d"], n)
    require(all(x > 0 for x in d), "positive squared lengths")
    factors = []
    for method in ("cgs", "mgs"):
        part = c[method]
        fields(part, "q r")
        q, r = matrix(part["q"], m, n), matrix(part["r"], n, n)
        require(all(r[i][i] == 1 and not any(r[i][:i]) for i in range(n)),
                "unit upper triangle")
        require(matmul(q, r) == a and gram(q) == diagonal(d), "thin QR and D")
        # Check each coefficient equation in its own basis. CGS projects
        # the input column, MGS projects the current residual.
        cols = transpose(q)
        for j, col in enumerate(transpose(a)):
            remainder = col
            for i in range(j):
                source = col if method == "cgs" else remainder
                require(dot(cols[i], source) == r[i][j]*d[i], "projection")
                remainder = difference(remainder, [r[i][j]*x for x in cols[i]])
            require(remainder == cols[j], "column residual")
        factors.append((q, r))
    require(factors[0] == factors[1], "CGS = MGS")
    check_cleared(c, a, *factors[0], d)
    g = gram(a)
    volume = det(g)
    bound = prod(g[i][i] for i in range(n))
    require(volume == rational(c["det"]) == prod(d), "Gram determinant")
    require(bound == rational(c["bound"]) and volume <= bound, "Hadamard bound")
    orthogonal = all(not any(row[:i]) for i, row in enumerate(g))
    require((volume == bound) == orthogonal, "Hadamard equality")
    if special:
        e = rational(c["eps"])
        require(e != 0 and a == lauchli(e), "Läuchli input")
        require(volume == e**4*(3+e**2) > 0, "Läuchli rank")
    check_ls(c, a)


def check_reflection(v, h):
    n = len(v)
    unit = identity(n)
    d = squared(v)
    require(d > 0, "nonzero normal")
    require(all(d*(unit[i][j]-h[i][j]) == 2*v[i]*v[j]
                for i in range(n) for j in range(n)), "reflector formula")
    require(matmul(h, h) == unit and gram(h) == unit, "involution and isometry")
    require(det(h) == -1 and apply(h, v) == [-x for x in v], "orientation")


def check_plane(step, i, j, n, a):
    require(type(step) is list and len(step) == 4, "rotation tuple")
    require((integer(step[0]), integer(step[1])) == (i, j), "rotation order")
    c, s = map(rational, step[2:])
    require(c*c+s*s == 1 and s != 0, "rational unit circle")
    g = identity(n)
    g[i][i], g[i][j], g[j][i], g[j][j] = c, s, -s, c
    require(gram(g) == identity(n) and det(g) == 1, "proper rotation")
    b = matmul(g, a)
    require(b[j][i] == 0 and b[i][i] > 0, "Givens elimination")
    return g, b


def check_qr(c, a):
    fields(c, "kind a q r steps")
    m, n = len(a), len(a[0])
    q, r = matrix(c["q"], m, m), matrix(c["r"], m, n)
    require(matmul(q, r) == a and gram(q) == identity(m), "full QR")
    require(all(not any(row[:i]) for i, row in enumerate(r)), "trapezoidal R")
    require(all(r[i][i] for i in range(n)), "full rank")
    for col in transpose(a):
        t = squared(col)
        require(isqrt(t.numerator)**2 == t.numerator and
                isqrt(t.denominator)**2 == t.denominator, "rational input norm")
    work, left = a, identity(m)
    steps = c["steps"]
    require(type(steps) is list, "QR steps")
    if c["kind"] == "householder":
        require(len(steps) == n, "reflector count")
        for i, raw in enumerate(steps):
            v = vector(raw, m)
            d = squared(v)
            require(d > 0 and not any(v[:i]), "active reflector")
            h = [[z-2*x*y/d for z, y in zip(row, v)] for x, row in zip(v, identity(m))]
            check_reflection(v, h)
            col = transpose(work)[i]
            after = apply(h, col)
            require(not any(after[i+1:]) and (after[i] < 0) == (col[i] >= 0),
                    "Householder sign and elimination")
            require(v[i:] == difference(col[i:], after[i:]), "normal from trailing column")
            work, left = matmul(h, work), matmul(h, left)
        require(det(q) == (-1)**n, "Householder determinant")
    else:
        pairs = [(i, j) for i in range(n) for j in range(m-1, i, -1)]
        require(len(steps) == len(pairs), "rotation count")
        for step, (i, j) in zip(steps, pairs):
            g, work = check_plane(step, i, j, m, work)
            left = matmul(g, left)
        require(det(q) == 1, "rotation product determinant")
    require(work == r and left == transpose(q), "ordered QR product")


def check_exact(c):
    require(c["kind"] in ("gs", "lauchli", "reflection", "householder", "givens"),
            "unknown certificate")
    if c["kind"] == "reflection":
        fields(c, "kind h v x y")
        n = len(c["v"])
        require(1 <= n <= 6, "dimension")
        v, x, y = (vector(c[k], n) for k in ("v", "x", "y"))
        h = matrix(c["h"], n, n)
        check_reflection(v, h)
        require(apply(h, x) == y and squared(y) == squared(x), "reflected norm")
        return
    m, n = len(c["a"]), len(c["a"][0])
    require(1 <= n <= min(m, 5) and m <= 6, "dimensions")
    a = matrix(c["a"], m, n)
    if c["kind"] in ("gs", "lauchli"):
        check_gs(c, a)
    else:
        check_qr(c, a)


def check_kernel(c):
    fields(c, "v x q y gram projection")
    v = vector(c["v"], 8, integer)
    x = vector(c["x"], 8, integer)
    cols = matrix(c["q"], 3, 8, integer)
    require(any(v) and all(abs(z) <= 127 for z in v), "normal domain")
    require(all(abs(z) <= 8192 for z in x), "input domain")
    require(all(abs(z) <= 2**24 for col in cols for z in col), "basis domain")
    y = vector(c["y"], 8, integer)
    d = squared(v)
    require(difference([d*z for z in x], y) == [2*dot(v, x)*z for z in v],
            "scaled reflector")
    require(squared(y) == d*d*squared(x) < 2**63, "scaled norm")
    require(matrix(c["gram"], 3, 3, integer) == gram(transpose(cols)), "batched Gram")
    require(vector(c["projection"], 3, integer) == apply(cols, x), "batched projection")


def reject(check, bad, label):
    try:
        check(bad)
    except Rejected:
        return 1
    raise RuntimeError(f"undetected corruption in {label}")


def tamper(check, c, path):
    bad = deepcopy(c)
    obj = bad
    *prefix, key = path
    for k in prefix:
        obj = obj[k]
    while type(obj[key]) is list:
        obj, key = obj[key], 0
    old = obj[key]
    obj[key] = old ^ 1 if type(old) is int else str(Fraction(old)+1)
    return reject(check, bad, path)


def exercise_fields(c):
    """Change one coefficient per field, including both independent factors."""
    kind = c["kind"]
    count = 0
    for key in c:
        if key == "kind":
            count += reject(check_exact, {**c, key: "unknown"}, key)
        elif key in ("cgs", "mgs"):
            for factor in ("q", "r"):
                count += tamper(check_exact, c, (key, factor))
        elif key == "steps" and kind == "givens":
            for slot in range(4):
                count += tamper(check_exact, c, (key, 0, slot))
        else:
            count += tamper(check_exact, c, (key,))
    if kind in ("householder", "givens"):
        # QR still multiplies out and Q remains orthogonal after two sign
        # flips. The ordered transformation record must rule this out.
        bad = deepcopy(c)
        for i in (0, 1):
            for row in bad["q"]:
                row[i] = str(-Fraction(row[i]))
            bad["r"][i] = [str(-Fraction(x)) for x in bad["r"][i]]
        count += reject(check_exact, bad, "unrecorded sign change")
        count += reject(check_exact, {**c, "steps": c["steps"][:-1]}, "truncation")
    elif kind == "reflection":
        count += reject(check_exact, {**c, "v": ["0"]*len(c["v"])}, "null normal")
    else:
        count += reject(check_exact, {**c, "scale": True}, "boolean scale")
        count += reject(check_exact, {**c, "det": "0/1"}, "noncanonical rational")
        bad = deepcopy(c)
        bad["d"][0] = "0"
        count += reject(check_exact, bad, "zero length")
    return count


def cross_check(h, g):
    """Unique thin QR up to a diagonal sign, even for a tall matrix."""
    require(g["a"] == h["a"], "paired inputs")
    for i in range(len(g["a"][0])):
        sign = rational(h["r"][i][i])/rational(g["r"][i][i])
        require(abs(sign) == 1, "paired diagonal")
        for x, y in zip(h["r"][i], g["r"][i]):
            require(rational(x) == sign*rational(y), "paired R")
        for x, y in zip(h["q"], g["q"]):
            require(rational(x[i]) == sign*rational(y[i]), "paired thin Q")


def records(name):
    with (DATA / name).open(encoding="ascii") as source:
        for number, line in enumerate(source, 1):
            try:
                c = json.loads(line)
                canonical = json.dumps(c, sort_keys=name == "exact.jsonl", separators=(",", ":"))
                require(canonical + "\n" == line, f"noncanonical {name} line {number}")
                yield c
            except json.JSONDecodeError as err:
                raise Rejected(f"{name} line {number}") from err


def main():
    check_polynomial()
    counts, steps = Counter(), Counter()
    paired = {"householder": [], "givens": []}
    eps = set()
    equal = optimal = mutations = 0
    cases = list(records("exact.jsonl"))
    require(len(set(map(str, cases))) == len(cases), "duplicate certificate")
    for c in cases:
        check_exact(c)
        kind = c["kind"]
        if counts[kind] == 0:
            mutations += exercise_fields(c)
        counts[kind] += 1
        if kind in paired:
            paired[kind].append(c)
            steps[kind] += len(c["steps"])
            fault = ("r", 0, 0)
        elif kind == "reflection":
            fault = ("y",)
        else:
            equal += c["bound"] == c["det"]
            optimal += c["x"] == c["xstar"]
            if kind == "lauchli":
                eps.add(rational(c["eps"]))
            fault = ("residual",)
        mutations += tamper(check_exact, c, fault)
    require(counts == {"gs": 64, "lauchli": 8, "reflection": 32,
                       "householder": 24, "givens": 24}, "case coverage")
    require({Fraction(1, 2**k) for k in (13, 27)} <= eps, "missing collapse input")
    require(equal == 12 and optimal == 10, "equality cases")
    for h, g in zip(paired["householder"], paired["givens"], strict=True):
        cross_check(h, g)
    print(f"exact PASS records={len(cases)} GS=LS={counts['gs']+counts['lauchli']} "
          f"Hadamard_equal={equal} reflections={counts['reflection']} "
          f"QR_pairs={counts['givens']} steps={dict(steps)} residual=0")
    total = 0
    for i, c in enumerate(records("kernels.jsonl")):
        check_kernel(c)
        if i == 5:
            for key in c:
                mutations += tamper(check_kernel, c, (key,))
        if i % 4 == 0:
            require(all(row[j] == 0 for k, row in enumerate(c["gram"])
                        for j in range(3) if j != k), "orthogonal subfamily")
        fault = (("y", i % 8), ("gram", i % 3, (i//3) % 3), ("projection", i % 3))
        mutations += tamper(check_kernel, c, fault[(i//9) % 3])
        total += 1
    require(total == 4099, "native case coverage")
    print(f"integer PASS kernel_rows={total} exact_and_integer_mutations_rejected={mutations}")


if __name__ == "__main__":
    main()
