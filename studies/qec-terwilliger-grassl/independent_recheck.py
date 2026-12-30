"""Standalone second calculation. Uses reverse Fourier counting and scalar recurrences."""

import sys

if __name__ == "__main__" and not sys.flags.isolated:
    print("REJECT isolated interpreter required: python3 -I independent_recheck.py")
    sys.exit(1)

import json
from itertools import product
from collections import Counter
from functools import cache, lru_cache
from hashlib import sha256
from fractions import Fraction
from pathlib import Path
from math import comb, factorial, isqrt

HERE = Path(__file__).resolve().parent
PIN = "5b3139324e790628b3536dd2cea699c13dea75a7af873dbc1e4386f807661b79"


def need(test, reason):
    if not test:
        raise ValueError(reason)


def whole(items, reason):
    need(all(type(v) is int for v in items), reason)


def claim_text(c):
    # Rebuild identifier and statement from the parameters alone.
    n, M, d, scope, kind, mode = (c[f] for f in ("n", "K", "d", "scope", "kind", "mode"))
    whole([n, M, d], "parameter type")
    need(1 <= n <= 25 and 3 <= d <= n and 1 <= M <= 1 << n, "parameter range")
    add = scope != "general_quantum"
    k = M.bit_length() - 1
    need(not add or M == 1 << k, "additive dimension")
    code = ("[[%d,%d,%d]]" % (n, k, d)) if add else ("((%d,%d,%d))" % (n, M, d))
    if kind in ("ame2", "ame3", "ame4"):
        text = "exclude AME(%d,%s)" % (n, kind[3:])
    elif kind == "witness":
        text = "%s exists at exact distance %d" % (code, d)
    elif kind == "point":
        need(M > 1, "point dimension")
        text = "%s satisfies the two-point relaxation only" % code
    elif M == 1:
        need(not add, "rank-one additive exclusion")
        text = "no pure state on %d qubits uniform through %d sites" % (n, d - 1)
    elif add:
        text = "exclude %s %s at distance at least %d" % (mode, code, d)
    else:
        text = "for %d qubits at distance at least %d, dimension <= %d" % (n, d, M - 1)
    tag = {"general_quantum": "q", "pure_stabilizer": "p", "stabilizer": "s"}[scope]
    return "%s%02d_%d_%d_%s_%s" % (tag, n, M, d, kind, mode), text


def encode(a):
    return (json.dumps(a, separators=(",", ":"), sort_keys=True) + "\n").encode("ascii")


def parse(data):
    def reject(s):
        raise ValueError("illegal scalar")

    try:
        need(len(data) <= 8000000, "length")
        tree = json.loads(
            data.decode("ascii"), parse_constant=reject, parse_float=reject
        )
        levels = [tree]
        for _ in range(32):
            lower = []
            for el in levels:
                if isinstance(el, dict):
                    lower.extend(el.values())
                elif isinstance(el, list):
                    lower.extend(el)
                else:
                    need(type(el) in (int, str), "non-integer or null")
            levels = lower
            if not levels:
                break
        need(not levels, "nesting limit")
        need(data == encode(tree), "duplicate or noncanonical encoding")
        return tree
    except (RecursionError, OverflowError) as exc:
        raise ValueError("JSON exceeds decoder limits") from exc


@cache
def poly(n, i, q=4):
    # Logarithmic derivative of (1+(q-1)z)^(n-i) (1-z)^i
    seq = [1]
    for j in range(n):
        term = ((q - 1) * n - q * i - (q - 2) * j) * seq[-1]
        if j:
            term -= (q - 1) * (n - j + 1) * seq[-2]
        value, rem = divmod(term, j + 1)
        need(rem == 0, "Krawtchouk recurrence")
        seq.append(value)
    return tuple(seq)


def constraints(n, M, d, mode):
    rows = {}
    signed = set()
    for j in range(n + 1):
        D = "D%d" % j
        H = "H%d" % j
        rows[D] = [
            M * poly(n, u)[j] - ((1 << n) if j == u else 0) for u in range(n + 1)
        ]
        rows[H] = [poly(n, u)[j] * (1 - 2 * (u & 1)) for u in range(n + 1)]
        if j < d or M == 1:
            signed.add(D)
        if 1 <= j < d and (M == 1 or mode == "pure"):
            rows["P%d" % j] = [0] * j + [1] + [0] * (n - j)
            signed.add("P%d" % j)
    if mode == "impure":
        rows["I"] = [-1] + [1] * (d - 1) + [0] * (n - d + 1)
    return rows, signed


def css_rows(n, r, s, d):
    L = {}
    fixed = set()
    for j in range(n + 1):
        for u, m in enumerate([r, s]):
            name = "C%d.%d" % (u, j)
            form = [poly(n, 0, 2)[j]] + [0] * (2 * n)
            for site in range(1, n + 1):
                form[n * u + site] = poly(n, site, 2)[j]
            form[(1 - u) * n + j if j else 0] -= 1 << m
            L[name] = form
            if j < d:
                fixed.add(name)
    return L, fixed


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def contradiction(system, proof):
    forms, signed = system
    need(type(proof) == dict and proof and proof.keys() <= forms.keys(), "dual domain")
    for name, c in proof.items():
        need(
            type(c) == int and c != 0 and (name in signed or c > 0), "dual sign " + name
        )
    cols = zip(*(forms[label] for label in proof))
    need(dot(proof.values(), next(cols)) < 0, "nonnegative origin")
    need(all(dot(proof.values(), col) <= 0 for col in cols), "positive residual")


def allowed(system, x):
    rows, signed = system
    need(
        type(x) == list
        and len(x) == len(next(iter(rows.values())))
        and x[0] > 0
        and all(type(a) == int and a >= 0 for a in x),
        "point format",
    )
    for name, line in rows.items():
        f = dot(line, x)
        need(f >= 0 and (f == 0 or name not in signed), "point violates " + name)


def positive(B, m):
    # Symmetric reverse elimination, with exact division by previous Bareiss pivot.
    need(
        type(B) == list
        and len(B) == m
        and all(
            type(r) == list and len(r) == m and all(type(z) == int for z in r)
            for r in B
        ),
        "matrix layout",
    )
    need(B == [list(r) for r in zip(*B)], "non-symmetric block")
    D = [r[:] for r in B]
    prior = 1
    for k in reversed(range(m)):
        a = D[k][k]
        need(a >= 0, "negative Schur pivot")
        if not a:
            need(not any(D[k][:k]), "bad kernel")
            continue
        for i in range(k):
            for j in range(i + 1):
                z, rem = divmod(D[i][j] * a - D[k][i] * D[k][j], prior)
                need(rem == 0, "Bareiss remainder")
                D[i][j] = D[j][i] = z
        prior = a


@lru_cache(6)
def patterns(n):
    entries = []
    for h in range(0, n + 1, 2):
        for c in range(n - h + 1):
            for a in range(n - h - c + 1):
                for b in range(n - h - c - a + 1):
                    zero = n - a - b - c - h
                    total = factorial(n) * 3 ** (n - zero) * 2**h
                    for j in (a, b, c, h, zero):
                        total //= factorial(j)
                    entries.append((a, b, c, h, tuple(sorted((a, b, c))) + (h,), total))
    return entries


def coefficient(n, a, b, c, h, r, s):
    # Choose the contrast sites, then determinant factors using the two
    # singletons. Remaining nonzero double sites use equal/different eigenvalues.
    z = n - a - b - c - h
    f = n - r - 2 * s
    if r > c + h or f + s < z:
        return 0
    eig = poly(c + h, r, 3)[h]
    if not eig:
        return 0
    ways = 0
    for p in range(max(0, s + r - h - c), min(s, a, b, f - z + s) + 1):
        singles = f - z + s - p
        ways += (
            (-1) ** p
            * comb(s, p)
            * comb(f, singles)
            * comb(singles, a - p)
            * comb(singles - a + p, b - p)
        )
    return ways * eig * 3 ** (f - z + s)


def inspect_sdp(n, M, d, mode, add, split, data):
    need(data.keys() == {"linear", "psd", "margin"}, "SDP keys")
    linear = data["linear"]
    matrices = data["psd"]
    whole(linear.values(), "SDP multiplier type")
    whole(data["margin"], "SDP margin type")
    rows, free = constraints(n, M, d, mode)
    val = poly(n, 0)
    use = [not (0 < j < d and (M == 1 or mode == "pure")) for j in range(n + 1)]
    base = lambda j: (0, 0, j, 0)
    res = Counter()
    seen = set()
    for label in rows:
        if label not in linear:
            continue
        y = linear[label]
        seen.add(label)
        need(label in free or y >= 0, "negative multiplier")
        for j, c in enumerate(rows[label]):
            if use[j]:
                res[base(j)] += val[j] * c * y
    layers = {}
    for r in range(n + 1):
        for s in range((n - r) // 2 + 1):
            ix = {
                i: z for z, i in enumerate(i for i in range(r + s, n + 1 - s) if use[i])
            }
            if ix:
                name = "%d.%d" % (r, s)
                positive(matrices[name], len(ix))
                layers[name] = r, s, ix
    need(layers.keys() == matrices.keys(), "extra SDP layer")
    tests = [[] for j in val]
    for i in range(1, n + 1):
        if not use[i]:
            continue
        label = "R%d" % i
        if label in linear:
            res[base(i)] -= linear[label] * val[i] * (1 << n)
            seen.add(label)
        if not split:
            continue
        need(not add, "split scope")
        for t in range(min(n - i, d - 1) + 1):
            for x in range(min(i, d - t - 1) + 1):
                for y in range(0, min(i - x, d - t - x - 1) + 1, 2):
                    if x + y + t == 0:
                        continue
                    tag = "F%d.%d.%d.%d" % (i, x, y, t)
                    if tag in linear:
                        seen.add(tag)
                        q = (
                            val[i]
                            * comb(i, x)
                            * comb(i - x, y)
                            * 2**y
                            * poly(n - i, 0)[t]
                            * linear[tag]
                        )
                        tests[i].append((x, y, t, q))
                        if use[t + x + y] and use[t + i - x]:
                            res[tuple(sorted((i - x - y, t, x))) + (y,)] -= q * (1 << n)
    need(seen == set(linear), "unknown linear form")
    for a, b, c, h, o, mass in patterns(n):
        i, j = a + c + h, b + c + h
        if not (use[i] and use[j] and use[a + b + h]):
            continue
        delta = mass * linear.get("R%d" % i, 0)
        for x, y, t, q in tests[i]:
            if h <= i - y:
                delta += (
                    q
                    * poly(n - i, t)[b]
                    * poly(i - y, x, 2)[h]
                    * 2**h
                    * poly(i - h, y, 2)[c]
                )
        res[o] += delta * M
        if i <= j:
            for label, (r, s, ix) in layers.items():
                if r <= c + h and i in ix and j in ix:
                    coeff = coefficient(n, a, b, c, h, r, s)
                    res[o] += coeff * matrices[label][ix[i]][ix[j]] * (1 + (i < j))
    rest = Fraction(res.pop(base(0)))
    for (a, b, c, h), q in res.items():
        if q < 0 and (add or (a, b, h) == (0, 0, 0)):
            continue
        w = [val[a + b + h], val[a + c + h], val[b + c + h]]
        denom = M * isqrt(max(w[0] * w[1], w[1] * w[2], w[0] * w[2]))
        rest += min(Fraction(abs(q)), Fraction(abs(q) << n, denom))
    need(
        rest < 0 and [-rest.numerator, rest.denominator] == data["margin"],
        "dual residual",
    )
    return len(layers)


def span(words):
    values = [0]
    for word in words:
        values.extend([word ^ u for u in values])
    return values


def matrix_check(n, k, d, proof):
    need(
        proof.keys() == {"minS", "rows"} and len(proof["rows"]) == n - k,
        "witness schema",
    )
    vectors = []
    mask = (1 << n) - 1
    for line in proof["rows"]:
        left, right = line.split("|")
        need(
            len(left) == len(right) == n and set(left + right) <= set("01"),
            "binary checks",
        )
        p = int(left + right, 2)
        dual = (p >> n) | ((p & mask) << n)
        need(all((dual & u).bit_count() % 2 == 0 for u in vectors), "not isotropic")
        vectors.append(p)
    half = len(vectors) // 2
    small = span(vectors[half:])
    freq = [0] * (n + 1)
    for u in span(vectors[:half]):
        for w in small:
            code = u ^ w
            freq[((code | (code >> n)) & mask).bit_count()] += 1
    need(freq[0] == 1 and sum(freq) == 1 << (n - k), "rank defect")
    allowed(constraints(n, 1 << k, d, "all"), freq)
    m = next(i for i in range(1, n + 1) if freq[i])
    need(m == proof["minS"], "incorrect minimum S")
    if k:
        m = next(
            i
            for i in range(1, n + 1)
            if sum(t * poly(n, j)[i] for j, t in enumerate(freq)) > (freq[i] << (n - k))
        )
    need(m == d, "distance mismatch")


def conditioned(A):
    # Independent formulation for the three residual 16-qubit spectra.
    M = 2048
    params = []
    for outside in range(13):
        for diff in (0, 2, 4):
            for same in range(5 - diff):
                other = 4 - diff - same
                if other < same:
                    continue
                u = outside + diff + same
                w = outside + diff + other
                needed = Counter([u, w])
                if u:
                    needed[4] += 1
                if all(A[t] >= x for t, x in needed.items()):
                    params.append((outside, diff, same, other))
    rows = {}
    E = set()
    for j in range(1, 17):
        key = "W%d" % j
        rows[key] = [sum(1 for t in (c, a) if b + h + t == j) for b, h, c, a in params]
        rows[key][0] -= A[j]
        E.add(key)
    for t in range(13):
        for y in (0, 2, 4):
            for x in range((4 - y) // 2 + 1):
                tag = "%d.%d.%d" % (x, y, t)
                weight = x + y + t
                zero = dot([poly(16, r)[weight] * (-1) ** r for r in range(17)], A) == 0
                if weight > 4 and not zero:
                    continue
                sh, dual = [], []
                size = poly(12, 0)[t] * comb(4, x) * comb(4 - x, y) * 2**y
                for b, h, c, a in params:
                    u = 0
                    if h <= 4 - y:
                        rev = (
                            poly(12, t)[b]
                            * poly(4 - y, x, 2)[h]
                            * 2**h
                            * poly(4 - h, y, 2)[c]
                        )
                        orbit = poly(12, 0)[b] * comb(4, c) * comb(4 - c, h) * 2**h
                        u, rem = divmod(rev * size, orbit)
                        need(rem == 0, "split count")
                    sh.append(2 * u * (-1) ** (b + h + c))
                    dual.append(
                        2 * u - (M * [a, c].count(x) if b == t and h == y else 0)
                    )
                if weight < 5:
                    rows["N" + tag] = dual
                    E.add("N" + tag)
                rows["S" + tag] = sh
                if zero:
                    E.add("S" + tag)
    return rows, E


def integer_test(n, k, d, mode, b):
    need(
        b.keys()
        == {"limits", "inverse", "denominator", "refutations", "candidates", "bounds"},
        "integer fields",
    )
    caps = b["limits"]
    need(caps.keys() == b["bounds"].keys(), "bound coverage")
    whole(caps.values(), "cap type")
    forms, eq = constraints(n, 2**k, d, "all")
    M = 2 ** (n - k)
    matrix = [[1] + [0] * n] + [forms["D" + str(i)] for i in range(d)]
    scales = []
    for name in sorted(caps):
        upper = caps[name]
        i = int(name[1:])
        need(
            0 <= upper <= 16 and 0 <= i <= n and name in ("a%d" % i, "t%d" % i),
            "coordinate",
        )
        v = (
            [int(i == j) for j in range(n + 1)]
            if name[0] == "a"
            else forms["H" + str(i)]
        )
        scales.append(M if name[0] == "t" else 1)
        matrix.append(v)
        contradiction(
            (dict(forms, over=[v[0] - scales[-1] * (upper + 1)] + v[1:]), eq),
            b["bounds"][name],
        )
    mult = b["denominator"]
    inv = b["inverse"]
    whole([mult] + list(caps.values()), "integer box type")
    need(mult > 0 and len(matrix) == len(inv) == n + 1, "rank")
    columns = list(zip(*matrix))
    for i, r in enumerate(inv):
        need(
            len(r) == n + 1
            and [dot(r, c) for c in columns] == [0] * i + [mult] + [0] * (n - i),
            "bad left inverse",
        )
    sizes = [caps[q] + 1 for q in sorted(caps)]
    count = 1
    for t in sizes:
        count *= t
    need(count <= 100000, "box too large")
    systems = constraints(n, 2**k, d, mode)
    cand = []
    # Compute each coordinate by substitution. Reject nonintegral or negative values early.
    coords = [
        (r[0], [(j, s * u) for j, (u, s) in enumerate(zip(r[d + 1 :], scales)) if u])
        for r in inv
    ]
    coords = sorted(enumerate(coords), key=lambda p: -len(p[1][1]))
    for point in product(*(range(t) for t in sizes)):
        A = [0] * (n + 1)
        for i, (c, terms) in coords:
            A[i], e = divmod(c + sum(f * point[j] for j, f in terms), mult)
            if e or A[i] < 0:
                break
        else:
            if mode == "impure" and sum(A[1:d]) == 0:
                continue
            if any(
                dot(row, A) < 0
                or dot(row, A) % (M if tag.startswith("H") else M * (1 << k))
                for tag, row in forms.items()
            ):
                continue
            allowed(systems, A)
            cand.append(A)
    need(
        sorted(cand) == b["candidates"] and len(cand) == len(b["refutations"]),
        "enumerator coverage",
    )
    for A, answer in zip(sorted(cand), b["refutations"]):
        if (n, k, d, mode) == (16, 5, 5, "impure"):
            need(A[4] > 0, "missing reference weight")
            contradiction(conditioned(A), answer)
            continue
        need(answer == "packing", "unexpected branch")
        h = [dot(forms["H%d" % j], A) // M for j in range(4)]
        if (n, k, d, mode) == (19, 13, 3, "all"):
            need(sum(A[1:3]) == 0 and h[1] >= 2, "distance three packing")
        else:
            need(
                (n, k, d, mode) == (14, 3, 5, "all") and A[1] + A[3] == 0,
                "packing context",
            )
            if A[2]:
                need((A[2], A[4], A[6]) == (1, 1, 0), "sum of two words")
            elif h[1]:
                need(h[1] >= 2 or h[3] > A[4], "weight one translation")
            else:
                available = 36 if h[2] else 42
                need(
                    h[3] > (available + A[4] * (1 if A[4] < 2 else 3)) // 3,
                    "label capacity",
                )


def verify_one(c, expected):
    try:
        need(
            c.keys() == expected.keys() | {"proof"}
            and {k: v for k, v in c.items() if k != "proof"} == expected,
            "metadata change",
        )
        need(c["novelty"] == "N0", "unexpected priority")
        need(claim_text(c) == (c["id"], c["statement"]), "statement or identifier")
        n, M, k, d, D = c["n"], c["K"], c["k"], c["d"], c["D"]
        scope, mode, kind = c["scope"], c["mode"], c["kind"]
        add = scope != "general_quantum"
        if add:
            need(
                scope in ("stabilizer", "pure_stabilizer")
                and D == 2
                and M == 2**k
                and (scope == "pure_stabilizer") == (mode == "pure"),
                "invalid additive scope",
            )
        else:
            need(k == "na" and mode == "all", "projector scope")
        need(
            (mode == "css") == (kind == "css") and (kind == "ame" + str(D) or D == 2),
            "field or CSS",
        )
        proof = c["proof"]
        model = constraints(n, M, d, mode)
        if kind == "witness":
            need(add, "additive construction")
            matrix_check(n, k, d, proof)
        elif kind in ("ame2", "ame3", "ame4"):
            need(
                not add
                and M == 1
                and d == n // 2 + 1
                and proof.keys() == {"minus", "scaled"},
                "AME fields",
            )
            t = proof["minus"]
            whole([t, proof["scaled"]], "swap type")
            need(0 <= t <= n, "swap count")
            value = dot(
                poly(n, t, 2), [D ** abs(n // 2 - min(j, n - j)) for j in range(n + 1)]
            )
            need(value < 0 and value == proof["scaled"], "swap sign")
        elif kind == "point":
            need(not add, "point scope")
            allowed(model, proof)
        elif kind == "impurity":
            need(add and mode == "impure", "wrong integrality")
            contradiction(model, proof)
        elif kind == "lp":
            need(
                not add and proof.keys() == ({"dual"} if M == 1 else {"dual", "below"}),
                "LP structure",
            )
            contradiction(model, proof["dual"])
            if M > 1:
                allowed(constraints(n, M - 1, d, mode), proof["below"])
        elif kind == "css":
            need(
                add and type(proof) == list and len(proof) == 1 + (n - k) // 2,
                "CSS split list",
            )
            for r, y in enumerate(proof):
                contradiction(css_rows(n, r, n - k - r, d), y)
        elif kind == "box":
            need(add, "integer-only proof")
            integer_test(n, k, d, mode, proof)
        elif kind in ("sdp", "split"):
            need(proof.keys() == {"point", "dual"}, "SDP record")
            allowed(model, proof["point"])
            return inspect_sdp(n, M, d, mode, add, kind == "split", proof["dual"])
        else:
            raise ValueError("unsupported method")
        return 0
    except (
        IndexError,
        KeyError,
        ArithmeticError,
        AttributeError,
        TypeError,
        RecursionError,
        StopIteration,
    ) as exc:
        raise ValueError("bad proof " + str(exc)) from exc


def audit(folder):
    def read(path):
        f = folder.joinpath(path)
        need(not f.is_symlink() and f.is_file(), "file required " + path)
        need(f.stat().st_size <= 8000000, "oversize " + path)
        return f.read_bytes()

    def hashof(b):
        return sha256(b).hexdigest()

    raw = read("manifest.json")
    index = parse(raw)
    need(hashof(raw) == PIN, "wrong manifest")
    expected = {f"certificates/{r['meta']['id']}.json": r for r in index["records"]}
    directory = folder.joinpath("certificates")
    need(
        not directory.is_symlink()
        and len(expected) == len(index["records"])
        and {s.relative_to(folder).as_posix() for s in directory.iterdir()}
        == set(expected),
        "proof file set",
    )
    files = set(expected) | set(
        "manifest.json grassl.json R4.json PRIOR_ART_QEC_TERWILLIGER.md QEC_TERWILLIGER_REPORT.md independent_recheck.py mutate_qec_terwilliger.py verify_qec_terwilliger.py run_r4.py generate_qec_terwilliger.py".split()
    )
    lines = read("SHA256SUMS").splitlines(keepends=True)
    need(len(lines) == len(files), "checksum count")
    for name, line in zip(sorted(files), lines):
        h = hashof(read(name))
        need(line == ("%s  %s\n" % (h, name)).encode(), "checksum " + name)
        if name in expected:
            need(expected[name]["sha256"] == h, "record not pinned")
    table = read("grassl.json")
    need(hashof(table) == index["grassl"], "wrong table")
    ref = parse(table)
    count = 0
    for path, item in expected.items():
        try:
            raw = read(path)
            need(hashof(raw) == item["sha256"], "digest")
            cert = parse(raw)
            count += verify_one(cert, item["meta"])
            if cert["kind"] == "witness":
                key = "%d_%d_%d" % (cert["n"], cert["k"], cert["d"])
                need(ref["checks"][key] == cert["proof"]["rows"], "snapshot matrix")
        except ValueError as exc:
            raise ValueError(path + " " + str(exc)) from exc
    return dict(
        blocks=count,
        proofs=len(expected),
        verifier="independent",
        manifest=PIN,
        status="PASS",
    )


if __name__ == "__main__":
    try:
        arg = sys.argv[1:]
        if arg and arg[0] == "--report":
            arg = arg[1:]
        need(len(arg) <= 1, "optional report destination required")
        result = encode(audit(HERE))
        if arg and arg[0] != "-":
            Path(arg[0]).write_bytes(result)
        sys.stdout.buffer.write(result)
    except (ValueError, OSError, RecursionError) as err:
        print("REJECT", err)
        sys.exit(1)
