"""Exact checker. Trust boundary and formulas are given in the report."""

import sys

if __name__ == "__main__" and not sys.flags.isolated:
    print("REJECT run in isolated mode: python3 -I verify_qec_terwilliger.py")
    sys.exit(1)

import hashlib
import json
import math
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import comb as C
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PIN = "5b3139324e790628b3536dd2cea699c13dea75a7af873dbc1e4386f807661b79"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def integers(values, why):
    require(all(type(v) is int for v in values), why)


def fracfree(A):
    n = len(A)
    require(all(type(row) is list and len(row) == n for row in A), "PSD shape")
    integers([v for row in A for v in row], "PSD entries")
    require(all(A[i][j] == A[j][i] for i in range(n) for j in range(i)), "asymmetric")
    while A:
        x, *u = A[0]
        require(x >= 0 and (x or not any(u)), "PSD pivot or null row")
        A = [r[1:] for r in A[1:]]
        if x and A:
            A = [[x * z - a * b for b, z in zip(u, r)] for a, r in zip(u, A)]
            g = math.gcd(*(v for row in A for v in row))
            if g > 1:
                A = [[v // g for v in row] for row in A]


@lru_cache(None)
def kraw(n, j, i, q=4):
    return sum(
        (-1) ** s * (q - 1) ** (j - s) * C(i, s) * C(n - i, j - s) for s in range(j + 1)
    )


def lp(n, K, d, mode):
    # Homogeneous forms on A, with A0 fixed to 1.
    R = range(n + 1)
    eq, pos = {}, {}
    for j in R:
        unit = [int(i == j) for i in R]
        row = [K * kraw(n, j, i) - (1 << n) * unit[i] for i in R]
        (eq if j < d or K == 1 else pos)["D" + str(j)] = row
        pos["H" + str(j)] = [(-1) ** i * kraw(n, j, i) for i in R]
        if 0 < j < d and (K == 1 or mode == "pure"):
            eq["P" + str(j)] = unit
    if mode == "impure":
        pos["I"] = [-1] + [int(j < d) for j in range(1, n + 1)]
    return eq, pos


def orbit(a, b, c, h):
    return (*sorted((a, b, c)), h)


@lru_cache(8)
def algebra(n):
    # Coefficients of (Z-W)^r (Z+2W-3XY)^s (1+3X+3Y+3Z+6W)^f.
    def multiply(P, L):
        out = defaultdict(int)
        for (a, b, c, h), v in P.items():
            for x, y, z, w, m in L:
                out[a + x, b + y, c + z, h + w] += v * m
        return {t: v for t, v in out.items() if v}

    mono = {(0, 0, 0, 0): 1}
    powers = [mono]
    for _ in range(n):
        powers.append(
            multiply(
                powers[-1],
                [
                    (0, 0, 0, 0, 1),
                    (1, 0, 0, 0, 3),
                    (0, 1, 0, 0, 3),
                    (0, 0, 1, 0, 3),
                    (0, 0, 0, 1, 6),
                ],
            )
        )
    mass = powers[n]
    blocks = {}
    for r in range(n + 1):
        for s in range((n - r) // 2 + 1):
            P = powers[n - r - 2 * s]
            for _ in range(s):
                P = multiply(P, [(0, 0, 1, 0, 1), (0, 0, 0, 1, 2), (1, 1, 0, 0, -3)])
            for _ in range(r):
                P = multiply(P, [(0, 0, 1, 0, 1), (0, 0, 0, 1, -1)])
            rows = defaultdict(lambda: defaultdict(int))
            for (a, b, c, h), v in P.items():
                if a <= b and not h % 2:
                    rows[a + c + h, b + c + h][orbit(a, b, c, h)] += v
            blocks[f"{r}.{s}"] = (list(range(r + s, n - s + 1)), dict(rows))
    return mass, blocks


def moment(n, K, d, mode, split=False, add=False):
    mass, blocks = algebra(n)
    V = [C(n, i) * 3**i for i in range(n + 1)]
    A = [(0, 0, i, 0) for i in range(n + 1)]

    def keep(i):
        return not (0 < i < d and (K == 1 or mode == "pure"))

    active = set()
    sums = [defaultdict(int) for _ in V]
    for (a, b, c, h), m in mass.items():
        if h % 2 or not all(map(keep, (a + c + h, b + c + h, a + b + h))):
            continue
        t = orbit(a, b, c, h)
        active.add(t)
        sums[a + c + h][t] += K * m
    eq, pos = lp(n, K, d, mode)

    def lift(L):
        return {
            name: {A[i]: v * V[i] for i, v in enumerate(row) if v and keep(i)}
            for name, row in L.items()
        }

    eq, pos = lift(eq), lift(pos)
    for i in range(1, n + 1):
        if keep(i):
            sums[i][A[i]] -= (1 << n) * V[i]
            eq["R" + str(i)] = dict(sums[i])
    if split:
        require(not add, "split proof scope")
        for i in range(1, n + 1):
            if not keep(i):
                continue
            inputs = [
                (a, b, c, h, m)
                for (a, b, c, h), m in mass.items()
                if a + c + h == i and orbit(a, b, c, h) in active
            ]
            bound = d - 1
            for y in range(0, min(i, bound) + 1, 2):
                for x in range(min(i, bound) - y + 1):
                    for t in range(min(n - i, bound - y - x) + 1):
                        if not x + y + t:
                            continue
                        name = f"{i}.{x}.{y}.{t}"
                        F = defaultdict(int)
                        for a, b, c, h, m in inputs:
                            if y > a + c:
                                continue
                            coeff = (
                                K
                                * m
                                * 2**y
                                * kraw(a + c, y, c, 2)
                                * kraw(i - y, x, h, 2)
                                * kraw(n - i, t, b)
                            )
                            o = orbit(a, b, c, h)
                            F[o] += coeff
                        target = (i - x - y, t, x, y)
                        o = orbit(*target)
                        if o in active:
                            F[o] -= 2**n * mass[target]
                        eq["F" + name] = dict(F)
    sub = {}
    for key, (idx, entries) in blocks.items():
        idx = list(filter(keep, idx))
        if idx:
            sub[key] = (
                idx,
                {
                    ij: {o: v for o, v in row.items() if o in active and v}
                    for ij, row in entries.items()
                    if ij[0] in idx and ij[1] in idx
                },
            )
    return V, A, active, eq, pos, sub


def check_moment(n, K, d, mode, z, add, split=False):
    V, A, active, eq, pos, blocks = moment(n, K, d, mode, split, add)
    require(set(z) == {"linear", "psd", "margin"}, "SDP fields")
    require(set(z["psd"]) == set(blocks), "block inventory")
    res = {o: 0 for o in active}
    integers(z["linear"].values(), "SDP multipliers")
    integers(z["margin"], "SDP margin")
    for name, y in z["linear"].items():
        require(name in eq or (name in pos and y >= 0), "illegal row multiplier")
        for o, c in (eq[name] if name in eq else pos[name]).items():
            res[o] += c * y
    for name, (ix, entries) in blocks.items():
        B = z["psd"][name]
        require(len(B) == len(ix), "block dimension")
        fracfree(B)
        for j, b in enumerate(ix):
            for i, a in enumerate(ix[: j + 1]):
                y = (1 if i == j else 2) * B[i][j]
                for o, c in entries.get((a, b), {}).items():
                    res[o] += y * c
    # Exact bound on the rounding remainder by shell averages.
    gap = Q(-res.pop(A[0]))
    for (a, b, c, h), v in res.items():
        if (add or a == b == h == 0) and v <= 0:
            continue
        x, y, _ = sorted([V[a + b + h], V[a + c + h], V[b + c + h]], reverse=True)
        gap -= abs(v) * min(Q(1), Q(1 << n, K * math.isqrt(x * y)))
    require(gap > 0 and z["margin"] == [gap.numerator, gap.denominator], "SDP margin")
    return len(blocks)


def css(n, k, d, r):
    eq, pos = {}, {}
    for u, size in enumerate((r, n - k - r)):
        for j in range(n + 1):
            row = [0] * (2 * n + 1)
            for i in range(n + 1):
                row[i + u * n if i else 0] = kraw(n, j, i, 2)
            row[j + (1 - u) * n if j else 0] -= 2**size
            (eq if j < d else pos)[f"C{u}.{j}"] = row
    return eq, pos


def farkas(model, y):
    eq, pos = model
    rows = eq | pos
    z = [0] * len(next(iter(rows.values())))
    integers(y.values(), "LP multipliers")
    for label, mult in y.items():
        require(label in rows and mult and (label in eq or mult > 0), "LP sign or row")
        for i, c in enumerate(rows[label]):
            z[i] += mult * c
    require(z[0] < 0 and max(z[1:]) <= 0, "Farkas coefficients")


def feasible(model, x):
    eq, pos = model
    require(type(x) is list, "primal shape")
    integers(x, "primal entries")
    require(
        len(x) == len(next(iter(eq.values()))) and min(x) >= 0 and x[0] > 0,
        "primal shape",
    )
    for label, row in (eq | pos).items():
        val = sum(a * b for a, b in zip(x, row))
        require(val == 0 if label in eq else val >= 0, "LP primal " + label)


def reference(n, k, d, A, i):
    # Fix a weight-i stabilizer. Count pairs {v,u+v} in S.
    M = 1 << (n - k)
    require(1 <= i <= n and A[i] > 0, "nonexistent reference")
    pairs = []
    for b in range(n - i + 1):
        for h in range(0, i + 1, 2):
            for c in range((i - h) // 2 + 1):
                a = i - h - c
                j = b + c + h
                l = b + a + h
                if A[j] >= 1 + (l == j) + (j == i and l != 0) and A[l] >= 1 + (
                    l == i and j != 0
                ):
                    pairs.append((a, b, c, h))
    require(pairs[0] == (i, 0, 0, 0), "origin")
    eq, pos = {}, {}
    for j in range(1, n + 1):
        row = [int(b + c + h == j) + int(b + a + h == j) for a, b, c, h in pairs]
        row[0] -= A[j]
        eq[f"W{j}"] = row
    for y in range(i + 1):
        for x in range((i - y) // 2 + 1):
            for t in range(n - i + 1):
                J = t + x + y
                low = J < d
                shadow = sum((-1) ** s * kraw(n, J, s) * z for s, z in enumerate(A))
                if not low and shadow and J > 4:
                    continue
                F, H = [], []
                for a, b, c, h in pairs:
                    u = (
                        0
                        if y > a + c
                        else 2 ** (y + 1)
                        * kraw(a + c, y, c, 2)
                        * kraw(i - y, x, h, 2)
                        * kraw(n - i, t, b)
                    )
                    H.append((-1) ** (b + c + h) * u)
                    F.append(
                        u
                        - M
                        * (int((b, c, h) == (t, x, y)) + int((b, a, h) == (t, x, y)))
                    )
                label = f"{x}.{y}.{t}"
                if low and not y % 2:
                    eq["N" + label] = F
                if (i - y) % 2 == 0:
                    (eq if not shadow else pos)["S" + label] = H
    return eq, pos


def box_rows(n, k, d, limits):
    eq, pos = lp(n, 2**k, d, "all")
    A = [[int(i == j) for i in range(n + 1)] for j in range(n + 1)]
    rows = [A[0]] + list(eq.values())
    factors = [1] + [0] * len(eq)
    for name, cap in sorted(limits.items()):
        require(
            name[0] in "at"
            and str(int(name[1:])) == name[1:]
            and 0 <= int(name[1:]) <= n
            and 0 <= cap <= 16,
            "box coordinate",
        )
        row = A[int(name[1:])] if name.startswith("a") else pos["H" + name[1:]]
        scale = 1 if name.startswith("a") else 2 ** (n - k)
        test = row[:]
        test[0] -= (cap + 1) * scale
        rows.append(row)
        factors.append(scale)
        yield name, (eq, pos | {"over": test})
    yield "", (rows, factors)


def enumerate_box(n, k, d, mode, z):
    keys = {"limits", "bounds", "inverse", "denominator", "candidates", "refutations"}
    require(
        set(z) == keys and set(z["limits"]) == set(z["bounds"]), "enumeration schema"
    )
    for name, m in box_rows(n, k, d, z["limits"]):
        if name:
            farkas(m, z["bounds"][name])
        else:
            rows, factors = m
    den = z["denominator"]
    inv = z["inverse"]
    integers([den] + [v for r in inv for v in r] + list(z["limits"].values()), "box integers")
    N = n + 1
    require(
        den > 0 and len(inv) == len(rows) == N and all(len(r) == N for r in inv),
        "inverse size",
    )
    for i, r in enumerate(rows):
        for j, c in enumerate(zip(*inv)):
            require(
                sum(a * b for a, b in zip(r, c)) == den * (i == j), "inverse failed"
            )
    model = lp(n, 2**k, d, mode)
    # Walk the box by partial sums of columns of the inverse.
    cols = [[x * f for x in c] for c, f in zip(zip(*inv), factors)]
    base = cols[0]
    spans = [
        (cols[d + 1 + i], m)
        for i, (_, m) in enumerate(sorted(z["limits"].items()))
        if m
    ]
    require(math.prod(1 + m for _, m in spans) <= 100000, "enumeration cap")
    survivors = []

    def walk(j, x):
        if j == len(spans):
            if any(u < 0 or u % den for u in x):
                return
            a = [u // den for u in x]
            if all(
                (u := sum(v * t for v, t in zip(row, a))) >= 0
                and (
                    label == "I"
                    or u % (2 ** (n if label.startswith("D") else n - k)) == 0
                )
                for label, row in model[1].items()
            ):
                survivors.append(a)
            return
        step, top = spans[j]
        for _ in range(top + 1):
            walk(j + 1, x)
            x = [u + v for u, v in zip(x, step)]

    walk(0, base)
    return sorted(survivors)


def check_box(n, k, d, mode, z):
    L = enumerate_box(n, k, d, mode, z)
    require(
        L == z["candidates"] and len(L) == len(z["refutations"]), "missing enumerator"
    )
    for A, w in zip(L, z["refutations"]):
        T = [
            sum((-1) ** i * kraw(n, j, i) * x for i, x in enumerate(A))
            // (1 << (n - k))
            for j in range(4)
        ]
        if (n, k, d, mode) == (14, 3, 5, "all"):
            require(w == "packing" and A[1] == A[3] == 0, "packing branch")
            if A[2]:
                require(A[2] == A[4] == 1 and A[6] == 0, "weight two obstruction")
            else:
                require(
                    T[1] > 1
                    or (T[1] and T[3] > A[4])
                    or 3 * T[3]
                    > 3 * (n - 2 * int(T[2] > 0)) + (A[4] if A[4] <= 1 else 3 * A[4]),
                    "shadow packing",
                )
        elif (n, k, d, mode) == (19, 13, 3, "all"):
            require(
                w == "packing" and not any(A[1:3]) and T[1] > 1, "singleton packing"
            )
        elif (n, k, d, mode) == (16, 5, 5, "impure"):
            farkas(reference(n, k, d, A, 4), w)
        else:
            raise ValueError("unresolved integer candidate")


def witness(n, k, d, rows):
    require(len(rows) == n - k, "check count")
    R = []
    for r in rows:
        require(
            type(r) == str
            and len(r) == 2 * n + 1
            and r[n] == "|"
            and set(r[:n] + r[n + 1 :]) <= {"0", "1"},
            "check matrix alphabet",
        )
        X, Z = int(r[:n], 2), int(r[n + 1 :], 2)
        require(
            all(((x & Z) ^ (z & X)).bit_count() % 2 == 0 for x, z in R), "commutator"
        )
        R.append((X, Z))
    x = z = 0
    A = [1] + [0] * n
    for t in range(1, 1 << len(R)):
        a, b = R[(t & -t).bit_length() - 1]
        x ^= a
        z ^= b
        A[(x | z).bit_count()] += 1
    require(A[0] == 1, "stabilizer rank")
    feasible(lp(n, 2**k, d, "all"), A)
    minS = next(i for i in range(1, n + 1) if A[i])
    if k:
        B = [
            sum(kraw(n, j, i) * x for i, x in enumerate(A)) // (1 << len(R))
            for j in range(n + 1)
        ]
        actual = next(j for j in range(1, n + 1) if B[j] > A[j])
    else:
        actual = minS
    require(actual == d, "witness distance")
    return minS


def canonical(obj):
    return (
        json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n"
    ).encode()


def decode(raw):
    def bad(_):
        raise ValueError("nonintegral literal")

    def unique(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), "duplicate key")
        return obj

    try:
        require(len(raw) <= 8000000, "oversize")
        data = json.loads(
            raw.decode("ascii"),
            parse_constant=bad,
            parse_float=bad,
            object_pairs_hook=unique,
        )
        todo = [(data, 0)]
        while todo:
            obj, h = todo.pop()
            require(
                h < 32 and type(obj) in (str, int, list, dict), "JSON type or depth"
            )
            if type(obj) in (list, dict):
                todo.extend(
                    (t, h + 1) for t in (obj if type(obj) == list else obj.values())
                )
        require(canonical(data) == raw, "noncanonical JSON")
        return data
    except (RecursionError, OverflowError) as e:
        raise ValueError("JSON nesting or number") from e


def describe(n, K, d, scope, kind, mode):
    require(1 <= n <= 25 and 1 <= K <= 2**n and 3 <= d <= n, "parameters")
    require(scope in ("general_quantum", "pure_stabilizer", "stabilizer"), "scope")
    add = scope != "general_quantum"
    require(
        (not add and mode == "all")
        or (
            add
            and K == 1 << (K.bit_length() - 1)
            and (
                (scope == "pure_stabilizer" and mode == "pure")
                or (scope == "stabilizer" and mode in ("all", "impure", "css"))
            )
        ),
        "scope mismatch",
    )
    require(
        (mode == "css") == (kind == "css")
        and (kind != "witness" or add and mode == "all"),
        "method scope",
    )
    k = K.bit_length() - 1
    param = f"[[{n},{k},{d}]]" if add else f"(({n},{K},{d}))"
    D = int(kind[3:]) if kind in ("ame2", "ame3", "ame4") else 2
    if kind.startswith("ame"):
        require(not add and K == 1 and d == 1 + n // 2, "AME context")
        claim = f"exclude AME({n},{D})"
    elif kind == "witness":
        claim = f"{param} exists at exact distance {d}"
    elif kind == "point":
        require(not add and K > 1, "point scope")
        claim = f"{param} satisfies the two-point relaxation only"
    elif K == 1:
        require(not add, "state scope")
        claim = f"no pure state on {n} qubits uniform through {d - 1} sites"
    elif add:
        claim = f"exclude {mode} {param} at distance at least {d}"
    else:
        claim = f"for {n} qubits at distance at least {d}, dimension <= {K - 1}"
    short = {"general_quantum": "q", "pure_stabilizer": "p", "stabilizer": "s"}[scope]
    return dict(
        id=f"{short}{n:02}_{K}_{d}_{kind}_{mode}",
        n=n,
        K=K,
        k=k if add else "na",
        d=d,
        D=D,
        scope=scope,
        kind=kind,
        mode=mode,
        novelty="N0",
        statement=claim,
    )


def check(cert, meta):
    try:
        head = describe(*(cert[a] for a in ("n", "K", "d", "scope", "kind", "mode")))
        require(
            head == meta
            and set(cert) == set(head) | {"proof"}
            and all(cert[k] == v for k, v in head.items()),
            "statement or scope",
        )
        n, K, k, d, mode, kind = [head[f] for f in ("n", "K", "k", "d", "mode", "kind")]
        add = k != "na"
        z = cert["proof"]
        if kind == "witness":
            require(
                set(z) == {"rows", "minS"} and z["minS"] == witness(n, k, d, z["rows"]),
                "purity",
            )
        elif kind in ("ame2", "ame3", "ame4"):
            require(set(z) == {"minus", "scaled"}, "swap schema")
            t = z["minus"]
            integers([t, z["scaled"]], "swap integers")
            require(0 <= t <= n, "swap sector")
            num = sum(
                (-1) ** i
                * C(t, i)
                * C(n - t, j)
                * head["D"] ** (n // 2 - min(i + j, n - i - j))
                for i in range(t + 1)
                for j in range(n - t + 1)
            )
            require(num == z["scaled"] and num < 0, "swap expectation")
        elif kind == "point":
            feasible(lp(n, K, d, "all"), z)
        elif kind == "lp":
            require(
                not add and set(z) == ({"dual", "below"} if K > 1 else {"dual"}),
                "LP structure",
            )
            farkas(lp(n, K, d, mode), z["dual"])
            if K > 1:
                feasible(lp(n, K - 1, d, "all"), z["below"])
        elif kind == "impurity":
            require(add and mode == "impure", "impurity scope")
            farkas(lp(n, K, d, mode), z)
        elif kind == "css":
            require(len(z) == (n - k) // 2 + 1, "CSS coverage")
            for r, y in enumerate(z):
                farkas(css(n, k, d, r), y)
        elif kind == "box":
            require(add, "integer scope")
            check_box(n, k, d, mode, z)
        elif kind in ("sdp", "split"):
            require(set(z) == {"point", "dual"}, "SDP structure")
            feasible(lp(n, K, d, mode), z["point"])
            return check_moment(n, K, d, mode, z["dual"], add, kind == "split")
        else:
            raise ValueError("method")
        return 0
    except (
        KeyError,
        TypeError,
        IndexError,
        AttributeError,
        OverflowError,
        RecursionError,
        ArithmeticError,
        StopIteration,
    ) as e:
        raise ValueError("invalid certificate structure " + str(e)) from e


AUX = {
    "verify_qec_terwilliger.py",
    "independent_recheck.py",
    "generate_qec_terwilliger.py",
    "mutate_qec_terwilliger.py",
    "run_r4.py",
    "QEC_TERWILLIGER_REPORT.md",
    "PRIOR_ART_QEC_TERWILLIGER.md",
    "R4.json",
    "manifest.json",
    "grassl.json",
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def release(root):
    def read(f):
        p = root.joinpath(f)
        require(p.is_file() and not p.is_symlink(), "missing or linked " + f)
        require(p.stat().st_size <= 8000000, "oversize " + f)
        return p.read_bytes()

    raw = read("manifest.json")
    M = decode(raw)
    require(digest(raw) == PIN, "manifest pin")
    inventory = M["records"]
    names = {f"certificates/{item['meta']['id']}.json": item for item in inventory}
    require(len(names) == len(inventory) and names, "manifest duplication")
    folder = root.joinpath("certificates")
    require(
        not folder.is_symlink()
        and {f"certificates/{p.name}" for p in folder.iterdir()} == set(names),
        "certificate directory",
    )
    sums = []
    blocks = 0
    pending = []
    for f in sorted(set(names) | AUX):
        data = read(f)
        sha = digest(data)
        sums.append(f"{sha}  {f}\n")
        if f == "grassl.json":
            require(sha == M["grassl"], "snapshot digest")
            decode(data)
        if f in names:
            item = names[f]
            require(sha == item["sha256"], "certificate digest " + f)
            pending.append((f, data, item))
    require(read("SHA256SUMS") == "".join(sums).encode(), "SHA256SUMS inventory")
    for f, data, item in pending:
        try:
            blocks += check(decode(data), item["meta"])
        except ValueError as err:
            raise ValueError(f + " " + str(err)) from err
    return dict(
        verifier="primary",
        manifest=PIN,
        proofs=len(names),
        blocks=blocks,
        status="PASS",
    )


def main():
    try:
        args = sys.argv[1:]
        if args[:1] == ["--report"]:
            args = args[1:]
        require(len(args) <= 1, "usage: verify_qec_terwilliger.py [--report] [PATH|-]")
        report = canonical(release(ROOT))
        if args and args != ["-"]:
            Path(args[0]).write_bytes(report)
        sys.stdout.buffer.write(report)
    except (OSError, ValueError, RecursionError) as err:
        print("REJECT", str(err))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
