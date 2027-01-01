#!/usr/bin/env python3
"""Offline, standard-library-only audit. No solver, generated tables or C code."""

from collections import Counter, defaultdict
from copy import deepcopy
from fractions import Fraction as Rat
from functools import cache
from itertools import combinations, permutations
from math import comb, gcd, lcm
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parent


class Invalid(ValueError):
    pass


def need(condition, reason):
    if not condition:
        raise Invalid(reason)


def bad_number(token):
    raise Invalid("noninteger JSON number")


def unique(items):
    data = dict(items)
    need(len(data) == len(items), "duplicate JSON key")
    return data


def load(path):
    return json.loads(
        path.read_text(encoding="utf-8"),
        parse_float=bad_number,
        parse_constant=bad_number,
        object_pairs_hook=unique,
    )


def keys(obj, required):
    need(type(obj) is dict and set(obj) == set(required.split()), "fields")


def natural(a):
    return type(a) is int and a >= 0


def rat(x):
    need(type(x) is str and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", x), "rational syntax")
    val = Rat(x)
    need(str(val) == x, "noncanonical fraction")
    return val


def matrix(A, h, w):
    need(
        type(A) is list
        and len(A) == h
        and all(
            type(row) is list and len(row) == w and all(type(v) is int for v in row) for row in A
        ),
        "integer matrix",
    )


def verify_ldl(b):
    """Sum D[k] col_k(L) col_k(L)^T in reverse, clearing denominators.
    A/z stores the partial sum exactly. Unstored entries of L are zero.
    """
    Q, scale, L = b["Q"], b["scale"], b["L"]
    need(type(b["D"]) is list and b["D"], "empty diagonal")
    D = list(map(rat, b["D"]))
    d = len(D)
    need(min(D) > 0, "D positive")
    need(natural(scale) and scale, "scale")
    matrix(Q, d, d)
    need(
        type(L) is list
        and len(L) == d
        and all(type(row) is list and len(row) == i + 1 for i, row in enumerate(L)),
        "triangle",
    )
    T = [list(map(rat, row)) for row in L]
    need(all(row[-1] == 1 for row in T), "unit diagonal")
    A = [[0] * d for _ in range(d)]
    z = 1
    for k in reversed(range(d)):
        col = [row[k] for row in T[k:]]
        den = lcm(*(x.denominator for x in col))
        col = [x.numerator * (den // x.denominator) for x in col]
        w = D[k] / den**2
        new = lcm(z, w.denominator)
        a, c = new // z, w.numerator * (new // w.denominator)
        g = new
        for i, x in enumerate(col, k):
            row = A[i]
            for j in range(k, i + 1):
                row[j] = a * row[j] + c * x * col[j - k]
                g = gcd(g, row[j])
        if g > 1:
            for i in range(k, d):
                for j in range(k, i + 1):
                    A[i][j] //= g
        z = new // g
    need(
        all(Q[i][j] * z == Q[j][i] * z == A[i][j] * scale for i in range(d) for j in range(i + 1)),
        "LDL product",
    )
    return d


# In this verifier the isomorphism engine packs one integer per injection
# into disjoint words of one Python integer. Combining the selected edge
# columns by OR acts on every injection at once, without any arithmetic carry.
@cache
def deck(n, r):
    return {e: i for i, e in enumerate(combinations(range(n), r))}


def restrict(n, r, h, vertices):
    pos = deck(n, r)
    return sum(
        1 << i
        for i, subset in enumerate(combinations(vertices, r))
        if h & (1 << pos[tuple(sorted(subset))])
    )


def pack(n, r, maps):
    width = 8 if comb(len(maps[0]), r) > 16 else 2
    columns = [0] * comb(n, r)
    pos = deck(n, r)
    for offset, p in enumerate(maps):
        for j, e in enumerate(combinations(p, r)):
            columns[pos[tuple(sorted(e))]] |= 1 << (8 * width * offset + j)
    length = width * len(maps)
    code = "Q" if width == 8 else "H"
    need(
        sys.byteorder == "little" and memoryview(bytes(width)).cast(code).itemsize == width,
        "requires little endian 16/64-bit words",
    )

    def images(h):
        x = 0
        while h:
            bit = h & -h
            x |= columns[bit.bit_length() - 1]
            h -= bit
        return memoryview(x.to_bytes(length, "little")).cast(code)

    return images


@cache
def orbit(n, r):
    return pack(n, r, list(permutations(range(n))))


def forbidden(n, problem):
    if problem == "pentagon":
        return [
            sum(1 << deck(n, 2)[e] for e in combinations(U, 2)) for U in combinations(range(n), 3)
        ]
    pos = deck(n, 3)

    def bit(*e):
        return 1 << pos[tuple(sorted(e))]

    if problem in ("tetra", "minus", "f5"):
        size = 4 if problem == "tetra" else 3
        bad = {
            sum(sub)
            for U in combinations(range(n), 4)
            for sub in combinations([bit(*e) for e in combinations(U, 3)], size)
        }
        if problem == "f5":
            for a, b, c, d, e in permutations(range(n), 5):
                bad.add(bit(a, b, c) | bit(a, b, d) | bit(c, d, e))
        return sorted(bad)
    if problem == "tight5":
        return sorted(
            {
                sum(bit(p[i], p[i - 1], p[i - 2]) for i in range(5))
                for p in permutations(range(n), 5)
            }
        )
    return []


@cache
def containers(n, r, problem):
    """Grow one vertex, considering every possible link. A forbidden mask
    completed by this step prunes all further supersets of that extension.
    Canonical representatives are minimum masks under the full symmetric group.
    """
    if n < r:
        return [0]
    old = containers(n - 1, r, problem)
    bits = [1 << k for e, k in deck(n, r).items() if e[-1] == n - 1]
    carry = [1 << deck(n, r)[e] for e in deck(n - 1, r)]
    cuts = {}
    bad = forbidden(n, problem)
    for bit in bits:
        cuts[bit] = [f for f in bad if f & bit and not any(f & b for b in bits if b > bit)]
    choices = set()
    for g in old:
        seq = [sum(x for i, x in enumerate(carry) if (g >> i) & 1)]
        for bit in bits:
            tests = [f ^ bit for f in cuts[bit]]
            seq += [v | bit for v in seq if all(v & w != w for w in tests)]
        choices.update(seq)
    result = []
    images = orbit(n, r)
    while choices:
        orb = images(choices.pop())
        result.append(min(orb))
        choices.difference_update(orb)
    return sorted(result)


@cache
def projection(n, r, t):
    """Tabulate both tail placements. A pair of indices represents a
    common ordered root tuple and two disjoint unordered sets, in that order.
    """
    k = (n - t) // 2
    idx, pairs = {}, []
    for root in permutations(range(n), t):
        left = tuple(x for x in range(n) if x not in root)
        for tail in combinations(left, k):
            other = tuple(x for x in left if x not in tail)
            pairs.append(
                (idx.setdefault(root + tail, len(idx)), idx.setdefault(root + other, len(idx)))
            )
    evaluator = pack(n, r, list(idx))
    m = t + k
    tails = [tuple(range(t)) + u for u in permutations(range(t, m))]

    @cache
    def flag(mask):
        return min(restrict(m, r, mask, order) for order in tails)

    @cache
    def typ(f):
        return restrict(m, r, f, tuple(range(t)))

    def evaluate(h):
        vec = list(map(flag, evaluator(h)))
        return Counter((vec[i], vec[j]) for i, j in pairs)

    return evaluate, typ, len(pairs)


def density(problem, n, h):
    if problem in HYPER:
        return Rat(h.bit_count(), comb(n, 3))
    k = 5 if problem in ("m5", "c5", "pentagon") else (3 if problem == "m3" else 4)
    hits = 0
    for U in combinations(range(n), k):
        deg = [0] * k
        for i, j in combinations(range(k), 2):
            if h >> deck(n, 2)[U[i], U[j]] & 1:
                deg[i] += 1
                deg[j] += 1
        if problem in ("m3", "m4", "m5"):
            hit = max(deg) == 0 or min(deg) == k - 1
        else:
            hit = (
                sorted(deg)
                == {"p4": [1, 1, 2, 2], "claw": [1, 1, 1, 3], "c5": [2] * 5, "pentagon": [2] * 5}[
                    problem
                ]
            )
        hits += hit
    return Rat(hits, comb(n, k))


HYPER = {"tetra", "minus", "f5", "tight5"}
PLAIN = {"m3", "m4", "m5", "claw", "p4", "c5"}


def prepare(b, n, r, size):
    extra = " basis" if "basis" in b else ""
    keys(b, "s t m flags denom Q scale L D coeff" + extra)
    s, t, m = b["s"], b["t"], b["m"]
    need(all(natural(u) for u in [s, t, m]) and 0 <= t < m and 2 * m - t == n, "flag orders")
    need(s < (1 << comb(t, r)) and min(orbit(t, r)(s)) == s, "root representative")
    fl = b["flags"]
    need(
        type(fl) is list and fl and all(natural(f) for f in fl) and fl == sorted(set(fl)),
        "flag list",
    )
    denom = projection(n, r, t)[2]
    need(natural(b["denom"]) and b["denom"] == denom, "pair denominator")
    need(type(b["coeff"]) is list and len(b["coeff"]) == size, "coefficient length")
    d = verify_ldl(b)
    W = b["Q"]
    if extra:
        X = b["basis"]
        matrix(X, d, len(fl))
        C = list(zip(*X))
        WX = [[sum(map(int.__mul__, row, col)) for col in C] for row in W]
        W = [[sum(map(int.__mul__, row, col)) for col in zip(*WX)] for row in C]
    else:
        need(d == len(fl), "flag dimension")
    weights = {(x, y): v for x, row in zip(fl, W) for y, v in zip(fl, row)}
    return weights, denom * b["scale"]


def check_group(group):
    """Share each fully recomputed product table across the objectives
    using the same universe. No table is read from disk."""
    problem, n = group[0]["problem"], group[0]["n"]
    need(natural(n) and 3 <= n <= 7 and problem in HYPER | PLAIN | {"pentagon"}, "problem")
    r = 3 if problem in HYPER else 2
    family = "all" if problem in PLAIN else problem
    H = containers(n, r, family)
    tasks = defaultdict(lambda: defaultdict(list))
    totals = []
    for ci, cert in enumerate(group):
        keys(cert, "problem n bound hosts blocks slack")
        p = cert["problem"]
        need(
            cert["n"] == n and (p in PLAIN if family == "all" else p == problem),
            "incompatible problem",
        )
        need(
            type(cert["hosts"]) is list
            and all(natural(h) for h in cert["hosts"])
            and cert["hosts"] == H,
            "container list",
        )
        need(type(cert["slack"]) is list and len(cert["slack"]) == len(H), "slack length")
        c = rat(cert["bound"])
        need(0 < c <= 1, "bound range")
        sign = -1 if p in ("m3", "m4", "m5") else 1
        totals.append([sign * (c - density(p, n, h)) for h in H])
        need(type(cert["blocks"]) is list and cert["blocks"], "missing blocks")
        for b in cert["blocks"]:
            W, z = prepare(b, n, r, len(H))
            tasks[b["t"]][b["s"]].append((ci, b, W, z))
    for t, types in tasks.items():
        evaluate, typ, count = projection(n, r, t)
        observed = defaultdict(set)
        for i, h in enumerate(H):
            table = evaluate(h)
            grouped = defaultdict(list)
            for pair, mult in table.items():
                s = typ(pair[0])
                if s in types:
                    observed[s].add(pair[0])
                    grouped[s].append((pair, mult))
            need(sum(table.values()) == count, "flag mass")
            for s, blocks in types.items():
                for ci, b, W, z in blocks:
                    value = Rat(sum(W.get(pair, 0) * u for pair, u in grouped[s]), z)
                    need(str(value) == b["coeff"][i], "flag-product coefficient")
                    totals[ci][i] -= value
        for s, blocks in types.items():
            for ci, b, W, z in blocks:
                need(b["flags"] == sorted(observed[s]), "rooted catalog")
    result = []
    for cert, residual in zip(group, totals):
        for v, a in zip(residual, cert["slack"]):
            need(rat(a) >= 0, "negative slack")
            need(v == rat(a), "coefficient identity")
        result.append(
            f"{cert['problem']} n={n} H={len(H)} blocks={len(cert['blocks'])} "
            f"c={cert['bound']} zero_slacks={residual.count(0)}"
        )
    return result


def k5_matrix(obj):
    """0 and 1 are fixed red probabilities. 2 stands for q."""
    keys(obj, "kind H F cut sign q poly divisor density")
    need(obj["kind"] == "weighted_k5", "model kind")
    need(
        all(type(obj[k]) is str and re.fullmatch("[0-9a-f]{64}", obj[k]) for k in ["H", "F"]),
        "mask",
    )
    red, frac = int(obj["H"], 16), int(obj["F"], 16)
    need(red & frac == 0 and natural(obj["cut"]) and obj["cut"] < 256, "binary cut")
    matrix(obj["sign"], 2, 2)

    def parity(x, m):
        return (x & m).bit_count() & 1

    M = [[0] * 512 for _ in range(512)]
    for x in range(256):
        for y in range(256):
            z = x ^ y
            if (frac >> z) & 1:
                need(parity(z, obj["cut"]) == 1, "fractional bipartition")
                u, v = (y, x) if parity(x, obj["cut"]) else (x, y)
                flip = sum(parity(u, a) * parity(v, b) for a, b in obj["sign"]) % 2
                same, other = 1 + flip, 2 - flip
            else:
                same = other = (red >> z) & 1
            M[x][y] = M[x + 256][y + 256] = same
            M[x + 256][y] = M[x][y + 256] = other
    need(all(M[i][j] == M[j][i] for i in range(512) for j in range(i)), "kernel symmetry")
    return M


def transitive(M):
    # Lift each unit translation of the base to a signed permutation.
    # Check the actual matrix at every ordered pair before using the orbit.
    generators = [[i ^ 256 for i in range(512)]]
    for bit in range(8):
        a = 1 << bit
        flip = {}
        for v in range(256):
            if v in flip:
                continue
            flip[v] = 0
            queue = [v]
            while queue:
                i = queue.pop()
                for j in range(256):
                    if M[i][j] != M[i][j + 256] and j not in flip:
                        flip[j] = flip[i] ^ (M[i][j] != M[i ^ a][j ^ a])
                        queue.append(j)
        generators.append([i ^ a ^ (flip[i % 256] << 8) for i in range(512)])
    for p in generators:
        need(
            len(set(p)) == 512
            and all(M[i][j] == M[p[i]][p[j]] for i in range(512) for j in range(512)),
            "automorphism",
        )
    reached, queue = {0}, [0]
    while queue:
        i = queue.pop()
        for p in generators:
            if p[i] not in reached:
                queue.append(p[i])
                reached.add(p[i])
    need(len(reached) == 512, "transitive orbit")


def bits(x):
    while x:
        y = x & -x
        yield y.bit_length() - 1
        x -= y


def k5_polynomial(M):
    """Anchor the first block at 0. Enumerate sorted multisets of four
    remaining blocks with their distinct ordering counts. At the final
    position intersect bitsets to count every extension by its exponent.
    """
    transitive(M)
    coeff = [0] * 11
    for excluded in (0, 1):
        valid = [sum(1 << j for j, x in enumerate(row) if x != excluded) for row in M]
        soft = [sum(1 << j for j, x in enumerate(row) if x == 2) for row in M]
        hist = [0] * 11
        for a in bits(valid[0]):
            V = valid[0] & valid[a] & (-1 << a)
            for b in bits(V):
                W = V & valid[b] & (-1 << b)
                start = (M[0][a] == 2) + (M[0][b] == 2) + (M[a][b] == 2)
                for c in bits(W):
                    j = start + (M[0][c] == 2) + (M[a][c] == 2) + (M[b][c] == 2)
                    S = W & valid[c]
                    ways = 4 if a == c else (12 if a == b or b == c else 24)
                    if (S >> c) & 1:
                        delta = (M[0][c] == 2) + (M[a][c] == 2) + (M[b][c] == 2) + (M[c][c] == 2)
                        hist[j + delta] += ways // (2 + (b == c) + (a == c))
                    T = S & (-1 << (c + 1))
                    if T:
                        # Bitwise four-input sum of the indicators of soft edges.
                        p, q, r, s = soft[0], soft[a], soft[b], soft[c]
                        lo = p ^ q ^ r ^ s
                        hi = (p & q) ^ (r & s) ^ ((p ^ q) & (r ^ s))
                        four = T & p & q & r & s
                        hist[j] += ways * (T & ~(lo | hi | four)).bit_count()
                        hist[j + 1] += ways * (T & lo & ~hi).bit_count()
                        hist[j + 2] += ways * (T & ~lo & hi).bit_count()
                        hist[j + 3] += ways * (T & lo & hi).bit_count()
                        hist[j + 4] += ways * four.bit_count()
        for k, num in enumerate(hist):
            if excluded == 0:
                coeff[k] += num
            else:
                for j in range(k + 1):
                    coeff[j] += num * comb(k, j) * (-1) ** j
    need(not any(coeff[7:]), "degree")
    return [Rat(x, 512**4) for x in coeff[:7]]


def weighted(obj):
    P = k5_polynomial(k5_matrix(obj))
    need(
        natural(obj["divisor"])
        and obj["divisor"]
        and type(obj["poly"]) is list
        and all(type(x) is int for x in obj["poly"])
        and [Rat(x, obj["divisor"]) for x in obj["poly"]] == P,
        "polynomial recount",
    )
    q = rat(obj["q"])
    need(0 < q < 1, "probability")

    def value(x):
        return sum(w * x**i for i, w in enumerate(P))

    reference = Rat(
        15673714979759994163603416177079938391, 9506253325201064188052898478602128982016
    )
    need(value(Rat(70438, 228317)) == reference, "89b comparator")
    need(value(q) == rat(obj["density"]) < reference, "upper witness value")
    # Bound the distance from the minimum of this polynomial by strong convexity.
    lower = 2 * P[2] + sum(i * (i - 1) * min(0, P[i]) for i in range(3, 7))
    slope = sum(i * P[i] * q ** (i - 1) for i in range(1, 7))
    need(lower > 0 and slope**2 / (2 * lower) < Rat(1, 10**48), "parameter precision")
    return f"weighted K5 blocks=512 q={q} density={value(q)} polynomial=verified"


@cache
def ch_tables():
    """Enumerate all 3^10 orientations, discard directed triangles and quotient by S5."""
    orders = list(permutations(range(5)))
    pairs = list(combinations(range(5), 2))
    seen = set()
    hosts = []
    grams = {}
    degrees = []
    arc = [[0] * 5 for _ in range(5)]

    def pack(order):
        val = 0
        for j in range(len(order) - 2, -1, -1):
            for k in range(len(order) - 1, j, -1):
                val = 3 * val + arc[order[j]][order[k]]
        return val

    def rooted(root, rest):
        return min(pack((root,) + tail) for tail in permutations(rest))

    for h in range(3**10):
        if h in seen:
            continue
        tmp = h
        for x, y in pairs:
            tmp, a = divmod(tmp, 3)
            arc[x][y], arc[y][x] = a, (-a) % 3
        seen.update(pack(order) for order in orders)
        if any(arc[x][y] == arc[y][z] == arc[z][x] == 1 for x, y, z in permutations(range(5), 3)):
            continue
        index = len(hosts)
        hosts.append(h)
        degrees.append(Counter())
        for x, y, z, v, w in orders:
            u = rooted(x, (y, z, v))
            degrees[-1][u, int(arc[x][w] == 1)] += 1
            first = rooted(x, (y, z))
            second = rooted(x, (v, w))
            grams.setdefault((1, 0), Counter())[index, first, second] += 1
            triple = x, y, z
            sig = pack(triple)
            if all(sig <= pack(o) for o in permutations(triple)):
                left = pack((x, y, z, v))
                right = pack((x, y, z, w))
                grams.setdefault((3, sig), Counter())[index, left, right] += 1
    rooted_flags = sorted({u for counts in degrees for u, _ in counts})
    return hosts, rooted_flags, degrees, grams


def verify_ch(data):
    """Verify the five-vertex directed triangle contradiction with independent sampling."""

    def shape(obj, size):
        need(type(obj) is list and len(obj) == size, "ch list shape")

    def same_ints(obj, expected):
        shape(obj, len(expected))
        need(all(natural(i) for i in obj) and obj == expected, "ch indices")

    keys(data, "problem n bound hosts blocks rooted weights degree z slack")
    need(data["problem"] == "ch" and natural(data["n"]) and data["n"] == 5, "ch problem")
    alpha, z = rat(data["bound"]), rat(data["z"])
    need(0 < alpha < 1 and z < 1, "ch threshold or nonpositive margin")
    hosts, rooted, degrees, grams = ch_tables()
    same_ints(data["hosts"], hosts)
    same_ints(data["rooted"], rooted)
    shape(data["weights"], len(rooted))
    W = dict(zip(rooted, map(rat, data["weights"])))
    need(min(W.values()) >= 0 and sum(W.values()) <= 100, "ch multipliers")
    shape(data["degree"], len(hosts))
    rows = []
    for index, counts in enumerate(degrees):
        term = sum(k * W[u] * (out - alpha) for (u, out), k in counts.items()) / 120
        need(term == rat(data["degree"][index]), "ch degree row")
        rows.append(1 + term)

    shape(data["blocks"], len(grams))
    for (t, sig), block in zip(sorted(grams), data["blocks"]):
        keys(block, "s t m flags denom Q scale L D coeff")
        same_ints([block[k] for k in ("t", "s", "m", "denom")], [t, sig, (5 + t) // 2, 120])
        counts = grams[t, sig]
        flags = sorted({a for _, a, _ in counts})
        same_ints(block["flags"], flags)
        need(verify_ldl(block) == len(flags), "ch flag dimension")
        pos = {f: i for i, f in enumerate(flags)}
        shape(block["coeff"], len(hosts))
        total = [0] * len(hosts)
        for (index, a, b), multiplicity in counts.items():
            total[index] += multiplicity * block["Q"][pos[a]][pos[b]]
        for index, entry in enumerate(total):
            value = Rat(entry, 120 * block["scale"])
            need(value == rat(block["coeff"][index]), "ch flag product")
            rows[index] += value
    need(max(rows) == z, "ch maximum row")
    shape(data["slack"], len(hosts))
    for row, s in zip(rows, data["slack"]):
        slack = rat(s)
        need(slack >= 0 and row + slack == z, "ch host identity")
    return (
        f"ch n=5 H={len(hosts)} blocks={len(grams)} weights={len(W)} "
        f"c={alpha} margin={1 - z} zero_slacks={rows.count(z)}"
    )


RAMSEY = {
    (4, 6): 35,
    (4, 7): 48,
    (5, 5): 42,
    (3, 10): 39,
    (3, 11): 46,
    (3, 12): 52,
    (4, 8): 58,
    (5, 6): 58,
    (3, 3, 4): 29,
    (3, 3, 3, 3): 50,
}
TURAN = ("C4", "C6", "K23", "K33")


def rows(obj, alphabet, diagonal):
    n = obj["n"]
    need(natural(n) and 1 <= n <= 65, "order")
    M = obj["matrix"]
    need(
        type(M) is list
        and len(M) == n
        and all(
            type(row) is str and len(row) == n and row[i] == diagonal for i, row in enumerate(M)
        ),
        "matrix shape or diagonal",
    )
    need(
        all(M[i][j] == M[j][i] and M[i][j] in alphabet for i, j in combinations(range(n), 2)),
        "colour or symmetry",
    )
    return M


def cliques(A, vs, size):
    # Partition into subsets containing/excluding a minimum-degree vertex.
    if len(vs) < size:
        return 0
    if size == 1:
        return len(vs)
    total = 0
    pool = set(vs)
    while len(pool) >= size:
        x = min(pool, key=lambda u: len(A[u] & pool))
        pool.remove(x)
        total += cliques(A, pool & A[x], size - 1)
    return total


def ramsey(obj):
    keys(obj, "kind sizes matrix n")
    sizes = obj["sizes"]
    need(
        obj["kind"] == "ramsey"
        and type(sizes) is list
        and all(natural(x) for x in sizes)
        and tuple(sizes) in RAMSEY
        and obj["n"] == RAMSEY[tuple(sizes)],
        "Ramsey sizes",
    )
    M = rows(obj, "0123"[: len(sizes)], "-")
    counts = []
    for color, k in enumerate(sizes):
        A = [{j for j, y in enumerate(row) if y == str(color)} for row in M]
        counts.append(cliques(A, range(len(M)), k))
    need(not any(counts), "monochromatic clique")
    return f"R{tuple(sizes)} >= {len(M) + 1} forbidden={counts}"


def copies(A, kind):
    V = range(len(A))
    if kind == "C4":
        return sum(comb(len(A[i] & A[j]), 2) for i, j in combinations(V, 2)) // 2
    if kind == "K23":
        return sum(comb(len(A[i] & A[j]), 3) for i, j in combinations(V, 2))
    if kind == "K33":
        return sum(comb(len(A[i] & A[j] & A[k]), 3) for i, j, k in combinations(V, 3)) // 2
    need(kind == "C6", "unknown pattern")
    # Fix every other vertex (one of the two possible triples). The three
    # intermediate vertices must be distinct and outside the chosen triple.
    total = 0
    for a, b, c in combinations(V, 3):
        X, Y, Z = (A[a] & A[b]) - {c}, (A[b] & A[c]) - {a}, (A[c] & A[a]) - {b}
        if X and Y and Z:
            total += (
                len(X) * len(Y) * len(Z)
                - len(X & Y) * len(Z)
                - len(Y & Z) * len(X)
                - len(X & Z) * len(Y)
                + 2 * len(X & Y & Z)
            )
    return total // 2


def turan(obj):
    keys(obj, "kind forbid n edges matrix")
    k, n = obj["forbid"], obj["n"]
    need(
        obj["kind"] == "turan"
        and k in TURAN
        and natural(n)
        and 25 <= n <= 65
        and natural(obj["edges"]),
        "Turan parameters",
    )
    M = rows(obj, "01", "0")
    A = [{j for j, x in enumerate(row) if x == "1"} for row in M]
    m = sum(map(len, A)) // 2
    need(m == obj["edges"], "edge count")
    need(copies(A, k) == 0, "forbidden " + k)
    return f"ex({n},{k}) >= {m} forbidden=0"


def verify_biplane(graph):
    """Check the extra structural claim for the 304-edge graph."""
    rowsums = [row.count("1") for row in graph["matrix"]]
    need(Counter(rowsums) == {10: 8, 11: 48}, "biplane degrees")
    rows = [
        {j for j, x in enumerate(row) if x == "1" or (i == j and rowsums[i] == 10)}
        for i, row in enumerate(graph["matrix"])
    ]
    need(all(len(x & y) == 2 for x, y in combinations(rows, 2)), "biplane intersections")


def mutate(certs, graphs):
    """Controls must reach the intended invariant. A crash is not a rejection."""
    failures = []

    def expect(name, reason, fn, obj):
        try:
            fn(obj)
        except Invalid as err:
            need(str(err) == reason, "wrong rejection for " + name + ": " + str(err))
            failures.append(name)
        else:
            raise Invalid("accepted fault " + name)

    cases = [
        ("negative-D", "D positive", ("blocks", 0, "D", 0), lambda a: str(-rat(a))),
        ("zero-D", "D positive", ("blocks", 0, "D", 0), lambda a: "0"),
        ("nonunit-L", "unit diagonal", ("blocks", 0, "L", 0, 0), lambda a: "2"),
        ("wrong-L", "LDL product", ("blocks", 0, "L", 1, 0), lambda a: str(rat(a) + 1)),
        ("asymmetry-Q", "LDL product", ("blocks", 0, "Q", 0, 1), lambda a: a + 1),
        ("scale", "LDL product", ("blocks", 0, "scale"), lambda a: a + 1),
        (
            "bound-minus-1e-12",
            "coefficient identity",
            ("bound",),
            lambda a: str(rat(a) - Rat(1, 10**12)),
        ),
        ("slack", "coefficient identity", ("slack", 0), lambda a: str(rat(a) + 1)),
        ("negative-slack", "negative slack", ("slack", 0), lambda a: "-1"),
        ("host", "container list", ("hosts", 0), lambda a: 1),
        ("catalog", "flag list", ("blocks", 0, "flags", 0), lambda a: 1),
        ("basis", "flag-product coefficient", ("blocks", 0, "basis", 0, 0), lambda a: a + 1),
        (
            "product",
            "flag-product coefficient",
            ("blocks", 0, "coeff", 0),
            lambda a: str(rat(a) + Rat(1, 120)),
        ),
        ("denominator", "pair denominator", ("blocks", 0, "denom"), lambda a: a + 1),
        ("root", "root representative", ("blocks", 0, "s"), lambda a: 1),
        ("omit-block", "coefficient identity", ("blocks",), lambda a: a[1:]),
    ]
    for label, reason, path, change in cases:
        data = deepcopy(certs["pentagon_5"])
        node = data
        for key in path[:-1]:
            node = node[key]
        node[path[-1]] = change(node[path[-1]])
        expect(label, reason, lambda x: check_group([x]), data)
    data = deepcopy(certs["m3_3"])
    data["bound"] = str(rat(data["bound"]) + Rat(1, 10**12))
    expect("lower-plus-1e-12", "coefficient identity", lambda x: check_group([x]), data)
    for name, field, reason in [
        ("ch-weight", "weights", "ch multipliers"),
        ("ch-degree", "degree", "ch degree row"),
    ]:
        data = deepcopy(certs["ch_5"])
        data[field][0] = "-1000"
        expect(name, reason, verify_ch, data)
    data = deepcopy(graphs["k5_512"])
    data["poly"][0] += 1
    expect("K5-polynomial", "polynomial recount", weighted, data)
    # One undirected edge per graph. Keep the matrix symmetric and adjust
    # the claimed edge total, so the rejection must be subgraph detection.
    for name, obj in sorted(graphs.items()):
        if obj["kind"] == "weighted_k5":
            continue
        is_r = obj["kind"] == "ramsey"
        if not is_r and obj["n"] != 56:
            continue
        b = deepcopy(obj)
        M = b["matrix"]
        j = 2 if name in ("ramsey_5_5_42", "turan_K23_56") else 1
        new = "1" if M[0][j] == "0" else "0"
        M[0] = M[0][:j] + new + M[0][j + 1 :]
        M[j] = new + M[j][1:]
        if is_r:
            expect(name, "monochromatic clique", ramsey, b)
        else:
            need(new == "1", "expected a nonedge")
            b["edges"] += 1
            expect(name, "forbidden " + b["forbid"], turan, b)
    need(len(failures) == 34, "control inventory")
    print(f"Rejected {len(failures)}/{len(failures)} planted faults")
    for label in failures:
        print("REJECT", label)


def inventory(folder, names):
    paths = sorted((ROOT / folder).iterdir())
    need([p.name for p in paths] == sorted(x + ".json" for x in names), folder + " inventory")
    return {path.stem: load(path) for path in paths}


def test_counts():
    # Positive controls check normalization on complete graphs. Also run the
    # six-cycle counter on a cycle with just one Hamilton circuit.
    for n in [6, 9]:
        A = [set(range(n)) - {i} for i in range(n)]
        for k in range(3, n + 1):
            need(cliques(A, range(n), k) == comb(n, k), "clique control")
        expected = {
            "C4": 3 * comb(n, 4),
            "K23": 10 * comb(n, 5),
            "K33": 10 * comb(n, 6),
            "C6": 60 * comb(n, 6),
        }
        for kind, m in expected.items():
            need(copies(A, kind) == m, "complete-graph control")
    cycle = [{(i - 1) % 6, (i + 1) % 6} for i in range(6)]
    need(copies(cycle, "C6") == 1, "cycle control")


def main():
    test_counts()
    groups = [
        "m3_3",
        "claw_4",
        "pentagon_5",
        "f5_5",
        "tetra_5",
        "tetra_6",
        "minus_6",
        "minus_7",
        "tight5_6",
        "c5_7 m4_7 m5_7 p4_7",
    ]
    certs = inventory("certificates", " ".join(groups + ["ch_5"]).split())
    for stem, cert in certs.items():
        need(stem == f"{cert['problem']}_{cert['n']}", "certificate name")
    print("Exact offline verification")
    for group in groups:
        for line in check_group([certs[s] for s in group.split()]):
            print(line, flush=True)
    print(verify_ch(certs["ch_5"]))
    names_r = ["ramsey_" + "_".join(map(str, (*sizes, n))) for sizes, n in RAMSEY.items()]
    names_t = [f"turan_{kind}_{n}" for kind in TURAN for n in range(25, 66)]
    graphs = inventory("witnesses", names_r + names_t + ["k5_512"])
    print(weighted(graphs["k5_512"]))
    for name in sorted(names_r):
        obj = graphs[name]
        line = ramsey(obj)
        need(name == "ramsey_" + "_".join(map(str, (*obj["sizes"], obj["n"]))), "Ramsey name")
        print(line)
    ledger = (ROOT / "prior_art" / "turan.csv").read_text().splitlines()[1:]
    need(len(ledger) == len(names_t), "ledger size")
    for name, row in zip(names_t, ledger):
        obj = graphs[name]
        line = turan(obj)
        need(
            name == f"turan_{obj['forbid']}_{obj['n']}"
            and row.split(",")[:3] == [obj["forbid"], str(obj["n"]), str(obj["edges"])],
            "Turan name or ledger",
        )
        print(line)
    verify_biplane(graphs["turan_K23_56"])
    print("56-point biplane reconstruction: trace 8, common intersections 2")
    mutate(certs, graphs)
    print(f"PASS certificates={len(certs)} Ramsey={len(names_r)} Turan={len(names_t)} weighted=1")


if __name__ == "__main__":
    main()
