"""Independent certificate checker. Uses only the standard library and JSONL."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from math import comb, gcd, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent


class Invalid(ValueError):
    """A certificate failed an exact check."""


def require(condition, message):
    if not condition:
        raise Invalid(message)


def fields(record, *keys):
    require(type(record) is dict and record.keys() == set(keys), f"expected fields {keys}")


def vector(v, n):
    require(type(v) is list and len(v) == n and all(type(x) is int for x in v),
            f"expected {n} integers")


def matrix(A, m, n):
    require(type(A) is list and len(A) == m, f"expected {m} rows")
    for row in A:
        vector(row, n)


def transpose(A):
    return [list(c) for c in zip(*A, strict=True)]


def dot(u, v):
    return sum(x * y for x, y in zip(u, v, strict=True))


def apply(A, v):
    return [dot(row, v) for row in A]


def multiply(A, B):
    cols = transpose(B)
    return [[dot(row, col) for col in cols] for row in A]


def det(M):
    """Signed determinant by fraction-free elimination with row pivoting."""
    B = [row[:] for row in M]
    n = len(B)
    sign = previous = 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if B[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            B[k], B[pivot] = B[pivot], B[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                top = B[k][k] * B[i][j] - B[i][k] * B[k][j]
                B[i][j], rem = divmod(top, previous)
                require(rem == 0, "inexact pivot division")
        previous = B[k][k]
    return sign * B[-1][-1]


def minor_gcds(A):
    """Gcd at every order, including orders above the rank.

    Along each increasing column subset, store the minors indexed by a row
    bitmask. Appending a column expands along that column. A missing bitmask
    represents a zero minor. No claimed ranks or factor values enter here.
    """
    if len(A) < len(A[0]):
        A = transpose(A)
    cols = [[(1 << i, x) for i, x in enumerate(col) if x] for col in zip(*A)]
    divisors = [0] * len(cols)

    def extend(start, order, minors):
        for j in range(start, len(cols)):
            out = {}
            for mask, value in minors.items():
                for bit, entry in cols[j]:
                    if mask & bit:
                        continue
                    # Each row larger than the appended row adds an inversion.
                    term = entry * value
                    if (mask & -bit).bit_count() % 2:
                        term = -term
                    key = mask | bit
                    out[key] = out.get(key, 0) + term
            out = {key: x for key, x in out.items() if x}
            if out:
                divisors[order] = gcd(divisors[order], *out.values())
                extend(j + 1, order + 1, out)

    extend(0, 0, {0: 1})
    return divisors


def unimodular(P, Q, n):
    matrix(P, n, n)
    matrix(Q, n, n)
    I = [[int(i == j) for j in range(n)] for i in range(n)]
    require(multiply(P, Q) == I and multiply(Q, P) == I, "inverse identity")
    require(abs(det(P)) == 1 and abs(det(Q)) == 1, "nonunit determinant")


def check_hermite(A, cert, rank, maximal, row):
    """Check both orientations in column coordinates."""
    fields(cert, "W", "Wi", "H")
    W, Wi, H = cert["W"], cert["Wi"], cert["H"]
    matrix(H, len(A), len(A[0]))
    unimodular(W, Wi, len(A) if row else len(A[0]))
    if row:
        A, W, Wi, H = map(transpose, (A, W, Wi, H))
    require(multiply(A, W) == H and multiply(H, Wi) == A, "lattice inclusions")
    previous = -1
    pivots = []
    for j, col in enumerate(transpose(H)):
        if j >= rank:
            require(not any(col), "expected zero column")
            continue
        i = next((i for i, x in enumerate(col) if x), -1)
        require(i > previous and col[i] > 0, "Hermite pivot")
        require(all(0 <= x < col[i] for x in H[i][:j]), "Hermite residue")
        pivots.append(col[i])
        previous = i
    if rank == len(A):
        require(prod(pivots) == maximal, "lattice index")
        if len(A) == len(A[0]):
            require(prod(pivots) == abs(det(A)), "covolume")


def check_form(f):
    fields(f, "name", "A", "smith", "column", "row", "delta", "quotient")
    A = f["A"]
    require(type(f["name"]) is str and f["name"], "missing name")
    require(type(A) is list and A and type(A[0]) is list and A[0], "empty matrix")
    m, n = len(A), len(A[0])
    matrix(A, m, n)
    s = f["smith"]
    fields(s, "U", "Ui", "V", "Vi", "S", "d")
    U, V, S, d = s["U"], s["V"], s["S"], s["d"]
    unimodular(U, s["Ui"], m)
    unimodular(V, s["Vi"], n)
    matrix(S, m, n)
    require(multiply(multiply(U, A), V) == S, "Smith product")
    require(type(d) is list and len(d) <= min(m, n), "invalid rank")
    r = len(d)
    vector(d, r)
    vector(f["delta"], r)
    require(all(x > 0 for x in d) and all(y % x == 0 for x, y in zip(d, d[1:])),
            "invariant factor chain")
    for i in range(m):
        for j in range(n):
            require(S[i][j] == (d[i] if i == j and i < r else 0), "Smith diagonal")
    divisors = minor_gcds(A)
    require(divisors == f["delta"] + [0] * (len(divisors) - r), "gcd of minors")
    for k in range(1, r + 1):
        require(divisors[k - 1] == prod(d[:k]), "determinantal divisor identity")
    quotient = f["quotient"]
    fields(quotient, "free", "cyclic")
    cyclic = [x for x in d if x != 1]
    vector(quotient["cyclic"], len(cyclic))
    require(type(quotient["free"]) is int and quotient["free"] == m - r
            and quotient["cyclic"] == cyclic, "cokernel")
    check_hermite(A, f["column"], r, divisors[-1], False)
    check_hermite(A, f["row"], r, divisors[-1], True)


def check_system(f, record):
    """Check a right hand side against a previously verified form."""
    fields(record, "name", "b", "answer")
    require(record["name"] == f["name"], "wrong matrix reference")
    A, b, ans = f["A"], record["b"], record["answer"]
    m, n = len(A), len(A[0])
    vector(b, m)
    d = f["smith"]["d"]
    c = apply(f["smith"]["U"], b)
    if any(c[len(d):]):
        fields(ans, "kind", "left")
        left = ans["left"]
        vector(left, m)
        require(ans["kind"] == "inconsistent" and not any(apply(transpose(A), left))
                and dot(left, b) != 0, "left null obstruction")
    elif any(ci % p for ci, p in zip(c, d)):
        fields(ans, "kind", "q", "num", "den")
        require(ans["kind"] == "torsion", "expected torsion")
        q, num, den = ans["q"], ans["num"], ans["den"]
        require(type(q) is list and len(q) == n, "rational solution length")
        for pair in q:
            vector(pair, 2)
            require(pair[1] > 0 and gcd(*pair) == 1, "noncanonical fraction")
        require(apply(A, [Fraction(*pair) for pair in q]) == b, "rational solution")
        vector(num, m)
        require(type(den) is int and den > 1, "obstruction denominator")
        require(all(x % den == 0 for x in apply(transpose(A), num)), "nonintegral y^T A")
        require(dot(num, b) % den != 0, "integral y^T b")
    else:
        fields(ans, "kind", "x")
        vector(ans["x"], n)
        require(ans["kind"] == "integer" and apply(A, ans["x"]) == b, "integer solution")


def check_projective_plane(f):
    """Check the oriented boundary and the closed surface it comes from."""
    vertices = set(range(6))
    edges = list(combinations(sorted(vertices), 2))
    A = f["A"]
    matrix(A, 15, 10)
    faces = set()
    for col in transpose(A):
        support = [edges[i] for i, x in enumerate(col) if x]
        face = frozenset(v for edge in support for v in edge)
        require(len(face) == 3 and len(support) == 3, "triangle support")
        boundary = [0] * 6
        for (u, v), x in zip(edges, col):
            require(abs(x) <= 1, "face coefficient")
            boundary[u] -= x
            boundary[v] += x
        require(not any(boundary), "boundary of boundary")
        faces.add(face)
    require(len(faces) == 10, "repeated triangle")
    require(all(sum(map(abs, row)) == 2 for row in A), "edge incidence")
    # Each vertex link is a simple 2-regular graph on five vertices, hence
    # a single cycle. The connected closed surface has Euler characteristic 1.
    require(f["smith"]["d"] == [1] * 9 + [2], "projective plane invariants")


def unique_object(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def read_records(path):
    with path.open(encoding="utf-8") as stream:
        for line in stream:
            yield json.loads(line, object_pairs_hook=unique_object)


def main():
    forms = {}
    orders = minors = full_square = 0
    for f in read_records(ROOT / "data/forms.jsonl"):
        check_form(f)
        name = f["name"]
        require(name not in forms, "duplicate matrix name")
        forms[name] = f
        m, n, r = len(f["A"]), len(f["A"][0]), len(f["delta"])
        orders += r
        minors += sum(comb(m, k) * comb(n, k) for k in range(1, min(m, n) + 1))
        full_square += m == n == r
    require("rp2" in forms, "missing projective plane")
    check_projective_plane(forms["rp2"])
    kinds = Counter()
    covered = set()
    seen = set()
    for record in read_records(ROOT / "data/systems.jsonl"):
        name = record["name"]
        require(type(name) is str and name in forms, "unknown matrix")
        check_system(forms[name], record)
        key = (name, tuple(record["b"]))
        require(key not in seen, "duplicate system")
        seen.add(key)
        kind = record["answer"]["kind"]
        kinds[kind] += 1
        covered.add((name, kind))
    for name, form in forms.items():
        q = form["quotient"]
        require((name, "integer") in covered, "missing feasible system")
        require(not q["cyclic"] or (name, "torsion") in covered, "missing obstruction")
        require(not q["free"] or (name, "inconsistent") in covered, "missing null witness")
    print(f"Smith={len(forms)} Hermite={2 * len(forms)} full_rank_square={full_square} "
          f"divisors={orders} minor_positions={minors} discrepancies=0")
    print(f"systems={len(seen)} integer={kinds['integer']} torsion={kinds['torsion']} "
          f"inconsistent={kinds['inconsistent']} RP2=OK")


if __name__ == "__main__":
    main()
