"""Independent integer certificate for the Watson tensor partition."""

import argparse
import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations


B = (
    (1, 0, 1, 1, 0),
    (1, 1, 0, 0, 1),
    (0, 1, 1, 0, 0),
    (0, 0, 0, 1, 1),
    (1, 1, 1, 1, 1),
)
RECTS = (
    ((0, 4, 5, 20), (0, 2, 3)),
    ((0, 4, 10, 14, 20), (10, 12, 13)),
    ((0, 4, 15, 20), (15, 17, 18)),
    ((1, 4, 21), (1, 4, 11, 14, 16, 19)),
    ((1, 24), (0, 10, 15)),
    ((2, 9), (1, 2)),
    ((2, 22, 24), (11, 12, 16, 17)),
    ((3, 9), (3, 4)),
    ((3, 23, 24), (13, 14, 18, 19)),
    ((5, 9, 10, 14, 20), (5, 7, 8)),
    ((5, 9, 15, 20), (20, 22, 23)),
    ((6,), (1, 4)),
    ((6, 9, 21), (0, 6, 9, 21, 24)),
    ((6, 24), (5, 20)),
    ((7, 22, 24), (1, 2, 6, 7, 21, 22)),
    ((8, 23, 24), (3, 4, 8, 9, 23, 24)),
    ((11, 14), (6, 9, 11, 14)),
    ((11, 21), (5, 10)),
    ((12,), (6, 7, 11, 12)),
    ((13,), (8, 9, 13, 14)),
    ((16,), (16, 19, 21, 24)),
    ((16, 19, 21), (15, 20)),
    ((17, 19), (16, 17, 21, 22)),
    ((18, 19), (18, 19, 23, 24)),
)


class CertificateError(ValueError):
    def __init__(self, code, detail=None):
        super().__init__(code, detail)
        self.code = code


def require(ok, code, detail=None):
    if not ok:
        raise CertificateError(code, detail)


def kron_cell(i, j):
    a, b = divmod(i, 5)
    c, d = divmod(j, 5)
    return B[a][c] * B[b][d]


def partition(rects):
    require(len(rects) == 24, "RECT_COUNT")
    counts = [[0] * 25 for _ in range(25)]
    p = q = area = 0
    for rows, cols in rects:
        for side in (rows, cols):
            require(side and len(set(side)) == len(side)
                    and all(type(v) is int and 0 <= v < 25 for v in side),
                    "RECT_SUPPORT")
        p += len(rows)
        q += len(cols)
        area += len(rows) * len(cols)
        for i in rows:
            for j in cols:
                counts[i][j] += 1
    require(p == 63, "RECT_P", p)
    require(q == 85, "RECT_Q", q)
    require(area == 225, "RECT_AREA", area)
    ones = 0
    for i in range(25):
        for j in range(25):
            wanted = kron_cell(i, j)
            require(counts[i][j] == wanted, "RECT_CELL", (i, j, counts[i][j], wanted))
            ones += wanted
    return dict(rectangles=len(rects), p=p, q=q, pq=p+q, area=area, ones=ones,
                zeros=625-ones, overlaps=sum(v > 1 for row in counts for v in row))


def rectangle_masks(matrix):
    """Enumerate every nonempty row set and every compatible nonempty column set."""
    m, n = len(matrix), len(matrix[0])
    for rows in range(1, 1 << m):
        row_ids = [i for i in range(m) if rows >> i & 1]
        common = sum(1 << j for j in range(n) if all(matrix[i][j] for i in row_ids))
        cols = common
        while cols:
            yield sum(cols << (n*i) for i in row_ids)
            cols = (cols - 1) & common


def matrix_mask(matrix):
    return sum(v << (i*len(row) + j)
               for i, row in enumerate(matrix) for j, v in enumerate(row))


def exact_cover(target, library, budget):
    """A pivot must belong to exactly one chosen rectangle. Return that partition."""
    @lru_cache(None)
    def search(rest, left):
        if not rest:
            return ()
        if not left:
            return None
        pivot = rest & -rest
        for mask in library:
            if mask & pivot and mask & rest == mask:
                tail = search(rest ^ mask, left-1)
                if tail is not None:
                    return (mask,) + tail
        return None

    return search(target, budget)


def watson_rank(library):
    target = matrix_mask(B)
    require(len(library) == len(set(library)) == 81, "RANK_LIBRARY")
    for mask in library:
        require(mask > 0 and mask & target == mask, "RANK_SUPPORT")
        cells = [divmod(k, 5) for k in range(25) if mask >> k & 1]
        require(len({i for i, _ in cells}) * len({j for _, j in cells}) == len(cells),
                "RANK_RECTANGLE")
    require(exact_cover(target, library, 4) is None, "RANK_LOWER")
    result = exact_cover(target, library, 5)
    require(result is not None and len(result) == 5, "RANK_UPPER")
    rest = target
    for rect in result:
        require(rect in library and rect & rest == rect, "RANK_WITNESS")
        rest ^= rect
    require(rest == 0, "RANK_WITNESS")
    return dict(candidates=len(library), rank=len(result), witness=list(result))


def prime(p):
    return p >= 2 and all(p % d for d in range(2, p) if d*d <= p)


def prime_power(n):
    for p in range(2, n+1):
        if not prime(p) or n % p:
            continue
        v = n
        while v % p == 0:
            v //= p
        return v == 1
    return False


def pg_size(p):
    return p*p + p + 1


def pg_point(p, i):
    if i < p*p:
        x, y = divmod(i, p)
        return (x, y, 1)
    if i < p*p + p:
        return (1, i-p*p, 0)
    return (0, 1, 0)


def pg_row(p, i):
    """Solve the polar equation in the affine chart, then at infinity."""
    sq = p*p
    if i < sq:
        x, y = divmod(i, p)
        return tuple(p*u + (x*u-y) % p for u in range(p)) + (sq+x,)
    if i < sq+p:
        return tuple(range(p*(i-sq), p*(i-sq+1))) + (sq+p,)
    return tuple(range(sq, sq+p+1))


def polar(p, left, right):
    x, y, z = left
    u, v, w = right
    return (x*u - y*w - z*v) % p == 0


def audit_plane(p, rows=pg_row):
    require(prime(p), "PG_PRIME", p)
    n = pg_size(p)
    points = tuple(pg_point(p, i) for i in range(n))
    require(len(set(points)) == n, "PG_COORDINATES")
    col_degrees = [0] * n
    small = [] if p <= 7 else None
    # For different affine slopes a common affine neighbor has to solve
    # (x-x')u = y-y'. Check uniqueness for every nonzero difference.
    # Equal slopes meet only at infinity. An infinity row fixes u, and
    # distinct infinity rows have just the last point in common.
    for diff in range(1, p):
        require(len({diff*u % p for u in range(p)}) == p, "PG_CANCELLATION")
    for i in range(n):
        js = rows(p, i)
        require(len(js) == len(set(js)) == p+1, "PG_ROW_DEGREE", i)
        for j in js:
            require(0 <= j < n and polar(p, points[i], points[j]), "PG_POLARITY", (i, j))
            col_degrees[j] += 1
        if small is not None:
            actual = frozenset(js)
            expected = frozenset(j for j in range(n) if polar(p, points[i], points[j]))
            require(actual == expected, "PG_INCIDENCE", i)
            small.append(actual)
    require(all(d == p+1 for d in col_degrees), "PG_COL_DEGREE")
    if small is not None:
        require(all(len(a & b) == 1 for a, b in combinations(small, 2)), "PG_PAIR")
    return dict(order=p, size=n, degree=p+1, weight=sum(col_degrees),
                k22_check="all_pairs" if small is not None else "affine_difference_permutations")


def dag(p):
    n = pg_size(p)
    e1 = [(j*n+y, r*n+y) for r, (_, cols) in enumerate(RECTS) for j in cols
          for y in range(n)]
    e2 = [(r*n+y, r*n+x) for r in range(24) for x in range(n) for y in pg_row(p, x)]
    e3 = [(r*n+x, i*n+x) for r, (rows, _) in enumerate(RECTS) for i in rows
          for x in range(n)]
    return [e1, e2, e3]


def audit_dag(p, layers):
    n = pg_size(p)
    sizes = (25*n, 24*n, 24*n, 25*n)
    lengths = [len(edges) for edges in layers]
    require(lengths == [85*n, 24*(p+1)*n, 63*n], "DAG_WIRES")
    for k, edges in enumerate(layers):
        require(all(0 <= u < sizes[k] and 0 <= v < sizes[k+1] for u, v in edges),
                "DAG_VERTEX")
    points = [pg_point(p, x) for x in range(n)]
    for source in range(25*n):
        j, y = divmod(source, n)
        counts = [0] * sizes[0]
        counts[source] = 1
        for edges, size in zip(layers, sizes[1:]):
            new = [0] * size
            for u, v in edges:
                new[v] += counts[u]
            counts = new
        for dest, count in enumerate(counts):
            i, x = divmod(dest, n)
            expected = kron_cell(i, j) * int(polar(p, points[x], points[y]))
            require(count == expected, "DAG_PATH", (source, dest, count, expected))
    return dict(order=p, layers=lengths, wires=sum(lengths), checked_entries=sizes[0]*sizes[-1])


# U, L, NU, NL and the reduced U/L. These are bounds, not claims of optimality.
CLAIMS = {
    149: (83771548, 83816250, 1872377869348, 1873377003750, 1874, 1875),
    157: (97739580, 97987650, 2424625761060, 2430779633550, 394, 395),
}


def bounds(plane, part, rank, claim):
    p, n, h = plane["order"], plane["size"], plane["weight"]
    u = part["rectangles"]*h + part["pq"]*n
    l = rank*rank*h
    require((u, l) == claim[:2], "BOUND_UNEQUAL")
    require((u*n, l*n) == claim[2:4], "BOUND_EQUAL")
    ratio = Fraction(u, l)
    require((ratio.numerator, ratio.denominator) == claim[4:], "BOUND_RATIO")
    require(l-u == (p-147)*n > 0, "BOUND_GAP")
    require(ratio == Fraction(24, 25) + Fraction(148, 25*(p+1)), "BOUND_REMAINDER")
    return dict(order=p, size=5*n, upper=u, lower=l, gap=l-u,
                equal_upper=u*n, equal_lower=l*n, equal_gap=(l-u)*n,
                ratio=[ratio.numerator, ratio.denominator])


def expect_fault(code, function, *args):
    try:
        function(*args)
    except CertificateError as exc:
        if exc.code == code:
            return code
        raise CertificateError("CONTROL_WRONG_ERROR", (code, exc.code)) from exc
    raise CertificateError("CONTROL_ACCEPTED", code)


def controls(part, rank, plane):
    errors = []

    def mutate(index, rows=None, cols=None):
        a, b = RECTS[index]
        return RECTS[:index] + ((a if rows is None else rows, b if cols is None else cols),) + RECTS[index+1:]

    errors.append(expect_fault("RECT_P", partition, mutate(0, rows=(0, 4, 5))))
    errors.append(expect_fault("RECT_Q", partition, mutate(0, cols=(0, 2))))
    moved = list(mutate(0, rows=(0, 4, 5)))
    moved[3] = ((1, 4, 20, 21), moved[3][1])
    errors.append(expect_fault("RECT_AREA", partition, moved))
    errors.append(expect_fault("RECT_CELL", partition, mutate(0, rows=(1, 4, 5, 20))))
    errors.append(expect_fault("RANK_LIBRARY", watson_rank, tuple(rectangle_masks(B))[1:]))

    def altered_row(p, i):
        row = pg_row(p, i)
        return (1,) + row[1:] if i == 0 else row

    errors.append(expect_fault("PG_POLARITY", audit_plane, 3, altered_row))
    errors.append(expect_fault("PG_ROW_DEGREE", audit_plane, 3,
                               lambda p, i: pg_row(p, i)[i == 0:]))
    graph = dag(2)
    u, v = graph[1][0]
    graph[1][0] = (u, v+1)
    errors.append(expect_fault("DAG_PATH", audit_dag, 2, graph))
    graph[1].pop()
    errors.append(expect_fault("DAG_WIRES", audit_dag, 2, graph))
    a, b, c, d, s, t = CLAIMS[149]
    for code, changed in (
        ("BOUND_UNEQUAL", (a+1, b, c, d, s, t)),
        ("BOUND_EQUAL", (a, b, c-100000, d-100000, s, t)),
        ("BOUND_RATIO", (a, b, c, d, s+1, t+1)),
    ):
        errors.append(expect_fault(code, bounds, plane, part, rank, changed))
    return sorted(errors)


def check():
    part = partition(RECTS)
    rank = watson_rank(tuple(rectangle_masks(B)))
    planes = {p: audit_plane(p) for p in (2, 3, 5, 7, 149, 157)}
    require(24*148+part["pq"] == 25*148 and 24*149+part["pq"] < 25*149,
            "CROSSOVER")
    require(not prime_power(148) and all(prime(p) for p in (149, 151, 157)), "PRIMALITY")
    return dict(partition=part, watson=rank, planes=list(planes.values()),
                dags=[audit_dag(p, dag(p)) for p in (2, 3)],
                bounds=[bounds(planes[p], part, rank["rank"], v) for p, v in CLAIMS.items()],
                minimal_prime_power_at_crossover=149,
                controls=controls(part, rank["rank"], planes[149]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", required=True)
    parser.parse_args()
    print(json.dumps(check(), sort_keys=True, separators=(",", ":"), allow_nan=False))
