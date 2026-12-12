"""Coefficient certificates indexed by exponent partitions and exact basis changes."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, factorial, lcm, prod


def partitions(d, width, height):
    if d == 0:
        yield ()
    elif height > 0:
        for a in range(min(width, d), 0, -1):
            for tail in partitions(d - a, a, height - 1):
                yield (a,) + tail


def canonical(exponents):
    return tuple(sorted(filter(None, exponents), reverse=True))


@cache
def removals(kind, k, mu):
    """Count ways to take one factor of degree k from a *fixed* target monomial."""
    counts = Counter()
    if kind == "h":
        for beta in product(*(range(min(a, k) + 1) for a in mu)):
            if sum(beta) == k:
                counts[canonical(a - b for a, b in zip(mu, beta))] += 1
    elif kind == "e":
        for indices in combinations(range(len(mu)), k):
            counts[canonical(a - (j in indices) for j, a in enumerate(mu))] += 1
    elif kind == "p":
        for i, a in enumerate(mu):
            if a >= k:
                counts[canonical(mu[:i] + (a - k,) + mu[i + 1:])] += 1
    else:
        raise ValueError(kind)
    return tuple(counts.items())


def orbit_size(mu, n):
    repeats = prod(factorial(m) for m in Counter(mu).values())
    return factorial(n) // (factorial(n - len(mu)) * repeats)


def elementary(mu):
    return int(not mu or mu[0] == 1)


def check_weight(mu, reciprocal):
    """D H = 1 and -t D' H, then both Newton identities, coefficient by coefficient."""
    d = sum(mu)
    h = p = newton_e = newton_h = wronski = 0
    for k in range(1, d + 1):
        sign = (-1) ** (k - 1)
        for beta, count in removals("e", k, mu):
            h += sign * count * reciprocal[beta]
            p += sign * k * count * reciprocal[beta]
            wronski -= sign * count  # direct h coefficient is one
        for beta, count in removals("p", k, mu):
            newton_e += sign * count * elementary(beta)
            newton_h += count
    if h != 1 or p != int(len(mu) == 1):
        raise ValueError(f"formal coefficient mismatch at {mu}")
    if newton_e != d * elementary(mu) or newton_h != d or 1 + wronski != 0:
        raise ValueError(f"identity residual at {mu}")
    return h


def universal():
    rows = []
    for n in range(9):
        reciprocal = {(): 1}
        for d in range(13):
            weights = list(partitions(d, d, n))
            if d:
                for mu in weights:
                    reciprocal[mu] = check_weight(mu, reciprocal)
            mass = sum(orbit_size(mu, n) for mu in weights)
            expected = 1 if d == 0 else comb(n + d - 1, d)
            if mass != expected or len(set(weights)) != len(weights):
                raise ValueError("incomplete coefficient coverage")
            rows.append(dict(n=n, degree=d, orbits=len(weights), monomials=mass))
    return rows


@cache
def coefficient(kind, parts, mu):
    if not parts:
        return int(not mu)
    return sum(count * coefficient(kind, parts[1:], beta)
               for beta, count in removals(kind, parts[0], mu))


def determinant(rows):
    """Fraction-free elimination with row swaps."""
    a = [row[:] for row in rows]
    last = sign = 1
    for j in range(len(a) - 1):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return 0
        if j != pivot:
            a[j], a[pivot] = a[pivot], a[j]
            sign = -sign
        for i in range(j + 1, len(a)):
            for k in range(j + 1, len(a)):
                a[i][k], r = divmod(a[i][k] * a[j][j] - a[i][j] * a[j][k], last)
                if r:
                    raise ValueError("nonintegral elimination step")
        last = a[j][j]
    return sign * a[-1][-1]


def z(parts):
    return prod(j ** m * factorial(m) for j, m in Counter(parts).items())


def coordinates(source, target):
    """Solve C target = source by reducing [target^T | source^T] over Q."""
    n = len(source)
    a = [[Q(x) for x in left + right] for left, right in zip(zip(*target), zip(*source))]
    for i in range(n):
        pivot = next((j for j in range(i, n) if a[j][i]), None)
        if pivot is None:
            raise ValueError("singular basis")
        a[pivot], a[i] = a[i], a[pivot]
        scale = a[i][i]
        a[i] = [x / scale for x in a[i]]
        for j in range(n):
            multiplier = a[j][i]
            if j != i and multiplier:
                a[j] = [x - multiplier * y for x, y in zip(a[j], a[i])]
    return [list(row) for row in zip(*(r[n:] for r in a))]


def check_coordinates(change, source, target):
    for row, monomials in zip(change, source, strict=True):
        if [sum(a * b for a, b in zip(row, col, strict=True)) for col in zip(*target)] != monomials:
            raise ValueError("basis change residual")


def infinity_norm(matrix):
    return max(sum(map(abs, row)) for row in matrix)


def validate(n, d, parts, weights, tables):
    if len(parts) != len(weights):
        raise ValueError("nonsquare basis transition")
    dets = {key: determinant(rows) for key, rows in tables.items()}
    index = prod(prod(lam) for lam in parts)
    if abs(dets["e"]) != 1 or abs(dets["h"]) != 1 or abs(dets["p"]) != index:
        raise ValueError("wrong lattice index")
    changes = {}
    if 1 <= d <= n:
        for kind in ("e", "h"):
            coeff = [Q((-1) ** (d - len(lam)) if kind == "e" else 1, z(lam))
                     for lam in parts]
            expansion = [sum(a * b for a, b in zip(column, coeff))
                         for column in zip(*tables["p"])]
            if expansion != tables[kind][parts.index((d,))]:
                raise ValueError("power-sum expansion")
            if lcm(*(a.denominator for a in coeff)) != factorial(d) or index % factorial(d):
                raise ValueError("incorrect denominator or index")
            changes[kind] = coeff
    return dets, changes


def basis_row(n, d):
    # Generator indices fit in n columns. Monomial indices fit in n rows.
    parts = list(partitions(d, n, d))
    weights = list(partitions(d, d, n))
    tables = {kind: [[coefficient(kind, lam, mu) for mu in weights] for lam in parts]
              for kind in ("e", "h", "p")}
    dets, changes = validate(n, d, parts, weights, tables)
    p_in_e = coordinates(tables["p"], tables["e"])
    if any(c.denominator != 1 for row in p_in_e for c in row):
        raise ValueError("nonintegral power sum in elementary generators")
    p_in_e = [list(map(int, row)) for row in p_in_e]
    e_in_p = coordinates(tables["e"], tables["p"])
    check_coordinates(p_in_e, tables["p"], tables["e"])
    check_coordinates(e_in_p, tables["e"], tables["p"])
    if determinant(p_in_e) * dets["e"] != dets["p"]:
        raise ValueError("transition determinant")
    if changes and e_in_p[parts.index((d,))] != changes["e"]:
        raise ValueError("elementary expansion disagrees with elimination")
    condition = infinity_norm(p_in_e) * infinity_norm(e_in_p)
    if 1 <= d <= n and condition != 2 ** d - 1:
        raise ValueError("stable degree condition number")
    return dict(n=n, degree=d, parts=parts, weights=weights, monomial_rows=tables,
                determinants=dets, single_generator_in_p=changes, p_in_e=p_in_e, e_in_p=e_in_p,
                condition_inf=condition)


def parity(xs, ys):
    # On binary tuples p_j is the number of ones for *every* j >= 1.
    def values(row):
        if any(x not in (0, 1) for x in row):
            raise ValueError("nonbinary witness")
        return dict(x=row, all_positive_p=sum(row), e2=sum(i * j for i, j in combinations(row, 2)))
    a, b = values(xs), values(ys)
    if len(xs) != len(ys) or (a["all_positive_p"] - b["all_positive_p"]) % 2:
        raise ValueError("power sums distinguish inputs mod 2")
    if (a["e2"] - b["e2"]) % 2 == 0:
        raise ValueError("no parity obstruction")
    return dict(left=a, right=b)


def certificates():
    return {"identities": universal(),
            "bases": [basis_row(n, d) for n in range(1, 9) for d in range(9)],
            "parity": [parity((0, 0), (1, 1)), parity((1, 0, 0), (1, 1, 1))]}


def mutations():
    tests = [lambda: parity((0, 0), (1, 0)), lambda: parity((1, 1), (1, 1)),
             lambda: check_weight((1, 1), {(): 1, (1,): 2}),
             lambda: coordinates([[1]], [[0]]),
             lambda: check_coordinates([[Q(1, 3)]], [[1]], [[2]])]
    for kind in ("e", "h", "p"):
        row = basis_row(3, 3)
        table = row["monomial_rows"]
        table[kind][0] = table[kind][1][:]
        tests.append(lambda r=row: validate(3, 3, r["parts"], r["weights"], r["monomial_rows"]))
    count = 0
    for test in tests:
        try:
            test()
        except ValueError:
            count += 1
        else:
            raise ValueError("undetected basis fault")
    return count
