"""Exact cross-check by dense coefficient arithmetic and row reduction."""

from fractions import Fraction as Q
from itertools import product
from math import comb


def require(condition, reason):
    if not condition:
        raise SystemExit(reason)


def mutant(tag, validator, *args):
    try:
        validator(*args)
    except SystemExit as failure:
        require(str(failure) == tag, f"unexpected rejection {failure}")
        return tag
    raise SystemExit(f"undetected mutation {tag}")


# Low degrees first. The empty tuple denotes zero.
def dense(values):
    a = list(map(Q, values))
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


def plus(a, b, sign=1):
    v = list(a) + [Q(0)] * max(0, len(b) - len(a))
    for k, entry in enumerate(b):
        v[k] += entry * sign
    return dense(v)


def times(a, b):
    result = [Q(0)] * (len(a) + len(b))
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            result[i + j] += u * v
    return dense(result)


def derivative(a):
    return dense(i * a[i] for i in range(1, len(a)))


def monic_gcd(a, b):
    while b:
        while len(a) >= len(b):
            a = plus(a, (0,) * (len(a) - len(b)) + b, -a[-1] / b[-1])
        a, b = b, a
    return tuple(c / a[-1] for c in a)


def wronskian(a, b):
    return plus(times(a, derivative(b)), times(derivative(a), b), -1)


def mason(a, b, c, claimed):
    require(a and b and c and plus(a, b) == c, "sum")
    require(monic_gcd(a, b) == (1,), "coprime")
    w = wronskian(a, b)
    require(w and w == wronskian(a, c) == wronskian(c, b), "wronskian")
    abc = times(times(a, b), c)
    repeated = monic_gcd(abc, derivative(abc))
    factors = (a, b, c)
    g = dense([1])
    for f in factors:
        g = times(g, monic_gcd(f, derivative(f)))
    require(g == repeated == monic_gcd(w, repeated), "repeated divisor")
    rad = len(abc) - len(repeated)
    require(rad == claimed, "radical")
    degrees = sorted(len(t) - 1 for t in factors)
    require(len(w) <= degrees[0] + degrees[1], "Wronskian degree")
    require(degrees[2] + 1 <= rad, "Mason")
    return degrees[2] + 1 == rad


def fermat_degrees(n, a, b, c):
    require(n >= 3 and max(a, b, c) > 0, "exponent")
    budget = n * (a + b + c) - (n - 1) * (a + b + c)
    require(n * max(a, b, c) + 1 > budget, "degree contradiction")


def rational_tests(kills):
    one = dense([1])
    for n in range(1, 9):
        x_n = dense([0] * n + [1])
        require(mason(x_n, one, plus(x_n, one), n + 1), "sharp family")
    left = dense([Q(1, 7), Q(-2, 7), Q(1, 7)])
    right = dense([0, Q(4, 7)])
    total = dense([Q(1, 7), Q(2, 7), Q(1, 7)])
    require(mason(left, right, total, 3), "two repeated factors")
    kills.append(mutant("radical", mason, left, right, total, 4))
    kills.append(mutant("coprime", mason, left, left, plus(left, left), 1))
    # Boundary exponent two has a non-constant Pythagorean triple.
    u, v, w = dense([-1, 0, 1]), dense([0, 2]), dense([1, 0, 1])
    mason(times(u, u), times(v, v), times(w, w), 5)
    kills.append(mutant("exponent", fermat_degrees, 2, 2, 1, 2))
    trials = 0
    for exponent in range(3, 9):
        for degrees in product(range(5), repeat=3):
            if any(degrees):
                fermat_degrees(exponent, *degrees)
                trials += 1
    return trials


def null_vector(matrix, p=0):
    normal = (lambda a: a % p) if p else Q
    rows = [list(map(normal, row)) for row in matrix]
    width = len(rows[0])
    pivots = []
    for i in range(width):
        top = len(pivots)
        pos = next((j for j in range(top, len(rows)) if rows[j][i]), None)
        if pos is None:
            continue
        rows[top], rows[pos] = rows[pos], rows[top]
        inv = pow(rows[top][i], -1, p) if p else Q(1) / rows[top][i]
        unit = rows[top] = [normal(v * inv) for v in rows[top]]
        for j, r in enumerate(rows):
            if j != top:
                rows[j] = [normal(y - r[i] * x) for x, y in zip(unit, r)]
        pivots.append(i)
    free = next((j for j in range(width) if j not in pivots), None)
    require(free is not None, "full rank")
    vector = [normal(0)] * width
    vector[free] = normal(1)
    for i, j in enumerate(pivots):
        vector[j] = normal(-rows[i][free])
    require(all(normal(sum(v * x for v, x in zip(row, vector))) == 0
                for row in matrix) and any(vector), "kernel")
    return vector


def hasse_row(n, point, order):
    return [0 if i < order else comb(i, order) * point ** (i - order)
            for i in range(n)]


def verify_jets(poly, support):
    require(poly and poly[-1], "zero")
    require(len(dict(support)) == len(support), "duplicate")
    for point, multiplicity in support:
        for j in range(multiplicity):
            row = hasse_row(len(poly), point, j)
            require(sum(a * b for a, b in zip(row, poly)) == 0, "jet")
    require(sum(m for _, m in support) < len(poly), "ceiling")


def kernels(kills):
    sites = [(-1, 2), (Q(1, 2), 3), (2, 1)]
    matrix = [hasse_row(7, x, i) for x, m in sites for i in range(m)]
    coeff = null_vector(matrix)
    verify_jets(coeff, sites)
    kills.append(mutant("jet", verify_jets, plus(coeff, [1]), sites))
    kills.append(mutant("duplicate", verify_jets, coeff, sites + sites[:1]))
    kills.append(mutant("zero", verify_jets, (), sites))
    for p in (2, 3, 5, 7):
        for values in product(range(p), repeat=3):
            a, b, c = values
            null_vector([[a, b, c], [c, a, b]], p)
    kills.append(mutant("full rank", null_vector, [[1, 0], [0, 1]], 3))


def energy(blocks, floor):
    for vector in product((-1, 0, 1), repeat=2 * len(blocks)):
        image = []
        for i, (a, b) in enumerate(blocks):
            x, y = vector[2 * i:2 * i + 2]
            image.extend((a * x + b * y, b * x + a * y))
        norm = sum(x * x for x in vector)
        require(sum(x * y for x, y in zip(vector, image)) >= floor * norm, "floor")
        require(any(image) or not norm, "nonzero image")
        yield image


def direct_sum(kills):
    blocks = [(3, 1), (5, -2), (4, 2)]
    changed = [(3, 1), (8, 4), (4, 2)]
    for v, w in zip(energy(blocks, 2), energy(changed, 2)):
        require(v[:2] + v[4:] == w[:2] + w[4:], "locality")
    kills.append(mutant("floor", lambda: list(energy(blocks, 3))))
    def signed_bound(defect, degree, multiplicity):
        require(0 <= defect <= degree - multiplicity, "trap")

    signed_bound(Q(1, 3), 4, 3)
    kills.append(mutant("trap", signed_bound, 0, 3, 4))
    for d in range(10):
        for m in range(1, 5):
            for k in range(8):
                if k * m > d:
                    require(all(not (0 <= z <= d - k * m) for z in range(11)), "trap")


def separation(terms, p):
    require(all(0 <= i < p and j >= 0 for i, j in terms), "overlap")
    return {i + j * p: c for (i, j), c in terms.items()}


def frobenius_jets(blocks, p, roots):
    for x in roots:
        for j in range(3):
            # (x+T)^p = x + T^p in this field.
            jet = sum(c * comb(i, j) * pow(x, i - j + k, p)
                      for (i, k), c in blocks.items() if i >= j)
            require(jet % p == 0, "Frobenius jet")


def modular_certificate(p, roots):
    # Solve for a monic polynomial, then divide by all the linear factors.
    degree = 3 * len(roots)
    rows = [hasse_row(degree + 1, x, j) for x in roots for j in range(3)]
    solution = null_vector(rows, p) if rows else [1]
    require(solution[-1] == 1, "monic")
    blocks = {(n % p, n // p): c for n, c in enumerate(solution) if c}
    expanded = separation(blocks, p)
    require(len(expanded) == len(blocks) and expanded.get(degree) == 1, "leading")
    frobenius_jets(blocks, p, roots)
    cofactor = solution[::-1]
    for x in roots:
        for _ in range(3):
            quotient = [cofactor[0]]
            for v in cofactor[1:]:
                quotient.append((x * quotient[-1] + v) % p)
            require(quotient.pop() == 0, "division")
            cofactor = quotient
    require(cofactor == [1], "factorisation")
    return max(expanded)


def point_check(count, predicted, p, genus):
    require(count == predicted, "count")
    require((count - p - 1) ** 2 <= 4 * p * genus ** 2, "bracket")


def curves(kills):
    cases = ((5, 1, 8), (7, 25, 8), (11, 25, 12), (13, 25, 20),
             (17, 25, 20), (19, 25, 20), (23, 25, 24), (7, 1, 8), (11, 1, 12))
    kills.append(mutant("overlap", separation, {(5, 0): 1, (0, 1): 4}, 5))
    kills.append(mutant("Frobenius jet", frobenius_jets, {(2, 0): 1}, 5, [0]))
    kills.append(mutant("count", point_check, 7, 8, 5, 1))
    kills.append(mutant("bracket", point_check, 11, 11, 5, 1))
    for p, linear, expected in cases:
        genus = 2 if linear == 1 and p != 5 else 1
        exponent = 2 * genus + 1
        require(p > 2 and all(p % t for t in range(2, p)), "prime")
        # At zero the derivative is -linear, elsewhere on the branch
        # locus it is (exponent - 1) * linear, even over an extension.
        require(((exponent - 1) * linear) % p != 0, "smooth")
        nonsquare = next(t for t in range(2, p) if pow(t, (p - 1) // 2, p) == p - 1)
        counts, degrees = [], []
        for weight in (1, nonsquare):
            fibres = [weight * (x ** exponent - linear * x) % p for x in range(p)]
            sites = [x for x, b in enumerate(fibres) if pow(b, (p - 1) // 2, p) == 1]
            require(fibres.count(0) == 3, "branch")
            degree = modular_certificate(p, sites)
            total = 1 + sum(y * y % p == b for b in fibres for y in range(p))
            point_check(total, 4 + 2 * len(sites), p, genus)
            require((total - p - 1) ** 2 <= 4 * p, "sample radius")
            require(total <= 4 + 2 * (degree // 3), "upper")
            counts.append(total)
            degrees.append(degree)
        require(sum(counts) == 2 * (p + 1), "complement")
        require(counts[0] >= 2 * (p + 1) - 4 - 2 * (degrees[1] // 3), "lower")
        point_check(counts[0], expected, p, genus)
        print(genus, p, *counts, *degrees)


def main():
    rejected = []
    kernels(rejected)
    trials = rational_tests(rejected)
    direct_sum(rejected)
    print(f"PASS kernels=Q+Fp Mason=10 Fermat_degree_cases={trials} block_floor=2")
    print("genus p count twist degree twist_degree")
    curves(rejected)
    print("REJECTED", ", ".join(sorted(rejected)))


if __name__ == "__main__":
    main()
