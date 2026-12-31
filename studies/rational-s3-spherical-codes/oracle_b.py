"""Distance spectra, zonal sums and a reconstruction by outer products."""
import collections
import math
import pathlib
from fractions import Fraction as Q


def insist(condition, tag):
    if not condition:
        raise ArithmeticError(tag)


def records(filename):
    with pathlib.Path(__file__).with_name(filename).open(encoding="ascii") as stream:
        for line in stream:
            yield [int(word) for word in line.split()]


def norm2(v):
    return sum(t**2 for t in v)


def spectrum(points, radius, limit):
    squared = radius**2
    hist = collections.Counter()
    for i, v in enumerate(points):
        insist(len(v) == 4 and norm2(v) == squared, "radius")
        one = two = three = 0
        for j, w in enumerate(points):
            distance = norm2([v[h]-w[h] for h in range(4)])
            u = 2*squared-distance
            one += u
            two += u**2-squared**2
            three += u**3-2*u*squared**2
            if i != j:
                insist(u < 0 or Q(u, 2*squared)**2 <= limit**2, "angle")
                hist[distance] += 1
        if len(points) > 16:
            insist((one, two, three) == (0, 0, 0), "zonal sums")
    size = len(points)
    insist(sum(hist.values()) == size*(size-1), "pair count")
    insist(all(n % 2 == 0 for n in hist.values()), "multiplicities")
    insist(1-Q(min(hist), 2*squared) == limit, "extremal cosine")
    if size == 16:
        insist(sum(v[0] for v in points) != 0, "centroid")
    else:
        fourth = sum((2*squared-t)**4*m for t, m in hist.items()) + size*(2*squared)**4
        insist(fourth != 2*size**2*squared**4, "strength")
    if size == 64:
        insist(len({tuple(v) for v in points}) == 64, "distinctness")
        for v in points:
            insist(sorted(map(abs, v)) == [45, 45, 45, 109], "orbit")
        # Compare the support deficit with its expansion as a sum of
        # nonnegative products on 0 <= each of x,y,z <= m.
        insist((109**2-11858, 2*109*45, 45**2-11858, 2*45**2)
               == (23, 9856-46, 23-9856, 46+4004), "support identity")
        insist(max(a+b for a, b, _, _ in points)**2 == 2*11858, "two-coordinate hole")
        delta = Q(8*11858, squared)-3
        insist(delta > 0 and delta**2 > 5, "distortion gap")
    return hist


# Work in the basis 1, sqrt(5). A pair here is sixteen times a dot product.
LEVELS = [(-16, 0), (-4, -4), (-8, 0), (4, -4), (0, 0),
          (-4, 4), (8, 0), (4, 4), (16, 0)]


def character(t):
    a, b = t
    x, y = Q(a, 8), Q(b, 8)
    # Closed forms of U_j(t/16) with z = 2 cos(theta).
    polys = [(0, 1), (-1, 0, 1), (0, -2, 0, 1),
             (1, 0, -3, 0, 1), (0, 3, 0, -4, 0, 1)]
    values = []
    for j, poly in enumerate(polys):
        p = q = 0
        for coeff in reversed(poly):
            p, q = x*p+5*y*q+coeff, y*p+x*q
        if j < 2:
            p = 500*p+1118*q
        else:
            insist(q == 0, "nonrational column")
        insist(p.denominator == 1, "integrality")
        values.append(int(p))
    return values


def price_floor(ab, degree):
    # Power the conjugate of the squared distance and divide by its norm.
    a, b = ab
    u = 16-a
    modulus = u*u-5*b*b
    insist(modulus > 0, "denominator")
    h, j = 10**6, 0
    for _ in range(degree):
        h, j = 8*(h*u+5*j*b), 8*(j*u+h*b)
    floor = math.isqrt(5*j*j)
    return (h+(floor if j >= 0 else -floor-1))//modulus**degree


def baseline():
    rows = list(records("factors.txt"))
    part, lines = rows[:5], rows[5:]
    insist(len(lines) == 60, "representatives")
    vertices = []
    for row in lines:
        coords = [(2*row[j]+row[j+1], row[j+1]) for j in range(0, 8, 2)]
        vertices.append(coords)
        shape = sorted((abs(x), abs(y)) for x, y in coords)
        if len(vertices) <= 12:
            insist(shape in [[(0, 0)]*3+[(4, 0)], [(2, 0)]*4], "short roots")
        else:
            order = []
            for h, k in coords:
                if k == 0:
                    insist(abs(h) in (0, 2), "axial coordinate")
                    order.append(abs(h)//2)
                else:
                    insist(abs(h) == abs(k) == 1, "golden coordinate")
                    order.append(2 if h*k == 1 else 3)
            insist(sorted(order) == list(range(4)), "icosian shape")
            inversions = sum(sum(t > v for t in order[:j]) for j, v in enumerate(order))
            insist(inversions % 2 == 0, "permutation")
    signed = vertices + [[(-x, -y) for x, y in row] for row in vertices]
    insist(len(set(map(tuple, signed))) == 120, "distinct roots")
    lut = [character(t) for t in LEVELS]
    ids = []
    for i, v in enumerate(signed):
        row = []
        for j, w in enumerate(signed):
            a = b = 0
            for (m, n), (r, s) in zip(v, w):
                a += m*r+5*n*s
                b += n*r+m*s
            idx = LEVELS.index((a, b))
            insist((idx == 8) == (i == j), "diagonal")
            if i % 60 < 12 and j % 60 < 12:
                insist(idx in (0, 2, 4, 6, 8), "short spectrum")
            if i != j:
                h, k = 4-a, 4-b
                insist(h >= 0 and h*h >= 5*k*k or k >= 0 and 5*k*k >= h*h, "hole")
            row.append(idx)
        ids.append(row)
    col = 8
    for order, data in enumerate(part, 1):
        norm, weights = data[0], data[1:]
        insist(norm >= 1 and all(w >= 1 for w in weights), "positive factor")
        matrix = [[0]*120 for _ in signed]
        for weight in weights:
            vec = [x[col] for x in lines]
            vec.extend([(-1)**order*v for v in vec])
            col += 1
            nz = [(i, v) for i, v in enumerate(vec) if v]
            for i, v in nz:
                for j, w in nz:
                    matrix[i][j] += weight*v*w
        for i in range(120):
            for j in range(120):
                insist(matrix[i][j] == norm*lut[ids[i][j]][order-1], "outer product")
    insist(all(len(row) == col for row in lines), "unused columns")
    return lut


def estimates(basis):
    limits = {}
    for record in records("duals.txt"):
        insist(len(record) == 17, "dual size")
        degree, local = record[:2]
        prices = [price_floor(t, degree) for t in LEVELS[:-1]]
        insist(record[2:10] == prices, "lower prices")
        divisor = record[10]
        insist(divisor > 0 and all(a >= 0 for a in record[12:]), "coefficient")
        values = [sum(Q(v*c, divisor) for v, c in zip([1]+r, record[11:])) for r in basis]
        for j in range(0, 8, 1+local):
            insist(values[j] <= prices[j], "infeasible polynomial")
        for count in ([16] if local or degree == 8 else [32, 64]):
            insist(local == int(count == 16 and degree != 8), "scope")
            key = count, degree
            insist(key not in limits, "duplicate")
            limits[key] = (count**2*Q(record[11], divisor)-count*values[-1])//2
    insist(len(limits) == 13, "inventory")
    return limits


def run():
    basis = baseline()
    floors = estimates(basis)
    for amount, prices, terms, threshold in [
            (16, [0]*6+[1, 6], [3000, 2000, 7, 7, 2000, 500, 0], 10),
            (32, [0]*7+[1], [1183962, 139750, 500, 559, 250000, 139750, 62519], 24),
            (64, [0]*7+[1], [1183962, 139750, 500, 559, 250000, 139750, 62519], 290)]:
        coeffs = [Q(v, terms[0]) for v in terms[1:]]
        polynomial = [sum(q*z for q, z in zip(coeffs, [1]+row)) for row in basis]
        insist(all(p >= z for p, z in zip(prices, polynomial)), "penalty")
        insist(amount*amount*coeffs[0]-amount*polynomial[-1] > threshold, "incidences")

    seq = iter(records("points.txt"))
    for count, radius, top in ((16, 2415, 2288978), (32, 11, 78), (64, 134, 13906)):
        block = [next(seq) for _ in range(count)]
        limit = Q(top, radius**2)
        hist = spectrum(block, radius, limit)
        if count == 16:
            insist(limit < Q(2, 5), "threshold")
        else:
            insist(0 < 4*limit-1 and (4*limit-1)**2 < 5, "separation")
        block[0][3] -= 1
        try:
            spectrum(block, radius, limit)
        except ArithmeticError as problem:
            if problem.args != ("radius",):
                raise
        else:
            raise ArithmeticError("mutation")
        print(count, sum(hist.values())//2, top, radius**2, "tamper rejected")
        for exponent in ([1, 2, 3, 4, 8] if count == 16 else range(1, 5)):
            energy = Q(0)
            ceiling = 0
            for dist, weight in hist.items():
                num, den = 10**6*radius**(2*exponent), dist**exponent
                energy += Q(weight*num, 2*den)
                quotient, rem = divmod(num, den)
                ceiling += (weight//2)*(quotient+bool(rem))
            low = floors[count, exponent]
            insist(energy <= ceiling and ceiling < low, "comparison")
            print(count, exponent*2, ceiling, low)
    insist(next(seq, None) is None, "trailing data")


if __name__ == "__main__":
    run()
