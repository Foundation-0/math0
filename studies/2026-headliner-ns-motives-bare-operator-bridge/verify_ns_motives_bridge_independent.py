"""Constructed rational examples, independent of files and numerical runs."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, lcm


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def transpose(a):
    return list(map(list, zip(*a, strict=True)))


def mul(a, b):
    columns = transpose(b)
    return [[sum(u * v for u, v in zip(row, col, strict=True))
             for col in columns] for row in a]


def add(a, b, factor=1):
    return [[x + factor * y for x, y in zip(r, s, strict=True)]
            for r, s in zip(a, b, strict=True)]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def pull(a, lift):
    return mul(transpose(lift), mul(a, lift))


def det(a):
    """Clear denominators row by row. Check pivoted Bareiss against Leibniz."""
    n = len(a)
    z, scale, last, orientation = [], 1, 1, 1
    for r in a:
        require(len(r) == n and all(isinstance(x, (int, Q)) for x in r), "square over Q")
        d = lcm(*(x.denominator for x in r))
        z.append([x.numerator * (d // x.denominator) for x in r])
        scale *= d
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if z[i][k]), None)
        if pivot is None:
            value = Q(0)
            break
        if pivot != k:
            z[pivot], z[k] = z[k], z[pivot]
            orientation *= -1
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                u = z[k][k] * z[i][j] - z[k][j] * z[i][k]
                z[i][j], rem = divmod(u, last)
                require(rem == 0, "non-integral Bareiss update")
            z[i][k] = 0
        last = z[k][k]
    else:
        value = Q(orientation * z[-1][-1], scale) if n else Q(1)
    direct = 0
    for p in permutations(range(n)):
        term = 1
        for i, j in enumerate(p):
            term *= a[i][j] * (-1) ** sum(v > j for v in p[:i])
        direct += term
    require(value == direct, "independent signed determinant")
    return value


def minors(a):
    require(a == transpose(a), "form must be symmetric")
    return [det([row[:k] for row in a[:k]]) for k in range(1, len(a) + 1)]


def split(a, k):
    """Solve for the unique form-orthogonal lift using column replacements."""
    h, b, c = [r[:k] for r in a[:k]], [r[k:] for r in a[:k]], [r[k:] for r in a[k:]]
    d = det(h)
    if d == 0:
        raise ValueError("degenerate eliminated space")
    top = []
    for j in range(k):
        top.append([-det([r[:j] + [v] + r[j+1:] for r, v in zip(h, col, strict=True)]) / d
                    for col in transpose(b)])
    lift = top + eye(len(c))
    s = add(c, mul(transpose(b), top))
    require(mul(a, lift) == [[0] * len(c) for _ in h] + s, "orthogonality and Schur identity")
    require(pull(a, lift) == s and det(a) == d * det(s), "slice and determinant")
    return s, lift


def slicing():
    require(det([[0, 1], [1, 0]]) == -1 and det([[0, 3], [0, 4]]) == 0, "pivot cases")
    a = [[-3, -Q(1, 2), 4, -1, 0],
         [-Q(1, 2), -2, 1, Q(1, 3), 2],
         [4, 1, -Q(55, 23), Q(241, 138), -Q(1, 69)],
         [-1, Q(1, 3), Q(241, 138), Q(106, 69), -Q(71, 92)],
         [0, 2, -Q(1, 69), -Q(71, 92), -Q(27, 46)]]
    require(minors(a)[:2] == [-3, Q(23, 4)], "two negative directions")
    s, lift = split(a, 2)
    require(s == [[3, Q(1, 2), Q(1, 3)], [Q(1, 2), 2, -Q(1, 4)],
                  [Q(1, 3), -Q(1, 4), Q(3, 2)]], "primitive Gram matrix")
    # A quotient coordinate y is the last three entries. P selects its lift.
    project = mul(lift, eye(5)[2:])
    require(mul(project, project) == project and mul(a, project) == mul(transpose(project), a),
            "self-adjoint idempotent")
    require(mul(project, transpose(eye(5)[:2])) == [[0, 0]] * 5, "kernel contains removed plane")
    require(mul(project, lift) == lift, "splitting")
    change = [[1, 2, 0], [0, 1, 1], [1, 0, 1]]
    require(det(change) == 3 and pull(a, mul(lift, change)) == pull(s, change), "basis transport")
    gamma = Q(3, 50)
    metric = pull(eye(5), lift)
    shifted = add(s, metric, -gamma)
    require(shifted == pull(add(a, eye(5), -gamma), lift), "shift on a fixed slice")
    require(min(minors(shifted)) > 0, "coercivity for the ambient metric")
    require(split(add(a, eye(5), -gamma), 2)[0] != shifted, "moving the slice changes the test")
    missed, _ = split(a, 1)
    require(missed[0][0] == -Q(23, 12), "a negative direction survived")
    require(a[2][2] < 0 < s[0][0], "same quotient coordinate, opposite signs on two sections")
    threshold = det(shifted) / det([r[1:] for r in shifted[1:]])
    for step, sign in ((-1, 1), (0, 0), (1, -1)):
        trial = [r[:] for r in shifted]
        trial[0][0] -= threshold + Q(step, 1000)
        require((det(trial) > 0) - (det(trial) < 0) == sign, "sharp perturbation threshold")
        require((min(minors(trial)) > 0) == (sign == 1), "strict shifted positivity")
    try:
        split([[0, 1], [1, 0]], 1)
    except ValueError as exc:
        require(str(exc) == "degenerate eliminated space", "singular rejection")
    else:
        raise ArithmeticError("accepted singular block")
    print(f"Slice: inertia (3+,2-), margin {gamma}, shifted minors {', '.join(map(str, minors(shifted)))}")
    print(f"Controls: missing pivot {missed[0][0]}, rank-one threshold {threshold}, singular block rejected")
    primitive_algebra(s)
    bad = [[1, 0, 0], [0, -1, 0], [0, 0, 1]]
    primitive_algebra(bad)
    line = [[1], [1], [0]]
    require(det(bad) == -1 and pull(bad, line) == [[0]] and min(minors(bad)) < 0,
            "indefinite primitive plane hides an isotropic line despite perfect ambient pairing")
    print("Graded form: all 2744 associative triples, primitive pairing equals the Schur form")


def primitive_algebra(s):
    """Independent graded multiplication table with a three-dimensional primitive part."""
    # Basis: unit, powers 1,2,3 of three separate generators, three extra
    # middle classes, common top. A basis product is a scalar times one class.
    weights = [Q(5, 2), -1, -Q(1, 2)]
    dimension = 14
    top = dimension-1
    def times(i, j):
        if i == 0 or j == 0:
            return 1, i+j
        if 10 <= i < top and 10 <= j < top:
            return s[i-10][j-10], top
        if i >= 10 or j >= 10 or (i-j) % 3:
            return 0, 0
        k = (i-1) % 3
        degree = 2 + (i-1)//3 + (j-1)//3
        if degree == 4:
            return weights[k], top
        if degree < 4:
            return 1, 1 + k + 3*(degree-1)
        return 0, 0

    def triple(i, j, k):
        a, h = times(i, j)
        b, t = times(h, k)
        return (a*b, t) if a*b else (0, 0)

    for i, j, k in product(range(dimension), repeat=3):
        require(times(i, j) == times(j, i) and triple(i, j, k) == triple(j, k, i), "graded algebra")
    def integral(i, j):
        a, t = times(i, j)
        return a if t == top else 0
    middle = [4, 5, 6, 10, 11, 12]
    form = [[integral(i, j) for j in middle] for i in middle]
    trace = [[integral(i, j) for j in (7, 8, 9)] for i in (1, 2, 3)]
    # h is the sum of degree-one generators. Multiplication by h kills
    # exactly the three extra middle classes and takes each square to its cube.
    hmap = [[sum(a for i in (1, 2, 3) for a, t in [times(i, j)] if t == k)
             for j in middle] for k in (7, 8, 9)]
    require(hmap == eye(6)[:3] and form[:3] == mul(trace, hmap), "Lefschetz trace")
    normal = [[Q(2, 5), Q(1, 5)], [1, 0], [0, 1]]
    require(sum(weights) == 1 and mul([weights], normal) == [[0, 0]], "primitive grade one")
    require(min(minors(pull([[-v for v in r] for r in trace], normal))) > 0, "negative trace plane")
    require(det(form) != 0 and pull(form, transpose(eye(6)[3:])) == s, "perfect middle and primitive slice")


def graph():
    # Two free coordinates, one prescribed coordinate. Free restriction
    # has a radical, so an inverse on the free block would be unsound.
    b = [[-1, 0, 0], [0, 0, 0], [0, 0, 2]]
    y = [[2, 0, -2], [0, 2, -4]]
    section = [[1], [2], [1]]
    require(det([r[:2] for r in y]) == 4 and mul(y, section) == [[0], [0]], "graph over the data")
    require(min(minors(add(b, mul(transpose(y), y)))) > 0, "corrective squares")
    require(pull(b, section) == [[1]], "positive graph")
    adapted = [[2, 0, 1], [0, 1, 2], [1, 0, 1]]
    require(det(adapted) == 1 and pull(b, adapted) == [[-2, 0, 0], [0, 0, 0], [0, 0, 1]],
            "nonpositive orthogonal complement and one null direction")
    require(split(pull(b, [[2, 1], [0, 2], [1, 1]]), 1)[0] == [[1]], "reduction by radical")
    require(mul(y[1:], [[1], [0], [0]]) == [[0]] and b[0][0] < 0, "first row indispensable")
    require(mul(y[:1], [[0], [1], [0]]) == [[0]] and b[1][1] == 0, "second row guards null mode")
    print("Graph: two corrective rows, one negative mode, one radical, reduced square 1")


def dilation():
    # Pullback of jets by x -> x/2, truncated before degree three.
    dilation_map = [[Q(x, 2**i) for x in r] for i, r in enumerate(eye(3))]
    reverse = [[x * 2**i for x in r] for i, r in enumerate(eye(3))]
    require(mul(reverse, dilation_map) == mul(dilation_map, reverse) == eye(3), "jet inverse")
    # On six coefficients, dilation respects the forgotten ideal but
    # translation moves the discarded monomial x^3 into observed degrees.
    read = eye(6)[:3]
    translate = [[comb(j, i) for j in range(6)] for i in range(6)]
    full = [[Q(x, 2**i) for x in r] for i, r in enumerate(eye(6))]
    require(mul(read, full) == mul(dilation_map, read), "dilation descends")
    require(mul(mul(read, translate), transpose([eye(6)[3]])) == [[1], [3], [3]], "translation defect")
    t = [r[1:] for r in dilation_map[1:]]
    inv = [r[1:] for r in reverse[1:]]
    require(mul(inv, t) == eye(2), "contraction is invertible")
    require(min(minors(add(eye(2), pull(eye(2), t), -1))) > 0, "strict energy loss")
    require(pull(eye(2), inv)[0][0] == 4, "reverse energy expands")
    # For T e_n = 2^(-n^2) e_n, a left inverse of norm <= M
    # would require 1 <= M * 2^(-n^2). Test constructive n for various M.
    for cap in (1, 2, 255, 65536, 10**12):
        n = cap.bit_length()
        require(cap < 2**n <= 2**(n*n) and cap * Q(1, 2**(n*n)) < 1, "inverse bound")
    print("Dilation: inverse exists on jets, reverse energy factor 4, heat inverse bounds obstructed")


def direct_terms(x, y):
    return [[x[2*i+k] * y[2*k+j] for k in range(2)] for i, j in product(range(2), repeat=2)]


def seven_terms(x, y):
    # Signed indices encode linear forms and the reconstruction columns.
    def linear(indices, vector):
        return sum(vector[i-1] if i > 0 else -vector[-i-1] for i in indices)
    inputs = (((1, 4), (1, 4)), ((3, 4), (1,)), ((1,), (2, -4)), ((4,), (3, -1)),
              ((1, 2), (4,)), ((3, -1), (1, 2)), ((2, -4), (3, 4)))
    leaves = [linear(a, x) * linear(b, y) for a, b in inputs]
    return [[linear((i,), leaves) for i in row]
            for row in ((1, 4, -5, 7), (3, 5), (2, 4), (1, -2, 3, 6))]


def rank_chart():
    """Check the dimension obstruction at the attaining decomposition.

    For an arbitrary decomposition the row argument in the audit forces
    2 <= 2*(r-6). Here the two columns modulo the kernel subspaces are
    tested by a Gram determinant, without assuming any particular pivots.
    """
    left = [[1, 0], [3, 1]]
    right = [[1, -2], [0, 1]]

    def slots(i, b):
        e = eye(4)[i]
        x = mul(mul(left, [e[:2], e[2:]]), right)
        y = mul([[1, 2], [0, 1]], [b[:2], b[2:]])
        (p, s, neg_u, w), (r, u), (q, _), (_, _, _, v) = seven_terms(x[0]+x[1], y[0]+y[1])
        require(neg_u == -u, "slot sign")
        return [p, q, r, s, u, v, w]

    def output(z):
        p, q, r, s, u, v, w = z
        return mul([[1, 0], [-3, 1]], [[p+s-u+w, r+u], [q+s, p-q+r+v]])

    probe = [2, 3, 5, 7]
    normalise = slots(0, probe)
    require(all(normalise), "nonzero chart factors")
    factors = [[Q(a, b) for a, b in zip(slots(i, probe), normalise, strict=True)] for i in (2, 1)]
    cols = []
    for b in eye(2):
        row1, row2 = b+[0, 0], [0, 0]+b
        x, y = slots(0, row1), slots(0, row2)
        sy, zy, sx = slots(2, row2), slots(1, row2), slots(2, row1)
        for f, arg, image in ((factors[0], y, sy), (factors[1], y, zy), (factors[0], x, sx)):
            require([a*t for a, t in zip(f, arg, strict=True)] == image, "diagonal action")
        diff = [a-t for a, t in zip(x, zy, strict=True)]
        require(output(y) == output(sy) == output(diff) == [[0, 0], [0, 0]], "kernel columns")
        require(output(x) == output(zy) == [b, [0, 0]] and output(sx) == [[0, 0], b], "separate rows")
        cols.extend([y+[0]*7, [0]*7+y, sy+diff])
    gram = det(mul(cols, transpose(cols)))
    require(gram > 0 and min(r for r in range(8) if 2 <= 2*(r-6)) == 7, "attained dimension bound")
    print(f"Rank: rational lower bound 7 attained, six-column Gram determinant {gram}")


def rounded_product_break():
    """One tie in a seven-product evaluation defeats a zero dot contract."""
    u = Q(1, 2**53)
    x, y = [0, 0, 0, 1], [1, 0, 0, u]
    exact = direct_terms(x, y)[0]
    p, s, neg_u, w = seven_terms(x, y)[0]
    require(sum(map(abs, exact)) == 0 and p+s+neg_u+w == 0, "exact zero")
    # At 1 the binary64 spacing is 2u. The upper neighbour has odd significand.
    held_p = round(p / (2*u)) * (2*u)
    require(p == 1+u and held_p == 1 and held_p+s == neg_u == 0, "ties to even")
    held = ((held_p+s)+neg_u)+w
    require(held == -u, "violation of zero implication even with an underflow allowance")
    # A scalar Schur pivot with leading block -1 and mixed entry 1.
    def pivot(entry):
        return split([[-1, 1], [1, -1+u/2+entry]], 1)[0][0][0]
    require(pivot(0) == u/2 and pivot(held) == -u/2, "sign of exact elimination flipped")
    print("Rounding: zero dot returned -2^-53, constructed Schur pivot +2^-54 to -2^-54")


def limb_product(x, y):
    # Signed base-16 splitting on the 1/32 grid, no dropped limbs.
    def digits(z):
        require((z * 32).denominator == 1 and abs(z * 32) < 256, "exact two-limb input")
        high, low = divmod(abs(int(z * 32)), 16)
        sign = -1 if z < 0 else 1
        return sign * low, sign * high
    a, b = [list(zip(*map(digits, arg), strict=True)) for arg in (x, y)]
    sums = [0] * 4
    for i, j in product(range(2), repeat=2):
        for index, row in enumerate(direct_terms(a[i], b[j])):
            require(sum(map(abs, row)) <= 2 * 15**2 < 2**15, "all partial sums fit")
            sums[index] += 16**(i+j) * sum(row)
    return [Q(s, 32**2) for s in sums]


def bilinear():
    for x, y in product(eye(4), repeat=2):
        target = [v for row in mul([x[:2], x[2:]], [y[:2], y[2:]]) for v in row]
        require(target == list(map(sum, seven_terms(x, y))) == list(map(sum, direct_terms(x, y))),
                "matrix multiplication structure constants")
    # Exact pre/post addition. Independent multiplicative leaf errors |delta| <= u.
    # Sum of absolute signed terms is convex in each input separately, so
    # vertices suffice. Signs chosen below attain the bound for each output.
    unit = Q(1, 128)
    maxima = []
    for recipe in (direct_terms, seven_terms):
        worst = [0] * 4
        for v in product((-1, 1), repeat=8):
            for i, terms in enumerate(recipe(v[:4], v[4:])):
                radius = sum(map(abs, terms))
                perturbed = sum(z * (1 + (unit if z >= 0 else -unit)) for z in terms)
                require(perturbed - sum(terms) == unit * radius, "sharp coordinate envelope")
                worst[i] = max(worst[i], radius)
        maxima.append(worst)
    x = [Q(i, 32) for i in (255, -127, 38, -39)]
    y = [Q(i, 32) for i in (113, -67, -241, 0)]
    require(limb_product(x, y) == list(map(sum, direct_terms(x, y))) == list(map(sum, seven_terms(x, y))),
            "exact signed splitting")
    require(maxima == [[2, 2, 2, 2], [8, 4, 4, 8]], "eight versus seven products")
    print(f"Bilinear: 16 basis pairs, sharp leaf radii in units of u {maxima}, exact two-limb splitting")


def newton():
    # F(x)=x^2-x+a at x=0. Frozen inverse -1, T(x)=x^2+a.
    k, lipschitz, a, radius = 1, 2, Q(3, 16), Q(1, 3)
    def f(x, c):
        return x*x - x + c
    require(2*k*k*lipschitz*a == Q(3, 4), "strict quadratic criterion")
    require(k*a + Q(k*lipschitz, 2)*radius**2 <= radius and k*lipschitz*radius < 1,
            "self-map and contraction on the complete real ball")
    small, large = Q(1, 4), Q(3, 4)
    require(f(small, a) == f(large, a) == 0 and small < radius < large, "local uniqueness only")
    # Equality has a double root. Strict contraction fails on the critical ball.
    boundary = Q(1, 2)
    require(2*k*k*lipschitz*boundary**2 == 1 and f(boundary, boundary**2) == 0
            and 2*boundary == 1, "neutral fixed point")
    for m in (2, 16, 1000):
        h = Q(1, 2*m)
        ratio = (boundary**2 - (boundary - h)**2) / h
        require(ratio == 1-h > 1-2*h, "secant tends to one")
    # Completing the square gives minimum c-1/4 at x=1/2.
    require(f(boundary, Q(17, 64)) == Q(1, 64) > 0, "no root beyond threshold")
    # Projection discards y in the system (F(x),0). Even an exact x cannot identify it.
    pairs = [(small, 0), (small, Q(1, 16))]
    require(all((f(x, a), 0) == (0, 0) and x*x+y*y < radius**2 for x, y in pairs)
            and pairs[0] != pairs[1], "hidden coordinate")
    print(f"Rigidity: radius {radius}, root {small}, second root {large}, neutral boundary, positive minimum beyond")


def comparison():
    # Quotient of triples by the two observations x+y and y+z.
    obs = [[1, 1, 0], [0, 1, 1]]
    kernel = [[1], [-1], [1]]
    section = [[1, 0], [0, 0], [0, 1]]
    require(mul(obs, section) == eye(2) and mul(obs, kernel) == [[0], [0]], "observation quotient")
    test = [[3, -2]]
    induced = mul(test, obs)
    require(mul(induced, section) == test and mul(induced, kernel) == [[0]], "unique factor")
    require(mul([[0, 1, 0]], kernel) != [[0]], "extra observation fails to descend")
    # A deliberately faulty product then rounding to the nearest 1/8,
    # then a signed elimination update. No claim about any specific run.
    exact = Q(3, 8) * Q(5, 8)
    product_error = Q(1, 32)
    computed = exact + product_error
    rounded = Q(round(8 * computed), 8)
    rounding_error = rounded - computed
    require(abs(product_error) > Q(1, 64) and 0 < abs(rounding_error) <= Q(1, 16),
            "violated product budget and bounded rounding")
    base = Q(31, 32)
    true_margin = base - 4 * exact
    held_margin = base - 4 * rounded
    require(held_margin - true_margin == -4 * (product_error + rounding_error), "signed propagation")
    require(held_margin < 0 < true_margin and
            abs(held_margin - true_margin) <= 4*(abs(product_error) + abs(rounding_error)),
            "lost positivity test")
    require(round(8 * exact) == round(8 * computed), "rounding can hide an earlier defect")
    print(f"Comparison: product defect {product_error}, rounding {rounding_error}, margin {true_margin} to {held_margin}")


def resolution():
    # Test every pair in the zero observation fibre. By linearity it
    # suffices to consider its elements against zero.
    for m in range(1, 7):
        modulus = 2**m
        for shear in range(modulus):
            div = next((i for i in range(m) if (shear >> i) & 1), m)
            for r in range(m+1):
                outputs = {shear*y % modulus for y in range(0, modulus, 2**r)}
                require(len(outputs) == 2**max(0, m-div-r), "successors of one visible cell")
                require((outputs == {0}) == (r >= m-div), "resolution threshold")
    print("Resolution: all shears and all visible bit counts through six bits")


if __name__ == "__main__":
    comparison()
    dilation()
    graph()
    slicing()
    bilinear()
    rank_chart()
    rounded_product_break()
    newton()
    resolution()
    print("PASS: independent finite examples and failure controls")
