"""Independent checks using Sylvester spaces, box collisions and split fibres."""

from fractions import Fraction


failures_caught = set()


def challenge(label, experiment):
    try:
        experiment()
    except SystemExit as err:
        if err.code == label:
            failures_caught.add(label)
            return
        raise
    raise SystemExit("invalid fixture survived: " + label)


# Sparse univariate arithmetic. Test ideal membership by column spans.
def collect(terms):
    values = {}
    for power, weight in terms:
        values[power] = values.get(power, Fraction()) + weight
    return {n: val for n, val in values.items() if val}


def convolution(f, g):
    return collect((r + s, x * y) for r, x in f.items() for s, y in g.items())


def determinant(f, g):
    return collect((r + s - 1, x * y * (s - r))
                   for r, x in f.items() for s, y in g.items() if r != s)


def eliminate(columns):
    basis = {}
    for col in columns:
        while col:
            key = max(col)
            if key not in basis:
                basis[key] = col
                break
            pivot = basis[key]
            scalar = Fraction(col[key], pivot[key])
            col = collect([*col.items()] + [(i, -scalar * c) for i, c in pivot.items()])
    return len(basis)


def gcd_degree(f, g, member=None):
    if not g:
        return max(f)
    size = max(f) + max(g)
    # Shifts of f up to degree deg(g)-1 and conversely.
    columns = []
    for poly in (f, g):
        for shift in range(size - max(poly)):
            columns.append({i + shift: c for i, c in poly.items()})
    rank = eliminate(columns)
    if member and eliminate(columns + [member]) > rank:
        raise SystemExit("Wronskian outside derivative ideal")
    return size - rank


def excess(poly, w=None):
    diff = {e - 1: v * e for e, v in poly.items() if e}
    return gcd_degree(poly, diff, w)


def test_triple(triple, radical, sharp=True):
    a, b, c = triple
    if not all(triple) or collect([*a.items(), *b.items()]) != c:
        raise SystemExit("invalid polynomial identity")
    if gcd_degree(a, b):
        raise SystemExit("coprime")
    w = determinant(a, b)
    if not w or determinant(a, c) != w or determinant(c, b) != w:
        raise SystemExit("Wronskian identity failed")
    full = convolution(a, convolution(b, c))
    defect = excess(full, w)
    if max(full) - defect != radical:
        raise SystemExit("radical")
    if sum(map(excess, triple)) != defect or max(w) < defect:
        raise SystemExit("incompatible gcd degrees")
    for excluded in triple:
        largest_possible = max(full) - max(excluded) - 1
        if max(w) > largest_possible or max(excluded) >= radical:
            raise SystemExit("Wronskian bound failed")
    if sharp and max(map(max, triple)) != radical - 1:
        raise SystemExit("claimed equality failed")


def degree_obstruction(power, dimensions):
    if power * max(dimensions) + 1 <= sum(dimensions):
        raise SystemExit("exponent")


def abc_tests():
    unit = {0: 1}
    for k in range(8, 0, -1):
        test_triple(({k: 1}, unit, {0: 1, k: 1}), 1 + k)
    inv = Fraction(1, 7)
    triple = ({2: inv, 1: -2 * inv, 0: inv},
              {1: 4 * inv}, {2: inv, 1: 2 * inv, 0: inv})
    test_triple(triple, 3)
    test_triple(({4: 1, 2: -2, 0: 1}, {2: 4}, {4: 1, 2: 2, 0: 1}), 5)
    challenge("radical", lambda: test_triple(triple, 2))
    challenge("coprime", lambda: test_triple(({1: 1}, {2: 1}, {1: 1, 2: 1}), 2))
    challenge("exponent", lambda: degree_obstruction(2, [2, 1, 2]))
    samples = 0
    for code in range(1, 125):
        dims = [code // place % 5 for place in (1, 5, 25)]
        for exp in range(8, 2, -1):
            degree_obstruction(exp, dims)
            samples += 1
    return samples


# Use exact Horner substitution T -> T+x, with descending coefficients.
def translate(seq, x):
    result = []
    for digit in seq:
        raised = result + [digit]
        for j, val in enumerate(result, start=1):
            raised[j] += x * val
        result = raised
    return result


def roots_check(seq, specifications):
    if not any(seq):
        raise SystemExit("zero")
    left = len(seq) - 1
    seen = set()
    for value, order in specifications:
        if value in seen:
            raise SystemExit("duplicate")
        seen.add(value)
        if any(translate(seq, value)[-order:]):
            raise SystemExit("jet")
        left -= order
    if left != 0:
        raise SystemExit("expected saturated degree")


def collision(base, dimension, image):
    table = {}
    for number in range(base ** dimension):
        digits = tuple((number // base ** h) % base for h in range(dimension))
        out = image(*digits)
        if out in table:
            diff = [(t - s) % base for t, s in zip(digits, table[out])]
            if not any(diff) or any(image(*diff)):
                raise SystemExit("bad collision difference")
            return
        table[out] = digits
    raise SystemExit("full rank")


def kernel_tests():
    data = [(2, 1), (Fraction(1, 2), 3), (-1, 2)]
    polynomial = {0: 1}
    for root, copies in data:
        for _ in range(copies):
            polynomial = convolution({0: -root, 1: 1}, polynomial)
    coefficients = [polynomial.get(key, 0) for key in reversed(range(7))]
    roots_check(coefficients, data)
    challenge("zero", lambda: roots_check([0] * 7, data))
    challenge("duplicate", lambda: roots_check(coefficients, data * 2))
    challenge("jet", lambda: roots_check(coefficients[::-1], data))
    for base in [7, 5, 3, 2]:
        for index in range(base ** 3):
            u, v, w = index % base, index // base % base, index // base ** 2

            def transform(s, t, r):
                return ((s * u + t * v + r * w) % base,
                        (s * w + t * u + r * v) % base)

            collision(base, 3, transform)
    challenge("full rank", lambda: collision(3, 2, lambda x, y: (x, y)))


def block_tests():
    # For a symmetric [[u,v],[v,u]] the two eigenvalues are u+v,u-v.
    spectrum = [(4, 2), (3, 7), (6, 2)]

    def minimum(c):
        if any(value < c for pair in spectrum for value in pair):
            raise SystemExit("floor")

    minimum(2)
    challenge("floor", lambda: minimum(3))

    def reconstruct(pairs):
        cols = []
        for i, (u, v) in enumerate(pairs):
            mean, diff = Fraction(u + v, 2), Fraction(u - v, 2)
            for column in ([mean, diff], [diff, mean]):
                cols.append([0] * (2 * i) + column + [0] * (4 - 2 * i))
        return cols

    before = reconstruct(spectrum)
    spectrum[1] = (12, 4)
    minimum(2)
    after = reconstruct(spectrum)
    if any(before[i] != after[i] for i in (0, 1, 4, 5)):
        raise SystemExit("off-site update")
    def feasible(mass, cost, cap):
        if mass < 0 or mass + cost > cap:
            raise SystemExit("trap")

    feasible(Fraction(2, 5), 7, 8)
    challenge("trap", lambda: feasible(Fraction(1, 7), 8, 8))
    for order in range(1, 5):
        for support in range(8):
            for degree in range(10):
                # Signed defect budget permits a non-negative integer iff
                # its maximum permissible value is itself non-negative.
                if (degree - support * order >= 0) != (support <= degree // order):
                    raise SystemExit("inconsistent signed defect")


def encode(p, table):
    folded = {}
    for block, slot, entry in table:
        address = block * p + slot
        if address in folded or divmod(address, p) != (block, slot):
            raise SystemExit("overlap")
        folded[address] = entry
    return [folded.get(n, 0) for n in range(max(folded), -1, -1)]


def residue_jets(coefs, modulus, locations):
    for value in locations:
        shifted = translate(coefs, value)
        if any(t % modulus for t in shifted[-3:]) or shifted[-4] % modulus == 0:
            raise SystemExit("Frobenius jet")


def split_bound(xs, modulus):
    # Multiply descending by X-r three times at each split fibre.
    seq = [1]
    for r in xs * 3:
        seq = [(t - r * s) % modulus for t, s in zip(seq + [0], [0] + seq)]
    packed = []
    for n, val in enumerate(reversed(seq)):
        block, slot = divmod(n, modulus)
        if val:
            packed.append((block, slot, val))
    if encode(modulus, packed) != seq or seq[0] % modulus != 1:
        raise SystemExit("lost monic term")
    residue_jets(seq, modulus, xs)
    height = len(seq) - 1
    if height != len(set(xs)) * 3:
        raise SystemExit("wrong height")
    return height


def confirm_size(actual, reference, radius_squared, centre):
    if actual != reference:
        raise SystemExit("count")
    if abs(actual - centre) ** 2 > radius_squared:
        raise SystemExit("bracket")


def double_covers():
    challenge("overlap", lambda: encode(7, [(1, 0, 1), (0, 7, -1)]))
    challenge("Frobenius jet", lambda: residue_jets([1, -3, 3, 0], 7, [1]))
    challenge("count", lambda: confirm_size(19, 20, 52, 14))
    challenge("bracket", lambda: confirm_size(22, 22, 52, 14))
    records = []
    for g, references in [(1, {5: 8, 7: 8, 11: 12, 13: 20, 17: 20, 19: 20, 23: 24}),
                          (2, {7: 8, 11: 12})]:
        for q, ref in references.items():
            # Both primality and smoothness follow from invertibility tests
            # in these odd residue rings, since f=X(X^(2g)-a).
            slope = 25 if g == 1 and q != 5 else 1
            if q % 2 == 0 or (slope * 2 * g) % q == 0:
                raise SystemExit("bad reduction")
            squares = {}
            for y in range(1, q):
                if not any(y * z % q == 1 for z in range(1, q)):
                    raise SystemExit("non-field")
                squares[y ** 2 % q] = squares.get(y ** 2 % q, 0) + 1
            if set(squares.values()) != {2}:
                raise SystemExit("inconsistent fibres")
            multiplier = min(set(range(1, q)).difference(squares))
            untwisted, twist, branch = [], [], []
            for x in range(q):
                value = x * (pow(x, 2 * g, q) - slope) % q
                if value == 0:
                    branch.append(x)
                elif value in squares:
                    untwisted.append(x)
                else:
                    twist.append(x)
                if value and ((value * multiplier % q in squares) == (value in squares)):
                    raise SystemExit("twist partition failed")
            if len(branch) != 3:
                raise SystemExit("unexpected ramification")
            direct, dual = split_bound(untwisted, q), split_bound(twist, q)
            centre = q + 1
            radius = (2 * g) ** 2 * q
            points = centre + len(untwisted) - len(twist)
            other = centre + len(twist) - len(untwisted)
            if (len(untwisted) - len(twist)) ** 2 > 4 * q:
                raise SystemExit("stronger sample inequality failed")
            confirm_size(points, ref, radius, centre)
            confirm_size(other, 2 * centre - ref, radius, centre)
            if 3 * (points - 4) > 2 * direct or 3 * (other - 4) > 2 * dual:
                raise SystemExit("certificate budget exceeded")
            records.append((g, q, points, other, direct, dual))
    return records


def audit():
    kernel_tests()
    cases = abc_tests()
    block_tests()
    data = double_covers()
    print("PASS kernels=Q+Fp Mason=10", "Fermat_degree_cases=" + str(cases), "block_floor=2")
    print("genus", "p", "count", "twist", "degree", "twist_degree")
    for record in data:
        print(*record)
    print("REJECTED " + ", ".join(sorted(failures_caught)))


if __name__ == '__main__':
    audit()
