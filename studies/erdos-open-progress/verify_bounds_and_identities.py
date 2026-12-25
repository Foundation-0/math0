"""Compare the two integer bounds for Erdős 616 and check finite matrix identities."""


def check(actual, expected, label):
    if actual != expected:
        raise ValueError(f"{label}: got {actual}, expected {expected}")


def compare_bounds():
    scale = 10**8
    denominator = 5 * scale + 1

    def bounds(r):
        return (r + 4) // 5, ((r + 2) * scale + denominator - 1) // denominator

    # Write r = 5m + j, 1 <= j <= 5. The first bound is m + 1.
    # The second is at most m iff m >= (j + 2) * scale.
    crossings = []
    for j in range(1, 6):
        m = (j + 2) * scale
        r = 5 * m + j
        check(bounds(r - 5), (m, m), f"preceding value for j={j}")
        check(bounds(r), (m + 1, m), f"first improvement for j={j}")
        crossings.append(r)
    check(min(crossings), 1_500_000_001, "first strict improvement")
    check(bounds(10), (2, 3), "strict improvement at r = 10")
    check(bounds(1_500_000_000), (300_000_000, 300_000_000), "last r before crossover")
    check(3 * denominator < 16 * scale and 5 * scale < denominator, True, "coefficient order")
    print("First smaller ceiling by residue j=1..5:", *crossings)


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def multiply(a, b):
    return [[sum(x * y for x, y in zip(row, col, strict=True))
             for col in zip(*b, strict=True)] for row in a]


def scale(k, a):
    return [[k * x for x in row] for row in a]


def characteristic(a):
    """Coefficients of det(xI - A), highest first, by the trace recurrence."""
    n = len(a)
    coeffs = [1]
    b = identity(n)
    for k in range(1, n + 1):
        b = multiply(a, b)
        c, remainder = divmod(-sum(b[i][i] for i in range(n)), k)
        check(remainder, 0, f"integrality at degree {n-k}")
        coeffs.append(c)
        for i in range(n):
            b[i][i] += c
    return coeffs


def polynomial_product(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return result


def cycles():
    for n, factor in [(5, [1, 1, -1]), (7, [1, 1, -2, -1])]:
        a = [[int((i - j) % n in (1, n - 1)) for j in range(n)] for i in range(n)]
        expected = polynomial_product([1, -2], polynomial_product(factor, factor))
        check(characteristic(a), expected, f"C{n} characteristic polynomial")
        # For a monic quadratic or cubic with constant term ±1, test both possible roots.
        for x in (-1, 1):
            check(sum(c * x**i for i, c in enumerate(reversed(factor))) != 0,
                  True, f"C{n} irreducibility")
        if n == 5:
            square = multiply(a, a)
            check([[square[i][j] + a[i][j] - int(i == j) for j in range(n)]
                   for i in range(n)], [[1] * n for _ in range(n)], "A² + A - I = J")
        print(f"C{n} characteristic coefficients:", *expected)


def lattices_and_hadamard():
    # Rows of symmetric basis matrices for FCC and twice its dual BCC.
    u = [[0, 1, 1], [1, 0, 1], [1, 1, 0]]
    v = [[-1, 1, 1], [1, -1, 1], [1, 1, -1]]
    fcc, bcc = multiply(u, u), multiply(v, v)
    check(multiply(u, v), scale(2, identity(3)), "dual bases")
    check(multiply(fcc, bcc), scale(4, identity(3)), "FCC times scaled BCC")

    h = [[(-1)**((i & j).bit_count()) for j in range(4)] for i in range(4)]
    f = [identity(4)[i ^ 1] for i in range(4)]
    p = [[1, 2, 1, 0], [1, 0, -1, 2], [1, 0, 1, 0], [1, 0, -1, 0]]
    check(multiply(h, h), scale(4, identity(4)), "Hadamard square")
    check(multiply(h, p), scale(2, multiply(p, f)), "H4 P = 2 P F")
    check(abs(characteristic(p)[-1]), 8, "absolute determinant of P")
    print("FCC times scaled BCC = 4I, H4 P = 2 P F, |det P| = 8")


if __name__ == "__main__":
    compare_bounds()
    cycles()
    lattices_and_hadamard()
