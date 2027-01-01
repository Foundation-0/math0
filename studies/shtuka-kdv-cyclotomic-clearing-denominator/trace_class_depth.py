"""Solve trace equations in the basis (z-1)^i and measure the denominator ideal."""

from fractions import Fraction
from math import comb, gcd


def require(condition, *data):
    if not condition:
        raise ArithmeticError(data)


def predicted_depth(p, n, e):
    if p == 2:
        if n <= 3:
            return Fraction(0)
        if n == 4:
            return Fraction(1, 2)
        return Fraction(n - 3, 2) - Fraction(4, e)
    if n == 1:
        return 1 - Fraction(2, p - 1)
    extra = int(n % 2 == 0 or p % 4 == 1)
    return Fraction(n, 2) - Fraction(1, p - 1) - Fraction(extra, e)


def order(value, index, p, e):
    """Order of nonzero value * (z-1)^index in uniformizer units."""
    while value % p == 0:
        value //= p
        index += e
    return index


def solve(p, n, js):
    q = p ** n
    h = q // p
    e = q - h
    # Triangular basis change followed by the h primitive-root relations.
    powers = [tuple(comb(i, k) for k in range(e)) for i in range(e)]
    for r in range(h):
        powers.append(tuple(-sum(col) for col in zip(*powers[r:e:h])))
    units = [(u, v) for u in range(1, q) for v in range(1, q) if u*v % q == 1]
    require(len(units) == e, p, n, "units")
    claimed = predicted_depth(p, n, e) * e
    require(claimed.denominator == 1, p, n, claimed)

    for j in js:
        minimum = n * e
        content = q
        for r in range(h):
            moments = []
            for a in range(r, e, h):
                terms = [powers[(j*v - a*u) % q] for u, v in units]
                moments.append(tuple(map(sum, zip(*terms))))
            # Gram block h(pI - J) gives q times the solution via I + J.
            for k, rhs in enumerate(zip(*moments)):
                mass = sum(rhs)
                scaled = [y + mass for y in rhs]
                trace_sum = sum(scaled)
                for value, y in zip(scaled, rhs):
                    require(h * (p * value - trace_sum) == q * y,
                            p, n, r, k, j, "trace equation")
                    if value:
                        content = gcd(content, value)
                        minimum = min(minimum, order(value, k, p, e))
        # Distinct basis terms have different valuations modulo e.
        defect = n * e - minimum
        require(defect == claimed, p, n, j, "ideal", defect, claimed)
        integer = q // content
        require(integer == p ** ((defect + e - 1) // e), p, n, j, "rounding")
        require(24 * j * integer ** 2 % q == 0, p, n, j, "clearing")
        if integer > 1:
            require(24 * j * (integer // p) ** 2 % q != 0, p, n, j, "minimality")
    return int(claimed)


def main():
    total = 0
    for p, bound in ((2, 9), (3, 5), (5, 3), (7, 3), (11, 2), (13, 2),
                     (17, 2), (19, 2), (23, 1), (29, 1)):
        results = []
        for n in range(1, bound + 1):
            q = p ** n
            js = [a for a in range(1, q) if a % p] if q <= 32 else [1, q - 1]
            results.append(solve(p, n, js))
            total += len(js)
        print("p", p, "uniformizer exponents", *results)
    print("Trace equations and exact ideal verified for", total, "unit inputs")


if __name__ == "__main__":
    main()
