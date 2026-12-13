"""Integer product expansions and coefficient checks in truncated series rings."""

from collections import Counter
from math import isqrt

LIMIT = 1000
PRODUCT_LIMIT = 300
GLAISHER_LIMIT = 250
PROGRESSIONS = ((5, 4, 199), (7, 5, 142), (11, 6, 90))


def _length(limit):
    if type(limit) is not int or limit < 0:
        raise ValueError("expected a nonnegative integer truncation degree")
    return limit + 1


def _unit(limit):
    coeffs = [0] * _length(limit)
    coeffs[0] = 1
    return coeffs


def partitions(limit):
    """Expand the reciprocal product directly, without pentagonal numbers."""
    counts = _unit(limit)
    for part in range(1, limit + 1):
        for n in range(part, limit + 1):
            counts[n] += counts[n - part]
    return counts


def euler_product(limit):
    """Multiply by 1-q^part in descending order to use each factor once."""
    coeffs = _unit(limit)
    for part in range(1, limit + 1):
        for n in range(limit, part - 1, -1):
            coeffs[n] -= coeffs[n - part]
    return coeffs


def pentagonal(limit):
    coeffs = _unit(limit)
    # The smaller of the two exponents is k(3k-1)/2 for k > 0.
    last = (1 + isqrt(1 + 24 * limit)) // 6
    for k in range(1, last + 1):
        for exponent in (k * (3*k - 1) // 2, k * (3*k + 1) // 2):
            if exponent <= limit:
                coeffs[exponent] = -1 if k % 2 else 1
    return coeffs


def multiply(a, b, limit):
    """Schoolbook multiplication modulo q^(limit+1), for dense inputs."""
    result = [0] * _length(limit)
    for i, x in enumerate(a):
        if i > limit:
            break
        if x:
            for j in range(min(len(b), limit + 1 - i)):
                result[i + j] += x * b[j]
    return result


def odd_distinct(limit):
    odd = _unit(limit)
    distinct = _unit(limit)
    for k in range(1, limit + 1, 2):
        for n in range(k, limit + 1):
            odd[n] += odd[n - k]
    for k in range(1, limit + 1):
        for n in range(limit, k - 1, -1):
            distinct[n] += distinct[n - k]
    return odd, distinct


def to_distinct(parts):
    """Merge equal odd parts according to the bits of their multiplicities."""
    result = []
    counts = Counter()
    for part in parts:
        if type(part) is not int or part <= 0 or part % 2 == 0:
            raise ValueError("expected odd positive parts")
        counts[part] += 1
    for part, count in counts.items():
        for bit in range(count.bit_length()):
            if (count >> bit) & 1:
                result.append(part << bit)
    return sorted(result)


def to_odd(parts):
    """Split each distinct part into a power of two copies of its odd part."""
    seen = set()
    result = []
    for part in parts:
        if type(part) is not int or part <= 0 or part in seen:
            raise ValueError("expected distinct positive parts")
        seen.add(part)
        multiplicity = part & -part
        result.extend([part // multiplicity] * multiplicity)
    return sorted(result)


def jacobi_product(limit):
    """Coefficients in Z[z,z^-1] of the symmetric triple product.

    Each row maps Laurent exponents to their nonzero coefficients. All factors
    have positive q-degree apart from the unit, so no z cutoff is necessary.
    """
    rows = [{} for _ in range(_length(limit))]
    rows[0][0] = 1
    for degree in range(1, limit + 1):
        factors = ((1, 1), (-1, 1)) if degree % 2 else ((0, -1),)
        for shift, sign in factors:
            for n in range(limit, degree - 1, -1):
                target = rows[n]
                for power, value in rows[n - degree].items():
                    exponent = power + shift
                    new = target.get(exponent, 0) + sign * value
                    if new:
                        target[exponent] = new
                    else:
                        target.pop(exponent, None)
    return rows


def check(label, n, value, expected):
    if value != expected:
        raise ArithmeticError(f"{label} at {n}: {value!r} != {expected!r}")


def euler_records(p, product):
    last = len(p) - 1
    sparse = pentagonal(last)
    inverse = multiply(sparse, p, last)
    check("Euler product length", last, len(product), len(p))
    for n, count in enumerate(p):
        check("pentagonal", n, product[n], sparse[n])
        check("reciprocal", n, inverse[n], int(n == 0))
        yield "euler", n, {"p": count, "euler": sparse[n], "product": inverse[n]}


def progression_records(p):
    special = {}
    for modulus, offset, last in PROGRESSIONS:
        special[modulus] = offset
        for n in range(last + 1):
            index = modulus * n + offset
            quotient, residue = divmod(p[index], modulus)
            check("Ramanujan remainder", index, residue, 0)
            check("quotient", index, quotient * modulus, p[index])
            yield f"ramanujan_{modulus}", n, {
                "index": index, "p": p[index], "quotient": quotient,
            }

    # A single nonzero residue refutes the corresponding uniform claim.
    for modulus in (5, 7, 11, 13):
        for offset in range(modulus):
            if offset == special.get(modulus):
                continue
            for index in range(offset, len(p), modulus):
                residue = p[index] % modulus
                if residue:
                    yield f"obstruction_{modulus}", offset, {
                        "index": index, "p": p[index], "remainder": residue,
                    }
                    break
            else:
                raise ArithmeticError(f"missing witness for {offset} mod {modulus}")


def product_records(product):
    limit = PRODUCT_LIMIT
    cube = multiply(multiply(product, product, limit), product, limit)
    triple = jacobi_product(limit)
    for n in range(limit + 1):
        root = isqrt(n)
        expected = {-root: 1, root: 1} if root * root == n else {}
        check("Jacobi triple product", n, triple[n], expected)
        powers = sorted(triple[n])
        yield "jacobi", n, {"powers": powers, "coefficients": [triple[n][j] for j in powers]}

        m = (isqrt(8*n + 1) - 1) // 2
        rhs = (-1)**m * (2*m + 1) if m * (m + 1) == 2*n else 0
        check("triangular", n, cube[n], rhs)
        yield "triangular", n, {"cube": cube[n]}


def records():
    p = partitions(LIMIT)
    product = euler_product(LIMIT)
    yield from euler_records(p, product)
    yield from progression_records(p)
    odd, distinct = odd_distinct(GLAISHER_LIMIT)
    for n in range(GLAISHER_LIMIT + 1):
        check("odd and distinct", n, odd[n], distinct[n])
        yield "glaisher", n, {"odd": odd[n], "distinct": distinct[n]}
    yield from product_records(product)
