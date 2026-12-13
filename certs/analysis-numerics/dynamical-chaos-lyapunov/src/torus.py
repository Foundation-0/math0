"""Integer torus automorphisms and exact half-open Baker partitions.

Matrices are flat tuples in row-major order acting on column vectors.
"""

from fractions import Fraction
from math import gcd

CAT = (2, 1, 1, 1)
INVERSE = (1, -1, -1, 2)
IDENTITY = (1, 0, 0, 1)
FIBONACCI = (1, 1, 1, 0)
PARTITIONS = (1, 2, 3, 4, 8, 16)
KINDS = frozenset({"area", "split", "cat", "baker", "collision"})


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _mul(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return a*e + b*g, a*f + b*h, c*e + d*g, c*f + d*h


def _mod(matrix, n):
    return tuple(value % n for value in matrix)


def _power(matrix, exponent, n):
    result = IDENTITY
    while exponent:
        if exponent & 1:
            result = _mod(_mul(result, matrix), n)
        matrix = _mod(_mul(matrix, matrix), n)
        exponent //= 2
    return result


def cat_power(steps, n):
    """Return A**steps modulo n, allowing negative steps via the integer inverse."""
    _require(type(n) is int and n >= 2, "expected an integer modulus >= 2")
    _require(type(steps) is int, "expected an integer exponent")
    return _power(CAT if steps >= 0 else INVERSE, abs(steps), n)


def pisano_period(n):
    """First return of (0,1) under (a,b) -> (b,a+b) modulo n."""
    _require(type(n) is int and n >= 2, "expected an integer modulus >= 2")
    a, b = 0, 1
    for k in range(1, n*n + 1):
        a, b = b, (a + b) % n
        if (a, b) == (0, 1):
            return k
    raise ArithmeticError("no return of a permutation on n² states")


def cat_order(n):
    """First simultaneous return of both basis vectors on the grid."""
    _require(type(n) is int and n >= 2, "expected an integer modulus >= 2")
    matrix = IDENTITY
    # A is the square of the Fibonacci matrix, whose order is at most n².
    for k in range(1, n*n + 1):
        matrix = _mod(_mul(matrix, CAT), n)
        if matrix == IDENTITY:
            return k
    raise ArithmeticError("cat recurrence bound exceeded")


def _prime_factors(number):
    divisor = 2
    while divisor*divisor <= number:
        if number % divisor == 0:
            yield divisor
            while number % divisor == 0:
                number //= divisor
        divisor += 1
    if number > 1:
        yield number


def _verify_order(matrix, n, order):
    _require(1 <= order <= n*n, "order outside recurrence bound")
    _require(_power(matrix, order, n) == IDENTITY, "failed grid recurrence")
    for prime in _prime_factors(order):
        _require(_power(matrix, order // prime, n) != IDENTITY, "nonminimal order")


def _verify_area(matrix, inverse):
    a, b, c, d = matrix
    _require(matrix == CAT and a*d - b*c == 1, "wrong cat matrix or determinant")
    _require(_mul(matrix, inverse) == _mul(inverse, matrix) == IDENTITY,
             "invalid integer inverse")
    form = (0, 1, -1, 0)
    _require(_mul((a, c, b, d), _mul(form, matrix)) == form,
             "symplectic form changed")


def _verify_split(a, b, d, e, u, v, w):
    """Check λ=(a+b√d)/e, s=(u+v√d)/w and their conjugates simultaneously."""
    _require((d, e, w) == (5, 2, 2), "expected canonical quadratic coordinates")
    _require(2*a == 3*e and a*a - d*b*b == e*e, "incorrect trace or norm")
    # The expanding root exceeds one. Its reciprocal is positive and below one.
    _require(a > e and b > 0, "incorrect ordering of eigenvalues")
    # λ = ((1 + √5)/2)² and the other eigenvalue is its conjugate.
    _require((4*a, 4*b) == ((1+d)*e, 2*e), "incorrect golden ratio square")
    # In the basis (1, √d), check both coordinates of A(1,s) = λ(1,s).
    _require(((2*w + u)*e, v*e) == (a*w, b*w), "wrong first coordinate")
    _require(((w + u)*e, v*e) == (a*u + d*b*v, a*v + b*u),
             "wrong second coordinate")
    _require(v != 0, "coincident eigendirections")


def _unit_square(x, y):
    _require(all(type(t) in (int, Fraction) and 0 <= t < 1 for t in (x, y)),
             "expected rational coordinates in [0,1)")
    return Fraction(x), Fraction(y)


def baker(x, y):
    """Stretch horizontally, cut in two and stack the right half on top."""
    x, y = _unit_square(x, y)
    branch = int(2*x)
    return 2*x - branch, (y + branch)/2


def baker_inverse(u, v):
    """Undo the stacking, assigning the common boundary to the upper strip."""
    u, v = _unit_square(u, v)
    branch = int(2*v)
    return (u + branch)/2, 2*v - branch


def _verify_partition(n, total, lower, upper):
    _require(n in PARTITIONS, "unsupported partition")
    images = set()
    counts = [0, 0]
    # Each half-open cell of size 1/(2n) by 1/n lies in a single branch.
    # Its image has size 1/n by 1/(2n), with the same area.
    for x in range(2*n):
        branch, u = divmod(x, n)
        for y in range(n):
            v = y + n*branch
            strip, row = divmod(v, n)
            _require(strip in (0, 1) and (u + strip*n, row) == (x, y),
                     "partition inverse failed")
            images.add((u, v))
            counts[strip] += 1
    _require(total == len(images) == 2*n*n and counts == [lower, upper] == [n*n]*2,
             "wrong partition or strip counts")


def _verify_collision(matrix, n, x, y):
    a, b, c, d = matrix
    _require(matrix == (2, 0, 0, 1) and n == 6, "wrong collision example")
    _require(gcd(a*d - b*c, n) != 1, "determinant is a unit")
    _require(0 <= x < n and 0 <= y < n and (x, y) != (0, 0),
             "expected a distinct grid point")
    _require((a*x + b*y) % n == (c*x + d*y) % n == 0, "no collision with zero")


def records():
    """Yield area, spectral, finite grid, partition and obstruction certificates."""
    yield ("area", *CAT, *INVERSE)
    yield ("split", 3, 1, 5, 2, -1, 1, 2)
    for n in range(2, 65):
        yield ("cat", n, cat_order(n), pisano_period(n))
    for n in PARTITIONS:
        yield ("baker", n, 2*n*n, n*n, n*n)
    yield ("collision", 2, 0, 0, 1, 6, 3, 0)


def verify(row):
    """Validate a single certificate, raising ValueError on any failed check."""
    _require(type(row) is tuple and row and type(row[0]) is str
             and all(type(value) is int for value in row[1:]), "invalid record")
    kind, values = row[0], row[1:]
    if kind == "area" and len(values) == 8:
        _verify_area(values[:4], values[4:])
    elif kind == "split" and len(values) == 7:
        _verify_split(*values)
    elif kind == "cat" and len(values) == 3:
        n, period, pisano = values
        _require(2 <= n <= 64, "grid outside certified range")
        _require(_mul(FIBONACCI, FIBONACCI) == CAT, "incorrect Fibonacci square")
        _verify_order(CAT, n, period)
        _verify_order(FIBONACCI, n, pisano)
        _require(period == pisano // gcd(pisano, 2), "inconsistent grid periods")
    elif kind == "baker" and len(values) == 4:
        _verify_partition(*values)
    elif kind == "collision" and len(values) == 7:
        _verify_collision(values[:4], *values[4:])
    else:
        raise ValueError("unknown torus record or invalid arity")
