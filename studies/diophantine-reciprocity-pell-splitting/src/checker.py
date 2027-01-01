"""Exact integer certificate checker.

This is the Python twin of `lean/DiophantineReciprocity/Certificates.lean`. Conditions are
tested in the same order and refusals carry the same fault codes. Only integers are used.
"""

OTHER = "other"

KINDS = {
    "cf_convergent": "cfConvergent",
    "pell_positive": "pellPositive",
    "pell_negative": "pellNegative",
    "neg_pell_obstruction": "negPellObstruction",
    "quadratic_reciprocity_witness": "reciprocity",
    "gaussian_split": "gaussianSplit",
    "eisenstein_split": "eisensteinSplit",
    "sum_of_squares_obstruction": "squaresObstruction",
}

FAULTS = (
    "unknownKind", "fieldCount", "fieldType", "cfLength", "cfQuotient", "cfNumerator",
    "cfDenominator", "cfSign", "pellDiscriminant", "pellBase", "pellExponent", "pellParity",
    "pellPower", "badMode", "unusedField", "obstructionFactor", "obstructionResidue",
    "obstructionDivisor", "primeTooLarge", "notPrime", "trialBound", "evenPrime",
    "equalPrimes", "latticeSumFirst", "latticeSumSecond", "symbolFirst", "symbolSecond",
    "splitNorm", "formExponent", "formValue",
)

FIELD_COUNT = {
    "cf_convergent": 4, "pell_positive": 6, "pell_negative": 6, "neg_pell_obstruction": 4,
    "quadratic_reciprocity_witness": 8, "gaussian_split": 4, "eisenstein_split": 4,
    "sum_of_squares_obstruction": 4,
}


def is_int(value):
    """True for integers. Booleans are not integers here."""
    return type(value) is int


def classify(value):
    """Name the shape of a field: an integer, a list of integers, or anything else."""
    if is_int(value):
        return "int"
    if type(value) is list and all(is_int(item) for item in value):
        return "ints"
    return OTHER


def first_fault(conditions):
    """Fault of the first failing condition. Later conditions are not evaluated."""
    for holds, fault in conditions:
        if not holds():
            return fault
    return None


def continuant_matrix(quotients):
    """Product of the matrices (t 1; 1 0)."""
    a, b, c, d = 1, 0, 0, 1
    for t in quotients:
        a, b, c, d = a * t + b, a, c * t + d, c
    return a, b, c, d


def pell_norm(d, x, y):
    return x * x - d * y * y


def pell_power(d, u, v, n):
    x, y = 1, 0
    for _ in range(n):
        x, y = u * x + d * v * y, u * y + v * x
    return x, y


def no_divisor_up_to(p, s):
    return all(p % k != 0 for k in range(2, s + 1))


def lattice_sum(p, a):
    """Sum of the integer parts of a*k/p over 1 <= k <= (p-1)/2."""
    return sum(a * k // p for k in range(1, (p - 1) // 2 + 1))


def sign_of(n):
    return 1 if n % 2 == 0 else -1


def prime_conditions(p, s):
    return [
        (lambda: p >= 2, "notPrime"),
        (lambda: 0 <= s <= 2000 and s < p < (s + 1) * (s + 1), "trialBound"),
        (lambda: no_divisor_up_to(p, s), "notPrime"),
    ]


def cf_conditions(quotients, p, q, sign):
    def matrix():
        return continuant_matrix(quotients)

    def determinant():
        a, b, c, d = matrix()
        return a * d - b * c

    return [
        (lambda: 1 <= len(quotients) <= 64, "cfLength"),
        (lambda: all(t >= 1 for t in quotients[1:]), "cfQuotient"),
        (lambda: matrix()[0] == p, "cfNumerator"),
        (lambda: matrix()[2] == q, "cfDenominator"),
        (lambda: determinant() == sign, "cfSign"),
    ]


def pell_positive_conditions(d, u, v, n, x, y):
    return [
        (lambda: d >= 2, "pellDiscriminant"),
        (lambda: u > 1 and v > 0 and pell_norm(d, u, v) == 1, "pellBase"),
        (lambda: 1 <= n <= 64, "pellExponent"),
        (lambda: pell_power(d, u, v, n) == (x, y), "pellPower"),
    ]


def pell_negative_conditions(d, u, v, n, x, y):
    return [
        (lambda: d >= 2, "pellDiscriminant"),
        (lambda: u > 0 and v > 0 and pell_norm(d, u, v) == -1, "pellBase"),
        (lambda: 1 <= n <= 64, "pellExponent"),
        (lambda: n % 2 == 1, "pellParity"),
        (lambda: pell_power(d, u, v, n) == (x, y), "pellPower"),
    ]


def neg_pell_conditions(d, mode, w, s):
    if mode == 0:
        return [
            (lambda: d == 4 * w, "obstructionFactor"),
            (lambda: s == 0, "unusedField"),
        ]
    if mode == 1:
        return prime_conditions(w, s) + [
            (lambda: w % 4 == 3, "obstructionResidue"),
            (lambda: d % w == 0, "obstructionDivisor"),
        ]
    return [(lambda: False, "badMode")]


def reciprocity_conditions(p, s, q, t, pq, qp, sum1, sum2):
    return (
        [(lambda: p <= 2000 and q <= 2000, "primeTooLarge")]
        + prime_conditions(p, s)
        + prime_conditions(q, t)
        + [
            (lambda: p != 2 and q != 2, "evenPrime"),
            (lambda: p != q, "equalPrimes"),
            (lambda: lattice_sum(p, q) == sum1, "latticeSumFirst"),
            (lambda: lattice_sum(q, p) == sum2, "latticeSumSecond"),
            (lambda: sign_of(sum2) == pq, "symbolFirst"),
            (lambda: sign_of(sum1) == qp, "symbolSecond"),
        ]
    )


def gaussian_conditions(p, s, a, b):
    return prime_conditions(p, s) + [(lambda: a * a + b * b == p, "splitNorm")]


def eisenstein_conditions(p, s, a, b):
    return prime_conditions(p, s) + [(lambda: a * a + a * b + b * b == p, "splitNorm")]


def squares_conditions(n, mode, a, b):
    if mode == 2:
        return [
            (lambda: a >= 0 and n == 4 * a + 3, "obstructionResidue"),
            (lambda: b == 0, "unusedField"),
        ]
    if mode == 3:
        return [
            (lambda: 0 <= a <= 64, "formExponent"),
            (lambda: b >= 0 and n == 4 ** a * (8 * b + 7), "formValue"),
        ]
    return [(lambda: False, "badMode")]


CONDITIONS = {
    "cf_convergent": cf_conditions,
    "pell_positive": pell_positive_conditions,
    "pell_negative": pell_negative_conditions,
    "neg_pell_obstruction": neg_pell_conditions,
    "quadratic_reciprocity_witness": reciprocity_conditions,
    "gaussian_split": gaussian_conditions,
    "eisenstein_split": eisenstein_conditions,
    "sum_of_squares_obstruction": squares_conditions,
}


def check(kind, fields):
    """Return None when the certificate is accepted and a fault code otherwise."""
    if type(kind) is not str or kind not in CONDITIONS:
        return "unknownKind"
    if len(fields) != FIELD_COUNT[kind]:
        return "fieldCount"
    shapes = [classify(value) for value in fields]
    wanted = ["int"] * len(fields)
    if kind == "cf_convergent":
        wanted[0] = "ints"
    if shapes != wanted:
        return "fieldType"
    return first_fault(CONDITIONS[kind](*fields))
