#!/usr/bin/env python3
"""Independent exact rational checks of the DAZE local and inlet identities."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product


@dataclass(frozen=True)
class Gaussian:
    re: F = F(0)
    im: F = F(0)

    def __post_init__(self):
        object.__setattr__(self, "re", F(self.re))
        object.__setattr__(self, "im", F(self.im))

    def __add__(self, other):
        return Gaussian(self.re + other.re, self.im + other.im)

    def __neg__(self):
        return Gaussian(-self.re, -self.im)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        return Gaussian(self.re * other.re - self.im * other.im,
                        self.re * other.im + self.im * other.re)

    def conjugate(self):
        return Gaussian(self.re, -self.im)

    def norm_sq(self):
        return self.re * self.re + self.im * self.im

    def __truediv__(self, other):
        denominator = other.norm_sq()
        if denominator == 0:
            raise RuntimeError("Gaussian rational division by zero")
        numerator = self * other.conjugate()
        return Gaussian(numerator.re / denominator, numerator.im / denominator)


ZERO, ONE, I = Gaussian(), Gaussian(1), Gaussian(0, 1)
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19)
SIGMAS = tuple(F(k, 2) for k in range(-2, 7))
PHASES = (ONE, -ONE, I, -I, Gaussian(F(3, 5), F(4, 5)),
          Gaussian(F(-5, 13), F(12, 13)))


def check(condition, context):
    if not condition:
        raise RuntimeError(context)


def sign(value):
    return (value > 0) - (value < 0)


def check_mobius():
    count = 0
    for r, re, im in product(
        (F(k, 5) for k in range(-4, 5)),
        (F(k, 3) for k in range(-4, 5)),
        (F(k, 4) for k in range(-3, 4)),
    ):
        z, r_complex = Gaussian(re, im), Gaussian(r)
        den = ONE - r_complex * z
        if den == ZERO:
            continue
        theta = (z - r_complex) / den
        check(1 - theta.norm_sq() ==
              (1 - r*r) * (1 - z.norm_sq()) / den.norm_sq(),
              f"Julia identity at r={r}, z={z}")
        count += 1
    return count


def check_prime_cells():
    count = 0
    for p, sigma in product(PRIMES, SIGMAS):
        # The squared half-density modulus is rational for every 2*sigma
        # integral. For integral sigma, w=p^(-s) is Gaussian rational with
        # a rational unit phase. Scaling the numerator by sqrt(p) gives
        # |Theta|^2 = |p*w-1|^2 / (p*|1-w|^2).
        z_sq = F(p) ** int(1 - 2*sigma)
        if sigma.denominator == 1:
            for phase in PHASES:
                w = Gaussian(F(p) ** (-int(sigma))) * phase
                den = ONE - w
                if den == ZERO:
                    continue
                theta_sq = (Gaussian(p) * w - ONE).norm_sq() / (p * den.norm_sq())
                rhs = (1 - F(1, p)) * (1 - z_sq) / den.norm_sq()
                check(p * w.norm_sq() == z_sq, "Half-density scaling")
                check(1 - theta_sq == rhs, f"Prime Julia identity {p}, {sigma}, {phase}")
                check(sign(1 - theta_sq) == sign(sigma - F(1, 2)),
                      "Prime Julia defect sign")
                check((ONE - w / Gaussian(p)) / den ==
                      ONE + Gaussian(1 - F(1, p)) * w / den,
                      "Compensated seam identity")
                count += 1
        else:
            # z=i*p^(1/2-sigma) is Gaussian rational, r=1/sqrt(p).
            # Orthogonality of the real and imaginary components eliminates
            # the irrational cross term exactly in both squared norms.
            z = Gaussian(0, F(p) ** int(F(1, 2) - sigma))
            check(z.norm_sq() == z_sq, "Half-density square at half-integer sigma")
            num_sq = z.norm_sq() + F(1, p)
            den_sq = 1 + z.norm_sq() / p
            theta_sq = num_sq / den_sq
            check(1 - theta_sq == (1 - F(1, p)) * (1 - z_sq) / den_sq,
                  f"Prime orthogonal-phase Julia identity {p}, {sigma}")
            check(sign(1 - theta_sq) == sign(sigma - F(1, 2)),
                  "Half-integer Julia defect sign")
            count += 1
    return count


def identity(size):
    return [[ONE if row == col else ZERO for col in range(size)]
            for row in range(size)]


def matrix_add(left, right):
    return [[a + b for a, b in zip(row_a, row_b)]
            for row_a, row_b in zip(left, right)]


def matrix_scale(scalar, matrix):
    return [[scalar * entry for entry in row] for row in matrix]


def matrix_mul(left, right):
    return [[sum((a * b for a, b in zip(row, col)), ZERO)
             for col in zip(*right)] for row in left]


def adjoint(matrix):
    return [[entry.conjugate() for entry in col] for col in zip(*matrix)]


def matvec(matrix, vector):
    return [sum((a * b for a, b in zip(row, vector)), ZERO) for row in matrix]


def determinant(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    result = ZERO
    for col, entry in enumerate(matrix[0]):
        minor = [row[:col] + row[col+1:] for row in matrix[1:]]
        term = entry * determinant(minor)
        result = result + (term if col % 2 == 0 else -term)
    return result


def inverse(matrix):
    size = len(matrix)
    rows = [row[:] + unit for row, unit in zip(matrix, identity(size))]
    for col in range(size):
        pivot = next((row for row in range(col, size) if rows[row][col] != ZERO), None)
        if pivot is None:
            raise RuntimeError("Singular matrix in inverse")
        rows[col], rows[pivot] = rows[pivot], rows[col]
        divisor = rows[col][col]
        rows[col] = [entry / divisor for entry in rows[col]]
        for row in range(size):
            if row != col:
                factor = rows[row][col]
                rows[row] = [a - factor*b for a, b in zip(rows[row], rows[col])]
    return [row[size:] for row in rows]


def norm_sq(vector):
    return sum((entry.norm_sq() for entry in vector), F(0))


def check_currents():
    count = 0
    # Include sparse states, Gaussian phases and support at every test prime.
    states = [[Gaussian(k+1, F(1, k+2)) for k in range(len(PRIMES))]]
    states += [[Gaussian(1, F(1, 3)) if j == k else ZERO
                for j in range(len(PRIMES))] for k in range(len(PRIMES))]
    for sigma, eta in product(SIGMAS, states):
        terms = [(1 - F(p)**int(1 - 2*sigma)) * entry.norm_sq()
                 for p, entry in zip(PRIMES, eta)]
        expected = sign(sigma - F(1, 2))
        for term, entry in zip(terms, eta):
            check(sign(term) == (expected if entry != ZERO else 0),
                  f"Per-prime current sign at {sigma}")
        check(norm_sq(eta) > 0, "Nonzero current witness")
        check(sign(sum(terms)) == expected, f"Total current sign at {sigma}")
        count += 1
    return count


def check_cayley():
    count = 0
    for size in (2, 3):
        # Hermitian strictly diagonally dominant Q0, with complex off-diagonals.
        q0 = [[Gaussian(row + 3) if row == col else
               Gaussian(F(1, 3), F(col-row, 4))
               for col in range(size)] for row in range(size)]
        unit = identity(size)
        check(adjoint(q0) == q0, "Hermitian Cayley parameter")
        plus = matrix_add(unit, matrix_scale(I, q0))
        minus = matrix_add(unit, matrix_scale(-I, q0))
        w = matrix_mul(minus, inverse(plus))
        check(matrix_mul(adjoint(w), w) == unit, "Cayley isometry")
        check(matrix_mul(w, adjoint(w)) == unit, "Cayley unitarity")
        eta = [Gaussian(F(k+1, 2), F(1, k+2)) for k in range(size)]
        # For half-odd-integer sigma each propagation multiplier is rational
        # times a unit phase, so the entire WZ action is Gaussian rational.
        for sigma in (F(-1, 2), F(1, 2), F(3, 2), F(5, 2)):
            propagated = [Gaussian(F(p)**int(F(1, 2)-sigma)) * phase * entry
                          for p, phase, entry in zip(PRIMES[:size], PHASES, eta)]
            returned = matvec(w, propagated)
            check(norm_sq(returned) == norm_sq(propagated), "Cayley norm preservation")
            balance = sum(((1-F(p)**int(1-2*sigma))*entry.norm_sq()
                           for p, entry in zip(PRIMES, eta)), F(0))
            check(norm_sq(eta) - norm_sq(returned) == balance,
                  "Conserved current derivation")
            check(sign(balance) == sign(sigma-F(1, 2)), "Cayley current sign")
            if sigma != F(1, 2):
                check(returned != eta, "Off-line nonzero state cannot close")
            count += 1
        # Construct a genuine nonzero closed state on the critical line:
        # choose the unitary identity and all phases equal to one.
        check(matvec(unit, eta) == eta and norm_sq(eta) > 0, "On-line closed witness")
    return count


def check_schur():
    count = 0
    for size in (2, 3):
        zero = [ZERO] * size
        e0 = [ONE] + [ZERO] * (size-1)
        kernel = [ONE] * size
        # A rank-(n-1) response with a nonzero inlet-one kernel and an
        # invertible tail block. Perturb its inlet diagonal to remove the kernel.
        singular = [[Gaussian(size-1) if j == k else Gaussian(-1)
                     for k in range(size)] for j in range(size)]
        regular = [row[:] for row in singular]
        regular[0][0] = regular[0][0] + Gaussian(F(2, 3), F(1, 5))
        q = [[Gaussian(F(j+k+1, 7)) for k in range(size)] for j in range(size)]
        bstar, e_scalar = ZERO, Gaussian(F(4, 3), F(2, 7))
        rhs = [e_scalar * bstar * entry for entry in e0]
        check(rhs == zero, "Zero inlet")
        for response, singular_case in ((regular, False), (singular, True)):
            b = matrix_add(response, q)
            m = matrix_add(b, matrix_scale(-ONE, q))
            check(m == response, "B-Q response")
            tail = [row[1:] for row in m[1:]]
            check(determinant(tail) != ZERO, "Invertible Schur tail")
            # Inlet-one Schur state and scalar output from the tail solve.
            x_tail = matvec(inverse(tail), [-row[0] for row in m[1:]])
            x_fixed = [ONE] + x_tail
            f1 = matvec(m, x_fixed)[0]
            check(matvec(m, x_fixed) == [f1] + [ZERO]*(size-1),
                  "Fixed-inlet Schur state")
            if singular_case:
                check(determinant(m) == ZERO, "Singular response determinant")
                check(x_fixed == kernel and kernel != zero and f1 == ZERO,
                      "Inlet-one nonzero kernel witness")
                check(matvec(m, kernel) == rhs, "Singular zero inlet admits kernel")
            else:
                check(determinant(m) != ZERO, "Regular response determinant")
                inv = inverse(m)
                check(matrix_mul(inv, m) == identity(size), "Left inverse certificate")
                check(matrix_mul(m, inv) == identity(size), "Right inverse certificate")
                check(matvec(inv, rhs) == zero, "Unique zero-inlet solution")
                check(f1 != ZERO and matvec(m, x_fixed) != rhs,
                      "Inlet-one state impossible at zero inlet")
            count += 1
    return count


def main():
    print(f"Julia rational cells: {check_mobius()} PASS")
    print(f"Prime-specialized Julia/seam cases: {check_prime_cells()} PASS")
    print(f"Eight-prime current sign balances: {check_currents()} PASS")
    print(f"Cayley 2x2/3x3 propagation balances: {check_cayley()} PASS")
    print(f"Schur 2x2/3x3 regular/singular cases: {check_schur()} PASS")


if __name__ == "__main__":
    main()
