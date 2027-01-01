#!/usr/bin/env python3
"""Exact signed-tree Schur inertia verifier (rational arithmetic only).

Checks tree Schur elimination, Sylvester inertia conservation across two pivot
orders, signed-square reconstruction, and shift-margin stability on fixed
indefinite trees plus seeded random symmetric matrices.

Every failed check raises AssertionError. There is no bare ``assert``.
"""

from __future__ import annotations

import hashlib
import random
import sys
from fractions import Fraction


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def mat_copy(A):
    return [row[:] for row in A]


def zeros(n):
    return [[Fraction(0) for _ in range(n)] for _ in range(n)]


def identity(n):
    A = zeros(n)
    for i in range(n):
        A[i][i] = Fraction(1)
    return A


def mat_vec(A, x):
    n = len(A)
    return [sum((A[i][j] * x[j] for j in range(n)), Fraction(0)) for i in range(n)]


def dot(u, v):
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def quad(A, x):
    return dot(x, mat_vec(A, x))


def sq_norm(x):
    return dot(x, x)


def swap_matrix(A, i, j):
    if i == j:
        return mat_copy(A)
    B = mat_copy(A)
    B[i], B[j] = B[j], B[i]
    for row in B:
        row[i], row[j] = row[j], row[i]
    return B


def permute_matrix(A, order):
    return [[A[i][j] for j in order] for i in order]


def is_symmetric(A):
    n = len(A)
    return all(A[i][j] == A[j][i] for i in range(n) for j in range(n))


def is_zero(A):
    return all(entry == 0 for row in A for entry in row)


def schur_scalar(A):
    """Scalar Schur step on a symmetric matrix with nonzero leading pivot."""
    p = A[0][0]
    check(p != 0, "scalar Schur requires a nonzero pivot")
    n = len(A)
    coupling = [A[0][j] for j in range(1, n)]
    schur = []
    for i in range(1, n):
        row = []
        for j in range(1, n):
            row.append(A[i][j] - coupling[i - 1] * coupling[j - 1] / p)
        schur.append(row)
    return p, coupling, schur


def block_inverse_action(a, b, c, u, v):
    det = a * c - b * b
    check(det != 0, "2x2 block must be invertible")
    cx = (c * u - b * v) / det
    cy = (-b * u + a * v) / det
    quad_form = (c * u * u - 2 * b * u * v + a * v * v) / det
    return det, cx, cy, quad_form


def schur_block2(A):
    """Eliminate a leading invertible 2×2 block from a symmetric matrix."""
    check(len(A) >= 2, "block Schur needs dimension at least 2")
    a, b, c = A[0][0], A[0][1], A[1][1]
    n = len(A)
    couplings = [(A[0][j], A[1][j]) for j in range(2, n)]
    schur = []
    for i in range(2, n):
        row = []
        ui, vi = couplings[i - 2]
        _, cxi, cyi, qi = block_inverse_action(a, b, c, ui, vi)
        for j in range(2, n):
            uj, vj = couplings[j - 2]
            _, cxj, cyj, _ = block_inverse_action(a, b, c, uj, vj)
            # S_ij = D_ij - m_i^T C^{-1} m_j
            correction = ui * cxj + vi * cyj
            row.append(A[i][j] - correction)
        schur.append(row)
        check(qi == ui * cxi + vi * cyi, "rank-one weight must match the inverse action")
    return schur


def sign_triple(pivot):
    if pivot > 0:
        return (1, 0, 0)
    if pivot < 0:
        return (0, 0, 1)
    return (0, 1, 0)


def add_inertia(left, right):
    return (left[0] + right[0], left[1] + right[1], left[2] + right[2])


def inertia_diagonal_first(A):
    """Elimination that prefers a nonzero diagonal pivot, else a 2×2 block."""
    n = len(A)
    check(is_symmetric(A), "inertia is defined for symmetric matrices")
    if n == 0:
        return (0, 0, 0)
    for i in range(n):
        if A[i][i] != 0:
            B = swap_matrix(A, 0, i)
            pivot, _, schur = schur_scalar(B)
            return add_inertia(sign_triple(pivot), inertia_diagonal_first(schur))
    if is_zero(A):
        return (0, n, 0)
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != 0:
                order = [i, j] + [k for k in range(n) if k != i and k != j]
                B = permute_matrix(A, order)
                check(B[0][0] == 0, "off-diagonal search runs only after the diagonal vanishes")
                tail = schur_block2(B)
                return add_inertia((1, 0, 1), inertia_diagonal_first(tail))
    raise AssertionError("nonzero symmetric matrix had no pivot")


def inertia_diagonal_last(A):
    """Same elimination, but the last nonzero diagonal pivot is taken first."""
    n = len(A)
    check(is_symmetric(A), "inertia is defined for symmetric matrices")
    if n == 0:
        return (0, 0, 0)
    for i in range(n - 1, -1, -1):
        if A[i][i] != 0:
            B = swap_matrix(A, 0, i)
            pivot, _, schur = schur_scalar(B)
            return add_inertia(sign_triple(pivot), inertia_diagonal_last(schur))
    if is_zero(A):
        return (0, n, 0)
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != 0:
                order = [i, j] + [k for k in range(n) if k != i and k != j]
                B = permute_matrix(A, order)
                tail = schur_block2(B)
                return add_inertia((1, 0, 1), inertia_diagonal_last(tail))
    raise AssertionError("nonzero symmetric matrix had no pivot")


def record_squares(A, active):
    """Return weighted linear forms on the original coordinates.

    ``active[k]`` is the original column currently sitting in position ``k``.
    """
    n = len(A)
    check(len(active) == n, "active coordinate list must match the matrix order")
    if n == 0:
        return []
    for i in range(n):
        if A[i][i] != 0:
            order = [i] + [k for k in range(n) if k != i]
            B = permute_matrix(A, order)
            new_active = [active[k] for k in order]
            pivot, coupling, schur = schur_scalar(B)
            form = [Fraction(0) for _ in range(max(active) + 1 if active else 0)]
            # Rebuild against the ambient dimension stored as max(active)+1.
            ambient = max(active) + 1
            form = [Fraction(0) for _ in range(ambient)]
            form[new_active[0]] = Fraction(1)
            for t, coeff in enumerate(coupling):
                form[new_active[t + 1]] += coeff / pivot
            rest_active = new_active[1:]
            return [(pivot, form)] + record_squares(schur, rest_active)
    if is_zero(A):
        return []
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != 0:
                order = [i, j] + [k for k in range(n) if k != i and k != j]
                B = permute_matrix(A, order)
                new_active = [active[k] for k in order]
                a, b, c = B[0][0], B[0][1], B[1][1]
                ambient = max(active) + 1
                if a != 0:
                    raise AssertionError("2x2 branch should see a zero diagonal")
                check(b != 0, "hyperbolic block needs a nonzero off-diagonal entry")
                # L1 = x + (c/(2b) + 1) y , weight b/2
                # L2 = x + (c/(2b) - 1) y , weight -b/2
                # in current coordinates (pos 0, pos 1), then embedded.
                l1 = [Fraction(0) for _ in range(ambient)]
                l2 = [Fraction(0) for _ in range(ambient)]
                l1[new_active[0]] = Fraction(1)
                l2[new_active[0]] = Fraction(1)
                l1[new_active[1]] = c / (2 * b) + 1
                l2[new_active[1]] = c / (2 * b) - 1
                tail = schur_block2(B)
                return [(b / 2, l1), (-(b / 2), l2)] + record_squares(tail, new_active[2:])
    raise AssertionError("square recorder found no pivot")


def eval_squares(forms, x):
    total = Fraction(0)
    for weight, coeff in forms:
        value = dot(coeff, x)
        total += weight * value * value
    return total


def random_symmetric(n, rng, bound=4):
    A = zeros(n)
    for i in range(n):
        for j in range(i, n):
            value = Fraction(rng.randint(-bound, bound))
            A[i][j] = value
            A[j][i] = value
    return A


def random_vector(n, rng):
    return [Fraction(rng.randint(-3, 3)) for _ in range(n)]


def check_split_identity(A, samples, rng, log):
    n = len(A)
    if n == 0 or A[0][0] == 0:
        return
    pivot, coupling, schur = schur_scalar(A)
    for _ in range(samples):
        x = random_vector(n, rng)
        x0, xs = x[0], x[1:]
        completed = x0 + dot(coupling, xs) / pivot
        got = quad(A, x)
        expect = pivot * completed * completed + quad(schur, xs)
        check(got == expect, "scalar Schur splitting failed on a sample")
    log.append(f"split:{n}:{pivot}")


def check_block_identity(rng, log):
    for _ in range(12):
        a = Fraction(rng.randint(-3, 3))
        b = Fraction(rng.randint(-3, 3))
        c = Fraction(rng.randint(-3, 3))
        if a * c - b * b == 0:
            a = a + 1
            if a * c - b * b == 0:
                c = c + 1
        det = a * c - b * b
        check(det != 0, "failed to build an invertible 2x2 block")
        u = Fraction(rng.randint(-3, 3))
        v = Fraction(rng.randint(-3, 3))
        d = Fraction(rng.randint(-3, 3))
        _, cx, cy, rank = block_inverse_action(a, b, c, u, v)
        schur = d - rank
        A = [
            [a, b, u],
            [b, c, v],
            [u, v, d],
        ]
        for _sample in range(4):
            x = Fraction(rng.randint(-3, 3))
            y = Fraction(rng.randint(-3, 3))
            t = Fraction(rng.randint(-3, 3))
            got = quad(A, [x, y, t])
            shifted = [x + cx * t, y + cy * t]
            block = a * shifted[0] ** 2 + 2 * b * shifted[0] * shifted[1] + c * shifted[1] ** 2
            expect = block + schur * t * t
            check(got == expect, "2x2 block Schur splitting failed")
    log.append("block-schur")


def inertia_matches_squares(A, log):
    n = len(A)
    forms = record_squares(A, list(range(n)))
    pos = sum(1 for w, _ in forms if w > 0)
    neg = sum(1 for w, _ in forms if w < 0)
    zero = n - pos - neg
    got = inertia_diagonal_first(A)
    check(got == (pos, zero, neg), f"square signs {pos, zero, neg} disagree with inertia {got}")
    check(got == inertia_diagonal_last(A), f"pivot-order inertia disagreed on {A}")
    log.append(f"inertia:{got}")


def check_squares_reconstruct(A, rng, samples, log):
    n = len(A)
    forms = record_squares(A, list(range(n)))
    for _ in range(samples):
        x = random_vector(n, rng)
        check(quad(A, x) == eval_squares(forms, x), "signed squares do not rebuild Q")
    log.append(f"rebuild:{n}:{len(forms)}")


def entry_bound(E):
    return max((abs(entry) for row in E for entry in row), default=Fraction(0))


def check_shift_margin(log):
    # diag(2, 3, -4). Positive floor δ = 2 on the complement of e_3.
    D = [[Fraction(2), 0, 0], [0, Fraction(3), 0], [0, 0, Fraction(-4)]]
    delta = Fraction(2)
    n = 3
    check(inertia_diagonal_first(D) == (2, 0, 1), "diagonal defect example has the wrong inertia")
    for x in (Fraction(k) for k in range(-2, 3)):
        for y in (Fraction(k) for k in range(-2, 3)):
            vec = [x, y, Fraction(0)]
            q = quad(D, vec)
            nrm = sq_norm(vec)
            check(q >= delta * nrm, "pivot floor fails on the coercive complement")
    # A symmetric perturbation with max |E_ij| * n < δ obeys |x^T E x| < δ ||x||^2.
    E = [
        [Fraction(1, 5), Fraction(1, 8), Fraction(-1, 7)],
        [Fraction(1, 8), Fraction(-1, 6), Fraction(1, 9)],
        [Fraction(-1, 7), Fraction(1, 9), Fraction(1, 4)],
    ]
    check(is_symmetric(E), "shift witness must be symmetric")
    bound = entry_bound(E) * n
    check(bound < delta, "constructed perturbation is outside the shift margin")
    perturbed = [[D[i][j] + E[i][j] for j in range(n)] for i in range(n)]
    check(inertia_diagonal_first(perturbed) == (2, 0, 1), "margin-respecting shift changed inertia")
    # Sharpness: a defect-axis push past the negative pivot flips n_-.
    E_break = [[0, 0, 0], [0, 0, 0], [0, 0, Fraction(5)]]
    broken = [[D[i][j] + E_break[i][j] for j in range(n)] for i in range(n)]
    check(not (entry_bound(E_break) * n < delta), "adversarial shift must leave the margin")
    check(inertia_diagonal_first(broken) == (3, 0, 0), "large defect push should erase the negative index")
    log.append("shift-margin")


def fixed_examples(log):
    hyperbolic = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
    check(inertia_diagonal_first(hyperbolic) == (1, 0, 1), "[[0,1],[1,0]] inertia")
    tridiag = [
        [Fraction(1), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(1), Fraction(1)],
        [Fraction(0), Fraction(1), Fraction(1)],
    ]
    check(inertia_diagonal_first(tridiag) == (2, 0, 1), "indefinite tridiagonal inertia")
    branched = [
        [Fraction(1), Fraction(1), Fraction(1)],
        [Fraction(1), Fraction(-1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(-1)],
    ]
    check(inertia_diagonal_first(branched) == (1, 0, 2), "branched tree inertia")
    singular = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(0)]]
    check(inertia_diagonal_first(singular) == (1, 1, 0), "rank-one inertia")
    zero = zeros(3)
    check(inertia_diagonal_first(zero) == (0, 3, 0), "zero matrix inertia")
    for name, matrix in (
        ("hyp", hyperbolic),
        ("tri", tridiag),
        ("branch", branched),
        ("sing", singular),
    ):
        inertia_matches_squares(matrix, log)
        check_squares_reconstruct(matrix, random.Random(7), 6, log)
        check_split_identity(matrix, 4, random.Random(11), log)
        log.append(name)
    log.append("fixed")


def random_suite(log):
    rng = random.Random(491)
    for n in range(1, 6):
        for trial in range(8):
            A = random_symmetric(n, rng)
            inertia_matches_squares(A, log)
            check_squares_reconstruct(A, rng, 3, log)
            if A[0][0] != 0:
                check_split_identity(A, 2, rng, log)
            log.append(f"rand:{n}:{trial}")


def main():
    log = []
    fixed_examples(log)
    check_block_identity(random.Random(17), log)
    check_shift_margin(log)
    random_suite(log)
    digest = hashlib.sha256("\n".join(log).encode("utf-8")).hexdigest()
    sys.stdout.write(f"PASS checks={len(log)} sha256={digest}\n")


if __name__ == "__main__":
    main()
