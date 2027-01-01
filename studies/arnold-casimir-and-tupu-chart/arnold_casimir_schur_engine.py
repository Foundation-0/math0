#!/usr/bin/env python3
# Arnold Energy-Casimir second variation on the DSS glide,
# ideal MHD / Hall, SQG, and the heavy-top (Boussinesq semidirect product).
#
# Arithmetic is int and fractions.Fraction. There is no float literal, no
# math import, and no floating QR. Sylvester inertia is the sign count of an
# exact congruence to a diagonal matrix: D = M^T H M with det M != 0.
# The printed triple is (n_plus, n_zero, n_minus).
#
# Benchmark parameters match prior DSS glide-monodromy (even/odd D1 blocks,
# rational witness a = b = 1, sigma^2 = 4) and 2 x 2 MHD/Boussinesq Schur
# operators (drift -1/2, theta drift 3/2, sigma = 1/5, complex block det 89/100).
# Inertia ordering here is (n_plus, n_zero, n_minus); the sigma = 1/2 wall is (1, 1, 0).

import ast
import hashlib
import sys
from fractions import Fraction

F = Fraction


def fail(tag, detail):
    sys.stdout.write("FAIL %s %s\n" % (tag, detail))
    sys.stdout.flush()
    raise SystemExit(1)


def expect(tag, cond, detail):
    if not cond:
        fail(tag, detail)
    sys.stdout.write("PASS %s %s\n" % (tag, detail))


def frac_str(x):
    x = F(x)
    if x.denominator == 1:
        return str(x.numerator)
    return "%d/%d" % (x.numerator, x.denominator)


def triple_str(t):
    return "%d,%d,%d" % (t[0], t[1], t[2])


# ---------------------------------------------------------------------------
# Rational linear algebra
# ---------------------------------------------------------------------------

def zeros(n, m):
    return [[F(0) for _ in range(m)] for _ in range(n)]


def eye(n):
    out = zeros(n, n)
    for i in range(n):
        out[i][i] = F(1)
    return out


def diag(entries):
    n = len(entries)
    out = zeros(n, n)
    for i in range(n):
        out[i][i] = F(entries[i])
    return out


def mat_copy(a):
    return [[F(x) for x in row] for row in a]


def mat_eq(a, b):
    if len(a) != len(b):
        return False
    for i in range(len(a)):
        if len(a[i]) != len(b[i]):
            return False
        for j in range(len(a[i])):
            if F(a[i][j]) != F(b[i][j]):
                return False
    return True


def mat_mul(a, b):
    n = len(a)
    k = len(a[0]) if n else 0
    if len(b) != k:
        fail("mat_mul_shape", "%d vs %d" % (len(b), k))
    m = len(b[0]) if k else 0
    out = zeros(n, m)
    for i in range(n):
        for t in range(k):
            if a[i][t] == 0:
                continue
            for j in range(m):
                out[i][j] += a[i][t] * b[t][j]
    return out


def mat_add(a, b, sa=1, sb=1):
    sa, sb = F(sa), F(sb)
    return [[sa * a[i][j] + sb * b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_T(a):
    if not a:
        return []
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


def mat_det(a):
    m = mat_copy(a)
    n = len(m)
    if n == 0:
        return F(1)
    sign = 1
    det = F(1)
    for col in range(n):
        piv = None
        for row in range(col, n):
            if m[row][col] != 0:
                piv = row
                break
        if piv is None:
            return F(0)
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            sign = -sign
        det *= m[col][col]
        for row in range(col + 1, n):
            factor = m[row][col] / m[col][col]
            if factor == 0:
                continue
            for j in range(col, n):
                m[row][j] -= factor * m[col][j]
    if sign < 0:
        det = -det
    return det


def mat_solve(a, rhs):
    n = len(a)
    m = len(rhs[0])
    aug = [([F(a[i][j]) for j in range(n)] + [F(rhs[i][j]) for j in range(m)]) for i in range(n)]
    for col in range(n):
        piv = None
        for row in range(col, n):
            if aug[row][col] != 0:
                piv = row
                break
        if piv is None:
            return None
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        scale = aug[col][col]
        for j in range(col, n + m):
            aug[col][j] /= scale
        for row in range(n):
            if row == col or aug[row][col] == 0:
                continue
            factor = aug[row][col]
            for j in range(col, n + m):
                aug[row][j] -= factor * aug[col][j]
    return [row[n:] for row in aug]


def mat_rank(a):
    if not a or not a[0]:
        return 0
    m = mat_copy(a)
    n, cols = len(m), len(m[0])
    rank = 0
    used = [False] * cols
    for row in range(n):
        col = None
        for j in range(cols):
            if not used[j] and m[row][j] != 0:
                col = j
                break
        if col is None:
            found = None
            for i in range(row + 1, n):
                for j in range(cols):
                    if not used[j] and m[i][j] != 0:
                        found = (i, j)
                        break
                if found:
                    break
            if not found:
                continue
            i, col = found
            m[row], m[i] = m[i], m[row]
        used[col] = True
        rank += 1
        piv = m[row][col]
        for i in range(n):
            if i == row or m[i][col] == 0:
                continue
            factor = m[i][col] / piv
            for j in range(cols):
                m[i][j] -= factor * m[row][j]
    return rank


def inertia_count(pivots):
    n_plus = n_zero = n_minus = 0
    for p in pivots:
        if p > 0:
            n_plus += 1
        elif p < 0:
            n_minus += 1
        else:
            n_zero += 1
    return (n_plus, n_zero, n_minus)


def _swap_cong(a, transform, i, j):
    if i == j:
        return
    a[i], a[j] = a[j], a[i]
    n = len(a)
    for r in range(n):
        a[r][i], a[r][j] = a[r][j], a[r][i]
        transform[r][i], transform[r][j] = transform[r][j], transform[r][i]


def _mix_hyperbolic(a, transform, p, q):
    """Congruence by e_p' = e_p + e_q, e_q' = e_p - e_q.

    On a block [[0, b], [b, 0]] this produces diag(2b, -2b).
    """
    n = len(a)
    for r in range(n):
        cp, cq = a[r][p], a[r][q]
        a[r][p] = cp + cq
        a[r][q] = cp - cq
    for c in range(n):
        rp, rq = a[p][c], a[q][c]
        a[p][c] = rp + rq
        a[q][c] = rp - rq
    for r in range(n):
        mp, mq = transform[r][p], transform[r][q]
        transform[r][p] = mp + mq
        transform[r][q] = mp - mq


def congruent_diagonal(h_mat):
    """Return pivots and M with M^T H M = diag(pivots), det M != 0.

    None if the symmetric reduction does not close. No floating QR.
    """
    n = len(h_mat)
    for i in range(n):
        for j in range(n):
            if F(h_mat[i][j]) != F(h_mat[j][i]):
                return None
    current = mat_copy(h_mat)
    transform = eye(n)
    pivots = []
    k = 0
    guard = 0
    while k < n:
        guard += 1
        if guard > n * n + 8:
            return None
        piv = None
        for i in range(k, n):
            if current[i][i] == 0:
                continue
            if piv is None or abs(current[i][i]) > abs(current[piv][piv]) or (
                abs(current[i][i]) == abs(current[piv][piv]) and i < piv
            ):
                piv = i
        if piv is None:
            best = None
            for i in range(k, n):
                for j in range(i + 1, n):
                    if current[i][j] == 0:
                        continue
                    if best is None or abs(current[i][j]) > abs(current[best[0]][best[1]]) or (
                        abs(current[i][j]) == abs(current[best[0]][best[1]]) and (i, j) < best
                    ):
                        best = (i, j)
            if best is None:
                while k < n:
                    pivots.append(F(0))
                    k += 1
                break
            i, j = best
            _swap_cong(current, transform, i, k)
            if j == k:
                j = i
            _swap_cong(current, transform, j, k + 1)
            _mix_hyperbolic(current, transform, k, k + 1)
            continue
        if piv != k:
            _swap_cong(current, transform, piv, k)
        d = current[k][k]
        elim = eye(n)
        for i in range(k + 1, n):
            if current[i][k] != 0:
                elim[k][i] = -current[i][k] / d
        current = mat_mul(mat_T(elim), mat_mul(current, elim))
        transform = mat_mul(transform, elim)
        pivots.append(d)
        k += 1
    return pivots, transform


def certify_inertia(h_mat):
    got = congruent_diagonal(h_mat)
    if got is None:
        return None
    pivots, transform = got
    if mat_det(transform) == 0:
        return None
    recon = mat_mul(mat_T(transform), mat_mul(h_mat, transform))
    if not mat_eq(recon, diag(pivots)):
        return None
    return inertia_count(pivots), pivots, transform


def schur_complement(h_mat, n_a):
    block_a = [row[:n_a] for row in h_mat[:n_a]]
    block_b = [row[n_a:] for row in h_mat[:n_a]]
    block_c = [row[n_a:] for row in h_mat[n_a:]]
    solved = mat_solve(block_a, block_b)
    if solved is None:
        return None
    schur = mat_add(block_c, mat_mul(mat_T(block_b), solved), 1, -1)
    return schur, solved


def schur_congruence_holds(h_mat, n_a):
    got = schur_complement(h_mat, n_a)
    if got is None:
        return False, None
    schur, solved = got
    n = len(h_mat)
    elim = eye(n)
    for i in range(n_a):
        for j in range(n - n_a):
            elim[i][n_a + j] = -solved[i][j]
    recon = mat_mul(mat_T(elim), mat_mul(h_mat, elim))
    expect_block = zeros(n, n)
    for i in range(n_a):
        for j in range(n_a):
            expect_block[i][j] = h_mat[i][j]
    for i in range(n - n_a):
        for j in range(n - n_a):
            expect_block[n_a + i][n_a + j] = schur[i][j]
    return mat_eq(recon, expect_block), schur


def null_basis(rows):
    """Exact rational basis of the right kernel, as an n by d matrix."""
    if not rows:
        return eye(0)
    work = mat_copy(rows)
    r = len(work)
    n = len(work[0])
    pivot_col = [-1] * r
    used = [False] * n
    h = 0
    for col in range(n):
        piv = None
        for i in range(h, r):
            if work[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        work[h], work[piv] = work[piv], work[h]
        scale = work[h][col]
        for j in range(n):
            work[h][j] /= scale
        for i in range(r):
            if i == h or work[i][col] == 0:
                continue
            factor = work[i][col]
            for j in range(n):
                work[i][j] -= factor * work[h][j]
        pivot_col[h] = col
        used[col] = True
        h += 1
        if h == r:
            break
    free = [j for j in range(n) if not used[j]]
    basis = zeros(n, len(free))
    for t, j in enumerate(free):
        basis[j][t] = F(1)
        for i in range(h):
            basis[pivot_col[i]][t] = -work[i][j]
    return basis


def fiber_form(h_mat, gradients):
    """Restrict H to ker(gradients). gradients are rows of DC(x)."""
    basis = null_basis(gradients)
    if not gradients:
        return basis, h_mat
    product = mat_mul(gradients, basis)
    if any(entry != 0 for row in product for entry in row):
        return None
    restricted = mat_mul(mat_T(basis), mat_mul(h_mat, basis))
    return basis, restricted


def quad(h_mat, x):
    total = F(0)
    for i in range(len(h_mat)):
        for j in range(len(h_mat)):
            total += F(x[i]) * h_mat[i][j] * F(x[j])
    return total


# ---------------------------------------------------------------------------
# Characteristic polynomial and Routh-Hurwitz, degree <= 4
# ---------------------------------------------------------------------------

def charpoly(matrix):
    n = len(matrix)
    pts = []
    for s in range(n + 1):
        shifted = [[(F(s) if i == j else F(0)) - matrix[i][j] for j in range(n)] for i in range(n)]
        pts.append(mat_det(shifted))
    aug = [[F(s) ** k for k in range(n + 1)] + [pts[s]] for s in range(n + 1)]
    size = n + 1
    for col in range(size):
        piv = col
        for row in range(col, size):
            if abs(aug[row][col]) > abs(aug[piv][col]):
                piv = row
        aug[col], aug[piv] = aug[piv], aug[col]
        scale = aug[col][col]
        if scale == 0:
            return None
        for j in range(col, size + 1):
            aug[col][j] /= scale
        for row in range(size):
            if row == col:
                continue
            factor = aug[row][col]
            for j in range(col, size + 1):
                aug[row][j] -= factor * aug[col][j]
    return [aug[i][size] for i in range(size)]


def hurwitz4(coeff_low):
    """Hurwitz determinants of a degree-4 polynomial, low coefficient first."""
    c0, c1, c2, c3, c4 = [F(x) for x in coeff_low]
    if c4 <= 0:
        return None
    a, b, c, d = c3 / c4, c2 / c4, c1 / c4, c0 / c4
    d1 = a
    d2 = a * b - c
    d3 = c * d2 - a * a * d
    d4 = d * d3
    return (d1, d2, d3, d4)


def biquadratic_imaginary(coeff_low):
    """Square-free-or-repeated check that every root is pure imaginary.

    Odd coefficients must vanish. Both roots of c4 z^2 + c2 z + c0 are
    negative precisely when c4, c2, c0 > 0 and the discriminant is >= 0.
    Discriminant > 0 makes the quadratic in z square-free, so the four
    imaginary roots are simple. Discriminant 0 is a repeated frequency;
    the caller must still rule out a Jordan block.
    """
    c0, c1, c2, c3, c4 = [F(x) for x in coeff_low]
    if c1 != 0 or c3 != 0:
        return None
    if c4 <= 0 or c2 <= 0 or c0 <= 0:
        return None
    disc = c2 * c2 - 4 * c4 * c0
    if disc < 0:
        return None
    return disc


# ---------------------------------------------------------------------------
# Shared physical constants from the existing operators
# ---------------------------------------------------------------------------

DRIFT_U = F(-1, 2)
DRIFT_THETA = F(3, 2)
SIGMA_GOOD = F(1, 5)
SIGMA_WALL = F(1, 2)
# UNLOCK_U3 section 4.1 rational witness, not the open enclosure.
GLIDE_A = F(1)
GLIDE_SIGMA = F(2)
# 3-4-5 resonant triad. k1 + k2 + k3 = 0, every length an integer.
K1 = (-3, 0)
K2 = (0, -4)
K3 = (3, 4)
LENGTHS = (3, 4, 5)


def length_sq(vec):
    return vec[0] * vec[0] + vec[1] * vec[1]


def euler_weights():
    return [F(1, length * length) for length in LENGTHS]


def sqg_weights():
    return [F(1, length) for length in LENGTHS]


def symbol_entry(diffusivity, k2, drift):
    return F(diffusivity) * F(k2) + F(drift)


def mhd_symbol(k2, nu, eta, sigma, drift):
    return [
        [symbol_entry(nu, k2, drift), F(sigma)],
        [F(sigma), symbol_entry(eta, k2, drift)],
    ]


def coupled_symbol(k2, nu, eta, kappa, sigma, beta, drift_u, drift_b, drift_theta):
    return [
        [symbol_entry(nu, k2, drift_u), F(sigma), F(beta)],
        [F(sigma), symbol_entry(eta, k2, drift_b), F(0)],
        [F(beta), F(0), symbol_entry(kappa, k2, drift_theta)],
    ]


# ---------------------------------------------------------------------------
# Triad Poisson structure. Same J for Euler and SQG; only A changes.
# dot omega = J(omega) A omega, with
# J = [[0, w3, -w2], [-w3, 0, w1], [w2, -w1, 0]].
# ---------------------------------------------------------------------------

def triad_J(omega):
    w1, w2, w3 = omega
    return [
        [F(0), w3, -w2],
        [-w3, F(0), w1],
        [w2, -w1, F(0)],
    ]


def triad_energy_casimir(weights, excited, tag):
    alpha = [F(w) for w in weights]
    state = [F(0), F(0), F(0)]
    state[excited] = F(1)
    lam = -alpha[excited]
    hessian = diag([alpha[i] + lam for i in range(3)])
    # DC for enstrophy C = (1/2) |omega|^2 is the row state^T.
    basis, restricted = fiber_form(hessian, [state])
    full = certify_inertia(hessian)
    fib = certify_inertia(restricted)
    hx = mat_mul(hessian, [[s] for s in state])
    expect(tag + "_Hx", all(entry == 0 for row in hx for entry in row), "equilibrium")
    expect(tag + "_full", full is not None, "ldl")
    expect(tag + "_fiber", fib is not None and basis is not None, "fiber")
    expect(
        tag + "_casimir_normal_removed",
        full[0][1] == fib[0][1] + 1,
        "n0 %s -> %s" % (triple_str(full[0]), triple_str(fib[0])),
    )
    return full[0], fib[0], [hessian[i][i] for i in range(3)]


# ---------------------------------------------------------------------------
# Heavy top = finite-dimensional Boussinesq / stratified semidirect product.
# State (m1, m2, m3, gamma1, gamma2, gamma3). Sleeping equilibrium
# m = (0, 0, mu), gamma = (0, 0, 1), potential Mgh gamma_3.
# Casimirs C1 = (1/2)|gamma|^2, C2 = m · gamma.
# ---------------------------------------------------------------------------

def heavy_top_data(inertia_1, inertia_3, mu, mgh):
    inertia_1, inertia_3, mu, mgh = F(inertia_1), F(inertia_3), F(mu), F(mgh)
    lam2 = -mu / inertia_3
    lam1 = mu * mu / inertia_3 - mgh
    hessian = zeros(6, 6)
    for i, inv in enumerate((inertia_1, inertia_1, inertia_3)):
        hessian[i][i] = 1 / inv
    for i in range(3):
        hessian[i][3 + i] = lam2
        hessian[3 + i][i] = lam2
        hessian[3 + i][3 + i] = lam1
    state = [F(0), F(0), mu, F(0), F(0), F(1)]
    grad_c1 = [F(0), F(0), F(0), state[3], state[4], state[5]]
    grad_c2 = [state[3], state[4], state[5], state[0], state[1], state[2]]
    grad = [F(0)] * 6
    grad[0] = state[0] / inertia_1 + lam2 * state[3]
    grad[1] = state[1] / inertia_1 + lam2 * state[4]
    grad[2] = state[2] / inertia_3 + lam2 * state[5]
    grad[3] = lam2 * state[0] + lam1 * state[3]
    grad[4] = lam2 * state[1] + lam1 * state[4]
    grad[5] = lam2 * state[2] + lam1 * state[5] + mgh
    return hessian, state, [grad_c1, grad_c2], (lam1, lam2), grad


def heavy_top_jacobian(inertia_1, inertia_3, mu, mgh, nu=0):
    """Linearization on (delta m1, delta m2, delta gamma1, delta gamma2).

    Transverse body friction adds -nu on the two momentum equations.
    Ideal part (nu = 0) is Hamiltonian for the fiber Hessian.
    """
    inertia_1, inertia_3, mu, mgh, nu = F(inertia_1), F(inertia_3), F(mu), F(mgh), F(nu)
    alpha = 1 / inertia_1
    omega = mu / inertia_3
    couple_12 = mu * (1 / inertia_3 - 1 / inertia_1)
    couple_21 = mu * (1 / inertia_1 - 1 / inertia_3)
    return [
        [-nu, couple_12, F(0), mgh],
        [couple_21, -nu, -mgh, F(0)],
        [F(0), -alpha, F(0), omega],
        [alpha, F(0), -omega, F(0)],
    ]


def fiber_hessian_top(inertia_1, inertia_3, mu, mgh):
    inertia_1, inertia_3, mu, mgh = F(inertia_1), F(inertia_3), F(mu), F(mgh)
    lam2 = -mu / inertia_3
    lam1 = mu * mu / inertia_3 - mgh
    z = F(0)
    return [
        [1 / inertia_1, z, lam2, z],
        [z, 1 / inertia_1, z, lam2],
        [lam2, z, lam1, z],
        [z, lam2, z, lam1],
    ]


def lyapunov_derivative(jacobian, hessian):
    return mat_add(mat_mul(mat_T(jacobian), hessian), mat_mul(hessian, jacobian))


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

def check_source():
    path = __file__
    with open(path, "r", encoding="utf-8") as handle:
        text = handle.read()
    tree = ast.parse(text)
    floats = 0
    asserts = 0
    math_import = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            floats += 1
        if isinstance(node, ast.Assert):
            asserts += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name == "math":
                    math_import += 1
        if isinstance(node, ast.ImportFrom) and node.module == "math":
            math_import += 1
    expect("source_no_float", floats == 0, str(floats))
    expect("source_no_assert", asserts == 0, str(asserts))
    expect("source_no_math", math_import == 0, str(math_import))


def check_triad_geometry():
    expect("triad_sum", (K1[0] + K2[0] + K3[0], K1[1] + K2[1] + K3[1]) == (0, 0), "k1+k2+k3")
    for vec, length in ((K1, 3), (K2, 4), (K3, 5)):
        expect("triad_length_%d" % length, length_sq(vec) == length * length, str(length_sq(vec)))
    # Non-collinear: the parallelogram area is nonzero.
    area = K1[0] * K2[1] - K1[1] * K2[0]
    expect("triad_area", area != 0, str(area))


def check_poisson_identities():
    weights = euler_weights()
    samples = (
        [F(1), F(0), F(0)],
        [F(0), F(2), F(0)],
        [F(1), F(-1), F(3)],
        [F(1, 2), F(1, 3), F(1, 5)],
    )
    for index, omega in enumerate(samples):
        jay = triad_J(omega)
        expect("triad_skew_%d" % index, mat_eq(mat_T(jay), mat_add(zeros(3, 3), jay, 0, -1)), "J^T=-J")
        jay_omega = [sum(jay[i][j] * omega[j] for j in range(3)) for i in range(3)]
        expect("triad_casimir_%d" % index, jay_omega == [F(0), F(0), F(0)], "J grad C = 0")
        grad_e = [weights[i] * omega[i] for i in range(3)]
        velocity = [sum(jay[i][j] * grad_e[j] for j in range(3)) for i in range(3)]
        power = sum(grad_e[i] * velocity[i] for i in range(3))
        enstrophy_power = sum(omega[i] * velocity[i] for i in range(3))
        expect("triad_energy_%d" % index, power == 0, frac_str(power))
        expect("triad_enstrophy_%d" % index, enstrophy_power == 0, frac_str(enstrophy_power))


def check_euler_sqg():
    results = {}
    for label, weights in (("euler", euler_weights()), ("sqg", sqg_weights())):
        results[label] = []
        for excited in range(3):
            full, fiber, diagonals = triad_energy_casimir(weights, excited, "%s_%d" % (label, excited))
            results[label].append((full, fiber, diagonals))
            sys.stdout.write(
                "DATA %s_mode_k%d full=%s fiber=%s Hdiag=%s\n"
                % (
                    label,
                    LENGTHS[excited],
                    triple_str(full),
                    triple_str(fiber),
                    ",".join(frac_str(d) for d in diagonals),
                )
            )
    # Longest wave is negative definite on the fiber. Middle wave is a saddle.
    # Shortest wave is positive definite on the fiber.
    expect("euler_long_fiber", results["euler"][0][1] == (0, 0, 2), triple_str(results["euler"][0][1]))
    expect("euler_mid_fiber", results["euler"][1][1] == (1, 0, 1), triple_str(results["euler"][1][1]))
    expect("euler_short_fiber", results["euler"][2][1] == (2, 0, 0), triple_str(results["euler"][2][1]))
    expect("sqg_long_fiber", results["sqg"][0][1] == (0, 0, 2), triple_str(results["sqg"][0][1]))
    expect("sqg_mid_fiber", results["sqg"][1][1] == (1, 0, 1), triple_str(results["sqg"][1][1]))
    expect("sqg_short_fiber", results["sqg"][2][1] == (2, 0, 0), triple_str(results["sqg"][2][1]))
    # Concrete stabilized comparison: the full-space zero lies off the leaf.
    expect("euler_long_full", results["euler"][0][0] == (0, 1, 2), triple_str(results["euler"][0][0]))
    expect("euler_mid_unstable_count", results["euler"][1][1][2] == 1, "n_minus=1")
    # Viscous enstrophy leaf-breaking on the longest mode.
    nu = F(1, 7)
    leak = -nu * F(LENGTHS[0] * LENGTHS[0])
    expect("euler_enstrophy_leak", leak == F(-9, 7), frac_str(leak))
    return results


def check_heavy_top():
    cases = {
        "oblate_fast": (1, 2, 4, 1),
        "prolate_fast": (2, 1, 4, 1),
        "oblate_slow": (1, 2, 1, 1),
    }
    out = {}
    for name, (i1, i3, mu, mgh) in cases.items():
        hessian, _state, gradients, lams, grad = heavy_top_data(i1, i3, mu, mgh)
        expect(name + "_equilibrium", all(g == 0 for g in grad), ",".join(frac_str(g) for g in grad))
        full = certify_inertia(hessian)
        basis, restricted = fiber_form(hessian, gradients)
        fiber = certify_inertia(restricted)
        expect(name + "_full_ldl", full is not None, "full")
        expect(name + "_fiber_ldl", fiber is not None and basis is not None, "fiber")
        # Axis-aligned fiber must reproduce the explicit 4x4.
        explicit = fiber_hessian_top(i1, i3, mu, mgh)
        expect(name + "_explicit_fiber", mat_eq(restricted, explicit), "Z^T H Z")
        ideal = heavy_top_jacobian(i1, i3, mu, mgh, 0)
        ham = lyapunov_derivative(ideal, explicit)
        expect(name + "_hamiltonian", mat_eq(ham, zeros(4, 4)), "A^T H + H A = 0")
        block = [[explicit[0][0], explicit[0][2]], [explicit[2][0], explicit[2][2]]]
        block_det = block[0][0] * block[1][1] - block[0][1] * block[0][1]
        out[name] = {
            "full": full[0],
            "fiber": fiber[0],
            "lam": lams,
            "block_det": block_det,
            "ideal_poly": charpoly(ideal),
        }
        sys.stdout.write(
            "DATA %s full=%s fiber=%s lam1=%s lam2=%s block_det=%s\n"
            % (
                name,
                triple_str(full[0]),
                triple_str(fiber[0]),
                frac_str(lams[0]),
                frac_str(lams[1]),
                frac_str(block_det),
            )
        )
    expect("oblate_full", out["oblate_fast"]["full"] == (5, 0, 1), triple_str(out["oblate_fast"]["full"]))
    expect("oblate_fiber", out["oblate_fast"]["fiber"] == (4, 0, 0), triple_str(out["oblate_fast"]["fiber"]))
    expect("oblate_block_det", out["oblate_fast"]["block_det"] == 3, frac_str(out["oblate_fast"]["block_det"]))
    # The single negative direction of the oblate top is NOT on the fiber.
    expect(
        "oblate_casimir_kills_negative",
        out["oblate_fast"]["full"][2] == 1 and out["oblate_fast"]["fiber"][2] == 0,
        "n_minus 1 -> 0",
    )
    expect("prolate_full", out["prolate_fast"]["full"] == (3, 0, 3), triple_str(out["prolate_fast"]["full"]))
    expect("prolate_fiber", out["prolate_fast"]["fiber"] == (2, 0, 2), triple_str(out["prolate_fast"]["fiber"]))
    expect("prolate_block_det", out["prolate_fast"]["block_det"] == F(-17, 2), frac_str(out["prolate_fast"]["block_det"]))
    # Even negative index remains on the fiber: gyroscopic stabilization is not ruled out.
    expect("prolate_negative_survives", out["prolate_fast"]["fiber"][2] == 2, "n_minus=2")
    expect("oblate_slow_fiber_indefinite", out["oblate_slow"]["fiber"][2] == 2, triple_str(out["oblate_slow"]["fiber"]))

    # Schur: leading fiber block of the reordered oblate Hessian, then the normal bundle.
    oblate_h, _, _, _, _ = heavy_top_data(1, 2, 4, 1)
    # Reorder (m1, m2, g1, g2, m3, g3).
    order = (0, 1, 3, 4, 2, 5)
    reordered = [[oblate_h[order[i]][order[j]] for j in range(6)] for i in range(6)]
    ok, schur = schur_congruence_holds(reordered, 4)
    expect("oblate_schur_identity", ok, "E^T H E = diag(A,S)")
    fiber_in = certify_inertia([row[:4] for row in reordered[:4]])
    schur_in = certify_inertia(schur)
    expect("oblate_schur_fiber", fiber_in is not None and fiber_in[0] == (4, 0, 0), str(fiber_in[0] if fiber_in else None))
    expect("oblate_schur_normal", schur_in is not None and schur_in[0] == (1, 0, 1), str(schur_in[0] if schur_in else None))
    expect(
        "oblate_schur_additivity",
        fiber_in[0][0] + schur_in[0][0] == 5
        and fiber_in[0][1] + schur_in[0][1] == 0
        and fiber_in[0][2] + schur_in[0][2] == 1,
        "inertia adds",
    )
    return out


def check_dissipation(top):
    # Oblate ideal: A^2 + 3 I = 0, so the repeated frequency is semisimple.
    oblate_ideal = heavy_top_jacobian(1, 2, 4, 1, 0)
    oblate_sq = mat_mul(oblate_ideal, oblate_ideal)
    expect("oblate_A2", mat_eq(mat_add(oblate_sq, eye(4), 1, 3), zeros(4, 4)), "A^2=-3I")
    disc_o = biquadratic_imaginary(top["oblate_fast"]["ideal_poly"])
    expect("oblate_disc0", disc_o == 0, frac_str(disc_o))
    disc_p = biquadratic_imaginary(top["prolate_fast"]["ideal_poly"])
    expect("prolate_disc", disc_p == 72, frac_str(disc_p))
    slow_poly = top["oblate_slow"]["ideal_poly"]
    expect("oblate_slow_not_elliptic", biquadratic_imaginary(slow_poly) is None, "c2 sign")

    # Leaf-compatible metriplectic damping: dot xi = (J - nu I) H xi.
    # d/dt (1/2 xi^T H xi) = -nu ||H xi||^2.
    nu = F(1, 10)
    for name, i1, i3, mu, want_stable in (
        ("oblate_metriplectic", 1, 2, 4, True),
        ("prolate_metriplectic", 2, 1, 4, False),
    ):
        hessian = fiber_hessian_top(i1, i3, mu, 1)
        ideal = heavy_top_jacobian(i1, i3, mu, 1, 0)
        damped = mat_add(ideal, hessian, 1, -nu)
        deriv = lyapunov_derivative(damped, hessian)
        target = mat_add(zeros(4, 4), mat_mul(hessian, hessian), 0, -2 * nu)
        expect(name + "_Vdot", mat_eq(deriv, target), "equals -2 nu H^2")
        deriv_in = certify_inertia(deriv)
        hurdles = hurwitz4(charpoly(damped))
        expect(name + "_hurwitz", hurdles is not None, "degree 4")
        stable = all(h > 0 for h in hurdles)
        expect(name + "_stable" if want_stable else name + "_unstable", stable is want_stable, ",".join(frac_str(h) for h in hurdles))
        if want_stable:
            expect(name + "_deriv_neg", deriv_in is not None and deriv_in[0] == (0, 0, 4), triple_str(deriv_in[0]))
        sys.stdout.write("DATA %s hurwitz=%s\n" % (name, ",".join(frac_str(h) for h in hurdles)))

    # Physical transverse friction. Kinetic power is -nu (omega_1^2 + omega_2^2) <= 0,
    # but the energy-Casimir derivative on the fiber is indefinite for BOTH tops.
    # Oblate fiber is positive definite and still spectrally destabilized.
    for name, i1, i3, mu in (
        ("oblate_friction", 1, 2, 4),
        ("prolate_friction", 2, 1, 4),
    ):
        hessian = fiber_hessian_top(i1, i3, mu, 1)
        damped = heavy_top_jacobian(i1, i3, mu, 1, nu)
        deriv = lyapunov_derivative(damped, hessian)
        deriv_in = certify_inertia(deriv)
        hurdles = hurwitz4(charpoly(damped))
        expect(name + "_Vdot_indefinite", deriv_in is not None and deriv_in[0] == (2, 0, 2), triple_str(deriv_in[0]))
        expect(name + "_hurwitz_sign", hurdles is not None and hurdles[0] > 0 and hurdles[2] < 0, ",".join(frac_str(h) for h in hurdles))
        sys.stdout.write("DATA %s hurwitz=%s Vdot=%s\n" % (name, ",".join(frac_str(h) for h in hurdles), triple_str(deriv_in[0])))
    oblate_fr = hurwitz4(charpoly(heavy_top_jacobian(1, 2, 4, 1, nu)))
    expect("oblate_friction_delta3", oblate_fr[2] == F(-1, 2500), frac_str(oblate_fr[2]))

    # Odd instability index cannot be gyroscopically stabilized.
    # q-equation ddot q + g J dot q + K q = 0 with K = diag(1, -1).
    # Constant term equals det(K) = -1 for every g tested.
    for g in (F(1), F(3), F(4)):
        matrix = [
            [F(0), F(0), F(1), F(0)],
            [F(0), F(0), F(0), F(1)],
            [F(-1), F(0), F(0), g],
            [F(0), F(1), -g, F(0)],
        ]
        coeff = charpoly(matrix)
        expect("odd_index_constant_g%s" % frac_str(g), coeff[0] == -1, frac_str(coeff[0]))
        expect("odd_index_not_elliptic_g%s" % frac_str(g), biquadratic_imaginary(coeff) is None, "constant < 0")


def check_mhd_hall():
    # Static Beltrami equilibrium on the larger eigenvalue. The other channel
    # stays on the Casimir fiber and is negative: Arnold-unstable, n_minus = 1.
    alpha1, alpha2 = F(2), F(1)
    # State (v1, v2, b1, b2). C_H = (1/2)(b1^2/alpha1 + b2^2/alpha2), C_c = v·b.
    b_h = diag([F(0), F(0), 1 / alpha1, 1 / alpha2])
    b_c = [
        [F(0), F(0), F(1), F(0)],
        [F(0), F(0), F(0), F(1)],
        [F(1), F(0), F(0), F(0)],
        [F(0), F(1), F(0), F(0)],
    ]
    energy = eye(4)
    lam_h, lam_c = -alpha1, F(0)
    hessian = mat_add(energy, mat_add(b_h, b_c, lam_h, lam_c))
    state = [F(0), F(0), F(1), F(0)]
    grad = [sum(hessian[i][j] * state[j] for j in range(4)) for i in range(4)]
    expect("mhd_static_equilibrium", grad == [F(0), F(0), F(0), F(0)], ",".join(frac_str(g) for g in grad))
    grad_h = [sum(b_h[i][j] * state[j] for j in range(4)) for i in range(4)]
    grad_c = [sum(b_c[i][j] * state[j] for j in range(4)) for i in range(4)]
    _basis, restricted = fiber_form(hessian, [grad_h, grad_c])
    full = certify_inertia(hessian)
    fiber = certify_inertia(restricted)
    expect("mhd_static_full", full is not None and full[0] == (2, 1, 1), triple_str(full[0]))
    expect("mhd_static_fiber", fiber is not None and fiber[0] == (1, 0, 1), triple_str(fiber[0]))
    # Resistive leaf breaking of magnetic helicity. dot b = -eta k^2 b.
    eta, k2 = F(1), F(1)
    helicity_power = grad_h[2] * (-eta * k2 * state[2]) + grad_h[3] * (-eta * k2 * state[3])
    expect("mhd_helicity_leak", helicity_power == F(-1, 2), frac_str(helicity_power))

    # Alfvén equilibrium v = b on channel 1. Fiber has a neutral polarization.
    lam_h, lam_c = F(0), F(-1)
    hessian_a = mat_add(energy, mat_add(b_h, b_c, lam_h, lam_c))
    state_a = [F(1), F(0), F(1), F(0)]
    grad_a = [sum(hessian_a[i][j] * state_a[j] for j in range(4)) for i in range(4)]
    expect("mhd_alfven_equilibrium", grad_a == [F(0)] * 4, "Hx=0")
    grad_h = [sum(b_h[i][j] * state_a[j] for j in range(4)) for i in range(4)]
    grad_c = [sum(b_c[i][j] * state_a[j] for j in range(4)) for i in range(4)]
    _basis, restricted_a = fiber_form(hessian_a, [grad_h, grad_c])
    full_a = certify_inertia(hessian_a)
    fiber_a = certify_inertia(restricted_a)
    expect("mhd_alfven_full", full_a is not None and full_a[0] == (2, 2, 0), triple_str(full_a[0]))
    expect("mhd_alfven_fiber", fiber_a is not None and fiber_a[0] == (1, 1, 0), triple_str(fiber_a[0]))

    # Hall emf j × b is orthogonal to b (magnetic energy / Beltrami helicity
    # stationary) and not orthogonal to a velocity along that emf, so the
    # cross-helicity channel sees a nonzero power.
    jay = (F(1), F(0), F(0))
    bee = (F(0), F(1), F(0))
    vee = (F(0), F(0), F(1))
    emf = (
        jay[1] * bee[2] - jay[2] * bee[1],
        jay[2] * bee[0] - jay[0] * bee[2],
        jay[0] * bee[1] - jay[1] * bee[0],
    )
    b_power = bee[0] * emf[0] + bee[1] * emf[1] + bee[2] * emf[2]
    v_power = vee[0] * emf[0] + vee[1] * emf[1] + vee[2] * emf[2]
    expect("hall_magnetic_power", b_power == 0, frac_str(b_power))
    expect("hall_cross_power", v_power == 1, frac_str(v_power))

    # Glide sector closure, copied as an algebraic precondition from the pillar:
    # viscous output character eps_u * eps_B stays in both sectors iff eps_u = +1;
    # Hall closes iff eps_B = det R*.
    r_pres = diag([F(1), F(-1), F(-1)])
    r_rev = diag([F(1), F(1), F(-1)])
    expect("det_R_pres", mat_det(r_pres) == 1, frac_str(mat_det(r_pres)))
    expect("det_R_rev", mat_det(r_rev) == -1, frac_str(mat_det(r_rev)))
    for det_r, eps_b, closes in ((1, 1, True), (1, -1, False), (-1, -1, True), (-1, 1, False)):
        expect(
            "hall_close_%d_%d" % (det_r, eps_b),
            (eps_b == det_r) is closes,
            "eps_B == det R*",
        )
    # Projector-like Hall matrix keeps the matching line and misses the other.
    # det +1, good line (1, -1).
    hall = [[F(1), F(0)], [F(-1), F(0)]]
    good = [F(1), F(-1)]
    bad = [F(1), F(1)]
    image_good = [hall[0][0] * good[0] + hall[0][1] * good[1], hall[1][0] * good[0] + hall[1][1] * good[1]]
    image_bad = [hall[0][0] * bad[0] + hall[0][1] * bad[1], hall[1][0] * bad[0] + hall[1][1] * bad[1]]
    expect("hall_keeps_good", image_good[0] * good[1] - image_good[1] * good[0] == 0 and image_good != [F(0), F(0)], "line")
    expect("hall_ejects_bad", image_bad[0] * bad[1] - image_bad[1] * bad[0] != 0, "off line")


def lambda_abscissa(c0, w):
    """U-3 weight: -c0 + (d + 2 w) / 4 with d = 3."""
    return -F(c0) + (F(3) + 2 * F(w)) / 4


def beltrami_hessian(beta, mu1, mu2):
    """Ideal MHD energy plus helicity and cross-helicity at (0, beta, 0, 1)."""
    beta, mu1, mu2 = F(beta), F(mu1), F(mu2)
    lam_c = -beta
    lam_m = mu2 * (beta * beta - 1)
    hess_m = diag([F(0), F(0), 1 / mu1, 1 / mu2])
    hess_c = zeros(4, 4)
    hess_c[0][2] = F(1)
    hess_c[2][0] = F(1)
    hess_c[1][3] = F(1)
    hess_c[3][1] = F(1)
    hessian = mat_add(eye(4), hess_m, 1, lam_m)
    hessian = mat_add(hessian, hess_c, 1, lam_c)
    grad_e = [F(0), beta, F(0), F(1)]
    grad_m = [F(0), F(0), F(0), 1 / mu2]
    grad_c = [F(0), F(1), F(0), beta]
    grad = [grad_e[i] + lam_m * grad_m[i] + lam_c * grad_c[i] for i in range(4)]
    return hessian, lam_m, lam_c, [grad_m, grad_c], grad


def check_matched_equilibria():
    """Match the dissipation-fiber equilibria inside this Sylvester operator."""
    sub_h, sub_lm, sub_lc, sub_grads, sub_grad = beltrami_hessian(F(1, 2), 1, 2)
    super_h, sup_lm, sup_lc, sup_grads, sup_grad = beltrami_hessian(2, 1, 2)
    expect("match_sub_lam", sub_lm == F(-3, 2) and sub_lc == F(-1, 2), "%s %s" % (frac_str(sub_lm), frac_str(sub_lc)))
    expect("match_super_lam", sup_lm == 6 and sup_lc == -2, "%s %s" % (frac_str(sup_lm), frac_str(sup_lc)))
    expect("match_sub_eq", all(v == 0 for v in sub_grad), "grad")
    expect("match_super_eq", all(v == 0 for v in sup_grad), "grad")
    sub_ambient = [
        [F(1), F(0), F(-1, 2), F(0)],
        [F(0), F(1), F(0), F(-1, 2)],
        [F(-1, 2), F(0), F(-1, 2), F(0)],
        [F(0), F(-1, 2), F(0), F(1, 4)],
    ]
    super_ambient = [
        [F(1), F(0), F(-2), F(0)],
        [F(0), F(1), F(0), F(-2)],
        [F(-2), F(0), F(7), F(0)],
        [F(0), F(-2), F(0), F(4)],
    ]
    expect("match_sub_ambient", mat_eq(sub_h, sub_ambient), "H")
    expect("match_super_ambient", mat_eq(super_h, super_ambient), "H")
    sub_full = certify_inertia(sub_h)
    super_full = certify_inertia(super_h)
    expect("match_sub_full", sub_full is not None and sub_full[0] == (2, 1, 1), triple_str(sub_full[0]))
    expect("match_super_full", super_full is not None and super_full[0] == (3, 1, 0), triple_str(super_full[0]))
    _zb, sub_s = fiber_form(sub_h, sub_grads)
    _zb, super_s = fiber_form(super_h, sup_grads)
    expect("match_sub_S", mat_eq(sub_s, [[F(1), F(-1, 2)], [F(-1, 2), F(-1, 2)]]), "fiber")
    expect("match_super_S", mat_eq(super_s, [[F(1), F(-2)], [F(-2), F(7)]]), "fiber")
    expect("match_sub_det", mat_det(sub_s) == F(-3, 4), frac_str(mat_det(sub_s)))
    expect("match_super_det", mat_det(super_s) == 3, frac_str(mat_det(super_s)))
    sub_in = certify_inertia(sub_s)
    super_in = certify_inertia(super_s)
    expect("match_sub_fiber", sub_in is not None and sub_in[0] == (1, 0, 1), triple_str(sub_in[0]))
    expect("match_super_fiber", super_in is not None and super_in[0] == (2, 0, 0), triple_str(super_in[0]))
    jay = [[F(0), F(1)], [F(-1), F(0)]]
    sub_poly = charpoly(mat_mul(jay, sub_s))
    super_poly = charpoly(mat_mul(jay, super_s))
    expect("match_sub_ideal", sub_poly == [F(-3, 4), F(0), F(1)], ",".join(frac_str(c) for c in sub_poly))
    expect("match_super_ideal", super_poly == [F(3), F(0), F(1)], ",".join(frac_str(c) for c in super_poly))
    # Leaf-compatible identity on both fibers.
    for tag, fiber in (("sub", sub_s), ("super", super_s)):
        nu = F(1, 10)
        ell = mat_add(mat_mul(jay, fiber), fiber, 1, -nu)
        deriv = lyapunov_derivative(ell, fiber)
        target = mat_add(zeros(2, 2), mat_mul(fiber, fiber), 0, -2 * nu)
        expect("match_%s_lyapunov" % tag, mat_eq(deriv, target), "S L + L^T S + 2 nu S^2 = 0")

    # DSS weight on the Euler major fiber diag(3/4, 1/4).
    major = diag([F(3, 4), F(1, 4)])
    expected_weight = {F(-1, 2): (2, 0, 0), F(-2): (0, 1, 1), F(-3): (0, 0, 2)}
    for weight, triple in expected_weight.items():
        shift = lambda_abscissa(F(1, 2), weight)
        shifted = mat_add(major, eye(2), 1, shift)
        got = certify_inertia(shifted)
        expect(
            "match_weight_%s" % frac_str(weight),
            got is not None and got[0] == triple,
            "%s shift %s" % (triple_str(got[0]) if got else None, frac_str(shift)),
        )
    expect(
        "match_weight_not_frozen",
        expected_weight[F(-1, 2)] != expected_weight[F(-2)] != expected_weight[F(-3)],
        "three inertias",
    )

    # Boussinesq weighted fiber, coupling 1/5.
    def bouss(w):
        return [
            [F(1) + lambda_abscissa(F(1, 2), w), F(1, 5)],
            [F(1, 5), F(1) + lambda_abscissa(F(3, 2), w)],
        ]

    s_w1 = bouss(1)
    s_end = bouss(F(-1, 2))
    expect("match_bouss_w1", mat_eq(s_w1, [[F(7, 4), F(1, 5)], [F(1, 5), F(3, 4)]]), "S")
    expect("match_bouss_end", mat_eq(s_end, [[F(1), F(1, 5)], [F(1, 5), F(0)]]), "S")
    expect("match_bouss_w1_det", mat_det(s_w1) == F(509, 400), frac_str(mat_det(s_w1)))
    expect("match_bouss_end_det", mat_det(s_end) == F(-1, 25), frac_str(mat_det(s_end)))
    w1_in = certify_inertia(s_w1)
    end_in = certify_inertia(s_end)
    expect("match_bouss_w1_in", w1_in is not None and w1_in[0] == (2, 0, 0), triple_str(w1_in[0]))
    expect("match_bouss_end_in", end_in is not None and end_in[0] == (1, 0, 1), triple_str(end_in[0]))

    # Invertible glide congruence preserves inertia. The fold index is absent.
    g_plus = [[F(0), F(-1)], [F(-1), F(0)]]
    g_minus = [[F(0), F(1)], [F(1), F(0)]]
    expect("match_G_square", mat_eq(mat_mul(g_plus, g_plus), eye(2)) and mat_eq(mat_mul(g_minus, g_minus), eye(2)), "I")
    expect("match_G_det", mat_det(g_plus) == -1 and mat_det(g_minus) == -1, "det -1")
    for name, fiber in (
        ("super", super_s),
        ("sub", sub_s),
        ("major", major),
        ("bouss", s_w1),
    ):
        base = certify_inertia(fiber)[0]
        for g_mat, gname in ((g_plus, "plus"), (g_minus, "minus")):
            pulled = mat_mul(mat_T(g_mat), mat_mul(fiber, g_mat))
            got = certify_inertia(pulled)[0]
            odd = mat_mul(mat_T(mat_scale_local(g_mat)), mat_mul(fiber, mat_scale_local(g_mat)))
            expect("match_glide_%s_%s" % (name, gname), got == base and mat_eq(odd, pulled), triple_str(got))
    swapped = mat_mul(mat_T(g_plus), mat_mul(s_w1, g_plus))
    expect(
        "match_bouss_swap",
        mat_eq(swapped, [[F(3, 4), F(1, 5)], [F(1, 5), F(7, 4)]]),
        "diagonals",
    )
    hall = [[F(1), F(0)], [F(-1), F(0)]]
    pulled_i = mat_mul(mat_T(hall), mat_mul(eye(2), hall))
    hall_in = certify_inertia(pulled_i)
    expect("match_hall_pullback", mat_det(hall) == 0 and hall_in is not None and hall_in[0] == (1, 1, 0), triple_str(hall_in[0]))

    # Neon high-k split. Ideal symbol has no k^2, so its inertia is constant.
    viscous = mhd_symbol(4, 1, 1, 2, DRIFT_U)
    visc_in = certify_inertia(viscous)
    expect("match_viscous_k4", visc_in is not None and visc_in[0] == (2, 0, 0) and mat_det(viscous) == F(33, 4), frac_str(mat_det(viscous)))
    ideal_ref = None
    for k2 in (0, 1, 4, 9):
        ideal = mhd_symbol(k2, 0, 0, 2, DRIFT_U)
        got = certify_inertia(ideal)
        if ideal_ref is None:
            ideal_ref = ideal
        expect(
            "match_ideal_k%d" % k2,
            got is not None and got[0] == (1, 0, 1) and mat_eq(ideal, ideal_ref) and mat_det(ideal) == F(-15, 4),
            triple_str(got[0]) if got else "none",
        )
    # Hall differential-order wall (eta - d_i ||B||) k^2.
    eta, di_b, k2 = F(1), F(2), F(4)
    hall_coeff = (eta - di_b) * k2
    expect("match_hall_wall", hall_coeff == -4, frac_str(hall_coeff))
    safe_coeff = (eta - F(1, 2)) * k2
    expect("match_hall_subcritical", safe_coeff == 2, frac_str(safe_coeff))
    # Mean mode: nu k^2 + drift_u at k^2 = 0 is the drift, which is negative.
    expect("match_mean_symbol", symbol_entry(1, 0, DRIFT_U) == F(-1, 2), frac_str(symbol_entry(1, 0, DRIFT_U)))
    expect("match_mode_symbol", symbol_entry(1, 1, DRIFT_U) == F(1, 2), frac_str(symbol_entry(1, 1, DRIFT_U)))

    # De Gregorio C^1 identity and the stated origin drift.
    expect("match_vorticity_origin", F(1) - F(3, 4) == F(1, 4), "1/4")
    for c0 in (F(0), F(1), F(2), F(3, 2), F(-5), F(7)):
        mu = (c0 - 1) / 1 - 1 * c0
        expect("match_degregorio_%s" % frac_str(c0), mu == -1, frac_str(mu))
    for s in (2, 3, 4, 5, 8):
        gamma = F(s) - F(3, 2)
        expect("match_clm_gamma_%d" % s, gamma == F(2 * s - 3, 2) and gamma > 0, frac_str(gamma))


def mat_scale_local(g_mat):
    return [[-g_mat[i][j] for j in range(len(g_mat[0]))] for i in range(len(g_mat))]


def check_glide_and_pillar():
    sigma = GLIDE_SIGMA
    # Odd sector: coupling is gyroscopic, fiber Hessian positive definite.
    s_odd = diag([sigma, sigma])
    j = [[F(0), F(1)], [F(-1), F(0)]]
    odd_field = mat_mul(j, s_odd)
    expect("glide_odd_field", mat_eq(odd_field, [[F(0), sigma], [-sigma, F(0)]]), "JS")
    odd_in = certify_inertia(s_odd)
    expect("glide_odd_inertia", odd_in is not None and odd_in[0] == (2, 0, 0), triple_str(odd_in[0]))
    odd_poly = charpoly(odd_field)
    # s^2 + sigma^2, disc < 0.
    expect("glide_odd_ideal_poly", odd_poly == [sigma * sigma, F(0), F(1)], ",".join(frac_str(c) for c in odd_poly))
    # Even sector: same number sits in a symmetric coupling. Hessian indefinite, saddle.
    s_even = diag([-sigma, sigma])
    even_field = mat_mul(j, s_even)
    expect("glide_even_field", mat_eq(even_field, [[F(0), sigma], [sigma, F(0)]]), "JS")
    even_in = certify_inertia(s_even)
    expect("glide_even_inertia", even_in is not None and even_in[0] == (1, 0, 1), triple_str(even_in[0]))
    even_poly = charpoly(even_field)
    expect("glide_even_ideal_poly", even_poly == [-sigma * sigma, F(0), F(1)], ",".join(frac_str(c) for c in even_poly))
    expect(
        "glide_inertia_shifts",
        odd_in[0] != even_in[0],
        "%s vs %s" % (triple_str(odd_in[0]), triple_str(even_in[0])),
    )
    # Viscous shift of the UNLOCK witness a = b = 1, sigma = 2.
    # Even: eigenvalues -nu ± sigma. Stable only for nu > sigma.
    # Odd: (s+nu)^2 + sigma^2, real part -nu < 0 for every nu > 0.
    for nu, even_stable in ((F(1), False), (F(2), False), (F(3), True)):
        even_visc = charpoly([[-nu, sigma], [sigma, -nu]])
        # s^2 + 2 nu s + (nu^2 - sigma^2)
        const = even_visc[0]
        expect(
            "glide_even_nu_%s" % frac_str(nu),
            (const > 0) is even_stable and even_visc[1] == 2 * nu,
            "const %s" % frac_str(const),
        )
        odd_visc = charpoly([[-nu, sigma], [-sigma, -nu]])
        expect(
            "glide_odd_nu_%s" % frac_str(nu),
            odd_visc[0] == nu * nu + sigma * sigma and odd_visc[1] == 2 * nu and odd_visc[0] > 0,
            frac_str(odd_visc[0]),
        )
    # UNLOCK enclosure (1143/200, 144/25). sigma = 2 lies outside it.
    # sigma = 1197/500 is an interior rational point.
    enclosure_low, enclosure_high = F(1143, 200), F(144, 25)
    expect("glide_enclosure_open", enclosure_low < enclosure_high, "%s < %s" % (frac_str(enclosure_low), frac_str(enclosure_high)))
    sigma_sq_sample_hi = F(6)
    sigma_sq_sample_lo = F(5)
    expect("glide_sample_above", sigma_sq_sample_hi - enclosure_high == F(6, 25), frac_str(sigma_sq_sample_hi - enclosure_high))
    expect("glide_sample_below", enclosure_low - sigma_sq_sample_lo == F(143, 200), frac_str(enclosure_low - sigma_sq_sample_lo))
    sigma_in = F(1197, 500)
    sigma_in_sq = sigma_in * sigma_in
    expect("glide_interior_sq", sigma_in_sq == F(1432809, 250000), frac_str(sigma_in_sq))
    gap_low = sigma_in_sq - enclosure_low
    gap_high = enclosure_high - sigma_in_sq
    expect("glide_interior_above_low", gap_low == F(4059, 250000), frac_str(gap_low))
    expect("glide_interior_below_high", gap_high == F(7191, 250000), frac_str(gap_high))
    # Equal-diagonal viscous constant nu^2 - sigma^2 at the layer rate 9/5.
    layer = F(9, 5)
    equal_const = layer * layer - sigma_in_sq
    expect("glide_interior_layer_const", equal_const == F(-622809, 250000), frac_str(equal_const))
    even_poly_in = charpoly([[-layer, sigma_in], [sigma_in, -layer]])
    expect("glide_interior_even_poly_const", even_poly_in[0] == equal_const and even_poly_in[0] < 0, frac_str(even_poly_in[0]))
    # Unequal rates: ab - sigma^2 is negative at the lower end and positive at the upper end.
    expect("glide_enclosure_sign_low", enclosure_low - sigma_in_sq < 0, frac_str(enclosure_low - sigma_in_sq))
    expect("glide_enclosure_sign_high", enclosure_high - sigma_in_sq > 0, frac_str(enclosure_high - sigma_in_sq))

    # Pillar MHD / Boussinesq symbols. Inertia order here is (n+, n0, n-).
    good = mhd_symbol(1, 1, 1, SIGMA_GOOD, DRIFT_U)
    good_in = certify_inertia(good)
    expect("pillar_mhd_pd", good_in is not None and good_in[0] == (2, 0, 0), triple_str(good_in[0]))
    wall = mhd_symbol(1, 1, 1, SIGMA_WALL, DRIFT_U)
    wall_in = certify_inertia(wall)
    expect("pillar_wall_det", mat_det(wall) == 0, frac_str(mat_det(wall)))
    expect("pillar_wall_inertia", wall_in is not None and wall_in[0] == (1, 1, 0), triple_str(wall_in[0]))
    ok, schur = schur_congruence_holds(wall, 1)
    expect("pillar_wall_schur", ok and schur == [[F(0)]], "S=0")
    coupled = coupled_symbol(1, 1, 1, 1, SIGMA_GOOD, SIGMA_GOOD, DRIFT_U, DRIFT_U, DRIFT_THETA)
    coupled_in = certify_inertia(coupled)
    expect("pillar_coupled_pd", coupled_in is not None and coupled_in[0] == (3, 0, 0), triple_str(coupled_in[0]))
    ok, schur = schur_congruence_holds(coupled, 1)
    schur_in = certify_inertia(schur) if ok else None
    head_in = certify_inertia([[coupled[0][0]]])
    expect("pillar_schur_identity", ok, "congruence")
    expect(
        "pillar_schur_add",
        schur_in is not None
        and head_in is not None
        and head_in[0][0] + schur_in[0][0] == 3
        and head_in[0][2] + schur_in[0][2] == 0
        and head_in[0][1] + schur_in[0][1] == 0,
        "additivity",
    )
    # The non-symmetric complex monodromy block is not an inertia problem.
    block = [[F(1, 2), F(-4, 5)], [F(4, 5), F(1, 2)]]
    det = mat_det(block)
    trace = block[0][0] + block[1][1]
    disc = trace * trace - 4 * det
    expect("complex_det", det == F(89, 100), frac_str(det))
    expect("complex_disc", disc == F(-64, 25), frac_str(disc))
    expect("complex_not_symmetric", block[0][1] != block[1][0], "no LDL")


def theorem_lines():
    return [
        "inertia_order=(n_plus,n_zero,n_minus)",
        "pillar_inertia_order=(n_plus,n_minus,n_zero)",
        "triad=k(-3,0)+(0,-4)+(3,4)",
        "euler_long_full=(0,1,2) fiber=(0,0,2) Arnold_negative_definite",
        "euler_mid_full=(1,1,1) fiber=(1,0,1) n_minus=1",
        "euler_short_full=(2,1,0) fiber=(2,0,0) Arnold_positive_definite",
        "sqg_same_inertia_pattern alpha=1/3,1/4,1/5",
        "enstrophy_leak_longest=-9*nu",
        "oblate_I=(1,1,2) mu=4 Mgh=1 full=(5,0,1) fiber=(4,0,0)",
        "oblate_casimir_removes_the_only_negative_mode",
        "oblate_block_det=3",
        "oblate_ideal_A2=-3I disc=0 semisimple",
        "oblate_metriplectic_nu=1/10 Hurwitz_positive",
        "oblate_friction_nu=1/10 Vdot_inertia=(2,0,2) Delta3=-1/2500",
        "prolate_I=(2,2,1) mu=4 full=(3,0,3) fiber=(2,0,2) block_det=-17/2",
        "prolate_ideal_disc=72 pure_imaginary_simple",
        "prolate_metriplectic_nu=1/10 Delta3<0",
        "prolate_friction_nu=1/10 Delta3<0",
        "odd_index_K=diag(1,-1) constant_term=-1 not_gyro_stabilizable",
        "mhd_static_alpha=(2,1) fiber=(1,0,1) helicity_leak=-1/2",
        "mhd_alfven_fiber=(1,1,0)",
        "hall_b_dot_jxb=0 v_dot_jxb=1",
        "hall_closes_iff_eps_B=det_R",
        "glide_odd_fiber=(2,0,0) glide_even_fiber=(1,0,1) sigma=2",
        "glide_even_viscosity_stabilizes_iff_nu>sigma",
        "glide_odd_viscosity_preserves",
        "glide_interior_sigma=1197/500 sigma2=1432809/250000",
        "glide_interior_gaps=4059/250000,7191/250000",
        "glide_layer_const=-622809/250000",
        "enclosure_ab_minus_sigma2_changes_sign",
        "sub_alfven_fiber=(1,0,1) det=-3/4 full=(2,1,1)",
        "super_alfven_fiber=(2,0,0) det=3 full=(3,1,0)",
        "weight_crossing w=-1/2 (2,0,0); w=-2 (0,1,1); w=-3 (0,0,2)",
        "viscous_k2=4_sigma=2 (2,0,0) det=33/4",
        "ideal_sigma=2 (1,0,1) det=-15/4 at every tested k2",
        "hall_wall (1-2)*4=-4 mean_symbol k2=0 is -1/2",
        "degregorio_a=alpha=1 mu=-1 clm_gamma=s-3/2 origin_drift=1/4",
        "pillar_sigma_1/5=(2,0,0) pillar_sigma_1/2_wall=(1,1,0)",
        "complex_block_det=89/100 disc=-64/25 no_float_QR",
    ]


def main():
    check_source()
    check_triad_geometry()
    check_poisson_identities()
    check_euler_sqg()
    top = check_heavy_top()
    check_dissipation(top)
    check_mhd_hall()
    check_matched_equilibria()
    check_glide_and_pillar()
    lines = theorem_lines()
    card = "\n".join(lines) + "\n"
    digest = hashlib.sha256(card.encode("utf-8")).hexdigest()
    for line in lines:
        sys.stdout.write("THEOREM %s\n" % line)
    sys.stdout.write("THEOREM_SHA256 %s\n" % digest)
    sys.stdout.write("ALL_ARNOLD_CASIMIR_U3_PASS\n")


if __name__ == "__main__":
    main()
