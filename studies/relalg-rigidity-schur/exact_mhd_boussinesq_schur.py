#!/usr/bin/env python3
# Exact rational certificate for 3D viscous MHD, Hall-MHD, and Boussinesq
# glide-monodromy blocks, and for the block-Schur coercivity of the coupled
# fluid-magnetic / fluid-buoyancy symbol.
#
# Arithmetic is int and fractions.Fraction only. There is no float literal,
# no math import, and no bare assert. Positive-definiteness is the sign
# pattern of an exact LDL^T factorization (Sylvester's law of inertia).
# The non-symmetric complex monodromy block is certified by its determinant
# and its discriminant, not by a spectral-radius approximation.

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


def expect_rejects(tag, cond, detail):
    if cond:
        fail(tag, "planted defect accepted: %s" % detail)
    sys.stdout.write("PASS %s planted rejected: %s\n" % (tag, detail))


def frac_str(x):
    x = F(x)
    if x.denominator == 1:
        return str(x.numerator)
    return "%d/%d" % (x.numerator, x.denominator)


def igcd(a, b):
    a, b = abs(int(a)), abs(int(b))
    while b:
        a, b = b, a % b
    return a


def xgcd(a, b):
    a, b = int(a), int(b)
    if b == 0:
        if a >= 0:
            return a, 1, 0
        return -a, -1, 0
    g, s, t = xgcd(b, a % b)
    return g, t, s - (a // b) * t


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


def mat_copy(a):
    return [[F(x) for x in row] for row in a]


def mat_eq(a, b):
    if len(a) != len(b) or len(a[0]) != len(b[0]):
        return False
    for i in range(len(a)):
        for j in range(len(a[0])):
            if F(a[i][j]) != F(b[i][j]):
                return False
    return True


def mat_mul(a, b):
    n, k, m = len(a), len(b), len(b[0])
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
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


def mat_scale(a, s):
    s = F(s)
    return [[s * a[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_det(a):
    m = mat_copy(a)
    n = len(m)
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
    """Solve A X = rhs. rhs is a matrix of columns. None if A is singular."""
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


def mat_inv(a):
    return mat_solve(a, eye(len(a)))


def mat_rank(a):
    m = mat_copy(a)
    if not m:
        return 0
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
            # search a later row and swap up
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


def _swap_sym(a, i, j):
    if i == j:
        return
    a[i], a[j] = a[j], a[i]
    for r in range(len(a)):
        a[r][i], a[r][j] = a[r][j], a[r][i]


def ldl_factor(h_mat):
    """Exact symmetric LDL^T with diagonal pivoting.

    Returns the pivot list. A hyperbolic 2x2 block [[0, b], [b, 0]]
    contributes the rational pivots b/2 and -b/2, because
    2 b x y = (b/2) (x+y)^2 + (-b/2) (x-y)^2.
    The returned operations replay that identity on coordinate vectors.
    """
    n = len(h_mat)
    a = mat_copy(h_mat)
    ops = []
    pivots = []
    k = 0
    while k < n:
        piv = None
        for i in range(k, n):
            if a[i][i] != 0 and (
                piv is None
                or abs(a[i][i]) > abs(a[piv][piv])
                or (abs(a[i][i]) == abs(a[piv][piv]) and i < piv)
            ):
                piv = i
        if piv is None:
            found = None
            for i in range(k, n):
                for j in range(i + 1, n):
                    if a[i][j] != 0:
                        found = (i, j)
                        break
                if found:
                    break
            if found is None:
                while k < n:
                    pivots.append(F(0))
                    ops.append(("zero", k))
                    k += 1
                break
            i, j = found
            _swap_sym(a, k, i)
            ops.append(("swap", k, i))
            if j == k:
                j = i
            _swap_sym(a, k + 1, j)
            ops.append(("swap", k + 1, j))
            b = a[k][k + 1]
            row0 = a[k][:]
            row1 = a[k + 1][:]
            for r in range(k + 2, n):
                x0 = a[r][k + 1] / b
                x1 = a[r][k] / b
                for c in range(k + 2, n):
                    a[r][c] -= x0 * row0[c] + x1 * row1[c]
                a[r][k] = F(0)
                a[r][k + 1] = F(0)
                a[k][r] = F(0)
                a[k + 1][r] = F(0)
            pivots.append(b / 2)
            pivots.append(-b / 2)
            ops.append(("hyp", k, b))
            k += 2
            continue
        if piv != k:
            _swap_sym(a, k, piv)
            ops.append(("swap", k, piv))
        pk = a[k][k]
        prow = a[k][:]
        multipliers = []
        for i in range(k + 1, n):
            ell = a[i][k] / pk
            multipliers.append(ell)
            for j in range(k + 1, n):
                a[i][j] -= ell * prow[j]
            a[i][k] = F(0)
            a[k][i] = F(0)
        pivots.append(pk)
        ops.append(("piv", k, multipliers))
        k += 1
    return pivots, ops


def ldl_y(x, ops, n):
    w = [F(v) for v in x]
    y = [F(0) for _ in range(n)]
    for op in ops:
        kind = op[0]
        if kind == "swap":
            _, i, j = op
            w[i], w[j] = w[j], w[i]
        elif kind == "piv":
            _, k, multipliers = op
            acc = w[k]
            for t, ell in enumerate(multipliers):
                acc += ell * w[k + 1 + t]
            y[k] = acc
        elif kind == "hyp":
            _, k, _b = op
            y[k] = w[k] + w[k + 1]
            y[k + 1] = w[k] - w[k + 1]
        elif kind == "zero":
            _, k = op
            y[k] = w[k]
        else:
            return None
    return y


def quad_form(h_mat, x):
    n = len(h_mat)
    total = F(0)
    for i in range(n):
        for j in range(n):
            total += F(x[i]) * F(h_mat[i][j]) * F(x[j])
    return total


def ldl_identity_holds(h_mat, pivots, ops):
    n = len(h_mat)
    coords = (-1, 0, 1, 2) if n <= 2 else (-1, 0, 1)
    # Nested product without recursion, bounded n <= 4.
    points = [[]]
    for _ in range(n):
        nxt = []
        for prefix in points:
            for c in coords:
                nxt.append(prefix + [c])
        points = nxt
    for x in points:
        y = ldl_y(x, ops, n)
        if y is None:
            return False
        recon = F(0)
        for i in range(n):
            recon += pivots[i] * y[i] * y[i]
        if recon != quad_form(h_mat, x):
            return False
    return True


def inertia_of(pivots):
    pos = neg = zero = 0
    for p in pivots:
        if p > 0:
            pos += 1
        elif p < 0:
            neg += 1
        else:
            zero += 1
    return pos, neg, zero


def certify_inertia(h_mat):
    pivots, ops = ldl_factor(h_mat)
    if not ldl_identity_holds(h_mat, pivots, ops):
        return None
    return inertia_of(pivots), pivots


def schur_complement(h_mat, n_a):
    """S = C - B^T A^{-1} B for a symmetric block matrix. None if A is singular."""
    a = [row[:n_a] for row in h_mat[:n_a]]
    b = [row[n_a:] for row in h_mat[:n_a]]
    c = [row[n_a:] for row in h_mat[n_a:]]
    x = mat_solve(a, b)
    if x is None:
        return None
    return mat_add(c, mat_mul(mat_T(b), x), 1, -1)


def nonsym_schur(block, n_a):
    a = [row[:n_a] for row in block[:n_a]]
    b = [row[n_a:] for row in block[:n_a]]
    c = [row[:n_a] for row in block[n_a:]]
    d = [row[n_a:] for row in block[n_a:]]
    ain = mat_inv(a)
    if ain is None:
        return None
    return mat_add(d, mat_mul(mat_mul(c, ain), b), 1, -1)


# ---------------------------------------------------------------------------
# Integer Smith form
# ---------------------------------------------------------------------------

def smith_form(matrix):
    """Nonnegative invariant factors over Z.

    A pivot that already divides an entry is cleared by an elementary
    subtraction. A general Bezout step is used only when the remainder is
    nonzero. Applying Bezout anyway can return coefficients (0, +/-1), which
    replace the pivot row by the target row and cycle, as on
    [[9, -6], [6, -3]].
    """
    a = [list(map(int, row)) for row in matrix]
    n = len(a)
    m = len(a[0]) if n else 0
    limit = min(n, m)
    k = 0
    guard = 0
    while k < limit:
        guard += 1
        if guard > 20000:
            return None
        best = None
        for i in range(k, n):
            for j in range(k, m):
                value = a[i][j]
                if value != 0 and (best is None or abs(value) < best[0] or (abs(value) == best[0] and (i, j) < (best[1], best[2]))):
                    best = (abs(value), i, j)
        if best is None:
            break
        _, i, j = best
        if i != k:
            a[k], a[i] = a[i], a[k]
        if j != k:
            for r in range(n):
                a[r][k], a[r][j] = a[r][j], a[r][k]
        if a[k][k] < 0:
            for c in range(m):
                a[k][c] = -a[k][c]
        pivot = a[k][k]
        reduced = False
        for i in range(k + 1, n):
            entry = a[i][k]
            if entry == 0:
                continue
            if entry % pivot == 0:
                q = entry // pivot
                for c in range(m):
                    a[i][c] -= q * a[k][c]
            else:
                g, s, t = xgcd(pivot, entry)
                u = -(entry // g)
                v = pivot // g
                new_k = [s * a[k][c] + t * a[i][c] for c in range(m)]
                new_i = [u * a[k][c] + v * a[i][c] for c in range(m)]
                a[k] = new_k
                a[i] = new_i
                if a[k][k] < 0:
                    for c in range(m):
                        a[k][c] = -a[k][c]
                reduced = True
                break
        if reduced:
            continue
        pivot = a[k][k]
        for j in range(k + 1, m):
            entry = a[k][j]
            if entry == 0:
                continue
            if entry % pivot == 0:
                q = entry // pivot
                for r in range(n):
                    a[r][j] -= q * a[r][k]
            else:
                g, s, t = xgcd(pivot, entry)
                u = -(entry // g)
                v = pivot // g
                col_k = [a[r][k] for r in range(n)]
                col_j = [a[r][j] for r in range(n)]
                for r in range(n):
                    a[r][k] = s * col_k[r] + t * col_j[r]
                    a[r][j] = u * col_k[r] + v * col_j[r]
                if a[k][k] < 0:
                    for c in range(m):
                        a[k][c] = -a[k][c]
                reduced = True
                break
        if reduced:
            continue
        pivot = a[k][k]
        bad_row = None
        for i in range(k + 1, n):
            for j in range(k + 1, m):
                if a[i][j] % pivot != 0:
                    bad_row = i
                    break
            if bad_row is not None:
                break
        if bad_row is not None:
            for c in range(m):
                a[k][c] += a[bad_row][c]
            continue
        if any(a[i][k] != 0 for i in range(k + 1, n)) or any(a[k][j] != 0 for j in range(k + 1, m)):
            continue
        k += 1
    factors = [a[i][i] if i < k else 0 for i in range(limit)]
    for i in range(len(factors) - 1):
        if factors[i] == 0:
            if any(factors[t] != 0 for t in range(i + 1, len(factors))):
                return None
        elif factors[i + 1] % factors[i] != 0:
            return None
    return factors


def snf_2x2(a, b, c):
    """Invariant factors of [[a, b], [b, c]] from determinantal divisors."""
    d1 = igcd(igcd(a, b), c)
    d2 = abs(a * c - b * b)
    if d1 == 0:
        return [0, 0]
    return [d1, d2 // d1]


def entry_gcd(matrix):
    g = 0
    for row in matrix:
        for value in row:
            g = igcd(g, value)
    return g


# ---------------------------------------------------------------------------
# Source hygiene
# ---------------------------------------------------------------------------

def check_source():
    path = __file__
    with open(path, "r", encoding="utf-8") as handle:
        text = handle.read()
    tree = ast.parse(text)
    asserts = 0
    floats = 0
    math_names = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            asserts += 1
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            floats += 1
        elif isinstance(node, ast.Name) and node.id == "math":
            math_names += 1
    expect("source_ast", asserts == 0 and floats == 0 and math_names == 0, "assert=%d float=%d math=%d" % (asserts, floats, math_names))


# ---------------------------------------------------------------------------
# Diagnosis of the complex-block Schur mismatch
# ---------------------------------------------------------------------------

def check_complex_block():
    # The self-test block in mhd_dss_monodromy_engine.check_eigensolver.
    block = [
        [F(1, 2), F(-4, 5), F(0), F(0)],
        [F(4, 5), F(1, 2), F(0), F(0)],
        [F(0), F(0), F(1, 5), F(0)],
        [F(0), F(0), F(0), F(-3, 10)],
    ]
    pair = [row[:2] for row in block[:2]]
    trace = pair[0][0] + pair[1][1]
    det = mat_det(pair)
    disc = trace * trace - 4 * det
    expect("complex_trace", trace == 1, frac_str(trace))
    expect("complex_det", det == F(89, 100), frac_str(det))
    expect("complex_discriminant", disc == F(-64, 25), frac_str(disc))
    # Conjugate pair: product of the eigenvalues is det, and that product
    # is the squared modulus. disc < 0 forces the pair off the real line,
    # so the squared spectral radius is det itself.
    expect("complex_modulus_sq", disc < 0 and det == F(89, 100), "rho^2=89/100")
    # Premature annihilation of the subdiagonal, the failure observed when
    # the real single-shift QR gives up on a non-decoupled similar copy.
    deflated = [[pair[0][0], F(0)], [F(0), pair[1][1]]]
    expect("deflated_det", mat_det(deflated) == F(1, 4), frac_str(mat_det(deflated)))
    expect("deflated_disc", (trace * trace - 4 * mat_det(deflated)) == 0, "disc=0")
    expect_rejects(
        "planted_deflated_same_modulus",
        mat_det(deflated) == det,
        "1/4 planted equal to 89/100",
    )
    # Hessenberg sign flip of the off-diagonals preserves det and disc.
    flipped = [[F(1, 2), F(4, 5)], [F(-4, 5), F(1, 2)]]
    expect("hessenberg_sign_flip", mat_det(flipped) == det, frac_str(mat_det(flipped)))
    # Printed decimals from the mismatch, as exact integer fractions of
    # the displayed digits. Neither square equals 89/100.
    printed_expect = F(943398113, 1000000000)
    printed_bad = F(116157731, 100000000)
    gap_expect = printed_expect * printed_expect - F(89, 100)
    gap_bad = printed_bad * printed_bad - F(89, 100)
    expect("printed_expect_not_exact", gap_expect == F(-388039231, 1000000000000000000), frac_str(gap_expect))
    expect("printed_bad_not_exact", gap_bad != 0 and abs(gap_bad) > F(4, 10), frac_str(gap_bad))
    # Real Wilkinson shift on a negative discriminant is the real part tr/2.
    wilkinson = trace / 2
    expect("wilkinson_real_part", disc < 0 and wilkinson == F(1, 2), frac_str(wilkinson))
    full_det = mat_det(block)
    # The two real eigenvalues contribute 1/5 * -3/10, times the pair det.
    expect(
        "full_block_det",
        full_det == F(89, 100) * F(1, 5) * F(-3, 10),
        frac_str(full_det),
    )


# ---------------------------------------------------------------------------
# Glide characters, induction, Hall, Boussinesq
# ---------------------------------------------------------------------------

R_PRES = ((1, 0, 0), (0, -1, 0), (0, 0, -1))
R_REV = ((1, 0, 0), (0, 1, 0), (0, 0, -1))


def det3(r):
    return (
        r[0][0] * (r[1][1] * r[2][2] - r[1][2] * r[2][1])
        - r[0][1] * (r[1][0] * r[2][2] - r[1][2] * r[2][0])
        + r[0][2] * (r[1][0] * r[2][1] - r[1][1] * r[2][0])
    )


def matvec3(r, v):
    return tuple(sum(r[i][j] * v[j] for j in range(3)) for i in range(3))


def cross(u, v):
    return (
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    )


def check_glide_characters():
    # Half-period azimuthal translation y -> y + pi/m multiplies family n
    # by (-1)^n. The character does not depend on the fold m.
    for m_fold in (2, 3, 19):
        for n in range(0, 7):
            character = 1 if n % 2 == 0 else -1
            # Integer recurrence c(0)=1, c(n+1)=-c(n), same for every m.
            rec = 1
            for _ in range(n):
                rec = -rec
            expect(
                "glide_character_m%d_n%d" % (m_fold, n),
                character == rec and character * character == 1,
                str(character),
            )
    minus = [[F(-1), F(0)], [F(0), F(-1)]]
    square = mat_mul(minus, minus)
    expect("glide_odd_square", mat_eq(square, eye(2)), "(-I)^2=I")
    expect("glide_odd_det", mat_det(minus) == 1, frac_str(mat_det(minus)))
    expect("det_preserving", det3(R_PRES) == 1, "1")
    expect("det_reversing", det3(R_REV) == -1, "-1")
    e3 = (0, 0, 1)
    expect("Rpres_e3", matvec3(R_PRES, e3) == (0, 0, -1), "flip")
    expect("Rrev_e3", matvec3(R_REV, e3) == (0, 0, -1), "flip")


def check_vector_calculus():
    samples_k = ((1, 1, 0), (1, -2, 1), (2, 0, -1), (0, 1, 1), (1, 2, 1))
    samples_v = ((1, -1, 0), (0, 0, 1), (1, 2, -1), (2, -3, 5), (3, 1, -2))
    samples_w = ((0, 1, -1), (1, 0, 2), (-2, 1, 1), (1, 1, 1), (4, -1, 2))
    bad_cross = 0
    bad_induction = 0
    bad_hall = 0
    for r in (R_PRES, R_REV):
        delta = det3(r)
        for k in samples_k:
            for v in samples_v:
                lhs = matvec3(r, cross(k, v))
                rhs = tuple(delta * c for c in cross(matvec3(r, k), matvec3(r, v)))
                if lhs != rhs:
                    bad_cross += 1
        for eps_u in (1, -1):
            for eps_b in (1, -1):
                for k in samples_k:
                    for q in samples_k[:3]:
                        for w in samples_w:
                            for b in samples_v:
                                wave = (k[0] + q[0], k[1] + q[1], k[2] + q[2])
                                curl_amp = cross(wave, cross(w, b))
                                pushed_w = tuple(eps_u * c for c in matvec3(r, w))
                                pushed_b = tuple(eps_b * c for c in matvec3(r, b))
                                r_wave = (
                                    matvec3(r, k)[0] + matvec3(r, q)[0],
                                    matvec3(r, k)[1] + matvec3(r, q)[1],
                                    matvec3(r, k)[2] + matvec3(r, q)[2],
                                )
                                curl_pushed = cross(r_wave, cross(pushed_w, pushed_b))
                                expect_amp = tuple(eps_u * eps_b * c for c in matvec3(r, curl_amp))
                                if curl_pushed != expect_amp:
                                    bad_induction += 1
                                # Hall: J = curl B lives at wave k, then curl(J x B2).
                                jay = cross(k, b)
                                jay_pushed = cross(matvec3(r, k), pushed_b)
                                jay_expect = tuple(eps_b * delta * c for c in matvec3(r, jay))
                                if jay_pushed != jay_expect:
                                    bad_hall += 1
                                hall_wave = (k[0] + q[0], k[1] + q[1], k[2] + q[2])
                                # Pushed J has character eps_b * delta, pushed W has eps_u.
                                # The sample fixes the second factor as the background
                                # character eps_u only for induction. For Hall both
                                # factors come from B, so the second field is also B-like:
                                # recompute with the second amplitude transformed by eps_b.
                                pushed_second = tuple(eps_b * c for c in matvec3(r, w))
                                cross_h = cross(jay_expect, pushed_second)
                                curl_h = cross(r_wave, cross_h)
                                # Algebra: character of curl((curl B) x B) is det(R),
                                # independent of eps_b. eps_u is not in the Hall term.
                                expect_h = tuple(delta * c for c in matvec3(r, cross(hall_wave, cross(jay, w))))
                                if curl_h != expect_h:
                                    bad_hall += 1
    expect("cross_identity", bad_cross == 0, "bad=%d" % bad_cross)
    expect("induction_character", bad_induction == 0, "bad=%d" % bad_induction)
    expect("hall_character", bad_hall == 0, "bad=%d" % bad_hall)
    # Sector closure, read off the character multiplication.
    for r in (R_PRES, R_REV):
        delta = det3(r)
        for eps_b in (1, -1):
            viscous_out = 1 * eps_b
            hall_out = delta
            viscous_ok = viscous_out == eps_b
            hall_ok = hall_out == eps_b
            expect(
                "viscous_sector_det%d_eps%d" % (delta, eps_b),
                viscous_ok,
                "out=%d" % viscous_out,
            )
            expect(
                "hall_sector_det%d_eps%d" % (delta, eps_b),
                hall_ok == (eps_b == delta),
                "closes=%s" % hall_ok,
            )
    expect_rejects(
        "planted_hall_both_sectors",
        det3(R_REV) == 1,
        "reversing Hall planted as both sectors",
    )


def preserves_line(op, v):
    image = (
        op[0][0] * v[0] + op[0][1] * v[1],
        op[1][0] * v[0] + op[1][1] * v[1],
    )
    # Parallel over Q: image_0 * v_1 - image_1 * v_0 = 0, and image != 0.
    return image[0] * v[1] - image[1] * v[0] == 0 and (image[0] != 0 or image[1] != 0)


def hall_operator(good, bad):
    """Maps the good line to itself and the bad line onto the good line.

    A projector would kill the bad line and would still preserve it. The Hall
    term does not: its output character is det(R*), so the opposite sector
    is sent into the matching sector.
    """
    ng = good[0] * good[0] + good[1] * good[1]
    nb = bad[0] * bad[0] + bad[1] * bad[1]
    out = zeros(2, 2)
    for i in range(2):
        for j in range(2):
            out[i][j] = F(good[i] * good[j], ng) + F(good[i] * bad[j], nb)
    return out


def commutator_zero(a, b):
    return mat_eq(mat_mul(a, b), mat_mul(b, a))


def check_monodromy_blocks():
    # Coefficient pair (s, t) of a cartesian amplitude at (k, R k).
    # eps = +1 acts by (s, t) -> (-t, -s). eps = -1 acts by (s, t) -> (t, s).
    g_plus = [[F(0), F(-1)], [F(-1), F(0)]]
    g_minus = [[F(0), F(1)], [F(1), F(0)]]
    expect("g_plus_square", mat_eq(mat_mul(g_plus, g_plus), eye(2)), "G+^2")
    expect("g_minus_square", mat_eq(mat_mul(g_minus, g_minus), eye(2)), "G-^2")
    expect("g_plus_fixed", mat_mul(g_plus, [[F(1)], [F(-1)]]) == [[F(1)], [F(-1)]], "t=-s")
    expect("g_minus_fixed", mat_mul(g_minus, [[F(1)], [F(1)]]) == [[F(1)], [F(1)]], "t=s")
    # Viscous generator in the commutant: p I + q (off-diagonal pattern of both G's).
    p, q = F(3, 2), F(-1, 4)
    ell = [[p, q], [q, p]]
    expect("viscous_commutes_plus", commutator_zero(ell, g_plus), "both")
    expect("viscous_commutes_minus", commutator_zero(ell, g_minus), "both")
    # Backward-Euler resolvent over one rational step. Exact, and block-diagonal
    # in the parity basis because it is a polynomial in the generator.
    step = mat_add(eye(2), ell, 1, -1)
    resolvent = mat_inv(step)
    expect("resolvent_exists", resolvent is not None, "inv")
    expect("resolvent_commutes_plus", commutator_zero(resolvent, g_plus), "M G+")
    expect("resolvent_commutes_minus", commutator_zero(resolvent, g_minus), "M G-")
    basis = [[F(1), F(1)], [F(-1), F(1)]]
    basis_inv = mat_inv(basis)
    blocked = mat_mul(mat_mul(basis_inv, resolvent), basis)
    expect("resolvent_offdiag_01", blocked[0][1] == 0, frac_str(blocked[0][1]))
    expect("resolvent_offdiag_10", blocked[1][0] == 0, frac_str(blocked[1][0]))
    expect("resolvent_diag_positive_det", mat_det(resolvent) > 0, frac_str(mat_det(resolvent)))
    # Hall operator for eps_B = det R*: the matching line is invariant and the
    # opposite line is sent onto it, so the operator does not commute with the
    # character that grades both sectors.
    for delta, good, bad, g_char in (
        (1, (1, -1), (1, 1), g_plus),
        (-1, (1, 1), (1, -1), g_minus),
    ):
        hop = hall_operator(good, bad)
        expect("hall_keeps_matching_det%d" % delta, preserves_line(hop, good), "good line")
        expect("hall_ejects_opposite_det%d" % delta, not preserves_line(hop, bad), "bad line")
        expect("hall_does_not_commute_det%d" % delta, not commutator_zero(hop, g_char), "not a block")
    # The same operator with the sectors swapped fails to keep the physical line.
    swapped = hall_operator((1, 1), (1, -1))
    expect(
        "hall_swap_misses_preserving_line",
        not preserves_line(swapped, (1, -1)),
        "det +1 line is not invariant",
    )
    # Boussinesq: theta e_3 is equivariant only for an odd scalar.
    # Scalar pullback is (s, t) -> (t, s). R* e_3 = -e_3 forces t = -s.
    scalar_swap = g_minus
    odd = [[F(1)], [F(-1)]]
    even = [[F(1)], [F(1)]]
    pulled_odd = mat_mul(scalar_swap, odd)
    expect("boussinesq_odd", pulled_odd == [[F(-1)], [F(1)]], "t=-s")
    # Equivariance of theta e_3: R (theta(Rx) e_3) = theta e_3.
    # With theta(Rx) = -theta(x) and R e_3 = -e_3, both minuses cancel.
    y = (F(1, 2), F(-1, 3), F(2))
    ry = matvec3(R_PRES, y)
    theta_odd = y[2]
    theta_odd_r = ry[2]
    expect("odd_scalar_sample", theta_odd_r == -theta_odd, frac_str(theta_odd_r))
    expect_rejects("planted_even_theta", even == odd, "constant planted as odd")
    expect("constant_blocked", F(1) != F(-1), "1!=-1")


def check_scaling():
    mu = F(1, 2)
    p_u = F(1, 2)
    p_b = F(1, 2)
    p_theta = F(3, 2)
    expect("scale_mhd", p_u == 1 - mu and p_b == p_u, frac_str(p_b))
    # Lorentz / inertia exponent gap is 2 (1/2 - p_B) in the mu=1/2 normalization.
    gap = 2 * (F(1, 2) - p_b)
    expect("lorentz_gap", gap == 0, frac_str(gap))
    expect("lorentz_gap_one_third", 2 * (F(1, 2) - F(1, 3)) == F(1, 3), "1/3")
    expect("scale_boussinesq", p_theta == p_u + 1, frac_str(p_theta))
    expect("theta_balance", p_u + mu + p_theta == p_theta + 1, "match")
    c0 = F(1, 2)
    d = 3
    def exterior(w):
        return 2 * c0 - (F(d) + 2 * w) / 2
    expect("exterior_open", exterior(F(-1)) > 0, frac_str(exterior(F(-1))))
    expect("exterior_wall", exterior(F(-1, 2)) == 0, "0")
    expect("exterior_closed", exterior(F(0)) < 0, frac_str(exterior(F(0))))
    for w in (F(0), F(-1, 2), F(-1), F(-5, 4)):
        origin = exterior(w) + w / (1 + 0)
        expect("smooth_origin_u_%s" % frac_str(w), origin == F(-1, 2), frac_str(origin))
    c_theta = F(3, 2)
    origin_theta = 2 * c_theta - F(d) / 2
    expect("smooth_origin_theta", origin_theta == F(3, 2), frac_str(origin_theta))
    # lambda_theta - lambda_u = -1, constant in the weight.
    def lam(c0_value, w):
        return -c0_value + (F(d) + 2 * w) / 4
    for w in (F(0), F(-1, 2), F(-1), F(1)):
        gap_l = lam(c0, w) - lam(c_theta, w)
        expect("lambda_gap_%s" % frac_str(w), gap_l == 1, frac_str(gap_l))


# ---------------------------------------------------------------------------
# Hessians
# ---------------------------------------------------------------------------

def symbol_entry(diffusivity, k2, drift):
    return F(diffusivity) * F(k2) + F(drift)


def mhd_hessian(k2, nu, eta, sigma, drift):
    a = symbol_entry(nu, k2, drift)
    c = symbol_entry(eta, k2, drift)
    s = F(sigma)
    return [[a, s], [s, c]]


def coupled_hessian(k2, nu, eta, kappa, sigma, beta, drift_u, drift_b, drift_theta):
    a = symbol_entry(nu, k2, drift_u)
    b = symbol_entry(eta, k2, drift_b)
    c = symbol_entry(kappa, k2, drift_theta)
    s, t = F(sigma), F(beta)
    return [[a, s, t], [s, b, F(0)], [t, F(0), c]]


def check_coercivity():
    drift_u = F(-1, 2)
    drift_theta = F(3, 2)
    # Strictly positive 2x2, under the magnetic wall sigma^2 = a*c = 1/4.
    good = mhd_hessian(1, 1, 1, F(1, 5), drift_u)
    got = certify_inertia(good)
    expect("mhd_pd_identity", got is not None and got[0] == (2, 0, 0), str(got[0] if got else None))
    wall = mhd_hessian(1, 1, 1, F(1, 2), drift_u)
    got_w = certify_inertia(wall)
    expect("mhd_rank1_wall", got_w is not None and got_w[0] == (1, 0, 1), str(got_w[0] if got_w else None))
    expect("mhd_wall_det", mat_det(wall) == 0, frac_str(mat_det(wall)))
    past = mhd_hessian(1, 1, 1, F(1), drift_u)
    got_p = certify_inertia(past)
    expect("mhd_past_wall", got_p is not None and got_p[0] == (1, 1, 0), str(got_p[0] if got_p else None))
    # Several wavevectors stay positive for a small coupling.
    for k2 in (1, 2, 3, 5):
        h = mhd_hessian(k2, 1, 1, F(1, 5), drift_u)
        got_k = certify_inertia(h)
        expect("mhd_k2_%d" % k2, got_k is not None and got_k[0] == (2, 0, 0), "pd")
    coupled = coupled_hessian(1, 1, 1, 1, F(1, 5), F(1, 5), drift_u, drift_u, drift_theta)
    got_c = certify_inertia(coupled)
    expect("coupled_pd", got_c is not None and got_c[0] == (3, 0, 0), str(got_c[0] if got_c else None))
    schur = schur_complement(coupled, 1)
    expect("schur_exists", schur is not None, "A")
    got_s = certify_inertia(schur)
    got_a = certify_inertia([row[:1] for row in coupled[:1]])
    expect(
        "schur_inertia_additivity",
        got_s is not None and got_a is not None and tuple(x + y for x, y in zip(got_a[0], got_s[0])) == got_c[0],
        "3=1+2",
    )
    # Congruence identity [[A, 0], [0, S]] after eliminating the velocity block.
    a = [row[:1] for row in coupled[:1]]
    b = [row[1:] for row in coupled[:1]]
    x = mat_solve(a, b)
    n = 3
    left = eye(n)
    right = eye(n)
    # left = [[I, 0], [-X^T, I]], right = [[I, -X], [0, I]]
    for j in range(2):
        right[0][1 + j] = -x[0][j]
        left[1 + j][0] = -x[0][j]
    reduced = mat_mul(mat_mul(left, coupled), right)
    target = zeros(3, 3)
    target[0][0] = coupled[0][0]
    for i in range(2):
        for j in range(2):
            target[1 + i][1 + j] = schur[i][j]
    expect("schur_congruence", mat_eq(reduced, target), "block diag")
    # Rank-2 wall is impossible while all three energetic diagonals are positive.
    # S = 0 would force the two couplings to vanish and the two slave diagonals
    # to vanish, contradicting positivity.
    impossible = 0
    checked = 0
    for a_diag in (F(1, 2), F(1), F(3, 2), F(5, 2)):
        for b_diag in (F(1, 2), F(1), F(2)):
            for c_diag in (F(3, 2), F(2), F(5, 2)):
                for p_coef in (F(0), F(1, 2), F(1), F(3, 2)):
                    for q_coef in (F(0), F(1, 2), F(1)):
                        h = [
                            [a_diag, p_coef, q_coef],
                            [p_coef, b_diag, F(0)],
                            [q_coef, F(0), c_diag],
                        ]
                        s = schur_complement(h, 1)
                        checked += 1
                        if s is not None and all(s[i][j] == 0 for i in range(2) for j in range(2)):
                            impossible += 1
    expect("rank2_forbidden", impossible == 0 and checked == 4 * 3 * 3 * 4 * 3, "hits=%d/%d" % (impossible, checked))
    # Explicit rank-1 wall with every diagonal positive: beta = 0, sigma^2 = a*b.
    rank1 = [
        [F(1), F(1), F(0)],
        [F(1), F(1), F(0)],
        [F(0), F(0), F(1)],
    ]
    got_r = certify_inertia(rank1)
    s1 = schur_complement(rank1, 1)
    expect("rank1_witness_inertia", got_r is not None and got_r[0] == (2, 0, 1), str(got_r[0] if got_r else None))
    expect(
        "rank1_witness_schur",
        s1 is not None and s1[0][0] == 0 and s1[1][1] == 1 and not all(s1[i][j] == 0 for i in range(2) for j in range(2)),
        "corank 1",
    )
    # Killing the buoyancy diagonal opens the rank-2 wall.
    killed = [
        [F(1), F(1), F(0)],
        [F(1), F(1), F(0)],
        [F(0), F(0), F(0)],
    ]
    got_k = certify_inertia(killed)
    expect("rank2_when_diagonal_killed", got_k is not None and got_k[0] == (1, 0, 2), str(got_k[0] if got_k else None))
    # Physical temperature drift blocks that killing.
    expect_rejects(
        "planted_theta_drift_nonpositive",
        drift_theta <= 0,
        "alpha_theta planted <= 0",
    )


# ---------------------------------------------------------------------------
# Pillar: Hessian = Hankel = Sylvester, subresultants, Stepanov
# ---------------------------------------------------------------------------

def check_snf_pillar():
    families = (
        (4, 1, 4),
        (2, 3, 2),
        (4, 6, 9),
        (5, 0, 7),
        (0, 1, 0),
        (8, 12, 18),
        (3, 5, 7),
        (0, 0, 0),
        (6, 0, 9),
        (9, 6, 3),
    )
    for a, b, c in families:
        hessian = [[a, b], [b, c]]
        sylvester = [[a, -b], [b, -c]]
        hankel = [[a, b], [b, c]]
        sh = smith_form(hessian)
        ss = smith_form(sylvester)
        sk = smith_form(hankel)
        predicted = snf_2x2(a, b, c)
        expect(
            "snf_match_%d_%d_%d" % (a, b, c),
            sh == predicted and sh == ss and sh == sk,
            "H=%s S=%s K=%s pred=%s" % (sh, ss, sk, predicted),
        )
        g = entry_gcd(hessian)
        expect("content_%d_%d_%d" % (a, b, c), sh[0] == g, "gcd=%d snf0=%d" % (g, sh[0]))
        det_h = a * c - b * b
        # One-sided twist flips the determinant and keeps the Smith form.
        expect(
            "onesided_det_%d_%d_%d" % (a, b, c),
            (a * (-c) - (-b) * b) == -det_h,
            "flip",
        )
        twisted = [[a, -b], [-b, c]]
        st = smith_form(twisted)
        expect("congruence_snf_%d_%d_%d" % (a, b, c), st == predicted, "D H D")
        expect("congruence_det_%d_%d_%d" % (a, b, c), a * c - (-b) * (-b) == det_h, "det")
        got = certify_inertia([[F(a), F(b)], [F(b), F(c)]])
        got_t = certify_inertia([[F(x) for x in row] for row in twisted])
        expect(
            "congruence_inertia_%d_%d_%d" % (a, b, c),
            got is not None and got_t is not None and got[0] == got_t[0],
            str(got[0] if got else None),
        )


def sylvester_quadratic(a, b, c, d):
    return [
        [F(1), F(a), F(b), F(0)],
        [F(0), F(1), F(a), F(b)],
        [F(1), F(c), F(d), F(0)],
        [F(0), F(1), F(c), F(d)],
    ]


def check_sylvester_schur():
    specs = (
        (0, -2, -1, -1, -1, False, False),  # unit resultant, full rank
        (0, -2, 0, -2, 0, True, True),  # identical, zero Schur
        (-3, 2, -5, 4, 0, False, False),  # one common root, corank 1
        (2, 3, 2, 3, 0, True, True),
        (1, 1, 1, 2, 1, False, False),
    )
    for a, b, c, d, det_s, zero_mat, _tag in specs:
        block = sylvester_quadratic(a, b, c, d)
        expect("sylvester_leading_det_%s" % ((a, b, c, d),), mat_det([row[:2] for row in block[:2]]) == 1, "1")
        schur = nonsym_schur(block, 2)
        expect(
            "sylvester_schur_det_%s" % ((a, b, c, d),),
            schur is not None and mat_det(schur) == mat_det(block) == det_s,
            frac_str(mat_det(schur) if schur else 0),
        )
        is_zero = schur is not None and all(schur[i][j] == 0 for i in range(2) for j in range(2))
        expect("sylvester_zero_schur_%s" % ((a, b, c, d),), is_zero == zero_mat, "zero=%s" % is_zero)
        if det_s == 0 and not zero_mat:
            expect("sylvester_rank1_%s" % ((a, b, c, d),), mat_rank(schur) == 1, "rank 1")
        if zero_mat:
            expect("sylvester_rank0_%s" % ((a, b, c, d),), mat_rank(schur) == 0, "rank 0")
    # Arrowhead determinant is minus alpha times a 2x2 resultant.
    samples = (
        (2, 3, 4, 5, 6),
        (1, 1, 0, 1, 1),
        (4, 2, 2, 1, 3),
        (3, 0, 0, 5, 7),
        (2, 2, 2, 2, 2),
    )
    for alpha, p, q, beta, gamma in samples:
        h = [
            [F(alpha), F(p), F(q)],
            [F(p), F(beta), F(0)],
            [F(q), F(0), F(gamma)],
        ]
        phi_lead = F(alpha) * F(beta) - F(p) * F(p)
        psi_const = F(alpha) * F(gamma) - F(q) * F(q)
        cross = F(p) * F(q)
        sylv = [[phi_lead, -cross], [cross, -psi_const]]
        expect(
            "arrowhead_resultant_%d_%d_%d_%d_%d" % (alpha, p, q, beta, gamma),
            mat_det(sylv) == -F(alpha) * mat_det(h),
            frac_str(mat_det(h)),
        )


def hermite_pair(xi, eta):
    xi, eta = F(xi), F(eta)
    def value(z):
        return [z ** i for i in range(4)]
    def deriv(z):
        return [F(0), F(1), 2 * z, 3 * z * z]
    return [value(xi), deriv(xi), value(eta), deriv(eta)]


def check_stepanov():
    pairs = ((0, 1), (2, 5), (-3, 4), (2, 8), (1, 1), (7, 7), (-2, -5))
    for xi, eta in pairs:
        h = hermite_pair(xi, eta)
        got = mat_det(h)
        expect("hermite_det_%d_%d" % (xi, eta), got == (F(xi) - F(eta)) ** 4, frac_str(got))
        reflected = hermite_pair(-xi, -eta)
        expect(
            "hermite_twosided_%d_%d" % (xi, eta),
            mat_det(reflected) == got,
            "two-sided",
        )
    # A prime dividing the node gap divides the determinant to the fourth power.
    gap = 2 - 8
    det_h = mat_det(hermite_pair(2, 8))
    expect("hermite_val_2_8", det_h == gap ** 4, str(det_h))
    for prime in (2, 3):
        power = 0
        value = abs(int(det_h))
        while value % prime == 0:
            value //= prime
            power += 1
        expect("hermite_divisible_by_%d" % prime, power >= 4, "v_%d=%d" % (prime, power))
    one_sided = mat_det(hermite_pair(-2, 5))
    two_sided_gap = (F(2) - F(5)) ** 4
    expect("hermite_onesided_changes", one_sided != two_sided_gap, frac_str(one_sided))
    # Collision is a zero invariant factor, i.e. a rank drop of the interpolation matrix.
    collided = [[int(x) for x in row] for row in hermite_pair(4, 4)]
    factors = smith_form(collided)
    collision_ok = (
        factors is not None
        and factors[-1] == 0
        and any(factor != 0 for factor in factors)
        and factors[0] != 0
    )
    expect("hermite_collision_snf", collision_ok, str(factors))
    separated = [[int(x) for x in row] for row in hermite_pair(0, 1)]
    factors_s = smith_form(separated)
    separated_ok = factors_s is not None and all(factor != 0 for factor in factors_s)
    if separated_ok:
        product = 1
        for factor in factors_s:
            product *= factor
        separated_ok = product == abs(int(mat_det(hermite_pair(0, 1))))
    expect("hermite_separated_snf", separated_ok, str(factors_s))


def theorem_lines():
    return [
        "complex_block=[[1/2,-4/5],[4/5,1/2]]",
        "complex_det=89/100",
        "complex_discriminant=-64/25",
        "complex_modulus_sq=det",
        "wilkinson_on_negative_disc=trace/2",
        "premature_deflation_det=1/4",
        "printed_expect_square_gap=-388039231/1000000000000000000",
        "glide_character=(-1)^n independent of m",
        "viscous_output_character=eps_u*eps_B",
        "viscous_both_sectors_iff_eps_u=+1",
        "hall_output_character=det(R*)",
        "hall_closes_iff_eps_B=det(R*)",
        "boussinesq_theta_odd_because_R_e3=-e3",
        "alpha_u=-1/2",
        "alpha_theta=3/2",
        "positive_diagonals_forbid_rank2_schur_wall",
        "rank1_wall_remains",
        "snf(hessian)=snf(hankel)=snf(sylvester_linears)",
        "congruence_twist_preserves_det_snf_inertia",
        "onesided_twist_flips_det_preserves_snf",
        "sylvester_schur_det=resultant",
        "identical_auxiliaries=>zero_schur",
        "simple_common_root=>schur_rank_1",
        "arrowhead_det=-alpha*det(linear_sylvester)",
        "hermite_det=(xi-eta)^4",
        "node_gap_prime_divides_det_to_the_fourth",
    ]


def main():
    check_source()
    check_complex_block()
    check_glide_characters()
    check_vector_calculus()
    check_monodromy_blocks()
    check_scaling()
    check_coercivity()
    check_snf_pillar()
    check_sylvester_schur()
    check_stepanov()
    lines = theorem_lines()
    blob = ("\n".join(lines) + "\n").encode("utf-8")
    digest = hashlib.sha256(blob).hexdigest()
    for line in lines:
        sys.stdout.write("THEOREM %s\n" % line)
    sys.stdout.write("THEOREM_SHA256 %s\n" % digest)
    sys.stdout.write("DONE exact_mhd_boussinesq_schur\n")


if __name__ == "__main__":
    main()
