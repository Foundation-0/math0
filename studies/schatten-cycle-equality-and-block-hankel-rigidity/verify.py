"""Exact checks for the dyadic power lock and the block Hankel kernel law.

Integers and fractions only. Every mismatch raises RuntimeError.
"""

from fractions import Fraction
from itertools import product

CHECKS = 0
CONTROLS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise RuntimeError(msg)


def control(cond, msg):
    """A negative control: `cond` must hold to show that a hypothesis is needed."""
    global CONTROLS
    check(cond, msg)
    CONTROLS += 1


# ---------------------------------------------------------------- matrices

def mul(a, b):
    n = len(a)
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n))
                 for i in range(n))


def tp(a):
    n = len(a)
    return tuple(tuple(a[j][i] for j in range(n)) for i in range(n))


def tr(a):
    return sum(a[i][i] for i in range(len(a)))


def dyadic(a, m):
    """a^(2^m) by repeated squaring."""
    for _ in range(m):
        a = mul(a, a)
    return a


def is_sym(a):
    return a == tp(a)


def is_normal(a):
    return mul(tp(a), a) == mul(a, tp(a))


def mat(rows):
    return tuple(tuple(r) for r in rows)


def all_matrices(n, vals):
    for e in product(vals, repeat=n * n):
        yield mat([e[i * n:(i + 1) * n] for i in range(n)])


def all_symmetric(n, vals):
    idx = [(i, j) for i in range(n) for j in range(i, n)]
    for e in product(vals, repeat=len(idx)):
        a = [[0] * n for _ in range(n)]
        for (i, j), x in zip(idx, e):
            a[i][j] = x
            a[j][i] = x
        yield mat(a)


# ---------------------------------------------------------------- part I

def power_data(a, m):
    """(tr A^q, S_q(A), condition) for q = 2^(m+1)."""
    lhs = tr(dyadic(a, m + 1))
    rhs = tr(dyadic(mul(tp(a), a), m))
    cond = is_normal(a) and is_sym(dyadic(a, m))
    return lhs, rhs, cond


def power_family(name, n, vals, depths):
    eq = [0] * depths
    strict = [0] * depths
    sym_power_gap = [0] * depths
    normal_gap = [0] * depths
    nonsym_eq = [0] * depths
    count = 0
    for a in all_matrices(n, vals):
        count += 1
        prev_eq = False
        for m in range(depths):
            lhs, rhs, cond = power_data(a, m)
            check(lhs <= rhs, f"{name}: lock fails at m={m} for {a}")
            check((lhs == rhs) == cond, f"{name}: equality law fails at m={m} for {a}")
            if prev_eq:
                check(lhs == rhs, f"{name}: equality not monotone at m={m} for {a}")
            prev_eq = lhs == rhs
            if lhs == rhs:
                eq[m] += 1
                if not is_sym(a):
                    nonsym_eq[m] += 1
            else:
                strict[m] += 1
                if is_sym(dyadic(a, m)):
                    sym_power_gap[m] += 1
                if is_normal(a):
                    normal_gap[m] += 1
    print(f"{name}: {count} matrices, depths q=2..{2 ** depths}")
    for m in range(depths):
        print(f"  q={2 ** (m + 1)}: equality {eq[m]}, strict {strict[m]}, "
              f"strict with symmetric A^(q/2) {sym_power_gap[m]}, "
              f"strict normal {normal_gap[m]}, equality with A not symmetric {nonsym_eq[m]}")
    # sharpness of each condition
    for m in range(1, depths):
        control(sym_power_gap[m] > 0, f"{name}: normality never needed at m={m}")
    control(normal_gap[0] > 0, f"{name}: symmetry of A never needed at q=2")
    control(eq[0] < eq[-1], f"{name}: equality set does not grow with depth")
    for m in range(1, depths):
        control(nonsym_eq[m] > 0, f"{name}: no non-symmetric equality case at m={m}")
    check(nonsym_eq[0] == 0, f"{name}: non-symmetric equality at q=2")


def pair_family(name, n, gram_vals, sym_vals, depths):
    grams = sorted({mul(tp(x), x) for x in all_matrices(n, gram_vals)})
    pairs = 0
    for y in grams:
        for w in grams:
            pairs += 1
            for m in range(depths):
                lhs = 2 * tr(dyadic(mul(y, w), m))
                rhs = tr(dyadic(y, m + 1)) + tr(dyadic(w, m + 1))
                check(lhs <= rhs, f"{name}: pair lock fails for Gram pair at m={m}")
                check((lhs == rhs) == (y == w), f"{name}: Gram equality law fails at m={m}")
                check((dyadic(y, m) == dyadic(w, m)) == (y == w),
                      f"{name}: dyadic root fails at m={m}")
    syms = list(all_symmetric(n, sym_vals))
    twisted = [0] * depths
    root_fail = 0
    for y in syms:
        for w in syms:
            for m in range(depths):
                lhs = 2 * tr(dyadic(mul(y, w), m))
                rhs = tr(dyadic(y, m + 1)) + tr(dyadic(w, m + 1))
                check(lhs <= rhs, f"{name}: pair lock fails for symmetric pair at m={m}")
                if lhs == rhs and y != w:
                    twisted[m] += 1
            if mul(y, y) == mul(w, w) and y != w:
                root_fail += 1
    print(f"{name}: {len(grams)} Gram matrices, {pairs} Gram pairs, "
          f"{len(syms) ** 2} symmetric pairs")
    print(f"  symmetric pairs with equality but Y != W by depth: {twisted}")
    print(f"  symmetric pairs with Y^2 = W^2 but Y != W: {root_fail}")
    check(twisted[0] == 0, f"{name}: symmetric equality off the diagonal at q=2")
    for m in range(1, depths):
        control(twisted[m] > 0, f"{name}: Gram hypothesis never needed at m={m}")
    control(root_fail > 0, f"{name}: square roots of symmetric matrices are unique")


def negacyclic(size):
    c = [[0] * size for _ in range(size)]
    for i in range(size - 1):
        c[i + 1][i] = 1
    c[0][size - 1] = -1
    return mat(c)


def depth_hierarchy():
    print("negacyclic shifts: first depth with equality")
    for j in range(6):
        size = 2 ** j
        c = negacyclic(size)
        check(is_normal(c), f"negacyclic {size} not normal")
        first = None
        for m in range(j + 3):
            lhs, rhs, cond = power_data(c, m)
            check(lhs <= rhs, f"negacyclic {size}: lock fails")
            check((lhs == rhs) == cond, f"negacyclic {size}: law fails at m={m}")
            check((lhs == rhs) == (m >= j), f"negacyclic {size}: depth wrong at m={m}")
            if lhs == rhs and first is None:
                first = m
        print(f"  size {size}: strict for q < {2 ** (j + 1)}, equality from q = {2 ** (first + 1)}")
        if j >= 1:
            control(first == j, f"negacyclic {size}: hierarchy collapses")

    J = mat([[0, 1], [0, 0]])
    R = mat([[1, -1], [1, 1]])
    for m in range(6):
        lhs, rhs, _ = power_data(J, m)
        check(lhs == 0 and rhs == 1, f"J gap wrong at m={m}")
        if m >= 1:
            check(is_sym(dyadic(J, m)), f"J power not symmetric at m={m}")
        lhs, rhs, _ = power_data(R, m)
        check((lhs == rhs) == (m >= 2), f"R depth wrong at m={m}")
    print("  J: gap 1 at every depth; R: strict at q=2,4, equality from q=8")

    Ys = mat([[1, 0], [0, -1]])
    Ws = mat([[0, 1], [1, 0]])
    check(mul(Ys, Ws) != mul(Ws, Ys), "Ys, Ws commute")
    for m in range(6):
        lhs = 2 * tr(dyadic(mul(Ys, Ws), m))
        rhs = tr(dyadic(Ys, m + 1)) + tr(dyadic(Ws, m + 1))
        check((lhs == rhs) == (m >= 2), f"signed pair depth wrong at m={m}")
    print("  diag(1,-1) and swap: pair equality from q=8 although they do not commute")


# ---------------------------------------------------------------- part II

def frac_matrix(rows):
    return [[Fraction(x) for x in r] for r in rows]


def rref_nullspace(m, ncols):
    """Exact basis of the null space of an integer or rational matrix."""
    a = [[Fraction(x) for x in r] for r in m]
    pivots = []
    row = 0
    for col in range(ncols):
        p = next((i for i in range(row, len(a)) if a[i][col] != 0), None)
        if p is None:
            continue
        a[row], a[p] = a[p], a[row]
        inv = a[row][col]
        a[row] = [x / inv for x in a[row]]
        for i in range(len(a)):
            if i != row and a[i][col] != 0:
                f = a[i][col]
                a[i] = [x - f * y for x, y in zip(a[i], a[row])]
        pivots.append(col)
        row += 1
    free = [c for c in range(ncols) if c not in pivots]
    basis = []
    for fcol in free:
        v = [Fraction(0)] * ncols
        v[fcol] = Fraction(1)
        for r, pc in enumerate(pivots):
            v[pc] = -a[r][fcol]
        basis.append(v)
    return basis


def rank(m, ncols):
    return ncols - len(rref_nullspace(m, ncols))


def is_psd(m):
    """Exact test by symmetric elimination."""
    a = [[Fraction(x) for x in r] for r in m]
    while a:
        k = len(a)
        if any(a[i][i] < 0 for i in range(k)):
            return False
        p = next((i for i in range(k) if a[i][i] > 0), None)
        if p is None:
            return all(a[i][j] == 0 for i in range(k) for j in range(k))
        piv = a[p][p]
        rest = [i for i in range(k) if i != p]
        a = [[a[i][j] - a[i][p] * a[p][j] / piv for j in rest] for i in rest]
    return True


def matvec(y, x):
    return [sum(y[i][k] * x[k] for k in range(len(x))) for i in range(len(y))]


def krylov_columns(y, cols, d):
    """Columns Y^j B_b for j <= d, ordered by (j, b)."""
    out = []
    pw = [list(c) for c in cols]
    for _ in range(d + 1):
        out.extend([list(c) for c in pw])
        pw = [matvec(y, c) for c in pw]
    return out


def moments(y, cols, top):
    r = len(cols)
    seq = []
    pw = [list(c) for c in cols]
    for _ in range(top + 1):
        seq.append([[sum(cols[a][x] * pw[b][x] for x in range(len(y))) for b in range(r)]
                    for a in range(r)])
        pw = [matvec(y, c) for c in pw]
    return seq


def hankel(seq, d, shift=0):
    r = len(seq[0])
    size = (d + 1) * r
    h = [[0] * size for _ in range(size)]
    for i in range(d + 1):
        for j in range(d + 1):
            for a in range(r):
                for b in range(r):
                    h[i * r + a][j * r + b] = seq[i + j + shift][a][b]
    return h


def apply(m, v):
    return [sum(Fraction(m[i][k]) * v[k] for k in range(len(v))) for i in range(len(m))]


def shift_vec(v, r):
    return [Fraction(0)] * r + list(v)


def hankel_case(y, cols, d, tag, stats):
    r = len(cols)
    n = len(y)
    seq = moments(y, cols, 2 * d + 4)
    h = hankel(seq, d)
    size = (d + 1) * r
    check(is_psd(h), f"{tag}: Hankel not PSD")
    kcols = krylov_columns(y, cols, d)
    kmat = [[kcols[c][x] for c in range(size)] for x in range(n)]
    ker = rref_nullspace(h, size)
    kker = rref_nullspace(kmat, size)
    check(len(ker) == len(kker), f"{tag}: kernel dimensions differ")
    for v in ker:
        check(all(x == 0 for x in apply(kmat, v)), f"{tag}: Hankel kernel vector misses Krylov")
        h2 = hankel(seq, d + 1)
        check(all(x == 0 for x in apply(h2, shift_vec(v, r))), f"{tag}: not recursively generated")
    for v in kker:
        check(all(x == 0 for x in apply(h, v)), f"{tag}: Krylov kernel vector misses Hankel")
    stats["cases"] += 1
    stats["kernel"] += len(ker)
    if ker:
        stats["singular"] += 1


def hankel_checks():
    stats = {"cases": 0, "kernel": 0, "singular": 0}
    for y in all_symmetric(2, (-1, 0, 1)):
        for b in product((-1, 0, 1), repeat=2):
            for d in (0, 1, 2):
                hankel_case(y, [b], d, f"n=2 r=1 {y} {b}", stats)
        for b1 in product((-1, 0, 1), repeat=2):
            for b2 in product((-1, 1), repeat=2):
                for d in (0, 1):
                    hankel_case(y, [b1, b2], d, f"n=2 r=2 {y}", stats)
    for y in all_symmetric(3, (-1, 0, 1)):
        for b in ((1, 0, 0), (1, 1, 0), (1, -1, 1)):
            hankel_case(y, [b], 2, f"n=3 r=1 {y} {b}", stats)
    print(f"block Hankel: {stats['cases']} realised cases, {stats['singular']} singular, "
          f"{stats['kernel']} kernel vectors, all recursively generated")

    # Stieltjes: shifted sequences of Gram realisations are realised by XX^T and XB
    st = 0
    for x in all_matrices(2, (-1, 0, 1)):
        y = mul(tp(x), x)
        z = mul(x, tp(x))
        for b in ((1, 0), (1, 1), (0, 1), (2, -1)):
            seq = moments(y, [b], 6)
            seq2 = moments(z, [matvec(x, b)], 5)
            check([s[0][0] for s in seq[1:]] == [s[0][0] for s in seq2],
                  "Stieltjes shift mismatch")
            for d in (0, 1, 2):
                check(is_psd(hankel(seq, d, shift=1)), "shifted Hankel not PSD")
            st += 1
    print(f"Stieltjes shift: {st} Gram realisations, shifted Hankel matrices PSD")

    # boundary witnesses
    flat = [[[1]], [[0]], [[0]], [[0]], [[1]]]
    control(is_psd(hankel(flat, 2)), "flat Hankel not PSD")
    v = [Fraction(0), Fraction(1)]
    control(all(x == 0 for x in apply(hankel(flat, 1), v)), "x not in kernel of H_1")
    control(any(x != 0 for x in apply(hankel(flat, 2), shift_vec(v, 1))),
            "flat sequence is recursively generated")
    print("(1,0,0,0,1): H_2 PSD, x in ker H_1, x^2 not in ker H_2: no realisation")
    near = moments(((0,),), [(1,)], 4)
    check([s[0][0] for s in near] == [1, 0, 0, 0, 0], "(1,0,0,0,0) not realised by Y=0")

    sign = moments(((-1,),), [(1,)], 4)
    check([s[0][0] for s in sign] == [1, -1, 1, -1, 1], "sign sequence wrong")
    control(is_psd(hankel(sign, 2)), "sign Hankel not PSD")
    control(not is_psd(hankel(sign, 0, shift=1)), "sign sequence has PSD shifted Hankel")
    print("(1,-1,1): realised by Y=(-1), shifted Hankel (-1) not PSD: no Gram realisation")

    k = ((0, -1), (1, 0))
    turn = moments(k, [(1, 0)], 4)
    control(not is_psd(hankel(turn, 1)), "quarter turn Hankel PSD")
    bad = 0
    total = 0
    for y in all_matrices(2, (-1, 0, 1)):
        if is_sym(y):
            continue
        for b in ((1, 0), (0, 1), (1, 1)):
            total += 1
            if not is_psd(hankel(moments(y, [b], 4), 1)):
                bad += 1
    control(bad > 0, "non-symmetric realisations always PSD")
    print(f"non-symmetric Y: {bad} of {total} sequences have an indefinite H_1")


def main():
    power_family("2x2 entries -2..2", 2, (-2, -1, 0, 1, 2), 4)
    power_family("3x3 entries -1..1", 3, (-1, 0, 1), 3)
    pair_family("2x2 pairs", 2, (-1, 0, 1), (-1, 0, 1), 4)
    pair_family("3x3 pairs", 3, (0, 1), (-1, 0, 1), 2)
    depth_hierarchy()
    hankel_checks()
    print(f"PASS {CHECKS} checks including {CONTROLS} negative controls")


if __name__ == "__main__":
    main()
