#!/usr/bin/env python3
"""Independent exact auditor for the Swarm AQ claims.

Integer and Fraction arithmetic only. No shared source with the Lean
producers. Failed checks raise SystemExit. The stdout receipt is the
canonical record.
"""

from __future__ import annotations

import ast
import sys
from fractions import Fraction
from pathlib import Path


CHECKS = 0


def require(cond, code):
    global CHECKS
    CHECKS += 1
    if not cond:
        sys.stderr.write("FAIL %s\n" % code)
        raise SystemExit(1)


def pair_index(n, i, j):
    if i > j:
        i, j = j, i
    return (i * (2 * n - i + 1)) // 2 + (j - i)


class RowSpace:
    """Online row reduction of a homogeneous system over Fraction."""

    def __init__(self, nvars):
        self.n = nvars
        self.rows = {}

    def add(self, eq):
        row = [eq[j] if isinstance(eq[j], Fraction) else Fraction(eq[j]) for j in range(self.n)]
        n = self.n
        for pivot in sorted(self.rows):
            factor = row[pivot]
            if factor == 0:
                continue
            basis = self.rows[pivot]
            for j in range(pivot, n):
                row[j] -= factor * basis[j]
        col = None
        for j in range(n):
            if row[j] != 0:
                col = j
                break
        if col is None:
            return
        scale = row[col]
        for j in range(col, n):
            row[j] /= scale
        for pivot, basis in self.rows.items():
            factor = basis[col]
            if factor == 0:
                continue
            for j in range(col, n):
                basis[j] -= factor * row[j]
        self.rows[col] = row

    def nullity(self):
        return self.n - len(self.rows)

    def null_basis(self):
        free = [c for c in range(self.n) if c not in self.rows]
        basis = []
        for free_col in free:
            vec = [Fraction(0) for _ in range(self.n)]
            vec[free_col] = Fraction(1)
            for pivot, row in self.rows.items():
                vec[pivot] = -row[free_col]
            basis.append(vec)
        return basis


def det_bareiss(matrix):
    n = len(matrix)
    a = [list(row) for row in matrix]
    sign = 1
    prev = 1
    for k in range(n):
        if a[k][k] == 0:
            swap = None
            for i in range(k + 1, n):
                if a[i][k] != 0:
                    swap = i
                    break
            if swap is None:
                return 0
            a[k], a[swap] = a[swap], a[k]
            sign = -sign
        if k + 1 == n:
            break
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = a[k][k] * a[i][j] - a[i][k] * a[k][j]
                if numerator % prev != 0:
                    sys.stderr.write("FAIL bareiss_div\n")
                    raise SystemExit(1)
                a[i][j] = numerator // prev
        prev = a[k][k]
    return sign * a[n - 1][n - 1]


def det_fraction(matrix):
    n = len(matrix)
    a = [[Fraction(x) for x in row] for row in matrix]
    sign = 1
    for k in range(n):
        pivot = None
        for i in range(k, n):
            if a[i][k] != 0:
                pivot = i
                break
        if pivot is None:
            return Fraction(0)
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        for i in range(k + 1, n):
            factor = a[i][k] / a[k][k]
            if factor == 0:
                continue
            for j in range(k, n):
                a[i][j] -= factor * a[k][j]
    out = Fraction(sign)
    for k in range(n):
        out *= a[k][k]
    return out


def det_agree(matrix):
    left = det_bareiss(matrix)
    right = det_fraction(matrix)
    require(right.denominator == 1, "det_integer")
    require(left == right.numerator, "det_methods")
    return left


def f2_rank_and_kernel(matrix):
    n = len(matrix)
    a = [[x % 2 for x in row] for row in matrix]
    pivot_of = [-1] * n
    row = 0
    for col in range(n):
        sel = None
        for i in range(row, n):
            if a[i][col] == 1:
                sel = i
                break
        if sel is None:
            continue
        a[row], a[sel] = a[sel], a[row]
        for i in range(n):
            if i != row and a[i][col] == 1:
                for j in range(n):
                    a[i][j] ^= a[row][j]
        pivot_of[row] = col
        row += 1
    rank = row
    kernel = []
    pivots = set(pivot_of[:rank])
    for free in range(n):
        if free in pivots:
            continue
        vec = [0] * n
        vec[free] = 1
        for r in range(rank):
            vec[pivot_of[r]] = a[r][free]
        kernel.append(tuple(vec))
    kernel.sort()
    return rank, kernel


def reflect_root(vector, index, cartan):
    pairing = 0
    for j, coeff in enumerate(vector):
        pairing += coeff * cartan[j][index]
    out = list(vector)
    out[index] -= pairing
    return tuple(out)


def weyl_roots(cartan, cap):
    n = len(cartan)
    seen = set()
    stack = []

    def push(vector):
        if vector in seen or all(coord == 0 for coord in vector):
            return
        seen.add(vector)
        require(len(seen) <= cap, "weyl_cap")
        stack.append(vector)

    for i in range(n):
        seed = [0] * n
        seed[i] = 1
        push(tuple(seed))
    while stack:
        current = stack.pop()
        for i in range(n):
            push(reflect_root(current, i, cartan))
    return seen


def leading_minors(matrix):
    minors = []
    for k in range(1, len(matrix) + 1):
        block = [row[:k] for row in matrix[:k]]
        minors.append(det_agree(block))
    return minors


def qadd(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def qscale(s, a):
    return (s * a[0], s * a[1], s * a[2], s * a[3])


def qconj(a):
    return (a[0], -a[1], -a[2], -a[3])


def qmul(a, b):
    w1, x1, y1, z1 = a
    w2, x2, y2, z2 = b
    return (
        w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2,
        w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
        w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2,
        w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2,
    )


def omul(x, y):
    left = qadd(qmul(x[:4], y[:4]), qscale(-1, qmul(qconj(y[4:]), x[4:])))
    right = qadd(qmul(y[4:], x[:4]), qmul(x[4:], qconj(y[:4])))
    return left + right


def onorm(x):
    return sum(coord * coord for coord in x)


def odot(x, y):
    return sum(a * b for a, b in zip(x, y))


def basis8(i):
    v = [0] * 8
    v[i] = 1
    return tuple(v)


def structure_table():
    table = []
    for i in range(8):
        row = []
        for j in range(8):
            prod = omul(basis8(i), basis8(j))
            nz = [(k, prod[k]) for k in range(8) if prod[k] != 0]
            require(len(nz) == 1, "oct_monomial")
            k, coeff = nz[0]
            require(coeff in (1, -1) or (i == 0 or j == 0), "oct_unit_coeff")
            require(abs(coeff) == 1, "oct_pm1")
            row.append((coeff, k))
        table.append(row)
    return table


def mul_by_table(table, x, y):
    out = [0] * 8
    for i in range(8):
        if x[i] == 0:
            continue
        for j in range(8):
            if y[j] == 0:
                continue
            coeff, k = table[i][j]
            out[k] += x[i] * y[j] * coeff
    return tuple(out)


def monomial_autos(table):
    """Signed permutations of the imaginary basis that preserve products."""
    images = []
    for i in range(1, 8):
        for j in range(1, 8):
            if i == j:
                continue
            coeff, k = table[i][j]
            images.append((i, j, k, coeff))
    found = []
    perms = []

    def extend(partial):
        if len(partial) == 7:
            perms.append(tuple(partial))
            return
        used = set(partial)
        for nxt in range(1, 8):
            if nxt not in used:
                partial.append(nxt)
                extend(partial)
                partial.pop()

    extend([])
    require(len(perms) == 5040, "perm_count")
    for perm in perms:
        pi = (0,) + perm
        ok = True
        for i, j, k, _coeff in images:
            ck, mk = table[pi[i]][pi[j]]
            if mk != pi[k]:
                ok = False
                break
        if not ok:
            continue
        for mask in range(128):
            signs = [1] + [1 if (mask >> (t - 1)) & 1 else -1 for t in range(1, 8)]
            good = True
            for i, j, k, coeff in images:
                sk, _mk = table[pi[i]][pi[j]]
                if signs[i] * signs[j] * sk != coeff * signs[k]:
                    good = False
                    break
            if good:
                found.append((tuple(pi), tuple(signs)))
    return found


def auto_matrix(pi, signs):
    mat = [[0] * 8 for _ in range(8)]
    mat[0][0] = 1
    for i in range(1, 8):
        mat[pi[i]][i] = signs[i]
    return mat


def apply_auto(pi, signs, x):
    out = [0] * 8
    out[0] = x[0]
    for i in range(1, 8):
        out[pi[i]] += signs[i] * x[i]
    return tuple(out)


def add_congruence(space, matrix):
    n = len(matrix)
    nvars = n * (n + 1) // 2
    for a in range(n):
        for b in range(n):
            eq = [Fraction(0) for _ in range(nvars)]
            for p in range(n):
                gp = matrix[p][a]
                if gp == 0:
                    continue
                for q in range(n):
                    coeff = gp * matrix[q][b]
                    if coeff == 0:
                        continue
                    eq[pair_index(n, p, q)] += coeff
            eq[pair_index(n, a, b)] -= 1
            space.add(eq)


def symmetric_from_vector(n, vec):
    mat = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            val = vec[pair_index(n, i, j)]
            mat[i][j] = val
            mat[j][i] = val
    return mat


def vector_of_symmetric(n, mat):
    vec = [Fraction(0) for _ in range(n * (n + 1) // 2)]
    for i in range(n):
        for j in range(i, n):
            vec[pair_index(n, i, j)] = mat[i][j]
    return vec


def in_nullspace(space, vec):
    row = [vec[j] if isinstance(vec[j], Fraction) else Fraction(vec[j]) for j in range(space.n)]
    for basis in space.rows.values():
        acc = Fraction(0)
        for j in range(space.n):
            acc += basis[j] * row[j]
        if acc != 0:
            return False
    return True


def forms_match(space, n, expected):
    vectors = [vector_of_symmetric(n, item) for item in expected]
    for vec in vectors:
        require(in_nullspace(space, vec), "form_member")
    rank = RowSpace(n * (n + 1) // 2)
    for vec in vectors:
        rank.add(vec)
    require(len(vectors) == space.nullity(), "form_dim")
    require(rank.nullity() == n * (n + 1) // 2 - len(vectors), "form_independent")


def gadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def gscale_add(acc, coeff, val):
    return gadd(acc, (coeff * val[0], coeff * val[1]))


def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gconj(a):
    return (a[0], -a[1])


def gdiv(a, b):
    den = b[0] * b[0] + b[1] * b[1]
    require(den != 0, "gdiv_zero")
    numer = gmul(a, gconj(b))
    return (numer[0] / den, numer[1] / den)


def gdet(matrix):
    n = len(matrix)
    a = [list(row) for row in matrix]
    sign = (Fraction(1), Fraction(0))
    for k in range(n):
        pivot = None
        for i in range(k, n):
            if a[i][k] != (Fraction(0), Fraction(0)):
                pivot = i
                break
        require(pivot is not None, "gdet_singular")
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = gmul(sign, (Fraction(-1), Fraction(0)))
        for i in range(k + 1, n):
            factor = gdiv(a[i][k], a[k][k])
            for j in range(k, n):
                prod = gmul(factor, a[k][j])
                a[i][j] = (a[i][j][0] - prod[0], a[i][j][1] - prod[1])
    out = sign
    for k in range(n):
        out = gmul(out, a[k][k])
    return out


def su4_ok(matrix):
    n = len(matrix)
    gram = []
    for i in range(n):
        row = []
        for j in range(n):
            acc = (Fraction(0), Fraction(0))
            for k in range(n):
                acc = gadd(acc, gmul(gconj(matrix[k][i]), matrix[k][j]))
            row.append(acc)
        gram.append(row)
    one = (Fraction(1), Fraction(0))
    zero = (Fraction(0), Fraction(0))
    for i in range(n):
        for j in range(n):
            expect = one if i == j else zero
            require(gram[i][j] == expect, "su4_gram")
    require(gdet(matrix) == one, "su4_det")


def real_of_complex(matrix):
    n = len(matrix)
    out = [[Fraction(0) for _ in range(2 * n)] for _ in range(2 * n)]
    for p in range(n):
        for q in range(n):
            a, b = matrix[p][q]
            out[2 * p][2 * q] = a
            out[2 * p][2 * q + 1] = -b
            out[2 * p + 1][2 * q] = b
            out[2 * p + 1][2 * q + 1] = a
    return out


def gi(sign=1):
    return (Fraction(0), Fraction(sign))


def gr(value):
    return (Fraction(value), Fraction(0))


def gone():
    return gr(1)


def gzero():
    return gr(0)


def complex_perm(images):
    n = len(images)
    mat = [[gzero() for _ in range(n)] for _ in range(n)]
    for src, dst in enumerate(images):
        mat[dst][src] = gone()
    return mat


def complex_diag(entries):
    n = len(entries)
    mat = [[gzero() for _ in range(n)] for _ in range(n)]
    for i, val in enumerate(entries):
        mat[i][i] = val
    return mat


def embed_real_rotation(n, p, q, c, s):
    mat = [[gzero() for _ in range(n)] for _ in range(n)]
    for i in range(n):
        mat[i][i] = gone()
    mat[p][p] = gr(c)
    mat[p][q] = gr(-s)
    mat[q][p] = gr(s)
    mat[q][q] = gr(c)
    return mat


def cross(u, w):
    return (
        u[1] * w[2] - u[2] * w[1],
        u[2] * w[0] - u[0] * w[2],
        u[0] * w[1] - u[1] * w[0],
    )


def dot3(u, w):
    return u[0] * w[0] + u[1] * w[1] + u[2] * w[2]


def zorn_mul(x, y):
    a, u1, u2, u3, v1, v2, v3, b = x
    c, w1, w2, w3, z1, z2, z3, d = y
    u = (u1, u2, u3)
    v = (v1, v2, v3)
    w = (w1, w2, w3)
    z = (z1, z2, z3)
    cx = cross(v, z)
    cw = cross(u, w)
    up = (
        a * w[0] + d * u[0] - cx[0],
        a * w[1] + d * u[1] - cx[1],
        a * w[2] + d * u[2] - cx[2],
    )
    vp = (
        c * v[0] + b * z[0] + cw[0],
        c * v[1] + b * z[1] + cw[1],
        c * v[2] + b * z[2] + cw[2],
    )
    return (
        a * c + dot3(u, z),
        up[0],
        up[1],
        up[2],
        vp[0],
        vp[1],
        vp[2],
        b * d + dot3(v, w),
    )


def zorn_norm(x):
    a, u1, u2, u3, v1, v2, v3, b = x
    return a * b - (u1 * v1 + u2 * v2 + u3 * v3)


def zorn_structure():
    per_coord = [0] * 8
    total = 0
    for i in range(8):
        for j in range(8):
            prod = zorn_mul(basis8(i), basis8(j))
            for k, coeff in enumerate(prod):
                if coeff != 0:
                    require(coeff in (1, -1), "zorn_pm1")
                    per_coord[k] += 1
                    total += 1
    return total, per_coord


def egcd(a, b):
    if b == 0:
        return a, 1, 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def crt_reconstruct(residues, moduli):
    total = 1
    for mod in moduli:
        total *= mod
    acc = 0
    for residue, mod in zip(residues, moduli):
        part = total // mod
        g, inv, _y = egcd(part, mod)
        require(g == 1, "crt_coprime")
        acc += residue * part * (inv % mod)
    return acc % total, total


def lcg(state):
    return (state * 1103515245 + 12345) % 2147483647


def group_ok(elems, mul, inv, one):
    for a in elems:
        require(mul(one, a) == a and mul(a, one) == a, "group_one")
        require(mul(inv(a), a) == one and mul(a, inv(a)) == one, "group_inv")
    for a in elems:
        for b in elems:
            for c in elems:
                left = mul(mul(a, b), c)
                right = mul(a, mul(b, c))
                require(left == right, "group_assoc")


def brace_stats(elems, mul, inv, one, opposite):
    if opposite:
        def circ(a, b):
            return mul(b, a)
    else:
        def circ(a, b):
            return mul(a, b)

    for x in elems:
        require(circ(inv(x), x) == one and circ(x, inv(x)) == one, "circ_inv")
        require(circ(one, x) == x and circ(x, one) == x, "circ_one")

    def add(a, b):
        return mul(a, b)

    def neg(a):
        return inv(a)

    def lam(a, b):
        return add(neg(a), circ(a, b))

    def rmap(a, b):
        image = lam(a, b)
        return (image, circ(circ(inv(image), a), b))

    dist_fail = 0
    auto_fail = 0
    homo_fail = 0
    for a in elems:
        images = []
        for b in elems:
            images.append(lam(a, b))
            for c in elems:
                left = circ(a, add(b, c))
                right = add(add(circ(a, b), neg(a)), circ(a, c))
                if left != right:
                    dist_fail += 1
                if lam(a, add(b, c)) != add(lam(a, b), lam(a, c)):
                    auto_fail += 1
        require(len(set(images)) == len(elems), "lam_bijective")
    for a in elems:
        for b in elems:
            for x in elems:
                left = lam(circ(a, b), x)
                right = lam(a, lam(b, x))
                if left != right:
                    homo_fail += 1

    ybe_fail = 0
    noninv = 0
    seen = []
    for a in elems:
        for b in elems:
            image = rmap(a, b)
            seen.append(image)
            if rmap(image[0], image[1]) != (a, b):
                noninv += 1
    require(len(set(seen)) == len(elems) * len(elems), "r_bijective")
    for a in elems:
        for b in elems:
            for c in elems:
                def r12(triple):
                    x, y = rmap(triple[0], triple[1])
                    return (x, y, triple[2])

                def r23(triple):
                    x, y = rmap(triple[1], triple[2])
                    return (triple[0], x, y)

                start = (a, b, c)
                left = r12(r23(r12(start)))
                right = r23(r12(r23(start)))
                if left != right:
                    ybe_fail += 1
    nonabel = 0
    for a in elems:
        for b in elems:
            if add(a, b) != add(b, a):
                nonabel += 1
    return dist_fail, auto_fail, homo_fail, ybe_fail, noninv, nonabel


def s3_pack():
    elems = []

    def build(prefix):
        if len(prefix) == 3:
            elems.append(tuple(prefix))
            return
        for val in range(3):
            if val not in prefix:
                prefix.append(val)
                build(prefix)
                prefix.pop()

    build([])

    def mul(p, q):
        return tuple(p[q[i]] for i in range(3))

    def inv(p):
        out = [0, 0, 0]
        for i, image in enumerate(p):
            out[image] = i
        return tuple(out)

    one = (0, 1, 2)
    return elems, mul, inv, one


def d4_pack():
    elems = [(i, s) for i in range(4) for s in (0, 1)]

    def mul(a, b):
        i, s = a
        j, t = b
        if s == 0:
            return ((i + j) % 4, t)
        return ((i - j) % 4, 1 - t)

    def inv(a):
        i, s = a
        if s == 0:
            return ((-i) % 4, 0)
        return (i, 1)

    return elems, mul, inv, (0, 0)


def q8_pack():
    pos = {
        (0, 0): (1, 0),
        (0, 1): (1, 1),
        (0, 2): (1, 2),
        (0, 3): (1, 3),
        (1, 0): (1, 1),
        (1, 1): (-1, 0),
        (1, 2): (1, 3),
        (1, 3): (-1, 2),
        (2, 0): (1, 2),
        (2, 1): (-1, 3),
        (2, 2): (-1, 0),
        (2, 3): (1, 1),
        (3, 0): (1, 3),
        (3, 1): (1, 2),
        (3, 2): (-1, 1),
        (3, 3): (-1, 0),
    }
    elems = [(s, u) for s in (1, -1) for u in range(4)]

    def mul(a, b):
        sa, ua = a
        sb, ub = b
        sc, uc = pos[(ua, ub)]
        return (sa * sb * sc, uc)

    def inv(a):
        s, u = a
        if u == 0:
            return (s, 0)
        return (-s, u)

    return elems, mul, inv, (1, 0)


def cyc_pack(n):
    elems = list(range(n))

    def mul(a, b):
        return (a + b) % n

    def inv(a):
        return (-a) % n

    return elems, mul, inv, 0


def solver_selftest():
    empty = RowSpace(3)
    require(empty.nullity() == 3, "row_empty")
    space = RowSpace(2)
    space.add([Fraction(1), Fraction(1)])
    require(space.nullity() == 1, "row_nullity")
    basis = space.null_basis()
    require(len(basis) == 1, "row_basis_len")
    require(basis[0][0] + basis[0][1] == 0, "row_basis_eq")


def count_assert_nodes(path):
    tree = ast.parse(path.read_text(encoding="utf-8"))
    found = 0
    for node in ast.walk(tree):
        if type(node).__name__ == "Assert":
            found += 1
    return found


def main():
    lines = []

    def emit(key, value):
        lines.append("%s=%s" % (key, value))

    solver_selftest()
    require(count_assert_nodes(Path(__file__)) == 0, "bare_assert_nodes")

    d4 = (
        (2, -1, 0, 0),
        (-1, 2, -1, -1),
        (0, -1, 2, 0),
        (0, -1, 0, 2),
    )
    d4_relabel = (
        (2, -1, -1, -1),
        (-1, 2, 0, 0),
        (-1, 0, 2, 0),
        (-1, 0, 0, 2),
    )
    e8 = (
        (2, -1, 0, 0, 0, 0, 0, 0),
        (-1, 2, -1, 0, 0, 0, 0, 0),
        (0, -1, 2, -1, 0, 0, 0, 0),
        (0, 0, -1, 2, -1, 0, 0, 0),
        (0, 0, 0, -1, 2, -1, 0, -1),
        (0, 0, 0, 0, -1, 2, -1, 0),
        (0, 0, 0, 0, 0, -1, 2, 0),
        (0, 0, 0, 0, -1, 0, 0, 2),
    )
    g2 = ((2, -1), (-3, 2))
    a2 = ((2, -1), (-1, 2))
    a3 = (
        (2, -1, 0),
        (-1, 2, -1),
        (0, -1, 2),
    )
    det_d4 = det_agree(d4)
    det_d4_b = det_agree(d4_relabel)
    det_e8 = det_agree(e8)
    require(det_d4 == 4 and det_d4_b == 4, "det_d4")
    require(det_e8 == 1, "det_e8")
    for minor in leading_minors(d4):
        require(minor > 0, "d4_pd")
    for minor in leading_minors(e8):
        require(minor > 0, "e8_pd")
    rank_d4, ker_d4 = f2_rank_and_kernel(d4)
    rank_e8, ker_e8 = f2_rank_and_kernel(e8)
    require(rank_d4 == 2 and len(ker_d4) == 2, "d4_kernel")
    require(rank_e8 == 8 and len(ker_e8) == 0, "e8_kernel")
    roots_d4 = weyl_roots(d4, 64)
    roots_e8 = weyl_roots(e8, 480)
    roots_g2 = weyl_roots(g2, 48)
    roots_a2 = weyl_roots(a2, 24)
    roots_a3 = weyl_roots(a3, 48)
    require(len(roots_d4) == 24, "d4_roots")
    require(len(roots_e8) == 240, "e8_roots")
    require(len(roots_g2) == 12, "g2_roots")
    require(len(roots_a2) == 6, "a2_roots")
    require(len(roots_a3) == 12, "a3_roots")
    dim_g2 = len(roots_g2) + 2
    dim_su3 = len(roots_a2) + 2
    dim_spin6 = len(roots_a3) + 3
    dim_d4 = len(roots_d4) + 4
    dim_e8 = len(roots_e8) + 8
    require(dim_g2 == 14, "dim_g2")
    require(dim_su3 == 8, "dim_su3")
    require(dim_spin6 == 15, "dim_spin6")
    require(dim_d4 == 28 and dim_e8 == 248, "dim_controls")
    dim_s6 = 6
    dim_s7 = 7
    orbit_g2 = dim_g2 - dim_su3
    quot_g2 = dim_s7 - orbit_g2
    orbit_spin = dim_spin6 - dim_su3
    quot_spin = dim_s7 - orbit_spin
    require(orbit_g2 == dim_s6 and quot_g2 == 1, "g2_quotient")
    require(orbit_spin == dim_s7 and quot_spin == 0, "spin6_quotient")

    int32_max = 2**31 - 1
    uint32_max = 2**32 - 1
    total_consts, per_coord = zorn_structure()
    require(total_consts == 32, "zorn_consts")
    require(per_coord == [4, 4, 4, 4, 4, 4, 4, 4], "zorn_dots")
    dot_length = per_coord[0]
    radius = 255
    term = dot_length * radius * radius
    k_s32 = int32_max // term
    k_u32 = uint32_max // term
    require(k_s32 == 8256, "k_8256")
    require(k_u32 == 16512, "k_16512")
    require(k_s32 * term <= int32_max < (k_s32 + 1) * term, "k_s32_wall")
    require(k_u32 * term <= uint32_max < (k_u32 + 1) * term, "k_u32_wall")
    require(k_u32 * term > int32_max, "u32_overshoot")
    k127 = int32_max // (dot_length * 127 * 127)
    k128 = int32_max // (dot_length * 128 * 128)
    require(k127 == 33286 and k128 == 32767, "signed_radii")
    require(k127 != 8256 and k128 != 8256, "k_not_signed")
    for i in range(8):
        for j in range(8):
            x, y = basis8(i), basis8(j)
            require(zorn_norm(zorn_mul(x, y)) == zorn_norm(x) * zorn_norm(y), "zorn_norm_basis")
    state = 17
    samples = []
    for _ in range(12):
        coords = []
        for _c in range(8):
            state = lcg(state)
            coords.append((state % 21) - 10)
        samples.append(tuple(coords))
    for x in samples:
        for y in samples:
            require(zorn_norm(zorn_mul(x, y)) == zorn_norm(x) * zorn_norm(y), "zorn_norm_sample")

    moduli = (256, 3, 5, 7, 11)
    for i, left in enumerate(moduli):
        for right in moduli[i + 1 :]:
            g, _x, _y = egcd(left, right)
            require(g == 1, "mixed_gcd")
    target = 123456
    residues = tuple(target % mod for mod in moduli)
    rebuilt, product = crt_reconstruct(residues, moduli)
    require(product == 295680, "mixed_product")
    require(rebuilt == target % product, "crt_roundtrip")
    require(all(rebuilt % mod == residues[i] for i, mod in enumerate(moduli)), "crt_residues")
    other, _product = crt_reconstruct(residues, moduli)
    require(other == rebuilt, "crt_unique_rep")

    table = structure_table()
    for i in range(8):
        for j in range(8):
            require(mul_by_table(table, basis8(i), basis8(j)) == omul(basis8(i), basis8(j)), "table_agrees")
            require(onorm(omul(basis8(i), basis8(j))) == 1, "oct_basis_norm")
    for x in samples:
        for y in samples[:4]:
            require(onorm(omul(x, y)) == onorm(x) * onorm(y), "oct_norm")
            require(mul_by_table(table, x, y) == omul(x, y), "oct_bilinear")
    alt_fail = 0
    assoc_witness = 0
    for i in range(8):
        for j in range(8):
            for k in range(8):
                x, y, z = basis8(i), basis8(j), basis8(k)
                if omul(omul(x, x), y) != omul(x, omul(x, y)):
                    alt_fail += 1
                if omul(omul(y, x), x) != omul(y, omul(x, x)):
                    alt_fail += 1
                if omul(omul(x, y), z) != omul(x, omul(y, z)):
                    assoc_witness += 1
    require(alt_fail == 0 and assoc_witness > 0, "alternative_not_assoc")

    autos = monomial_autos(table)
    require(len(autos) > 1, "autos_nontrivial")
    orbit = set()
    fixes_real = True
    phi_fail = 0
    homo_sample_fail = 0
    for pi, signs in autos:
        if pi[0] != 0 or signs[0] != 1:
            fixes_real = False
        image = apply_auto(pi, signs, basis8(1))
        orbit.add(image)
        for i in range(8):
            for j in range(8):
                left = apply_auto(pi, signs, omul(basis8(i), basis8(j)))
                right = omul(apply_auto(pi, signs, basis8(i)), apply_auto(pi, signs, basis8(j)))
                if left != right:
                    homo_sample_fail += 1
        for i in range(8):
            for j in range(8):
                for k in range(8):
                    u, v, w = basis8(i), basis8(j), basis8(k)
                    phi = odot(omul(u, v), w)
                    pu = apply_auto(pi, signs, u)
                    pv = apply_auto(pi, signs, v)
                    pw = apply_auto(pi, signs, w)
                    if odot(omul(pu, pv), pw) != phi:
                        phi_fail += 1
    require(fixes_real, "g2_fixes_real")
    require(homo_sample_fail == 0 and phi_fail == 0, "g2_auto_laws")
    expected_orbit = set()
    for i in range(1, 8):
        expected_orbit.add(basis8(i))
        neg = [0] * 8
        neg[i] = -1
        expected_orbit.add(tuple(neg))
    require(orbit == expected_orbit, "g2_transitive_signed")
    e1, e2 = basis8(1), basis8(2)
    _coeff3, index3 = table[1][2]
    require(index3 not in (0, 1, 2), "phi_axis")
    e3 = basis8(index3)
    phi_pos = odot(omul(e1, e2), e3)
    neg3 = tuple(-c for c in e3)
    phi_neg = odot(omul(e1, e2), neg3)
    dots = (odot(e1, e2), odot(e1, e3), odot(e2, e3))
    dots_neg = (odot(e1, e2), odot(e1, neg3), odot(e2, neg3))
    require(phi_pos == _coeff3 and phi_neg == -_coeff3 and dots == dots_neg == (0, 0, 0), "phi_orientation")
    probe = (Fraction(3, 5), Fraction(4, 5), 0, 0, 0, 0, 0, 0)
    require(sum(coord * coord for coord in probe) == 1, "unit_probe")
    moved = False
    for pi, signs in autos:
        image = apply_auto(pi, signs, probe)
        require(image[0] == probe[0], "probe_real_fixed")
        if image != probe:
            moved = True
    require(moved, "same_real_part_moves")

    quad = RowSpace(36)
    for pi, signs in autos:
        add_congruence(quad, auto_matrix(pi, signs))
    real_sq = [[Fraction(0) for _ in range(8)] for _ in range(8)]
    real_sq[0][0] = Fraction(1)
    im_sq = [[Fraction(1 if i == j and i != 0 else 0) for j in range(8)] for i in range(8)]
    require(quad.nullity() == 2, "g2_quad_dim")
    forms_match(quad, 8, (real_sq, im_sq))

    generators = [
        complex_diag((gi(1), gi(-1), gone(), gone())),
        complex_diag((gone(), gi(1), gi(-1), gone())),
        complex_diag((gi(1), gone(), gone(), gi(-1))),
        complex_perm((1, 2, 0, 3)),
        complex_perm((1, 0, 3, 2)),
        embed_real_rotation(4, 0, 1, Fraction(3, 5), Fraction(4, 5)),
        embed_real_rotation(4, 1, 2, Fraction(5, 13), Fraction(12, 13)),
        embed_real_rotation(4, 2, 3, Fraction(8, 17), Fraction(15, 17)),
    ]
    spin_space = RowSpace(36)
    herm = [[Fraction(1 if i == j else 0) for j in range(8)] for i in range(8)]
    for gen in generators:
        su4_ok(gen)
        add_congruence(spin_space, real_of_complex(gen))
    require(spin_space.nullity() == 1, "su4_quad_dim")
    forms_match(spin_space, 8, (herm,))
    start = ((Fraction(1), Fraction(0)), gzero(), gzero(), gzero())
    seen_norms = set()
    images = [start]
    for gen in generators:
        nxt = []
        for vec in images:
            out = []
            for row in gen:
                acc = gzero()
                for entry, coord in zip(row, vec):
                    acc = gadd(acc, gmul(entry, coord))
                out.append(acc)
            nxt.append(tuple(out))
        images = nxt
        for vec in images:
            norm = Fraction(0)
            for re, im in vec:
                norm += re * re + im * im
            seen_norms.add(norm)
    require(seen_norms == {Fraction(1)}, "spin_norm_orbit")

    families = (
        ("s3",) + s3_pack(),
        ("d4",) + d4_pack(),
        ("q8",) + q8_pack(),
        ("z6",) + cyc_pack(6),
        ("z8",) + cyc_pack(8),
    )
    summary = {}
    for name, elems, mul, inv, one in families:
        group_ok(elems, mul, inv, one)
        for opposite in (0, 1):
            stats = brace_stats(elems, mul, inv, one, opposite)
            summary[(name, opposite)] = stats
            dist_fail, auto_fail, homo_fail, ybe_fail, _noninv, _nonabel = stats
            require(dist_fail == 0 and auto_fail == 0 and homo_fail == 0 and ybe_fail == 0, name + "_laws")
    for name in ("s3", "d4", "q8"):
        for opposite in (0, 1):
            _d, _a, _h, _y, noninv, nonabel = summary[(name, opposite)]
            require(nonabel > 0 and noninv > 0, name + "_noninvolutive")
    for name in ("z6", "z8"):
        for opposite in (0, 1):
            _d, _a, _h, _y, noninv, nonabel = summary[(name, opposite)]
            require(nonabel == 0 and noninv == 0, name + "_involutive")

    emit("cartan_d4_det", det_d4)
    emit("cartan_d4_relabel_det", det_d4_b)
    emit("cartan_e8_det", det_e8)
    emit("cartan_d4_f2_rank", rank_d4)
    emit("cartan_d4_f2_kernel_dim", len(ker_d4))
    emit("cartan_d4_f2_kernel", ",".join("".join(str(bit) for bit in vec) for vec in ker_d4))
    emit("cartan_e8_f2_rank", rank_e8)
    emit("cartan_e8_f2_kernel_dim", len(ker_e8))
    emit("weyl_roots_d4", len(roots_d4))
    emit("weyl_roots_e8", len(roots_e8))
    emit("weyl_roots_g2", len(roots_g2))
    emit("weyl_roots_a2", len(roots_a2))
    emit("weyl_roots_a3", len(roots_a3))
    emit("dim_g2", dim_g2)
    emit("dim_su3", dim_su3)
    emit("dim_spin6", dim_spin6)
    emit("dim_su4", dim_spin6)
    emit("dim_s6", dim_s6)
    emit("dim_s7", dim_s7)
    emit("g2_orbit_dim", orbit_g2)
    emit("g2_quotient_dim", quot_g2)
    emit("spin6_orbit_dim", orbit_spin)
    emit("spin6_quotient_dim", quot_spin)
    emit("zorn_structure_constants", total_consts)
    emit("zorn_dot_length", dot_length)
    emit("zorn_output_lanes", 8)
    emit("byte_radius", radius)
    emit("k_s32", k_s32)
    emit("k_u32", k_u32)
    emit("k_s32_accumulator", k_s32 * term)
    emit("k_u32_accumulator", k_u32 * term)
    emit("int32_max", int32_max)
    emit("k_radius127_dot4", k127)
    emit("k_radius128_dot4", k128)
    emit("mixed_radix_product", product)
    emit("octonion_monomial_autos", len(autos))
    emit("g2_signed_orbit", len(orbit))
    emit("g2_quadratic_invariants", quad.nullity())
    emit("su4_quadratic_invariants", spin_space.nullity())
    emit("phi_pos", phi_pos)
    emit("phi_neg", phi_neg)
    for name, _elems, _mul, _inv, _one in families:
        for opposite in (0, 1):
            dist_fail, auto_fail, homo_fail, ybe_fail, noninv, nonabel = summary[(name, opposite)]
            tag = name + "_" + ("opposite" if opposite else "trivial")
            emit(tag + "_dist_fail", dist_fail)
            emit(tag + "_lambda_fail", auto_fail)
            emit(tag + "_lambda_homo_fail", homo_fail)
            emit(tag + "_ybe_fail", ybe_fail)
            emit(tag + "_nonabelian_pairs", nonabel)
            emit(tag + "_noninvolutive_pairs", noninv)
    emit("checks", CHECKS)
    emit("status", "PASS")
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
