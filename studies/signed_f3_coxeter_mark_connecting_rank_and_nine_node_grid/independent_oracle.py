"""Derive the same finite data using extensions, pairings and subgroup synthesis."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
import json
import math
import os
import stat
import sys


class Rejected(Exception):
    pass


def reject_float(_text):
    raise Rejected("JSON number outside the integers")


def checked_path(name):
    current = os.sep
    mode = os.lstat(current).st_mode
    components = name.split(os.sep)
    if not os.path.isabs(name):
        components = os.getcwd().split(os.sep) + components
    for step in components:
        if step in ("", "."):
            continue
        if not stat.S_ISDIR(mode):
            raise Rejected("non-directory path component")
        if step == "..":
            current = os.path.dirname(current)
            continue
        current = os.path.join(current, step)
        mode = os.lstat(current).st_mode
        if stat.S_ISLNK(mode):
            raise Rejected("symbolic path component")
    return current


def serialize(data):
    return (json.dumps(data, allow_nan=False, separators=(",", ":"), sort_keys=True)
            + "\n").encode("utf-8")


def multiply(p, q):
    return tuple(p[j] for j in q)


def parity(p):
    # Sign by counting even-length cycles.
    remaining = set(range(len(p)))
    flips = 0
    while remaining:
        a = min(remaining)
        length = 0
        while a in remaining:
            remaining.remove(a)
            length += 1
            a = p[a]
        flips += length - 1
    return flips % 2


def dimension_from_count(size):
    dimension = 0
    while size > 1:
        size, remainder = divmod(size, 3)
        if remainder:
            raise Rejected("nonlinear solution count")
        dimension += 1
    return dimension


# Exact linear algebra over F_3, implemented independently of the primary.

def rref(rows, ncols):
    matrix = [list(row) for row in rows]
    pivots = []
    r = 0
    for c in range(ncols):
        if r >= len(matrix):
            break
        piv = next((i for i in range(r, len(matrix)) if matrix[i][c] % 3), None)
        if piv is None:
            continue
        matrix[r], matrix[piv] = matrix[piv], matrix[r]
        inv = 1 if matrix[r][c] == 1 else 2
        matrix[r] = [(x * inv) % 3 for x in matrix[r]]
        for i in range(len(matrix)):
            if i != r and matrix[i][c] % 3:
                factor = matrix[i][c]
                matrix[i] = [(x - factor * y) % 3 for x, y in zip(matrix[i], matrix[r])]
        pivots.append(c)
        r += 1
    return matrix[:r], pivots


def rank(rows, ncols):
    matrix = [list(row) for row in rows]
    r = 0
    for c in range(ncols):
        if r >= len(matrix):
            break
        piv = next((i for i in range(r, len(matrix)) if matrix[i][c] % 3), None)
        if piv is None:
            continue
        matrix[r], matrix[piv] = matrix[piv], matrix[r]
        inv = 1 if matrix[r][c] == 1 else 2
        matrix[r] = [(x * inv) % 3 for x in matrix[r]]
        for i in range(r + 1, len(matrix)):
            if matrix[i][c] % 3:
                factor = matrix[i][c]
                matrix[i] = [(x - factor * y) % 3 for x, y in zip(matrix[i], matrix[r])]
        r += 1
    return r


def nullspace(rows, ncols):
    reduced, pivots = rref(rows, ncols)
    free = [c for c in range(ncols) if c not in pivots]
    basis = []
    for f in free:
        vec = [0] * ncols
        vec[f] = 1
        for row, p in zip(reduced, pivots, strict=True):
            vec[p] = (-row[f]) % 3
        basis.append(tuple(vec))
    return basis


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def transpose(a):
    return tuple(tuple(a[j][i] for j in range(len(a))) for i in range(len(a[0])))


def columns(a):
    return [tuple(col) for col in zip(*a)]


def mat_mul(a, b):
    bt = columns(b)
    return tuple(tuple(sum(x * y for x, y in zip(row, col, strict=True)) % 3
                         for col in bt) for row in a)


def mat_vec(a, v):
    return tuple(sum(x * y for x, y in zip(row, v, strict=True)) % 3 for row in a)


def inverse(a):
    n = len(a)
    rows = [list(a[i]) + [int(i == j) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next(i for i in range(c, n) if rows[i][c] % 3)
        rows[c], rows[piv] = rows[piv], rows[c]
        inv = 1 if rows[c][c] == 1 else 2
        rows[c] = [(x * inv) % 3 for x in rows[c]]
        for i in range(n):
            if i != c and rows[i][c] % 3:
                factor = rows[i][c]
                rows[i] = [(x - factor * y) % 3 for x, y in zip(rows[i], rows[c])]
    return tuple(tuple(row[n:]) for row in rows)


def quotient_functionals(gens, m):
    # Row vectors vanishing on the span of gens.
    return nullspace([list(g) for g in gens], m)


def quotient_coords(funcs, v):
    return tuple(sum(f[i] * v[i] for i in range(len(v))) % 3 for f in funcs)


# The permutation module quotient M_n = A_n / k*1 (when 3 | n) or A_n,
# represented by raw canonical vectors.

def module_dimension(n):
    count = 0
    for params in product(range(3), repeat=n - 1):
        if n % 3 == 0 and sum(params) % 3:
            continue
        count += 1
    return dimension_from_count(count)


def module_basis(n):
    if n % 3 == 0:
        return [tuple(int(i == j) - int(i == n - 2) for i in range(n))
                for j in range(n - 2)]
    return [tuple(int(i == j) - int(i == n - 1) for i in range(n))
            for j in range(n - 1)]


def normalize(v):
    n = len(v)
    if n % 3 == 0:
        c = v[-1] % 3
        return tuple((x - c) % 3 for x in v)
    return tuple(x % 3 for x in v)


def module_coords(v):
    n = len(v)
    return tuple(v[:n - 2] if n % 3 == 0 else v[:n - 1])


def raw_apply(g, v):
    w = [0] * len(v)
    for i, x in enumerate(v):
        w[g[i]] = x % 3
    return tuple(w)


def apply_perm(g, v):
    return normalize(raw_apply(g, v))


def action_matrix(g, n):
    basis = module_basis(n)
    cols = [module_coords(apply_perm(g, v)) for v in basis]
    d = len(basis)
    return tuple(tuple(cols[j][i] for j in range(d)) for i in range(d))


def swap_perm(n, i):
    g = list(range(n))
    g[i], g[i + 1] = g[i + 1], g[i]
    return tuple(g)


def cycle_perm(lengths):
    offset = 0
    g = []
    for length in lengths:
        g.extend(range(offset + 1, offset + length))
        g.append(offset)
        offset += length
    return tuple(g)


def cohomology_size(n):
    d = module_dimension(n)
    m = n - 1
    gens = [swap_perm(n, i) for i in range(m)]
    # Raw parametrization of M_n representatives: R maps free parameters
    # to a canonical raw vector (last coordinate zero when 3 | n).
    R = [[0] * d for _ in range(n)]
    for c in range(d):
        R[c][c] = 1
    if n % 3 == 0:
        for c in range(d):
            R[n - 2][c] = 2
    else:
        for c in range(d):
            R[n - 1][c] = 2
    words = []
    for i in range(m):
        for j in range(i, m):
            words.append((i, i) if i == j else (i, j) * (3 if j == i + 1 else 2))
    rows = []
    for word in words:
        prefixes = []
        acc = tuple(range(n))
        for k in word:
            prefixes.append(acc)
            acc = tuple(acc[gens[k][x]] for x in range(n))
        inverses = []
        for pi in prefixes:
            inv = [0] * n
            for x in range(n):
                inv[pi[x]] = x
            inverses.append(inv)
        for a in range(n - 1):
            row = [0] * (m * d)
            for pos, k in enumerate(word):
                inv = inverses[pos]
                for c in range(d):
                    coeff = R[inv[a]][c]
                    if n % 3 == 0:
                        coeff = (coeff - R[inv[n - 1]][c]) % 3
                    row[k * d + c] = (row[k * d + c] + coeff) % 3
            rows.append(row)
    z1 = m * d - rank(rows, m * d)
    mats = [action_matrix(g, n) for g in gens]
    fixed_rows = [[(mat[i][j] - int(i == j)) % 3 for j in range(d)]
                  for mat in mats for i in range(d)]
    b1 = d - len(nullspace(fixed_rows, d))
    e0 = tuple(int(i == 0) for i in range(n))
    coeff = []
    aug = []
    for mat, g in zip(mats, gens, strict=True):
        y = raw_apply(g, e0)
        mark = module_coords(normalize(tuple((y[i] - e0[i]) % 3 for i in range(n))))
        for i in range(d):
            row = [(mat[i][j] - int(i == j)) % 3 for j in range(d)]
            coeff.append(row)
            aug.append(row + [mark[i]])
    mark_flag = 0 if rank(coeff, d) == rank(aug, d + 1) else 1
    return [n, d, z1, b1, mark_flag]


def signed_dimensions(parts):
    # Signed fixed dimensions on M_n by transfer along cycles.  For the
    # plus space solve gv - v = c*1; for the minus space solve gv + v = c*1.
    # On each cycle the values follow a recurrence in the initial value
    # a_i and the common displacement c; consistency at the cycle end and
    # the sum-zero equation cut out the solution space.
    if sum(parts) % 3:
        raise Rejected("cycle degree")

    def solve(plus):
        r = len(parts)
        nvars = r + 1
        rows = []
        sum_row = [0] * nvars
        for i, length in enumerate(parts):
            alpha, beta = 1, 0
            tot_a = tot_c = 0
            for _ in range(length):
                tot_a = (tot_a + alpha) % 3
                tot_c = (tot_c + beta) % 3
                if plus:
                    beta = (beta + 1) % 3
                else:
                    alpha, beta = (-alpha) % 3, (1 - beta) % 3
            row = [0] * nvars
            row[i] = (alpha - 1) % 3
            row[r] = beta
            rows.append(row)
            sum_row[i] = (sum_row[i] + tot_a) % 3
            sum_row[r] = (sum_row[r] + tot_c) % 3
        rows.append(sum_row)
        return nvars - rank(rows, nvars) - 1

    return [solve(True), solve(False)]


def cycle_inventory():
    shapes = set()
    for size in (6, 9, 12):
        def collect(length, remaining, suffix):
            if length == 1:
                shapes.add((1,) * remaining + suffix)
                return
            for multiplicity in range(remaining // length + 1):
                collect(length - 1, remaining - length * multiplicity,
                        (length,) * multiplicity + suffix)
        collect(size, size, ())
    shapes |= {(2, size - 2) for size in range(12, 43, 6)}
    degrees = set(range(12, 43, 6)) | set(range(9, 34, 6))
    shapes |= {(1, size - 1) for size in degrees}
    shapes |= {(1, 1, 1, size - 3) for size in range(12, 43, 6)}
    shapes |= {(1, 1, size - 2) for size in range(9, 34, 6)}
    return [[p, signed_dimensions(p)] for p in sorted(shapes, key=lambda p: (sum(p), p))]


def form(v, w):
    return sum(v[i] * w[i + 2] - v[i + 2] * w[i] for i in range(2)) % 3


def form_matrix(interleaved):
    def unit(i):
        return tuple(int(j == i) for j in range(4))

    if interleaved:
        def omega(v, w):
            return (v[0] * w[1] - v[1] * w[0] + v[2] * w[3] - v[3] * w[2]) % 3
    else:
        omega = form
    return tuple(tuple(omega(unit(i), unit(j)) for j in range(4)) for i in range(4))


def connecting_model(a, b, omega):
    # Constants for the connecting maps of 0 -> U -> W -> T -> 0 with
    # F = [[a, c], [0, b]], independent of the cross block c.
    k = len(a)
    t = len(b)
    minus_omega = tuple(tuple(-x % 3 for x in row) for row in omega)
    if mat_mul(transpose(a), mat_mul(omega, a)) != minus_omega:
        raise Rejected("minus multiplier")
    a_inv = inverse(a)
    a_inv2 = mat_mul(a_inv, a_inv)
    b_inv = inverse(b)
    b_inv2 = mat_mul(b_inv, b_inv)
    a2 = mat_mul(a, a)
    b2 = mat_mul(b, b)
    a2m1 = [[(a2[i][j] - int(i == j)) % 3 for j in range(k)] for i in range(k)]
    b2m1 = [[(b2[i][j] - int(i == j)) % 3 for j in range(t)] for i in range(t)]
    q_u = quotient_functionals(columns(a2m1), k)
    t_g = nullspace(b2m1, t)
    t_sign = {}
    for sigma in (1, 2):
        rows = [row[:] for row in b2m1]
        rows += [[(b[i][j] - sigma * int(i == j)) % 3 for j in range(t)]
                 for i in range(t)]
        t_sign[sigma] = nullspace(rows, t)
    b_inv2m1 = [[(b_inv2[i][j] - int(i == j)) % 3 for j in range(t)] for i in range(t)]
    q_t = quotient_functionals(b_inv2m1, t)
    duals = []
    omega_inv_t = transpose(inverse(omega))
    for sigma in (1, 2):
        rows = transpose([[(a[i][j] - sigma * int(i == j)) % 3 for j in range(k)]
                          for i in range(k)])
        for lam in nullspace(rows, k):
            v = mat_vec(omega_inv_t, lam)
            hits = [s for s in (1, 2)
                    if mat_vec(a, v) == tuple(s * x % 3 for x in v)]
            if len(hits) != 1:
                raise Rejected("dual eigenvalue")
            duals.append((lam, hits[0]))
    return {"a": a, "b": b, "k": k, "t": t, "a_inv": a_inv, "a_inv2": a_inv2,
            "b_inv": b_inv, "b_inv2": b_inv2, "q_u": q_u, "q_t": q_t,
            "t_g": t_g, "t_sign": t_sign, "duals": duals}


def connecting_ranks(data, c):
    # D and E ranks from the definitions.  D: T^G -> U_G sends the class of
    # w to [(G-1)w]; E: (U*)^G -> (T*)_G sends lambda to [(G*-1)lift].
    # Ordinary signs on E are read off the eigenvalue of the omega-dual
    # vector.  The pairing identity <E lambda, t> = -<lambda, D t> is
    # checked on every basis pair.
    a = data["a"]
    k, t = data["k"], data["t"]
    ac = mat_mul(a, c)
    cb = mat_mul(c, data["b"])
    acb = [[(ac[i][j] + cb[i][j]) % 3 for j in range(t)] for i in range(k)]
    acb_tv = {tv: mat_vec(acb, tv) for tv in data["t_g"]}
    d = []
    for sigma in (1, 2):
        images = [quotient_coords(data["q_u"], mat_vec(acb, tv))
                  for tv in data["t_sign"][sigma]]
        d.append(rank(images, len(data["q_u"])))
    cb1 = mat_mul(c, data["b_inv"])
    cb2 = mat_mul(c, data["b_inv2"])
    t1 = mat_mul(data["a_inv2"], cb1)
    t2 = mat_mul(data["a_inv"], cb2)
    topright = [[(-t1[i][j] - t2[i][j]) % 3 for j in range(t)] for i in range(k)]
    topright_t = transpose(topright)
    groups = {1: [], 2: []}
    for lam, tau in data["duals"]:
        mu = mat_vec(topright_t, lam)
        groups[tau].append(quotient_coords(data["q_t"], mu))
        for tv in data["t_g"]:
            lhs = sum(mu[i] * tv[i] for i in range(t)) % 3
            rhs = (-sum(lam[i] * x for i, x in enumerate(acb_tv[tv]))) % 3
            if lhs != rhs:
                raise Rejected("connecting pairing")
    e = [rank(groups[1], len(data["q_t"])), rank(groups[2], len(data["q_t"]))]
    return tuple(d), tuple(e)


def pairing_bounds():
    b = ((1, 0), (0, 2))
    omega = form_matrix(False)
    models = (((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2)),
              ((1, 1, 0, 0), (0, 1, 0, 0), (0, 0, 2, 0), (0, 0, 1, 2)))
    results = []
    for a in models:
        data = connecting_model(a, b, omega)
        sizes = [len(nullspace([[(a[i][j] - s * int(i == j)) % 3 for j in range(4)]
                               for i in range(4)], 4)) for s in (1, 2)]
        counts = defaultdict(int)
        for values in product(range(3), repeat=8):
            c = tuple(tuple(values[2 * i:2 * i + 2] for i in range(4)))
            d, e = connecting_ranks(data, c)
            transverse = tuple(s - x for s, x in zip(sizes, d, strict=True))
            counts[(*d, *e, *transverse)] += 1
        results.append([sizes, [[*key, count] for key, count in sorted(counts.items())]])
    return results


def branch_columns():
    a = ((1, 0, 0, 0), (0, 2, 0, 0), (0, 0, 0, 1), (0, 0, 1, 2))
    omega = form_matrix(True)
    dim = [len(nullspace([[(a[i][j] - s * int(i == j)) % 3 for j in range(4)]
                         for i in range(4)], 4)) for s in (1, 2)]
    records = []
    for degree in range(9, 34, 6):
        for axis, shape in ((1, (1, degree - 1)), (0, (1, 1, degree - 2))):
            g = cycle_perm(shape)
            b = action_matrix(g, degree)
            tp, tm = signed_dimensions(shape)
            data = connecting_model(a, b, omega)
            basis = module_basis(degree)
            for active in (0, 1):
                cols = []
                for x in basis:
                    y = raw_apply(g, x)
                    col = [0, 0, 0, 0]
                    col[axis] = (-active * (y[1] - y[2])) % 3
                    cols.append(tuple(col))
                c = tuple(tuple(cols[j][i] for j in range(len(cols)))
                          for i in range(4))
                d, e = connecting_ranks(data, c)
                for v_type in ((2, 10), (1, 11), (1, 1, 1, 9)):
                    vp, vm = signed_dimensions(v_type)
                    records.append([degree, list(shape), active, list(v_type),
                                    list(d), list(e),
                                    [dim[0] - d[0], dim[1] - d[1]],
                                    [vm - vp, tm - tp + d[0] - d[1]]])
    return records


def symplectic_counts():
    vectors = list(product(range(3), repeat=4))
    origin = vectors.pop(0)
    representatives = {min(v, tuple(-x % 3 for x in v)) for v in vectors}
    axes = [tuple(int(i == j) for i in range(4)) for j in range(4)]

    def normalized(v):
        return tuple(x % 3 for x in v)

    def shift(v, u, coefficient):
        return normalized(x + coefficient * y for x, y in zip(v, u, strict=True))

    def move(a, b):
        difference = shift(b, a, -1)
        scalar = form(a, difference)
        return shift(a, difference, scalar * scalar) if scalar else a

    anchor = min(representatives)
    for v in representatives:
        if form(anchor, v):
            if move(anchor, v) != v:
                raise Rejected("transvection conjugacy")
        elif v != anchor:
            middle = next(u for u in vectors if form(anchor, u) and form(u, v))
            if move(anchor, middle) != middle or move(middle, v) != v:
                raise Rejected("two conjugating transvections")
    products = 0
    for a, b in product(sorted(representatives), repeat=2):
        if a == b or form(a, b):
            continue
        products += 1
        for axis in axes:
            left = shift(shift(origin, a, form(axis, a) + form(axis, b)), b,
                         form(axis, a) + form(axis, b))
            left = shift(left, shift(a, b, -1), form(axis, a) - form(axis, b))
            right = shift(shift(origin, a, 2 * form(axis, a)), b, 2 * form(axis, b))
            if left != right:
                raise Rejected("rank one tensor identity")
    # Count symplectic frames by the fibres over the first nonzero vector.
    first = vectors[0]
    companions = [v for v in vectors if form(first, v) == 1]
    second = companions[0]
    complement = [v for v in vectors if not form(first, v) and not form(second, v)]
    final = [v for v in complement if form(complement[0], v) == 1]
    order = len(vectors) * len(companions) * len(complement) * len(final)
    # Iterate a transvection on a pairing vector until it returns, giving
    # the order of the common abelianized class.
    x = min(representatives)
    start = next(v for v in vectors if form(v, x))
    step = shift(start, x, form(start, x))
    transvection_order = 1
    while step != start:
        step = shift(step, x, form(step, x))
        transvection_order += 1
        if transvection_order > 12:
            raise Rejected("transvection order")
    # The class tau satisfies 2 tau = 4 tau (rank one identity) and
    # 3 tau = 0 (iterated order).
    abelianized = {i for i in range(transvection_order)
                   if (2 * i - 4 * i) % transvection_order == 0
                   and (3 * i) % transvection_order == 0}
    return [len(representatives), products, order, order // len(abelianized),
            transvection_order]


def translation_data():
    # Central-minus fixed dimensions: z0 acts by -1 on U and trivially on
    # the label quotient, so a vector is fixed exactly when -x = x.
    fixed_vectors = [v for v in product(range(3), repeat=4) if
                     all(-x % 3 == x for x in v)]
    # A representative of the label quotient is normalized at the last label.
    fixed_labels = []
    for entries in product(range(3), repeat=5):
        v = (*entries, 0)
        if all(len({(x - y) % 3 for x, y in zip(v,
                                              (*v[:i], v[i + 1], v[i], *v[i + 2:]),
                                              strict=True)}) == 1 for i in range(5)):
            fixed_labels.append(v)
    free_entries = sum((-x) % 3 == x for x in range(3))
    number_of_entries = len(fixed_vectors[0]) * (len(fixed_labels[0]) - 1)
    return [dimension_from_count(len(fixed_vectors)), dimension_from_count(len(fixed_labels)),
            number_of_entries * dimension_from_count(free_entries)]


def compositions(d):
    for triple in product(range(d + 1), repeat=3):
        if sum(triple) == d:
            yield triple


def tree_matrix(a, b):
    # First pick the graph from the two support sizes. Solve the edge weights
    # by repeatedly removing a leaf, keeping the unsolved vertex margins.
    residual = dict(enumerate(a + b))
    ar = [i for i in range(3) if a[i]]
    bc = [j + 3 for j in range(3) if b[j]]
    edges = set()
    if len(ar) == 1:
        edges = {(ar[0], j) for j in bc}
    elif len(bc) == 1:
        edges = {(i, bc[0]) for i in ar}
    elif ar:
        i0 = next(i for i in range(3) if i not in ar)
        j0 = next(j for j in range(3, 6) if j not in bc)
        edges = {(i, j0) for i in ar} | {(i0, j) for j in bc} | {(i0, j0)}
    result = [0] * 9
    while edges:
        vertex = next(v for v in range(6) if sum(v in edge for edge in edges) == 1)
        edge = next(e for e in edges if vertex in e)
        other = next(v for v in edge if v != vertex)
        result[3 * edge[0] + edge[1] - 3] = residual[vertex]
        residual[other] -= residual.pop(vertex)
        edges.remove(edge)
    if any(residual.values()):
        raise Rejected("tree margin")
    return result


def grid_slots_group():
    # The grid group generated by adjacent row swaps, adjacent column swaps
    # and the side exchange, closed under composition on the nine slots.
    def slot(fn):
        return tuple(fn(i, j) for i in range(3) for j in range(3))

    def row_swap(i0):
        return slot(lambda i, j: 3 * ((i0 + 1 if i == i0 else i0 if i == i0 + 1 else i)) + j)

    def col_swap(j0):
        return slot(lambda i, j: 3 * i + (j0 + 1 if j == j0 else j0 if j == j0 + 1 else j))

    generators = (row_swap(0), row_swap(1), col_swap(0), col_swap(1),
                  slot(lambda i, j: 3 * j + i))
    identity = tuple(range(9))
    elements = {identity}
    queue = [identity]
    for g in queue:
        for s in generators:
            h = tuple(g[s[i]] for i in range(9))
            if h not in elements:
                elements.add(h)
                queue.append(h)
    if len(elements) != 2 * math.factorial(3) * math.factorial(3):
        raise Rejected("grid group order")
    return sorted(elements)


def invariant_nonnegative(a, b):
    # Nonnegative lifts vanish on zero-margin rows and columns; enumerate
    # one live entry and derive the rest from the margin equations, then
    # impose invariance under swaps of equal-margin rows and columns.
    d = sum(a)
    rows = [i for i in range(3) if a[i] != 0]
    cols = [j for j in range(3) if b[j] != 0]
    if len(rows) != 2 or len(cols) != 2:
        raise Rejected("control shape")
    i1, i2 = rows
    j1, j2 = cols
    count = 0
    for w in range(d + 1):
        x = a[i1] - w
        y = b[j1] - w
        z = a[i2] - y
        if min(x, y, z) < 0 or x + z != b[j2]:
            continue
        if a[i1] == a[i2] and (w != y or x != z):
            continue
        if b[j1] == b[j2] and (w != x or y != z):
            continue
        count += 1
    return count


def margin_inventory():
    elements = grid_slots_group()
    output = []
    for d in range(9):
        triples = list(compositions(d))
        count = negative = mass = checks = 0
        for a in triples:
            for b in triples:
                if (a + b).count(0) < 2:
                    continue
                matrix = tree_matrix(a, b)
                count += 1
                negative += sum(x < 0 for x in matrix)
                mass += sum(map(abs, matrix))
                for g in elements:
                    permuted = [0] * 9
                    for i in range(9):
                        permuted[g[i]] = matrix[i]
                    a2 = tuple(sum(permuted[3 * i + j] for j in range(3))
                               for i in range(3))
                    b2 = tuple(sum(permuted[3 * i + j] for i in range(3))
                               for j in range(3))
                    if tree_matrix(a2, b2) != permuted:
                        raise Rejected("slot equivariance")
                    checks += 1
        output.append([d, count, negative, mass, checks])
    test = (0, 1, 1)
    return [output, tree_matrix(test, test), invariant_nonnegative(test, test)]


def small_subgroups(group):
    identity = tuple(range(3))
    for size in range(1, len(group) + 1):
        for subset in combinations(group, size):
            if identity in subset and all(multiply(a, b) in subset for a, b in product(subset, repeat=2)):
                yield frozenset(subset)


def quotient_groups(h, subgroups):
    for kernel in subgroups:
        if not kernel <= h:
            continue
        if any({multiply(x, n) for n in kernel} != {multiply(n, x) for n in kernel}
               for x in h):
            continue
        cosets = sorted({tuple(sorted(multiply(x, n) for n in kernel)) for x in h})
        which = {x: i for i, coset in enumerate(cosets) for x in coset}
        table = tuple(tuple(which[multiply(a[0], b[0])] for b in cosets) for a in cosets)
        yield cosets, table


def grid_group_inventory():
    sym = tuple(permutations(range(3)))
    identity = sym[0]
    groups = list(small_subgroups(sym))
    quotients = {h: list(quotient_groups(h, groups)) for h in groups}

    def multiply_slots(a, b):
        p, q, s = a
        u, v, t = b
        if s:
            u, v = v, u
        return multiply(p, u), multiply(q, v), s ^ t

    def swap_extensions(h):
        yield h
        seen = set()
        for a, b in product(sym, repeat=2):
            g = (a, b, 1)
            if g in seen or multiply_slots(g, g) not in h:
                continue
            right = {multiply_slots(x, g) for x in h}
            if {multiply_slots(g, x) for x in h} == right:
                seen |= right
                yield h | right

    def stabilizer_pattern(h):
        unvisited = set(product(range(3), repeat=2))
        sizes = []
        while unvisited:
            i, j = min(unvisited)
            images = {(p[j], q[i]) if swap else (p[i], q[j]) for p, q, swap in h}
            stabilizer = sum((p[j], q[i]) == (i, j) if swap else
                             (p[i], q[j]) == (i, j) for p, q, swap in h)
            size = len(h) // stabilizer
            if size != len(images):
                raise Rejected("grid stabilizer")
            sizes.append(size)
            unvisited -= images
        return tuple(sorted(sizes))

    histogram = defaultdict(int)
    for left, right in product(groups, repeat=2):
        for (cosets, a), (classes, b) in product(quotients[left], quotients[right]):
            if len(a) != len(b):
                continue
            for iso in permutations(range(len(a))):
                if any(iso[a[i][j]] != b[iso[i]][iso[j]]
                       for i, j in product(range(len(a)), repeat=2)):
                    continue
                h = {(p, q, 0) for i, coset in enumerate(cosets)
                     for p, q in product(coset, classes[iso[i]])}
                if (identity, identity, 0) not in h:
                    raise Rejected("missing grid identity")
                for full in swap_extensions(h):
                    profile = stabilizer_pattern(full)
                    if len(profile) > 1 and min(profile) > 3:
                        raise Rejected("nontransitive grid profile")
                    histogram[len(full), len(h), profile] += 1
    return [[*key, multiplicity] for key, multiplicity in sorted(histogram.items())]


def geometry_counts():
    rows = columns = range(3)
    positions = set(product(rows, columns))
    # At (i,j) use x_i = 1 and eliminate y_j. The quadratic term on
    # the four surviving variables pairs the remaining x's and y's.
    determinants = []
    for i, j in sorted(positions):
        pairs = [tuple(k for k in rows if k != i), tuple(k + 3 for k in columns if k != j)]
        rest = sorted(k for pair in pairs for k in pair)
        coefficients = {tuple(sorted(pair)): Fraction(1) for pair in pairs}
        gram = [[coefficients.get(tuple(sorted((a, b))), 0) for b in rest] for a in rest]
        det = sum((1 - 2 * parity(p)) * math.prod(gram[k][p[k]] for k in range(len(rest)))
                  for p in permutations(range(len(rest))))
        if not det:
            raise Rejected("ordinary quadratic term")
        determinants.append(len(rest))
    incidence = sorted(sum(a != i and b != j for a, b in positions) for i, j in positions)
    edges = sum(math.comb(sum(a == i for a, _ in positions), 2) for i in rows)
    edges += sum(math.comb(sum(b == j for _, b in positions), 2) for j in columns)
    cliques = sum(math.comb(sum(a == i for a, _ in positions), 3) for i in rows)
    cliques += sum(math.comb(sum(b == j for _, b in positions), 3) for j in columns)
    # A permutation support meets each row and column once, so every
    # two-cell derivative of a row or column product vanishes there.
    parity_counts = [0, 0]
    supports = [choice for choice in combinations(sorted(positions), 3)
                if len({i for i, _ in choice}) == len({j for _, j in choice}) == len(rows)]
    for support in supports:
        p = tuple(j for _, j in support)
        parity_counts[parity(p)] += 1
    perm = tuple(permutations(rows))
    for a, b, p in product(perm, repeat=3):
        inverse = tuple(p.index(i) for i in rows)
        for q in (p, inverse):
            if parity(multiply(a, multiply(q, b))) != (parity(a) + parity(b) + parity(p)) % 2:
                raise Rejected("permutation support parity")
    return [len(positions), determinants, len(positions), incidence, edges, cliques,
            len(supports), parity_counts]


def hensel_roots(p, target):
    # Lift cube roots of target from residues mod p to mod p^2, using the
    # derivative when it is a unit and checking all lifts otherwise.
    modulus = p * p
    roots = [r for r in range(p) if (r * r * r - target) % p == 0]
    total = 0
    for r in roots:
        deriv = (3 * r * r) % p
        if deriv:
            inv = next(y for y in range(1, p) if deriv * y % p == 1)
            fr = (r * r * r - target) % modulus
            t = (-(fr // p) * inv) % p
            x = r + t * p
            total += int((x * x * x - target) % modulus == 0)
        else:
            for t in range(p):
                x = r + t * p
                total += int((x * x * x - target) % modulus == 0)
    return total


def inertia_counts():
    counts = {}
    for a, b in product((1, 2), range(3)):
        divisor = math.gcd(a - 1, 3)
        counts[(a, b)] = divisor if b % divisor == 0 else 0

    def sheet_fixed(rhs_degree):
        # Sheets are exponent pairs (i, e) with x = zeta^i w^e times a
        # constant; the deck substitution w -> zeta w sends (i, e) to
        # (i + e, e), so the induced map on sheet indices is i -> i + e.
        if rhs_degree % 3:
            raise Rejected("sheet degree")
        return counts[(1, (rhs_degree // 3) % 3)]

    return [sorted(counts.values()), sheet_fixed(3), sheet_fixed(0),
            hensel_roots(2, 2), hensel_roots(3, 2)]


def calculate():
    return dict(cohomology=[cohomology_size(n) for n in (3, 4, 5, 6, 7, 8, 9, 12)],
                cycles=cycle_inventory(), connecting=pairing_bounds(),
                branch_rows=branch_columns(), symplectic=symplectic_counts(),
                translation=translation_data(), margins=margin_inventory(),
                grid_groups=grid_group_inventory(), geometry=geometry_counts(),
                inertia=inertia_counts())


def entry(arguments):
    root = os.path.dirname(os.path.abspath(__file__))
    derive_only = False
    while arguments:
        option, *arguments = arguments
        if option == "--derive" and not derive_only:
            derive_only = True
        elif option == "--root" and arguments:
            root, *arguments = arguments
        else:
            raise Rejected("arguments")
    checked_path(__file__)
    directory = checked_path(root)
    if not os.path.isdir(directory):
        raise Rejected("root directory")
    for name in ("TMPDIR", "TEMP", "TMP"):
        if os.environ.get(name):
            temp = checked_path(os.environ[name])
            if os.path.commonpath((directory, temp)) == directory:
                raise Rejected("temporary path inside root")
    if derive_only:
        sys.stdout.buffer.write(serialize(calculate()))
        return 0
    filename = checked_path(os.path.join(directory, "CERTIFICATES.json"))
    if not stat.S_ISREG(os.lstat(filename).st_mode):
        raise Rejected("regular certificate")
    with open(filename, "rb") as file:
        raw = file.read()
    parsed = json.loads(raw, parse_constant=reject_float, parse_float=reject_float)
    if serialize(parsed) != raw or serialize(calculate()) != raw:
        sys.stderr.write("CERTIFICATE MISMATCH\n")
        return 4
    sys.stdout.write("EXACT CERTIFICATE PASS\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(entry(sys.argv[1:]))
    except (Rejected, OSError, UnicodeError, json.JSONDecodeError) as error:
        message = str(error) if isinstance(error, Rejected) else error.__class__.__name__
        sys.stderr.write("REJECTED " + message + "\n")
        sys.exit(3)
