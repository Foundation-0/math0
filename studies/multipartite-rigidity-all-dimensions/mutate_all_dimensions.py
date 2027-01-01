#!/usr/bin/env python3
"""Mutation suite for verify_gale.py and verify_primal.py.

Each mutant replaces either a closed formula or a rank oracle by a plausible
wrong version and reruns the verifier's own comparison blocks.  A mutant is
killed when at least one block reports a mismatch.  The suite passes only if
every mutant is killed and the unmutated controls report no mismatch.

The oracle values do not depend on the formula under test, so they are
computed once and replayed for every formula mutant.

Usage:  python3 -I -B mutate_all_dimensions.py
"""

import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


VG = load("verify_gale")
VP = load("verify_primal")
T = VG.tri
C2 = VG.choose2


def memoised(function):
    table = {}

    def wrapper(first, second, source):
        key = (repr(first), repr(second))
        if key not in table:
            table[key] = function(first, second, source)
        return table[key]

    return wrapper


DEP = memoised(VG.dep_dim)
KER = memoised(VG.kernel_dim)
RIG = memoised(VP.rigidity_rank)
QUA = memoised(VP.quadric_count)

Q_MAX, D_MAX, O_COUNT, N_MAX = 7, 7, 24, 10


# ------------------------------------------------------- verifier harness

def gale_deficiency_blocks(formula, oracle=DEP):
    return [VG.check_theorem_d(D_MAX, 2, 11, formula=formula, oracle=oracle),
            VG.check_open_regime(O_COUNT, 17, 21, 12, 420, formula=formula, oracle=oracle),
            VG.check_anchors(13, formula=formula, oracle=oracle)]


def gale_kernel_blocks(formula, oracle=KER):
    return list(VG.check_theorem_q(Q_MAX, 14, formula=formula, oracle=oracle))


def primal_blocks(rank_formula, oracle=RIG):
    return [VP.block_exhaustive(N_MAX, 15, rank_formula=rank_formula, oracle=oracle),
            VP.block_anchors(16, rank_formula=rank_formula, oracle=oracle),
            VP.block_open(VP.OPEN_CASES, 17, rank_formula=rank_formula, oracle=oracle)]


def primal_kernel_blocks(formula, oracle=QUA):
    return [VP.block_quadrics(7, 4, 18, kernel_formula=formula, oracle=oracle)]


def mismatches(blocks):
    total = 0
    for block in blocks:
        total += block.bad if hasattr(block, "bad") else block.wrong
    return total


# --------------------------------------------------- deficiency mutants

def terms(m, parts):
    mu, sigma, theta = VG.deficiency_terms(m, parts)
    return mu, sigma, (theta if theta is not None else -10 ** 9)


def stars(m, parts, inner_floor=True, truncated=True, centres=None, keep=None):
    k = len(parts)
    best = None
    for c in (range(k) if centres is None else centres):
        gains = []
        for j in range(k):
            if j == c:
                continue
            z = parts[c] + parts[j] - m
            value = (T(z) if truncated else z * (z + 1) // 2) - parts[j]
            if value > 0 or not inner_floor:
                gains.append(value)
        gains.sort(reverse=True)
        if keep is not None:
            gains = gains[:keep]
        total = sum(gains) - parts[c]
        if best is None or total > best:
            best = total
    return best


def triangles(m, parts, correction=True, truncated=True, top_only=False):
    k = len(parts)
    order = sorted(range(k), key=lambda i: -parts[i])
    best = -10 ** 9
    triples = [tuple(order[:3])] if top_only and k >= 3 else [
        (a, b, c) for a in range(k) for b in range(a + 1, k) for c in range(b + 1, k)]
    for a, b, c in triples:
        x, y, z = parts[a], parts[b], parts[c]
        t = x + y + z - 2 * m
        corr = (T(t) if truncated else t * (t + 1) // 2) if correction else 0
        best = max(best, T(x + y - m) + T(x + z - m) + T(y + z - m) - corr - x - y - z)
    return best


def d_no_maxwell(m, p):
    mu, sigma, theta = terms(m, p)
    return max(0, sigma, theta)


def d_no_star(m, p):
    mu, sigma, theta = terms(m, p)
    return max(0, mu, theta)


def d_no_triangle(m, p):
    mu, sigma, theta = terms(m, p)
    return max(0, mu, sigma)


def d_star_without_inner_floor(m, p):
    mu, sigma, theta = terms(m, p)
    return max(0, mu, stars(m, p, inner_floor=False), theta)


def d_star_untruncated(m, p):
    mu, sigma, theta = terms(m, p)
    return max(0, mu, stars(m, p, truncated=False), theta)


def d_star_largest_centre_only(m, p):
    mu, sigma, theta = terms(m, p)
    centre = max(range(len(p)), key=lambda i: p[i])
    return max(0, mu, stars(m, p, centres=[centre]), theta)


def d_star_two_terms(m, p):
    mu, sigma, theta = terms(m, p)
    return max(0, mu, stars(m, p, keep=2), theta)


def d_star_one_term(m, p):
    mu, sigma, theta = terms(m, p)
    return max(0, mu, stars(m, p, keep=1), theta)


def d_triangle_without_correction(m, p):
    mu, sigma, theta = terms(m, p)
    return max(0, mu, sigma, triangles(m, p, correction=False))


def d_triangle_untruncated_correction(m, p):
    mu, sigma, theta = terms(m, p)
    return max(0, mu, sigma, triangles(m, p, truncated=False))


def d_triangle_top_three_only(m, p):
    mu, sigma, theta = terms(m, p)
    return max(0, mu, sigma, triangles(m, p, top_only=True))


def d_m_plus_one(m, p):
    return VG.deficiency(m + 1, p)


def d_m_minus_one(m, p):
    return VG.deficiency(m - 1, p)


def d_maxwell_with_squares(m, p):
    mu, sigma, theta = terms(m, p)
    return max(0, sum(T(x) for x in p) - T(m), sigma, theta)


def d_one_less(m, p):
    return max(0, VG.deficiency(m, p) - 1)


def d_one_more_when_positive(m, p):
    value = VG.deficiency(m, p)
    return value + 1 if value else 0


def d_sum_of_excesses(m, p):
    mu, sigma, theta = terms(m, p)
    return max(0, mu) + max(0, sigma) + max(0, theta)


def d_no_floor(m, p):
    mu, sigma, theta = terms(m, p)
    return max(mu, sigma, theta)


def d_maxwell_only(m, p):
    mu, sigma, theta = terms(m, p)
    return max(0, mu)


DEFICIENCY_MUTANTS = (
    d_no_maxwell, d_no_star, d_no_triangle, d_star_without_inner_floor, d_star_untruncated,
    d_star_two_terms, d_star_one_term,
    d_triangle_without_correction, d_triangle_untruncated_correction,
    d_m_plus_one, d_m_minus_one, d_maxwell_with_squares,
    d_one_less, d_one_more_when_positive, d_sum_of_excesses, d_no_floor, d_maxwell_only,
)

# Not mutants: by Corollary C these two forms equal the closed formula, so the
# verifier must accept them.  They are run as extra controls.
EQUIVALENT_FORMS = (d_star_largest_centre_only, d_triangle_top_three_only)


# ------------------------------------------------------- kernel mutants

def k_parts(m, dims):
    a = sorted(dims, reverse=True)
    mx = sum(T(x) for x in a) - T(m)
    st = sum(T(a[0] + x - m) for x in a[1:])
    tr = -10 ** 9
    if len(a) >= 3:
        tr = (T(a[0] + a[1] - m) + T(a[0] + a[2] - m) + T(a[1] + a[2] - m)
              - T(a[0] + a[1] + a[2] - 2 * m))
    return a, mx, st, tr


def k_no_maxwell(m, dims):
    a, mx, st, tr = k_parts(m, dims)
    return max(0, st, tr)


def k_no_star(m, dims):
    a, mx, st, tr = k_parts(m, dims)
    return max(0, mx, tr)


def k_no_triangle(m, dims):
    a, mx, st, tr = k_parts(m, dims)
    return max(0, mx, st)


def k_star_second_centre(m, dims):
    a, mx, st, tr = k_parts(m, dims)
    if len(a) >= 2:
        st = sum(T(a[1] + x - m) for i, x in enumerate(a) if i != 1)
    return max(0, mx, st, tr)


def k_star_two_terms(m, dims):
    a, mx, st, tr = k_parts(m, dims)
    st = sum(T(a[0] + x - m) for x in a[1:3])
    return max(0, mx, st, tr)


def k_triangle_without_correction(m, dims):
    a, mx, st, tr = k_parts(m, dims)
    if len(a) >= 3:
        tr = T(a[0] + a[1] - m) + T(a[0] + a[2] - m) + T(a[1] + a[2] - m)
    return max(0, mx, st, tr)


def k_maxwell_off_by_one(m, dims):
    a, mx, st, tr = k_parts(m, dims)
    return max(0, mx + 1, st, tr)


def k_sum(m, dims):
    a, mx, st, tr = k_parts(m, dims)
    return max(0, mx) + max(0, st)


KERNEL_MUTANTS = (
    k_no_maxwell, k_no_star, k_no_triangle, k_star_second_centre, k_star_two_terms,
    k_triangle_without_correction, k_maxwell_off_by_one, k_sum,
)


# --------------------------------------------------------- rank mutants

def r_generic(parts, d, deficiency_formula=None, small=True, big=True, target_shift=0,
              wrong_binomial=False):
    n = sum(parts)
    edges = VP.edge_count(parts)
    if small and n <= d + 1:
        return edges
    m = n - d - 1
    if big and max(parts) > m:
        return edges
    motions = VP.pairs(d) if wrong_binomial else VP.pairs(d + 1)
    gap = (deficiency_formula or (lambda mm, pp: VP.closed_deficiency(pp, mm)))(m, parts)
    return d * n - motions - gap + target_shift


def r_ignore_big_part_rule(parts, d):
    return r_generic(parts, d, big=False)


def r_ignore_small_graph_rule(parts, d):
    n = sum(parts)
    if n <= d + 1:
        return min(VP.edge_count(parts), d * n - VP.pairs(d + 1))
    return VP.closed_rank(parts, d)


def r_wrong_motion_count(parts, d):
    return r_generic(parts, d, wrong_binomial=True)


def r_maxwell_only(parts, d):
    return r_generic(parts, d, deficiency_formula=d_maxwell_only)


def r_no_triangle(parts, d):
    return r_generic(parts, d, deficiency_formula=d_no_triangle)


def r_no_star(parts, d):
    return r_generic(parts, d, deficiency_formula=d_no_star)


def r_star_two_terms(parts, d):
    return r_generic(parts, d, deficiency_formula=d_star_two_terms)


def r_target_off_by_one(parts, d):
    return r_generic(parts, d, target_shift=-1)


def r_edges_capped_by_target(parts, d):
    n = sum(parts)
    return min(VP.edge_count(parts), d * n - VP.pairs(d + 1)) if n > d + 1 else VP.edge_count(parts)


RANK_MUTANTS = (
    r_ignore_big_part_rule, r_ignore_small_graph_rule, r_wrong_motion_count, r_maxwell_only,
    r_no_triangle, r_no_star, r_star_two_terms, r_target_off_by_one, r_edges_capped_by_target,
)


# ------------------------------------------------------- oracle mutants

def o_dep_with_squares(m, parts, rng):
    rows = []
    for n in parts:
        block = [rng.vector(m) for _ in range(n)]
        for u in range(n):
            for v in range(u, n):
                rows.append(VG.pack(VG.sym_product(block[u], block[v], m)))
    return len(rows) - VG.rank_mod_p(rows, T(m))


def o_dep_flat_vectors(m, parts, rng):
    rows = []
    for n in parts:
        block = [rng.vector(m - 1) + [0] for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                rows.append(VG.pack(VG.sym_product(block[u], block[v], m)))
    return len(rows) - VG.rank_mod_p(rows, T(m))


def o_dep_shared_vector(m, parts, rng):
    shared = rng.vector(m)
    rows = []
    for n in parts:
        block = [rng.vector(m) for _ in range(n)]
        block[0] = shared
        for u in range(n):
            for v in range(u + 1, n):
                rows.append(VG.pack(VG.sym_product(block[u], block[v], m)))
    return len(rows) - VG.rank_mod_p(rows, T(m))


def o_dep_rank_too_small(m, parts, rng):
    value = VG.dep_dim(m, parts, rng)
    return value + 1 if sum(C2(n) for n in parts) > 0 else value


def o_kernel_without_squares(m, dims, rng):
    rows = []
    for a in dims:
        basis = [rng.vector(m) for _ in range(a)]
        for u in range(a):
            for v in range(u + 1, a):
                rows.append(VG.pack(VG.sym_product(basis[u], basis[v], m)))
    return sum(T(a) for a in dims) - len(rows) + len(rows) - VG.rank_mod_p(rows, T(m))


def o_kernel_nested_subspaces(m, dims, rng):
    big = [rng.vector(m) for _ in range(max(dims))]
    rows = []
    for a in dims:
        for u in range(a):
            for v in range(u, a):
                rows.append(VG.pack(VG.sym_product(big[u], big[v], m)))
    return len(rows) - VG.rank_mod_p(rows, T(m))


def o_rigidity_collinear(parts, d, source):
    n = sum(parts)
    colour = []
    for index, size in enumerate(parts):
        colour.extend([index] * size)
    direction = [source.residue() for _ in range(d)]
    place = []
    for _ in range(n):
        t = source.residue()
        place.append([t * x % VP.Q for x in direction])
    matrix = []
    for u in range(n):
        for v in range(u + 1, n):
            if colour[u] != colour[v]:
                row = [0] * (d * n)
                for t in range(d):
                    diff = (place[u][t] - place[v][t]) % VP.Q
                    row[d * u + t] = diff
                    row[d * v + t] = (VP.Q - diff) % VP.Q
                matrix.append(row)
    return VP.rank_of(matrix, d * n)


def o_rigidity_complete_graph(parts, d, source):
    return VP.rigidity_rank([1] * sum(parts), d, source)


def o_rigidity_one_dimension_lower(parts, d, source):
    return VP.rigidity_rank(parts, d - 1, source) if d > 1 else 0


def o_rigidity_merged_parts(parts, d, source):
    if len(parts) < 2:
        return VP.rigidity_rank(parts, d, source) + 1
    return VP.rigidity_rank([parts[0] + parts[1]] + list(parts[2:]), d, source)


def o_quadrics_too_few_points(dims, m, source):
    monomials = [(i, j) for i in range(m) for j in range(i, m)]
    conditions = []
    for a in dims:
        basis = [[source.residue() for _ in range(m)] for _ in range(a)]
        for _ in range(a):
            weights = [source.residue() for _ in range(a)]
            point = [sum(w * b[t] for w, b in zip(weights, basis)) % VP.Q for t in range(m)]
            conditions.append([point[i] * point[j] % VP.Q for (i, j) in monomials])
    return len(monomials) - VP.rank_of(conditions, len(monomials))


# ------------------------------------------------------------------ main

def main():
    results = []

    def run(kind, name, thunk):
        try:
            bad = mismatches(thunk())
            how = "mismatches %6d" % bad
        except (VG.CheckFailure, VP.Failure) as exc:
            bad = 1
            how = "guard: %s" % exc
        results.append((kind, name, bad))
        print("%-8s %-40s %s  %s" % (kind, name, how, "killed" if bad else "SURVIVED"))

    controls = (mismatches(gale_deficiency_blocks(VG.deficiency))
                + mismatches(gale_kernel_blocks(VG.kernel_formula))
                + mismatches(primal_blocks(VP.closed_rank))
                + mismatches(primal_kernel_blocks(VP.closed_kernel)))
    print("controls (no mutation): mismatches %d" % controls)
    for form in EQUIVALENT_FORMS:
        extra = mismatches(gale_deficiency_blocks(form))
        controls += extra
        print("control  %-40s mismatches %6d  (equivalent form, must be 0)" % (form.__name__, extra))
    for mutant in DEFICIENCY_MUTANTS:
        run("formula", mutant.__name__, lambda f=mutant: gale_deficiency_blocks(f))
    for mutant in KERNEL_MUTANTS:
        run("formula", mutant.__name__, lambda f=mutant: gale_kernel_blocks(f))
        run("formula", mutant.__name__ + "/points",
            lambda f=mutant: primal_kernel_blocks(lambda dims, m: f(m, dims)))
    for mutant in RANK_MUTANTS:
        run("formula", mutant.__name__, lambda f=mutant: primal_blocks(f))
    for mutant in (o_dep_with_squares, o_dep_flat_vectors, o_dep_shared_vector,
                   o_dep_rank_too_small):
        run("oracle", mutant.__name__,
            lambda f=mutant: [VG.check_theorem_d(6, 2, 21, oracle=f),
                              VG.check_anchors(22, oracle=f)])
    for mutant in (o_kernel_without_squares, o_kernel_nested_subspaces):
        run("oracle", mutant.__name__,
            lambda f=mutant: list(VG.check_theorem_q(5, 23, oracle=f)))
    for mutant in (o_rigidity_collinear, o_rigidity_complete_graph,
                   o_rigidity_one_dimension_lower, o_rigidity_merged_parts):
        run("oracle", mutant.__name__, lambda f=mutant: [VP.block_exhaustive(8, 24, oracle=f)])
    run("oracle", "o_quadrics_too_few_points",
        lambda: [VP.block_quadrics(4, 3, 25, oracle=o_quadrics_too_few_points)])
    killed = sum(1 for _, _, bad in results if bad)
    print("mutants: %d killed: %d survived: %d" % (len(results), killed, len(results) - killed))
    ok = controls == 0 and killed == len(results)
    print("MUTATION: %s" % ("PASS (100% kill)" if ok else "FAIL"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
