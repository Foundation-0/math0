"""Independent R4 check for Mechanism A and post-order tree peaks.

Stdlib only. Failures raise SystemExit. Output is a fixed record.
"""

import itertools
import sys


def check(cond, msg):
    if not cond:
        sys.stderr.write("FAIL " + msg + "\n")
        raise SystemExit(1)


def support_product(radius, force_r):
    inside = 1 if radius < force_r else 0
    outside = 0 if radius <= force_r else 1
    return inside * outside


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def mul_vec(rows, v):
    return [dot(row, v) for row in rows]


def quad(rows, v):
    return dot(v, mul_vec(rows, v))


def add_mat(a, b):
    return [[x + y for x, y in zip(ra, rb)] for ra, rb in zip(a, b)]


def seq_peak(base, jobs):
    acc = base
    best = base
    for pk, rt in jobs:
        best = max(best, acc + pk)
        acc += rt
    best = max(best, acc)
    return best


def score_ge(a, b):
    apk, art = a
    bpk, brt = b
    return bpk + art <= apk + brt


def count_lt(head, tail):
    total = 0
    for job in tail:
        if not score_ge(head, job):
            total += 1
    return total


def inv_count(jobs):
    total = 0
    for i, job in enumerate(jobs):
        total += count_lt(job, jobs[i + 1 :])
    return total


def bubble(jobs):
    if len(jobs) < 2:
        return list(jobs)
    a, b = jobs[0], jobs[1]
    rest = jobs[2:]
    if score_ge(a, b):
        return [a] + bubble([b] + rest)
    return [b] + bubble([a] + rest)


def order_children(jobs):
    out = list(jobs)
    fuel = inv_count(out)
    for _ in range(fuel):
        out = bubble(out)
    return out


def multiset(jobs):
    return sorted(jobs)


def peak_tree(tree):
    kind = tree[0]
    if kind == "leaf":
        return tree[1]
    jobs = [(peak_tree(child), child[2]) for child in tree[3]]
    return seq_peak(tree[1], jobs)


def sum_w(tree):
    if tree[0] == "leaf":
        return tree[1]
    return tree[1] + sum(sum_w(child) for child in tree[3])


def max_path(tree):
    if tree[0] == "leaf":
        return tree[1]
    kids = tree[3]
    extra = 0
    for child in kids:
        extra = max(extra, max_path(child))
    return tree[1] + extra


def path_spec(anc, tree):
    if tree[0] == "leaf":
        return anc + tree[1]
    return path_spec_list(anc + tree[1], tree[3])


def path_spec_list(anc, kids):
    if not kids:
        return anc
    return max(path_spec(anc, kids[0]), path_spec_list(anc, kids[1:]))


def ports_zero(tree):
    if tree[2] != 0:
        return False
    if tree[0] == "leaf":
        return True
    return all(ports_zero(child) for child in tree[3])


def bal(depth):
    if depth == 0:
        return ("leaf", 1, 0, [])
    child = bal(depth - 1)
    return ("node", 1, 0, [child, child])


def chain543():
    return ("node", 5, 0, [("node", 4, 0, [("leaf", 3, 0, [])])])


def skew_mat():
    rows = [[0, 0, 0, 0, 0] for _ in range(5)]
    rows[1][2] = 4
    rows[2][1] = -4
    rows[3][4] = 7
    rows[4][3] = -7
    return rows


def sym_mat():
    return [[2 if i == j else 0 for j in range(5)] for i in range(5)]


def boost_mat():
    rows = [[0, 0, 0, 0, 0] for _ in range(5)]
    rows[2][2] = 1
    return rows


def b_force():
    return [4, 0, 0, 0, 0]


def nonskew_detected():
    rows = [[0, 1], [1, 0]]
    return quad(rows, [1, 1]) != 0


def bad_order_detected():
    heavy = (10, 1)
    light = (6, 5)
    return seq_peak(2, [light, heavy]) > seq_peak(2, [heavy, light])


def check_sort_family(base, jobs):
    ordered = order_children(jobs)
    check(inv_count(ordered) == 0, "sorted inversion " + str(jobs))
    check(multiset(ordered) == multiset(jobs), "sorted multiset " + str(jobs))
    best = seq_peak(base, ordered)
    check(best <= seq_peak(base, jobs), "sort does not raise " + str(jobs))
    for perm in itertools.permutations(jobs):
        check(best <= seq_peak(base, perm), "opt vs perm " + str(perm))


def main():
    checks = 0
    force_r = 165
    side = 40960
    for radius in (0, 1, 164, 165, 166, 21120, 40960, 42240):
        check(support_product(radius, force_r) == 0, "support " + str(radius))
        checks += 1
    check(force_r * (2 ** 7) == 21120, "band seventh")
    check(force_r * (2 ** 8) == 42240, "band eighth")
    check(force_r * (2 ** 7) <= side < force_r * (2 ** 8), "seven bands")
    check(side * 33 == 21120 * 64, "outer ratio")
    check(side * 33 == force_r * 8192, "side quotient")
    for k in range(8):
        check(force_r * (2 ** k) <= side, "band inside " + str(k))
        checks += 1
    checks += 5

    skew = skew_mat()
    sym = sym_mat()
    boost = boost_mat()
    force = b_force()
    samples = (
        [0, 0, 0, 0, 0],
        [4, -3, 8, 1, -2],
        [1, 1, 1, 1, 1],
        [-5, 2, 9, 0, 4],
        [3, 0, 1, 0, 7],
    )
    for vec in samples:
        mv = mul_vec(skew, vec)
        check(dot(force, mv) == 0, "cross")
        check(quad(skew, vec) == 0, "skew quad")
        check(quad(add_mat(sym, skew), vec) == quad(sym, vec), "gap preserved")
        check(dot(force, mul_vec(boost, vec)) == 0, "boost cross")
        boosted = add_mat(sym, boost)
        check(quad(add_mat(boosted, skew), vec) == quad(boosted, vec), "boosted skew")
        checks += 5
    e2 = [0, 0, 1, 0, 0]
    check(quad(sym, e2) == 2, "sym e2")
    check(quad(boost, e2) == 1, "boost e2")
    check(quad(add_mat(sym, boost), e2) == 3, "boosted e2")
    check(quad(sym, e2) < quad(add_mat(sym, boost), e2), "strict boost")
    checks += 4

    s = 10
    check((5 - 2) * s + 2 * s == 5 * s, "young split")
    check((5 - 2) * s < 5 * s, "young strict")
    check((5 - 2) * s == 3 * s, "three tenths")
    checks += 3

    heavy = (10, 1)
    light = (6, 5)
    check(seq_peak(2, [heavy, light]) == 12, "exchange good")
    check(seq_peak(2, [light, heavy]) == 17, "exchange bad")
    check(inv_count([heavy, light]) == 0, "heavy inv")
    check(inv_count([light, heavy]) == 1, "light inv")
    checks += 4

    job_h = (10, 1)
    job_m = (7, 3)
    job_l = (4, 4)
    expected = {
        (job_h, job_m, job_l): 10,
        (job_h, job_l, job_m): 12,
        (job_m, job_h, job_l): 13,
        (job_m, job_l, job_h): 17,
        (job_l, job_h, job_m): 14,
        (job_l, job_m, job_h): 17,
    }
    for perm, value in expected.items():
        check(seq_peak(0, perm) == value, "three job " + str(value))
        checks += 1
    check(seq_peak(0, order_children([job_l, job_m, job_h])) == 10, "three sorted")
    checks += 1

    families = (
        (0, [(10, 1), (7, 3), (4, 4)]),
        (2, [(10, 1), (6, 5)]),
        (0, [(5, 0), (4, 0), (3, 0)]),
        (1, [(3, 1), (3, 1), (8, 2), (1, 0)]),
        (4, [(2, 2), (9, 0), (4, 3)]),
        (0, []),
        (6, [(1, 1)]),
    )
    for base, jobs in families:
        check_sort_family(base, jobs)
        checks += 1

    chain = chain543()
    check(peak_tree(chain) == 12, "chain peak")
    check(sum_w(chain) == 12, "chain sum")
    check(max_path(chain) == 12, "chain path")
    check(path_spec(0, chain) == 12, "chain ancestor")
    check(5 + 4 < peak_tree(chain), "two front")
    check(peak_tree(chain) == sum_w(chain), "path saturated")
    checks += 6

    for depth in range(9):
        tree = bal(depth)
        check(ports_zero(tree), "bal ports")
        check(peak_tree(tree) == depth + 1, "bal peak")
        check(sum_w(tree) == 2 ** (depth + 1) - 1, "bal sum")
        check(max_path(tree) == depth + 1, "bal path")
        check(path_spec(0, tree) == peak_tree(tree), "bal ancestor")
        check(peak_tree(tree) <= sum_w(tree), "dominance")
        check(2 ** depth <= sum_w(tree), "exponential")
        gap = sum_w(tree) - peak_tree(tree)
        check(gap == 2 ** (depth + 1) - depth - 2, "gap")
        if depth >= 1:
            check(peak_tree(tree) < sum_w(tree), "strict")
            checks += 1
        checks += 8

    fork = ("node", 2, 0, [("leaf", 5, 0, []), ("leaf", 1, 0, [])])
    check(ports_zero(fork), "fork ports")
    check(peak_tree(fork) == max_path(fork) == path_spec(0, fork) == 7, "fork path")
    check(sum_w(fork) == 8, "fork sum")
    check(peak_tree(fork) < sum_w(fork), "fork compresses")
    checks += 4

    kept = ("node", 2, 0, [("leaf", 10, 1, []), ("leaf", 6, 5, [])])
    check(peak_tree(kept) == 12, "kept ports peak")
    check(sum_w(kept) == 18, "kept sum")
    check(peak_tree(kept) < sum_w(kept), "kept dominates")
    checks += 3

    check(nonskew_detected(), "negative nonskew")
    check(bad_order_detected(), "negative order")
    checks += 2

    sys.stdout.write(
        "MECHA_TREE_STACK_R4\n"
        "support_product_zero=1\n"
        "band_seventh=21120\n"
        "band_eighth=42240\n"
        "outer_ratio=1351680\n"
        "young_gap=3/10\n"
        "cross_term=0\n"
        "skew_quad=0\n"
        "boost_gap=2<3\n"
        "exchange=12<17\n"
        "three_job_min=10\n"
        "chain_peak=12\n"
        "chain_sum=12\n"
        "two_front=9<12\n"
        "bal_peak=d+1\n"
        "bal_sum=2^(d+1)-1\n"
        "bal_strict=d>=1\n"
        "sort_dominates=1\n"
        "neg_nonskew=1\n"
        "neg_bad_order=1\n"
        "checks=" + str(checks) + "\n"
        "STATUS=PASS\n"
    )


if __name__ == "__main__":
    main()
