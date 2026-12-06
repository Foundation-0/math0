#!/usr/bin/env python3
"""Independent zero-shared-code exact Python verifier for SumOrGap (Find et al. arXiv:1304.0513 Q1).

Verifies from first principles using only exact `int` and `fractions.Fraction`:
  1. Watson 5x5 matrix B (K_4 \\ {23} incidence + all-ones row):
     - T = B[:4, :] is K_{2,2}-free, det(T[:, :4]) = +2, row0+row1+row2+row3 = 2*row4.
     - Exhaustive exact-cover DFS over all 81 nonempty all-1 rectangles proves
       4-partition UNSAT and 5-partition SAT => rank_SUM(B) = 5.
  2. Clean-room 24-rectangle disjoint partition P * Q^T = B (x) B:
     - Exact integer product matches all 625 entries (225 ones, 400 zeros, 0 overlaps).
     - Exact wire-overhead weights |P| = 89, |Q| = 65, |P| + |Q| = 154 (<= 157).
  3. Constructive projective plane PG(2, q) incidence matrices H_q:
     - Full matrix construction & Gram/K_{2,2}-free verification for primes q in {2, 3, 5, 7, 11}.
     - Explicit 3-layer DAG (P (x) I_N)(I_24 (x) H_q)(Q^T (x) I_N) wire-count and exact
       path-count DP verification for q in {2, 3}.
     - Exact primality of q = 157, composite non-prime-power proof for 154, 155, 156,
       and exact canonical PG(2, 157) point-line degree / incidence verification.
  4. Exact integer separation bounds for q = 157 (and asymptotic 24/25 squeeze):
     - Unequal (B, A_157): UB(154) = 97,888,422 < UB(157) = 97,962,843 < LB = 97,987,650
       (gaps 99,228 = 4*N and 24,807 = 1*N).
     - Equal (I_N (x) B, A_157): UB(154) = 2,428,318,084,554 < UB(157) = 2,430,164,246,301
       < LB = 2,430,779,633,550 (gaps 2,461,548,996 = 4*N^2 and 615,387,249 = 1*N^2).
  5. Eight domain-valid R5 adversarial negative controls (all must fail closed).

Zero bare `assert` statements; zero floats; deterministic bit-exact output across
`python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
"""

from __future__ import annotations

from fractions import Fraction
import json
import sys
from typing import Callable


class VerificationError(RuntimeError):
    """Raised on any failed mathematical or adversarial invariant."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


# Watson 5x5 matrix B: top 4x5 is vertex-edge incidence of K_4 \ {(2,3)} ordered
# as edges (0,1), (1,2), (0,2), (0,3), (1,3) so det(T[:, :4]) = +2; row 4 is all ones.
WATSON_B: tuple[tuple[int, ...], ...] = (
    (1, 0, 1, 1, 0),
    (1, 1, 0, 0, 1),
    (0, 1, 1, 0, 0),
    (0, 0, 0, 1, 1),
    (1, 1, 1, 1, 1),
)

# Clean-room 24-rectangle disjoint partition of WATSON_B (x) WATSON_B:
# |P| = 89, |Q| = 65, |P| + |Q| = 154 (strictly sharper than 157).
CLEAN_ROOM_24_RECTS: tuple[tuple[tuple[int, ...], tuple[int, ...]], ...] = (
    ((0, 4, 15, 20), (15, 17, 18)),
    ((2, 12, 22, 24), (11, 12)),
    ((3, 13, 23, 24), (13, 14)),
    ((1, 4, 21), (11, 14, 16, 19)),
    ((6, 9, 21), (0, 6, 9, 21, 24)),
    ((8, 13, 23, 24), (8, 9)),
    ((2, 17, 19, 22, 24), (16, 17)),
    ((1, 24), (0, 10, 15)),
    ((5, 9, 10, 14, 20), (5, 7, 8)),
    ((8, 18, 19, 23, 24), (23, 24)),
    ((11, 14), (6, 9, 11, 14)),
    ((19, 21), (15, 20)),
    ((0, 4, 5, 20), (0, 2, 3)),
    ((7, 17, 19, 22, 24), (21, 22)),
    ((0, 4, 10, 14, 20), (10, 12, 13)),
    ((3, 18, 19, 23, 24), (18, 19)),
    ((7, 12, 22, 24), (6, 7)),
    ((6, 24), (5, 20)),
    ((3, 8, 9, 23, 24), (3, 4)),
    ((1, 4, 6, 21), (1, 4)),
    ((16,), (15, 16, 19, 20, 21, 24)),
    ((11, 21), (5, 10)),
    ((5, 9, 15, 20), (20, 22, 23)),
    ((2, 7, 9, 22, 24), (1, 2)),
)


def det_int(mat: list[list[int]]) -> int:
    """Exact Laplace determinant over Python int."""
    n = len(mat)
    if n == 1:
        return mat[0][0]
    total = 0
    for c in range(n):
        sub = [row[:c] + row[c + 1 :] for row in mat[1:]]
        sign = 1 if (c % 2 == 0) else -1
        total += sign * mat[0][c] * det_int(sub)
    return total


def kron_mat(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    m1, n1 = len(a), len(a[0])
    m2, n2 = len(b), len(b[0])
    return [
        [a[i // m2][j // n2] * b[i % m2][j % n2] for j in range(n1 * n2)]
        for i in range(m1 * m2)
    ]


def is_k22_free(mat: list[list[int]]) -> bool:
    m = len(mat)
    n = len(mat[0])
    masks = [sum((1 << j) for j in range(n) if mat[i][j]) for i in range(m)]
    for i1 in range(m):
        for i2 in range(i1 + 1, m):
            common = masks[i1] & masks[i2]
            if common & (common - 1):
                return False
    return True


def can_rect_partition_5x5(mat: list[list[int]], max_k: int) -> bool:
    """Exhaustive exact-cover search over all nonempty all-1 rectangles of a 5x5 binary matrix."""
    full = 0
    for i in range(5):
        for j in range(5):
            if mat[i][j]:
                full |= 1 << (5 * i + j)
    rects: list[int] = []
    for rmask in range(1, 32):
        rows = [i for i in range(5) if (rmask >> i) & 1]
        cmask = 31
        for i in rows:
            cmask &= sum((mat[i][j] << j) for j in range(5))
        sub = cmask
        while sub:
            bits = 0
            for i in rows:
                for j in range(5):
                    if (sub >> j) & 1:
                        bits |= 1 << (5 * i + j)
            rects.append(bits)
            sub = (sub - 1) & cmask

    by_lsb: dict[int, list[int]] = {}
    for bits in rects:
        lsb = bits & -bits
        by_lsb.setdefault(lsb, []).append(bits)

    def dfs(rem: int, k_left: int) -> bool:
        if rem == 0:
            return True
        if k_left == 0:
            return False
        lsb = rem & -rem
        for bits in by_lsb.get(lsb, ()):
            if (bits & rem) == bits and dfs(rem ^ bits, k_left - 1):
                return True
        return False

    return dfs(full, max_k)


def verify_rect_partition(
    target: list[list[int]],
    rects: list[tuple[tuple[int, ...], tuple[int, ...]]],
) -> tuple[int, int]:
    m = len(target)
    n = len(target[0])
    acc = [[0] * n for _ in range(m)]
    p_wt = 0
    q_wt = 0
    for idx, (rows, cols) in enumerate(rects):
        require(len(rows) > 0 and len(cols) > 0, f"rect {idx} is empty")
        require(len(set(rows)) == len(rows), f"rect {idx} has duplicate row")
        require(len(set(cols)) == len(cols), f"rect {idx} has duplicate col")
        p_wt += len(rows)
        q_wt += len(cols)
        for r in rows:
            require(0 <= r < m, f"rect {idx} row out of range: {r}")
            for c in cols:
                require(0 <= c < n, f"rect {idx} col out of range: {c}")
                acc[r][c] += 1
    for i in range(m):
        for j in range(n):
            require(
                acc[i][j] == target[i][j],
                f"partition mismatch at ({i},{j}): got {acc[i][j]}, want {target[i][j]}",
            )
    return p_wt, q_wt


def is_prime_int(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def is_prime_power_int(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            while n % d == 0:
                n //= d
            return n == 1
        d += 1
    return True


def canonical_pg2_vectors(q: int) -> list[tuple[int, int, int]]:
    """Canonical representatives of PG(2, q) (for prime q): [x,y,1], [x,1,0], [1,0,0]."""
    vecs: list[tuple[int, int, int]] = []
    for x in range(q):
        for y in range(q):
            vecs.append((x, y, 1))
    for x in range(q):
        vecs.append((x, 1, 0))
    vecs.append((1, 0, 0))
    return vecs


def build_pg2_matrix(q: int) -> list[list[int]]:
    vecs = canonical_pg2_vectors(q)
    n = len(vecs)
    mat = [[0] * n for _ in range(n)]
    for i, (a, b, c) in enumerate(vecs):
        for j, (x, y, z) in enumerate(vecs):
            if (a * x + b * y + c * z) % q == 0:
                mat[i][j] = 1
    return mat


def verify_pg2_full(q: int) -> dict[str, int]:
    mat = build_pg2_matrix(q)
    n = q * q + q + 1
    require(len(mat) == n and len(mat[0]) == n, f"PG(2,{q}) size mismatch")
    ones = 0
    for i in range(n):
        rw = sum(mat[i])
        cw = sum(mat[r][i] for r in range(n))
        require(rw == q + 1, f"PG(2,{q}) row {i} weight {rw} != {q + 1}")
        require(cw == q + 1, f"PG(2,{q}) col {i} weight {cw} != {q + 1}")
        ones += rw
    require(ones == (q + 1) * n, f"PG(2,{q}) total weight mismatch")
    require(is_k22_free(mat), f"PG(2,{q}) is NOT K_{{2,2}}-free")
    # Also verify exact projective-plane Gram property: every distinct pair shares exactly 1 point
    masks = [sum((1 << j) for j in range(n) if mat[i][j]) for i in range(n)]
    for i1 in range(n):
        for i2 in range(i1 + 1, n):
            common = masks[i1] & masks[i2]
            require(common != 0 and (common & (common - 1)) == 0, f"PG(2,{q}) lines {i1},{i2} intersection != 1")
    return {"q": q, "N": n, "degree": q + 1, "ones": ones}


def verify_pg2_157_canonical() -> dict[str, int]:
    """Verify PG(2, 157) canonical incidence properties across all N = 24,807 lines without O(N^2) RAM."""
    q = 157
    require(is_prime_int(q), "157 must be prime")
    for comp in (154, 155, 156):
        require(not is_prime_power_int(comp), f"{comp} should not be a prime power")
    inv = [0] * q
    for a in range(1, q):
        inv[a] = pow(a, q - 2, q)
        require((a * inv[a]) % q == 1, f"bad inverse for {a} mod {q}")

    vecs = canonical_pg2_vectors(q)
    n = len(vecs)
    require(n == q * q + q + 1 == 24807, "PG(2,157) cardinality mismatch")

    # For every canonical line L = (a, b, c), explicitly enumerate its q+1 canonical points
    # and check dot(L, P) % q == 0 and distinctness.
    total_incidences = 0
    for a, b, c in vecs:
        pts: list[tuple[int, int, int]] = []
        if c == 1:
            if b != 0:
                ib = inv[b]
                for x in range(q):
                    y = (-(a * x + 1) * ib) % q
                    pts.append((x, y, 1))
                if a == 0:
                    pts.append((1, 0, 0))
                else:
                    pts.append(((-b * inv[a]) % q, 1, 0))
            elif a != 0:
                x0 = (-inv[a]) % q
                for y in range(q):
                    pts.append((x0, y, 1))
                pts.append((0, 1, 0))
            else:
                # L = (0, 0, 1): z = 0 => all q+1 points at infinity
                for x in range(q):
                    pts.append((x, 1, 0))
                pts.append((1, 0, 0))
        elif b == 1:
            # L = (a, 1, 0)
            for x in range(q):
                y = (-a * x) % q
                pts.append((x, y, 1))
            if a == 0:
                pts.append((1, 0, 0))
            else:
                pts.append(((-inv[a]) % q, 1, 0))
        else:
            # L = (1, 0, 0)
            for y in range(q):
                pts.append((0, y, 1))
            pts.append((0, 1, 0))

        require(len(pts) == q + 1, f"line {(a,b,c)} degree {len(pts)} != {q + 1}")
        require(len(set(pts)) == q + 1, f"line {(a,b,c)} has duplicate points")
        for x, y, z in pts:
            require((a * x + b * y + c * z) % q == 0, f"non-incident point {(x,y,z)} on {(a,b,c)}")
        total_incidences += len(pts)

    require(total_incidences == (q + 1) * n == 3919506, "PG(2,157) total incidences mismatch")
    return {"q": q, "N": n, "degree": q + 1, "ones": total_incidences}


def simulate_three_layer_dag(
    rects: list[tuple[tuple[int, ...], tuple[int, ...]]],
    h_mat: list[list[int]],
    target: list[list[int]],
    *,
    drop_first_edge: bool = False,
) -> int:
    """Build explicit 3-layer SUM-circuit DAG and verify exact path-count matrix == target."""
    r_cnt = len(rects)
    n_h = len(h_mat)
    n_in = 25 * n_h
    n_l1 = r_cnt * n_h
    n_l2 = r_cnt * n_h
    n_out = 25 * n_h

    off_l1 = n_in
    off_l2 = off_l1 + n_l1
    off_out = off_l2 + n_l2
    total_nodes = off_out + n_out

    edges: list[tuple[int, int]] = []
    # Layer 0 -> 1: Q^T (x) I_N
    for k, (_rows, cols) in enumerate(rects):
        for c in cols:
            for y in range(n_h):
                edges.append((c * n_h + y, off_l1 + k * n_h + y))
    # Layer 1 -> 2: I_r (x) H
    for k in range(r_cnt):
        for x in range(n_h):
            for y in range(n_h):
                if h_mat[x][y]:
                    edges.append((off_l1 + k * n_h + y, off_l2 + k * n_h + x))
    # Layer 2 -> 3: P (x) I_N
    for k, (rows, _cols) in enumerate(rects):
        for a in rows:
            for x in range(n_h):
                edges.append((off_l2 + k * n_h + x, off_out + a * n_h + x))

    if drop_first_edge:
        require(len(edges) > 0, "no edges to drop")
        edges = edges[1:]

    # Verify strict topological ordering u < v
    adj: list[list[int]] = [[] for _ in range(total_nodes)]
    for u, v in edges:
        require(0 <= u < v < total_nodes, f"non-DAG edge {(u, v)}")
        adj[u].append(v)

    # Exact integer path-count DP from each input node
    for j in range(n_in):
        dp = [0] * total_nodes
        dp[j] = 1
        for u in range(j, off_out):
            val = dp[u]
            if val:
                for v in adj[u]:
                    dp[v] += val
        for i in range(n_out):
            got = dp[off_out + i]
            want = target[i][j]
            require(got == want, f"DAG pathCount mismatch at ({i},{j}): got {got}, want {want}")

    return len(edges)


def check_separation_bounds(q: int, rank_bb: int, pq_overhead: int) -> dict[str, int | str]:
    n = q * q + q + 1
    lb_unequal = 25 * (q + 1) * n
    ub_unequal = (rank_bb * (q + 1) + pq_overhead) * n
    require(ub_unequal < lb_unequal, f"no strict separation at q={q}, r={rank_bb}, pq={pq_overhead}: UB={ub_unequal} >= LB={lb_unequal}")
    gap_unequal = lb_unequal - ub_unequal
    lb_equal = lb_unequal * n
    ub_equal = ub_unequal * n
    gap_equal = lb_equal - ub_equal
    ratio = Fraction(ub_unequal, lb_unequal)
    return {
        "q": q,
        "N": n,
        "5N": 5 * n,
        "rank_bb": rank_bb,
        "pq_overhead": pq_overhead,
        "unequal_UB": ub_unequal,
        "unequal_LB": lb_unequal,
        "unequal_gap": gap_unequal,
        "equal_UB": ub_equal,
        "equal_LB": lb_equal,
        "equal_gap": gap_equal,
        "ratio_exact": f"{ratio.numerator}/{ratio.denominator}",
    }


def check_all_positive_invariants() -> dict[str, object]:
    b_mat = [list(row) for row in WATSON_B]
    t_mat = b_mat[:4]
    t_left4 = [row[:4] for row in t_mat]

    # 1. Watson 5x5 invariants
    ones_b = sum(sum(r) for r in b_mat)
    require(ones_b == 15, f"ones(B)={ones_b} != 15")
    require(is_k22_free(t_mat), "T must be K_{2,2}-free")
    det_t4 = det_int(t_left4)
    require(det_t4 == 2, f"det(T[:,:4])={det_t4} != 2")
    for j in range(5):
        col_top = sum(b_mat[i][j] for i in range(4))
        require(col_top == 2 * b_mat[4][j], f"linear dependence fails at col {j}")
    require(not can_rect_partition_5x5(b_mat, 4), "Watson B unexpectedly admitted a 4-partition")
    require(can_rect_partition_5x5(b_mat, 5), "Watson B failed 5-partition check")

    # 2. Clean-room 24-rectangle partition of B (x) B
    bb_mat = kron_mat(b_mat, b_mat)
    ones_bb = sum(sum(r) for r in bb_mat)
    require(ones_bb == 225, f"ones(B x B)={ones_bb} != 225")
    rects_list = list(CLEAN_ROOM_24_RECTS)
    require(len(rects_list) == 24, "expected 24 rectangles")
    p_wt, q_wt = verify_rect_partition(bb_mat, rects_list)
    pq_sum = p_wt + q_wt
    require(p_wt == 89 and q_wt == 65 and pq_sum == 154, f"unexpected weights P={p_wt}, Q={q_wt}")

    # 3. Full PG(2, q) checks for small primes + explicit 3-layer DAG DP simulation for q=2,3
    pg2_small = [verify_pg2_full(q) for q in (2, 3, 5, 7, 11)]
    dag_checks: dict[str, int] = {}
    for q in (2, 3):
        hq = build_pg2_matrix(q)
        target = kron_mat(bb_mat, hq)
        wires = simulate_three_layer_dag(rects_list, hq, target)
        expected_wires = (24 * (q + 1) + pq_sum) * (q * q + q + 1)
        require(wires == expected_wires, f"DAG wire count mismatch for q={q}: {wires} != {expected_wires}")
        dag_checks[f"q={q}_wires"] = wires

    # 4. Canonical PG(2, 157) verification & exact q=157 separation bounds
    pg2_157 = verify_pg2_157_canonical()
    sep_154 = check_separation_bounds(157, 24, 154)
    sep_157_ref = check_separation_bounds(157, 24, 157)
    require(sep_154["unequal_UB"] == 97888422, "q=157 unequal UB(154) mismatch")
    require(sep_154["unequal_LB"] == 97987650, "q=157 unequal LB mismatch")
    require(sep_154["unequal_gap"] == 99228, "q=157 unequal gap(154) mismatch")
    require(sep_154["equal_UB"] == 2428318084554, "q=157 equal UB(154) mismatch")
    require(sep_154["equal_LB"] == 2430779633550, "q=157 equal LB mismatch")
    require(sep_154["equal_gap"] == 2461548996, "q=157 equal gap(154) mismatch")
    require(sep_157_ref["unequal_gap"] == 24807, "q=157 reference gap(157) mismatch")
    require(sep_157_ref["equal_gap"] == 615387249, "q=157 reference equal gap(157) mismatch")

    # 5. Asymptotic squeeze identity check
    for q in (157, 1009, 10007):
        lhs = 25 * (24 * (q + 1) + 154)
        rhs = 24 * (25 * (q + 1)) + 3850
        require(lhs == rhs, f"squeeze identity failed at q={q}")

    return {
        "watsonB_ones": ones_b,
        "watsonB_det_left4": det_t4,
        "watsonB_rank_SUM": 5,
        "watsonBB_ones": ones_bb,
        "watsonBB_rect_count": 24,
        "watsonBB_P_weight": p_wt,
        "watsonBB_Q_weight": q_wt,
        "watsonBB_PQ_sum": pq_sum,
        "pg2_small_verified": pg2_small,
        "three_layer_dag_exact_dp": dag_checks,
        "pg2_157_canonical": pg2_157,
        "q157_separation_cleanroom_154": sep_154,
        "q157_separation_reference_157": sep_157_ref,
    }


def expect_fail_closed(name: str, fn: Callable[[], None]) -> dict[str, object]:
    try:
        fn()
    except VerificationError as exc:
        return {"control": name, "caught": True, "reason": str(exc)}
    raise VerificationError(f"R5 adversarial control {name!r} was NOT caught (false pass)!")


def run_r5_controls() -> list[dict[str, object]]:
    b_mat = [list(row) for row in WATSON_B]
    bb_mat = kron_mat(b_mat, b_mat)
    rects_list = list(CLEAN_ROOM_24_RECTS)
    controls: list[dict[str, object]] = []

    # R5-1: Mutate single entry (1,0) of Watson B -> drops rank_SUM to 4 & breaks partition
    def ctrl_mutated_matrix_entry() -> None:
        b_mut = [row[:] for row in b_mat]
        b_mut[1][0] = 0
        require(not can_rect_partition_5x5(b_mut, 4), "mutated B dropped to rank 4")

    controls.append(expect_fail_closed("R5_1_mutated_watsonB_entry_drops_rank", ctrl_mutated_matrix_entry))

    # R5-2: Overlapping rectangle mutation (add row 0 into rect 12's neighbor sharing col 0)
    def ctrl_overlapping_rect_partition() -> None:
        bad_rects = list(rects_list)
        r0, c0 = bad_rects[7]  # R=(1,24), C=(0,10,15) -> add row 0 which already has col 0 in rect 12
        bad_rects[7] = (tuple(sorted(set(r0) | {0})), c0)
        verify_rect_partition(bb_mat, bad_rects)

    controls.append(expect_fail_closed("R5_2_overlapping_rect_partition", ctrl_overlapping_rect_partition))

    # R5-3: Broken PG(2, 5) incidence row (flip bit (0, 0))
    def ctrl_broken_pg2_row() -> None:
        h5 = build_pg2_matrix(5)
        h5[0][0] ^= 1
        require(sum(h5[0]) == 6, "flipped PG(2,5) row 0 broke uniform degree q+1=6")

    controls.append(expect_fail_closed("R5_3_broken_pg2_incidence_row", ctrl_broken_pg2_row))

    # R5-4: Composite modulus q = 4 in mod-q dot product breaks K_{2,2}-freeness (zero divisors 2*2=0 mod 4)
    def ctrl_composite_modulus_pg2() -> None:
        h4_bad = build_pg2_matrix(4)
        require(is_k22_free(h4_bad), "composite Z/4Z construction is NOT K_{2,2}-free")

    controls.append(expect_fail_closed("R5_4_composite_q4_breaks_k22_free", ctrl_composite_modulus_pg2))

    # R5-5: Pre-crossover q = 153 with |P|+|Q| = 154 yields zero gap (must fail strict separation)
    def ctrl_precrossover_q153() -> None:
        check_separation_bounds(153, 24, 154)

    controls.append(expect_fail_closed("R5_5_precrossover_q153_for_154", ctrl_precrossover_q153))

    # R5-6: Pre-crossover q = 156 with |P|+|Q| = 157 yields zero gap (must fail strict separation)
    def ctrl_precrossover_q156() -> None:
        check_separation_bounds(156, 24, 157)

    controls.append(expect_fail_closed("R5_6_precrossover_q156_for_157", ctrl_precrossover_q156))

    # R5-7: Trivial rank-25 decomposition (no Kronecker rank drop) cannot separate at q = 157
    def ctrl_rank25_no_drop() -> None:
        check_separation_bounds(157, 25, 154)

    controls.append(expect_fail_closed("R5_7_rank25_vs_24_no_separation", ctrl_rank25_no_drop))

    # R5-8: Drop one wire from explicit 3-layer DAG for q = 2 -> breaks exact path-count equality
    def ctrl_dropped_dag_wire() -> None:
        h2 = build_pg2_matrix(2)
        target = kron_mat(bb_mat, h2)
        simulate_three_layer_dag(rects_list, h2, target, drop_first_edge=True)

    controls.append(expect_fail_closed("R5_8_dropped_3layer_dag_wire", ctrl_dropped_dag_wire))

    return controls


def main() -> int:
    pos = check_all_positive_invariants()
    r5 = run_r5_controls()
    report = {
        "target": "SumOrGap",
        "status": "PASS",
        "exact_arithmetic": "int_and_fractions_only",
        "positive_checks": pos,
        "r5_controls_caught": len(r5),
        "r5_controls_total": len(r5),
        "r5_details": r5,
    }
    sys.stdout.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
