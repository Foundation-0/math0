#!/usr/bin/env python3
"""Independent zero-shared-code exact oracle for Erdős Problem #600 theorem suite.

Uses adjacency matrices / exact integer matrix products (A^2) and symplectic polar space
W(3, 2) over F_2^4 for GQ(2, 2) — completely independent representation & construction
from oracle_erdos600_primary.py. Zero floats, zero bare asserts.
"""

from fractions import Fraction
from itertools import combinations


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"INDEPENDENT CHECK FAILED: {msg}")


def matmul(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    m = len(B[0])
    k_dim = len(B)
    # Sparse-accelerated exact integer matmul
    res = [[0] * m for _ in range(n)]
    for i in range(n):
        row_a = A[i]
        row_r = res[i]
        for k in range(k_dim):
            aik = row_a[k]
            if aik:
                row_b = B[k]
                for j in range(m):
                    if row_b[j]:
                        row_r[j] += aik * row_b[j]
    return res


def kronecker(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    na, nb = len(A), len(B)
    out = [[0] * (na * nb) for _ in range(na * nb)]
    for i in range(na):
        for j in range(na):
            aij = A[i][j]
            if aij:
                for p in range(nb):
                    for q in range(nb):
                        out[i * nb + p][j * nb + q] = aij * B[p][q]
    return out


def verify_simple_sym(A: list[list[int]]) -> None:
    n = len(A)
    for i in range(n):
        check(len(A[i]) == n, "non-square matrix")
        check(A[i][i] == 0, "self-loop found")
        for j in range(i + 1, n):
            check(A[i][j] in (0, 1) and A[i][j] == A[j][i], "non-symmetric or non-0/1")


def check_admissible_matrix(A: list[list[int]], r: int) -> tuple[bool, int]:
    """Check F_r-admissibility directly from A^2 entries on edges."""
    verify_simple_sym(A)
    n = len(A)
    A2 = matmul(A, A)
    edges = 0
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] == 1:
                edges += 1
                b = A2[i][j]
                if b < 1 or b > r - 1:
                    return False, edges
    return True, edges


def build_gq22_symplectic_W32() -> list[list[int]]:
    """Construct GQ(2,2) independently as collinearity graph of symplectic polar space W(3, 2).

    Vertices: 15 nonzero vectors v in F_2^4.
    Edge u ~ v iff u != v and omega(u, v) = u0*v1 + u1*v0 + u2*v3 + u3*v2 == 0 (mod 2).
    """
    vecs = [((x >> 3) & 1, (x >> 2) & 1, (x >> 1) & 1, x & 1) for x in range(1, 16)]
    n = len(vecs)
    check(n == 15, "W(3,2) should have 15 points")
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        u = vecs[i]
        for j in range(i + 1, n):
            v = vecs[j]
            omega = (u[0] * v[1] + u[1] * v[0] + u[2] * v[3] + u[3] * v[2]) & 1
            if omega == 0:
                A[i][j] = 1
                A[j][i] = 1
    return A


def twin_clone_matrix(A: list[list[int]], v: int, edge_vv: int = 0) -> list[list[int]]:
    n = len(A)
    B = [row + [row[v]] for row in A]
    last = list(A[v]) + [0]
    if edge_vv:
        B[v][n] = 1
        last[v] = 1
    B.append(last)
    return B


def weighted_blowup_matrix(A: list[list[int]], weights: list[int]) -> list[list[int]]:
    n = len(A)
    idx_map = []
    for i, w in enumerate(weights):
        idx_map.extend([i] * w)
    N = len(idx_map)
    return [[A[idx_map[p]][idx_map[q]] for q in range(N)] for p in range(N)]


def safe_delete_matrix(A: list[list[int]], u: int, drop_e1: bool = True) -> list[list[int]]:
    n = len(A)
    A2 = matmul(A, A)
    keep = [i for i in range(n) if i != u]
    m = len(keep)
    B = [[0] * m for _ in range(m)]
    for pi, i in enumerate(keep):
        for pj, j in enumerate(keep):
            if A[i][j] == 1:
                if drop_e1 and A[u][i] == 1 and A[u][j] == 1 and A2[i][j] == 1:
                    continue
                B[pi][pj] = 1
    return B


def main() -> None:
    print("=== INDEPENDENT MATRIX/SYMPLECTIC ORACLE FOR ERDOS PROBLEM #600 ===")

    # 1. Verify W(3, 2) algebraic SRG equation: A^2 = 6*I + 1*A + 3*(J - I - A) = 3*I - 2*A + 3*J
    A = build_gq22_symplectic_W32()
    verify_simple_sym(A)
    A2 = matmul(A, A)
    for i in range(15):
        for j in range(15):
            expected = 6 if i == j else (1 if A[i][j] == 1 else 3)
            check(A2[i][j] == expected, f"W(3,2) SRG equation failed at ({i},{j}): {A2[i][j]} != {expected}")
    ok, e_cnt = check_admissible_matrix(A, 2)
    check(ok and e_cnt == 45, f"W(3,2) admissibility/edges mismatch: {ok}, {e_cnt}")
    print("  [1] W(3,2) over F_2^4: exact matrix equation A^2 = 3I - 2A + 3J (srg(15,6,1,3), m=45) PASSED!")

    # 2. Algebraic proof + entrywise verification of B_{r,k} = (A^{otimes k}) otimes J_{r-1}
    # Verify exact Kronecker identity (A otimes A)^2 == A^2 otimes A^2 on n=225!
    A_sq = kronecker(A, A)
    A_sq_2 = matmul(A_sq, A_sq)
    A2_kron = kronecker(A2, A2)
    check(A_sq_2 == A2_kron, "Kronecker square identity (A x A)^2 != A^2 x A^2")
    # Entrywise check on B_{2,2} (n=225)
    min_ne = 10**9
    for i in range(225):
        check(A_sq_2[i][i] == 36, "B_{2,2} degree != 36")
        for j in range(i + 1, 225):
            if A_sq[i][j] == 1:
                check(A_sq_2[i][j] == 1, "B_{2,2} edge booksize != 1")
            else:
                check(A_sq_2[i][j] >= 3, "B_{2,2} non-edge codeg < 3")
                if A_sq_2[i][j] < min_ne:
                    min_ne = A_sq_2[i][j]
    check(min_ne == 3, f"Expected min non-edge codeg 3 in B_{{2,2}}, got {min_ne}")
    print("  [2] Exact Kronecker identity (A x A)^2 == A^2 x A^2 on n=225 (min non-edge codeg=3) PASSED!")

    # Verify B_{r,1} for r=2..6 using J_{r-1} Kronecker product
    for r in range(2, 7):
        t = r - 1
        Jt = [[1] * t for _ in range(t)]
        Br1 = kronecker(A, Jt)
        Br1_2 = matmul(Br1, Br1)
        n = 15 * t
        for i in range(n):
            check(Br1_2[i][i] == 6 * t, f"B_{{{r},1}} deg mismatch")
            for j in range(i + 1, n):
                if Br1[i][j] == 1:
                    check(Br1_2[i][j] == r - 1, f"B_{{{r},1}} edge booksize != {r-1}")
                else:
                    check(Br1_2[i][j] >= 3 * (r - 1) and Br1_2[i][j] >= r + 1, f"B_{{{r},1}} saturation failed")
    print("  [3] B_{r,1} = W(3,2) x J_{r-1} for r=2..6: exact booksize r-1 & non-edge codeg >= 3(r-1) >= r+1 PASSED!")

    # 3. Verify Twin Clone, Weighted Partial 2-Blowup, and Safe Deletion on W(3,2) + non-regular graphs
    # Build disjoint K_3 union K_3 (n=6, m=6, F_2-admissible) and test ALL 2^6 weighted 2-blowups
    K3 = [[0, 1, 1], [1, 0, 1], [1, 1, 0]]
    K3uK3 = [[0] * 6 for _ in range(6)]
    for off in (0, 3):
        for i in range(3):
            for j in range(3):
                K3uK3[off + i][off + j] = K3[i][j]
    for t in range(7):
        s_edges = 0
        cnt = 0
        for S in combinations(range(6), t):
            w = [2 if i in S else 1 for i in range(6)]
            B = weighted_blowup_matrix(K3uK3, w)
            ok_b, eb = check_admissible_matrix(B, 3)
            check(ok_b, f"K3uK3 partial blowup failed F_3 at t={t}")
            s_edges += eb
            cnt += 1
        n_cur = 6 + t
        check(Fraction(s_edges, cnt) == Fraction(n_cur * (n_cur - 1) - 2 * t, 30) * 6, "K3uK3 exact avg mismatch")
    print("  [4] Exact partial 2-blowup average identity over all 64 subsets of K_3 u K_3 PASSED!")

    # Twin clone on W(3,2): all 15 vertices produce 16-vertex F_3-admissible graph with 51 edges
    for v in range(15):
        C = twin_clone_matrix(A, v, edge_vv=0)
        ok_c, ec = check_admissible_matrix(C, 3)
        check(ok_c and ec == 51, f"W(3,2) twin clone v={v} failed: {ok_c}, {ec}")
    # Safe deletion on W(3,2): all 15 vertices produce 14-vertex F_2-admissible graph with 36 edges
    tot_del = 0
    for u in range(15):
        D = safe_delete_matrix(A, u, drop_e1=True)
        ok_d, ed = check_admissible_matrix(D, 2)
        check(ok_d and ed == 36, f"W(3,2) safe delete u={u} failed: {ok_d}, {ed}")
        tot_del += ed
    check(tot_del == (15 - 3) * 45, "Exact r=2 safe deletion sum identity mismatch")
    print("  [5] W(3,2) twin-clone (all 15: m=51, F_3) & safe-delete (all 15: m=36, F_2) PASSED!")

    # Non-regular graph: 4 K_4's sharing vertex 0 (n=13, m=24, F_3-admissible, Delta=12, delta=3)
    StarK4 = [[0] * 13 for _ in range(13)]
    for block in range(4):
        verts = [0, 1 + 3 * block, 2 + 3 * block, 3 + 3 * block]
        for x in verts:
            for y in verts:
                if x != y:
                    StarK4[x][y] = 1
    ok_s, es = check_admissible_matrix(StarK4, 3)
    check(ok_s and es == 24, "StarK4 should be F_3-admissible with 24 edges")
    D_s = safe_delete_matrix(StarK4, 1, drop_e1=True)
    ok_ds, eds = check_admissible_matrix(D_s, 3)
    # In K_4 every edge has booksize 2, so E_1(1) is empty: 24 - 3 = 21 edges survive!
    check(ok_ds and eds == 21, f"StarK4 safe delete mismatch: {ok_ds}, {eds}")
    # Vertex 0 still has index 0 in D_s with degree 11 -> 21 + 11 = 32 edges (+8 gain!)
    C_s = twin_clone_matrix(D_s, 0, edge_vv=0)
    ok_cs, ecs = check_admissible_matrix(C_s, 4)
    check(ok_cs and ecs == 32, f"StarK4 delete+clone mismatch: {ok_cs}, {ecs}")
    # Verify theorem bound: 2*(ecs - es) >= 2*Delta - (r+1)*delta - 2*r = 24 - 12 - 6 = 6 (actual 2*8 = 16 >= 6!)
    check(2 * (ecs - es) >= 2 * 12 - 4 * 3 - 6, "Non-regular gap bound mismatch")
    print(f"  [6] Non-regular Star4(K_4) (r=3, n=13): m=24 -> 32 (+8 edges, 2*gain=16 >= bound 6) PASSED!")

    # 4. Verify pure-integer Theorem 1 telescoping inequality on concrete decreasing-density sequence
    # Check exact identity:
    # M*(M+1)*F(N0) <= N0*(N0+1)*F(M) + sum_{n=N0+1}^M (N0*(N0+1)*M*(M+1) / (n*(n+1))) * (F_{r+1}(n) - F_r(n))
    # Using Fraction for exact rational check!
    N0 = 10
    Fr = {n: (n * n) // (n.bit_length() + 1) for n in range(N0, 61)}
    Fr1 = {n: max(Fr[n], (n + 1) * Fr[n - 1] // (n - 1) + 1) for n in range(N0 + 1, 61)}
    for M in range(N0 + 1, 61):
        lhs = Fraction(Fr[N0], N0 * (N0 + 1)) - Fraction(Fr[M], M * (M + 1))
        rhs = sum(Fraction(Fr1[n] - Fr[n], n * (n + 1)) for n in range(N0 + 1, M + 1))
        check(rhs >= lhs, f"Telescoping rational bound failed at M={M}")
        # Also multiplicative relative-gap product bound:
        prod_lhs = Fraction(1, 1)
        for n in range(N0 + 1, M + 1):
            prod_lhs *= Fraction(Fr1[n], Fr[n])
        prod_rhs = Fraction(Fr[N0], N0 * (N0 + 1)) / Fraction(Fr[M], M * (M + 1))
        check(prod_lhs >= prod_rhs, f"Multiplicative relative-gap bound failed at M={M}")
    print("  [7] Exact Fraction additive & multiplicative telescoping inequalities (n=10..60) PASSED!")

    # 5. Independent Adversarial Negative Controls
    bad1 = twin_clone_matrix(A, 0, edge_vv=1)
    ok_b1, _ = check_admissible_matrix(bad1, 3)
    check(not ok_b1, "NegControl 1 FAILED: adjacent clone of W(3,2) must fail F_3")

    bad2 = safe_delete_matrix(A, 0, drop_e1=False)
    ok_b2, _ = check_admissible_matrix(bad2, 2)
    check(not ok_b2, "NegControl 2 FAILED: unsafe delete of W(3,2) must fail F_2")

    # Add a single non-edge to W(3,2): must fail F_3
    non_edge = next((i, j) for i in range(15) for j in range(i + 1, 15) if A[i][j] == 0)
    bad3 = [list(row) for row in A]
    bad3[non_edge[0]][non_edge[1]] = 1
    bad3[non_edge[1]][non_edge[0]] = 1
    ok_b3, _ = check_admissible_matrix(bad3, 3)
    check(not ok_b3, "NegControl 3 FAILED: single non-edge addition to W(3,2) must fail F_3")

    print("  [8] All 3 independent adversarial negative controls PASSED!")
    print("\nALL INDEPENDENT MATRIX/SYMPLECTIC ORACLE CHECKS PASSED (RC=0)!")


if __name__ == "__main__":
    main()
