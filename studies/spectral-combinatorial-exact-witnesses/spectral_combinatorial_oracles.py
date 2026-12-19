"""
Zero-Shared-Code Pure-Z/Q Independent Mathematical Oracles.

Pure Python 3 standard library (`int`, `fractions.Fraction`, `math.comb`, `math.lcm`,
`math.gcd`, `math.isqrt`). ZERO float literals, ZERO `float()` calls, ZERO bare `assert`s,
and ZERO shared implementation with upstream `LuminaBench/solved-conjectures` scripts.
"""
from __future__ import annotations

from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, lcm
from typing import Callable


class OracleFailure(ValueError):
    """Explicit exact-oracle failure never stripped by python3 -O."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"{code}: {message}")


def require_exact(cond: bool, code: str, message: str) -> None:
    """Explicit non-assert guard."""
    if not cond:
        raise OracleFailure(code, message)


# ---------------------------------------------------------------------------
# Shared Exact Linear Algebra Primitives (Fraction RREF, Faddeev-LeVerrier, LDL^T)
# ---------------------------------------------------------------------------

def _to_exact_fraction(val: object) -> Fraction:
    """Convert exact int or Fraction to Fraction, rejecting bool, float, and other non-exact types."""
    require_exact(
        isinstance(val, (int, Fraction)) and not isinstance(val, bool),
        "EXACT_TYPE_REQUIRED",
        f"expected exact int or Fraction, got {type(val).__name__}",
    )
    return Fraction(val)


def _require_nonempty_int_matrix(matrix: list[list[int]], *, square: bool = False) -> tuple[int, int]:
    """Validate non-empty, rectangular (optionally square) matrix of exact ints (rejecting bool/float)."""
    require_exact(isinstance(matrix, list) and len(matrix) > 0, "EMPTY_MATRIX", "matrix must be non-empty")
    ncols = len(matrix[0])
    require_exact(ncols > 0, "EMPTY_MATRIX", "matrix rows must be non-empty")
    for row in matrix:
        require_exact(isinstance(row, list) and len(row) == ncols, "RAGGED_MATRIX", "matrix rows must have uniform length")
        for val in row:
            require_exact(
                isinstance(val, int) and not isinstance(val, bool),
                "EXACT_TYPE_REQUIRED",
                f"expected exact int entry, got {type(val).__name__}",
            )
    if square:
        require_exact(len(matrix) == ncols, "NON_SQUARE_MATRIX", "matrix must be square")
    return len(matrix), ncols


def rref_rank_fraction(matrix: list[list[int]] | list[list[Fraction]]) -> int:
    """Compute exact rank over Q via Fraction Gaussian elimination."""
    require_exact(isinstance(matrix, list) and len(matrix) > 0, "EMPTY_MATRIX", "matrix must be non-empty")
    ncols = len(matrix[0])
    require_exact(ncols > 0, "EMPTY_MATRIX", "matrix rows must be non-empty")
    for row in matrix:
        require_exact(isinstance(row, list) and len(row) == ncols, "RAGGED_MATRIX", "matrix rows must have uniform length")
    rows = [[_to_exact_fraction(x) for x in row] for row in matrix]
    nrows = len(rows)
    pivot_row = 0
    for col in range(ncols):
        cand = next((r for r in range(pivot_row, nrows) if rows[r][col] != 0), None)
        if cand is None:
            continue
        rows[pivot_row], rows[cand] = rows[cand], rows[pivot_row]
        piv = rows[pivot_row][col]
        for r in range(pivot_row + 1, nrows):
            if rows[r][col] != 0:
                fac = rows[r][col] / piv
                for c in range(col, ncols):
                    rows[r][c] -= fac * rows[pivot_row][c]
        pivot_row += 1
        if pivot_row == nrows:
            break
    return pivot_row


def ldl_inertia_exact(matrix: list[list[int]] | list[list[Fraction]]) -> tuple[int, int, int]:
    """
    Exact Bunch-Kaufman 1x1 / 2x2 congruence Sylvester inertia `(n_pos, n_zero, n_neg)`
    for any non-empty symmetric matrix over Q (`Fraction`). Zero floats.
    """
    require_exact(isinstance(matrix, list) and len(matrix) > 0, "EMPTY_MATRIX", "matrix must be non-empty")
    n = len(matrix)
    require_exact(
        all(isinstance(row, list) and len(row) == n for row in matrix),
        "NON_SQUARE_MATRIX",
        "matrix must be non-empty and square",
    )
    A = [[_to_exact_fraction(matrix[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            require_exact(A[i][j] == A[j][i], "NOT_SYMMETRIC", f"asymmetry at ({i},{j})")

    pos = zero = neg = 0
    k = 0
    one = Fraction(1, 1)
    while k < n:
        if A[k][k] != 0:
            piv = A[k][k]
            if piv > 0:
                pos += 1
            else:
                neg += 1
            inv_p = one / piv
            col = [A[i][k] for i in range(k + 1, n)]
            m = len(col)
            for idx_i in range(m):
                ci = col[idx_i]
                if ci == 0:
                    continue
                i = k + 1 + idx_i
                fac = ci * inv_p
                row_i = A[i]
                for idx_j in range(idx_i, m):
                    cj = col[idx_j]
                    if cj != 0:
                        val = row_i[k + 1 + idx_j] - fac * cj
                        row_i[k + 1 + idx_j] = val
                        A[k + 1 + idx_j][i] = val
            k += 1
        else:
            swap_j = next((j for j in range(k + 1, n) if A[j][j] != 0), None)
            if swap_j is not None:
                A[k], A[swap_j] = A[swap_j], A[k]
                for r in A:
                    r[k], r[swap_j] = r[swap_j], r[k]
                continue
            pair_j = next((j for j in range(k + 1, n) if A[k][j] != 0), None)
            if pair_j is None:
                zero += 1
                k += 1
                continue
            if pair_j != k + 1:
                A[k + 1], A[pair_j] = A[pair_j], A[k + 1]
                for r in A:
                    r[k + 1], r[pair_j] = r[pair_j], r[k + 1]
            # 2x2 block [[0, b], [b, 0]] has eigenvalues +b, -b -> (1, 0, 1)
            b = A[k][k + 1]
            require_exact(b != 0, "ZERO_2X2_PIVOT", "unexpected zero off-diagonal pivot")
            pos += 1
            neg += 1
            inv_b = one / b
            for i in range(k + 2, n):
                ui = A[i][k]
                vi = A[i][k + 1]
                if ui == 0 and vi == 0:
                    continue
                for j in range(i, n):
                    uj = A[j][k]
                    vj = A[j][k + 1]
                    if uj != 0 or vj != 0:
                        val = A[i][j] - (ui * vj + vi * uj) * inv_b
                        A[i][j] = val
                        A[j][i] = val
            k += 2
    return (pos, zero, neg)


def faddeev_leverrier_charpoly_int(mat: list[list[int]]) -> list[int]:
    """Exact characteristic polynomial det(xI - mat) in descending powers over Z."""
    n, _ = _require_nonempty_int_matrix(mat, square=True)
    B = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    coeffs = [1]
    for k in range(1, n + 1):
        # M = mat @ B
        M = [[sum(mat[i][t] * B[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        tr = sum(M[i][i] for i in range(n))
        require_exact(tr % k == 0, "NON_INTEGRAL_CHARPOLY", f"non-integral trace/{k}")
        ck = -(tr // k)
        coeffs.append(ck)
        if k < n:
            B = [[M[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return coeffs


def mat_mul_int(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    rows, inner_a = _require_nonempty_int_matrix(A, square=False)
    inner_b, cols = _require_nonempty_int_matrix(B, square=False)
    require_exact(inner_a == inner_b, "MATMUL_DIM_MISMATCH", f"inner dim {inner_a} != {inner_b}")
    return [[sum(A[i][k] * B[k][j] for k in range(inner_a)) for j in range(cols)] for i in range(rows)]


# ---------------------------------------------------------------------------
# 1. `spectral-rank-bounds`: 102-v Rank-4 lambda_2=17 & P4-Blowup Minimality
# ---------------------------------------------------------------------------

def build_p4_blowup_adj(sizes: tuple[int, int, int, int]) -> list[list[int]]:
    """Construct simple undirected adjacency matrix for P4 blowup of given cell sizes."""
    labels = [c for c, sz in enumerate(sizes) for _ in range(sz)]
    n = len(labels)
    return [[1 if abs(labels[i] - labels[j]) == 1 else 0 for j in range(n)] for i in range(n)]


def check_simple_connected_graph(adj: list[list[int]]) -> tuple[int, int, dict[int, int]]:
    n = len(adj)
    require_exact(n >= 2, "GRAPH_TOO_SMALL", "graph must have >= 2 vertices")
    for i in range(n):
        require_exact(len(adj[i]) == n and adj[i][i] == 0, "INVALID_DIAG", "non-square or self-loop")
        for j in range(i + 1, n):
            require_exact(adj[i][j] in (0, 1) and adj[i][j] == adj[j][i], "INVALID_EDGE", "not simple undirected")
    seen = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for v, e in enumerate(adj[u]):
            if e and v not in seen:
                seen.add(v)
                q.append(v)
    require_exact(len(seen) == n, "GRAPH_DISCONNECTED", "graph is not connected")
    degs = [sum(row) for row in adj]
    return n, sum(degs) // 2, dict(sorted(Counter(degs).items()))


def verify_spectral_rank_102() -> dict[str, object]:
    """
    Independently verify LuminaBench 102-v rank-4 lambda_2=17 disproof of #631 & #642,
    prove minimal integer-lambda_2 vs general P4-blowup (97-v & 98-v), and verify negative/boundary controls.
    """
    sizes = (34, 17, 17, 34)
    A = build_p4_blowup_adj(sizes)
    n, edges, deg_hist = check_simple_connected_graph(A)
    require_exact(n == 102 and edges == 1445, "WRONG_102V_SIZE", "expected 102 vertices, 1445 edges")
    require_exact(deg_hist == {17: 68, 51: 34}, "WRONG_DEGREE_HIST", f"unexpected degrees {deg_hist}")

    # Equitable quotient intertwining A * L = L * B_eq and explicit 98-dim nullspace basis N
    L = [[1 if c == lbl else 0 for lbl in range(4)] for c, sz in enumerate(sizes) for _ in range(sz)]
    B_eq = [
        [0, 17, 0, 0],
        [34, 0, 17, 0],
        [0, 17, 0, 34],
        [0, 0, 17, 0],
    ]
    require_exact(mat_mul_int(A, L) == mat_mul_int(L, B_eq), "EQUITABLE_FAIL", "A*L != L*B_eq")

    # 98 pairwise independent zero-sum vectors inside cells (33 + 16 + 16 + 33 = 98)
    null_cols: list[list[int]] = []
    offset = 0
    for sz in sizes:
        for t in range(1, sz):
            vec = [0] * 102
            vec[offset] = 1
            vec[offset + t] = -1
            null_cols.append(vec)
        offset += sz
    require_exact(len(null_cols) == 98, "WRONG_NULL_COUNT", "expected 98 null vectors")
    N_mat = [[null_cols[j][i] for j in range(98)] for i in range(102)]
    AN = mat_mul_int(A, N_mat)
    require_exact(all(v == 0 for row in AN for v in row), "NULLSPACE_NONZERO", "A*N != 0")

    # Combined basis [L | N] has rank 102 and A itself has exact Fraction rank 4
    LN = [L[i] + N_mat[i] for i in range(102)]
    require_exact(rref_rank_fraction(LN) == 102, "BASIS_NOT_FULL_RANK", "rank([L|N]) != 102")
    rk_A = rref_rank_fraction(A)
    require_exact(rk_A == 4, "WRONG_RANK", f"expected rank 4, got {rk_A}")

    # Faddeev-LeVerrier characteristic polynomial of B_eq: (x^2-1156)(x^2-289) = x^4 - 1445*x^2 + 334084
    cp_b = faddeev_leverrier_charpoly_int(B_eq)
    require_exact(cp_b == [1, 0, -1445, 0, 334084], "WRONG_CHARPOLY", f"unexpected charpoly {cp_b}")

    # Exact Fraction LDL^T Sylvester inertia bracketing on full 102x102 A - mu*I
    expected_inertia = {
        35: (0, 0, 102),
        34: (0, 1, 101),
        33: (1, 0, 101),
        18: (1, 0, 101),
        17: (1, 1, 100),
        16: (2, 0, 100),
        1: (2, 0, 100),
        0: (2, 98, 2),
        -1: (100, 0, 2),
        -16: (100, 0, 2),
        -17: (100, 1, 1),
        -18: (101, 0, 1),
        -33: (101, 0, 1),
        -34: (101, 1, 0),
        -35: (102, 0, 0),
    }
    observed_inertia: dict[str, list[int]] = {}
    for mu, exp_in in expected_inertia.items():
        M = [[A[i][j] - (mu if i == j else 0) for j in range(102)] for i in range(102)]
        inert = ldl_inertia_exact(M)
        require_exact(inert == exp_in, "INERTIA_MISMATCH", f"mu={mu}: got {inert}, expected {exp_in}")
        observed_inertia[str(mu)] = list(inert)

    # Exact eigenvectors lifted via L
    for eig, vec4 in ((34, [1, 2, 2, 1]), (17, [1, 1, -1, -1]), (-17, [1, -1, -1, 1]), (-34, [1, -2, 2, -1])):
        v102 = [[sum(L[i][c] * vec4[c] for c in range(4))] for i in range(102)]
        Av = mat_mul_int(A, v102)
        require_exact(
            all(Av[i][0] == eig * v102[i][0] for i in range(102)),
            "EIGENVECTOR_FAIL",
            f"eigenvector check failed for lambda={eig}",
        )

    # Disproof thresholds #631 & #642 derived directly from LDL^T inertia + charpoly root
    lambda2_cands = [
        mu
        for mu in sorted(expected_inertia)
        if mu > 0 and observed_inertia[str(mu)][0] == 1 and observed_inertia[str(mu)][1] == 1
    ]
    require_exact(len(lambda2_cands) == 1, "LAMBDA2_INERTIA_FAIL", f"expected unique lambda2, got {lambda2_cands}")
    lambda2 = lambda2_cands[0]
    require_exact(
        cp_b[0] * (lambda2 ** 4) + cp_b[2] * (lambda2 ** 2) + cp_b[4] == 0,
        "LAMBDA2_ROOT_FAIL",
        f"lambda2={lambda2} not root of quotient charpoly",
    )
    require_exact(lambda2 > (2 ** rk_A) and lambda2 > (rk_A ** 2), "DISPROOF_THRESHOLD_FAIL", f"{lambda2} <= 16")

    # Minimal P4-blowup characterization (integer vs irrational lambda_2)
    # Minimal asymmetric (27,19,15,36) on 97 vertices and symmetric (33,16,16,33) on 98 vertices
    A97 = build_p4_blowup_adj((27, 19, 15, 36))
    n97, edges97, _ = check_simple_connected_graph(A97)
    rk97 = rref_rank_fraction(A97)
    inert97_16 = ldl_inertia_exact([[A97[i][j] - (16 if i == j else 0) for j in range(n97)] for i in range(n97)])
    require_exact(n97 == 97 and rk97 == 4 and inert97_16 == (2, 0, 95), "MIN97_FAIL", "97v witness failed")

    A98 = build_p4_blowup_adj((33, 16, 16, 33))
    n98, edges98, _ = check_simple_connected_graph(A98)
    rk98 = rref_rank_fraction(A98)
    inert98_16 = ldl_inertia_exact([[A98[i][j] - (16 if i == j else 0) for j in range(n98)] for i in range(n98)])
    require_exact(n98 == 98 and rk98 == 4 and inert98_16 == (2, 0, 96), "MIN98_FAIL", "98v witness failed")

    # Unrestricted exhaustive search over ALL positive (a,b,c,d) with a+b+c+d <= 102:
    #   (1) 0 blowups with n <= 96 satisfy lambda_2 > 16 (y_minus > 256)
    #   (2) Minimal lambda_2 > 16 blowup has n = 97; minimal symmetric has n = 98 (33,16,16,33)
    #   (3) 0 blowups with n <= 101 have integer/rational lambda_2 >= 17, and (34,17,17,34) at n=102 is unique
    le_96_gt16_count = 0
    n97_gt16: list[tuple[int, int, int, int]] = []
    n98_sym_gt16: list[tuple[int, int, int, int]] = []
    le_101_int_ge17_count = 0
    le_102_int_ge17: list[tuple[int, int, int, int]] = []

    for a in range(1, 100):
        for b in range(1, 101 - a):
            ab = a * b
            for c in range(1, 102 - a - b):
                s_abc = ab + b * c
                abc = ab * c
                for d in range(1, 103 - a - b - c):
                    tot_v = a + b + c + d
                    s = s_abc + c * d
                    if s <= 512:
                        continue
                    p = abc * d
                    if (65536 - 256 * s + p) > 0:
                        if tot_v <= 96:
                            le_96_gt16_count += 1
                        elif tot_v == 97:
                            n97_gt16.append((a, b, c, d))
                        elif tot_v == 98 and a == d and b == c:
                            n98_sym_gt16.append((a, b, c, d))
                    if s >= 578:
                        disc = s * s - 4 * p
                        sd = isqrt(disc)
                        if sd * sd == disc and (s - sd) % 2 == 0:
                            y_minus = (s - sd) // 2
                            if y_minus >= 289:
                                lam = isqrt(y_minus)
                                if lam * lam == y_minus:
                                    if tot_v <= 101:
                                        le_101_int_ge17_count += 1
                                    else:
                                        le_102_int_ge17.append((a, b, c, d))

    require_exact(le_96_gt16_count == 0, "SMALLER_P4_EXISTS", f"found {le_96_gt16_count} <=96v counterexamples")
    require_exact((27, 19, 15, 36) in n97_gt16, "MIN97_SEARCH_FAIL", "missing (27,19,15,36) in n=97 search")
    require_exact(
        all(not (a == d and b == c) for a, b, c, d in n97_gt16),
        "MIN97_SYM_UNEXPECTED",
        "unexpected symmetric 97v tuple",
    )
    require_exact(
        (33, 16, 16, 33) in n98_sym_gt16 and len(n98_sym_gt16) == 8,
        "MIN98_SYM_SEARCH_FAIL",
        f"got {n98_sym_gt16}",
    )
    # Prove (33, 16, 16, 33) achieves the strict maximum lambda_2 among all 98v symmetric blowups:
    # lambda_2(a,b,b,a) = (sqrt(b^2+4ab)-b)/2 < (sqrt(2368)-16)/2 <=> (sqrt(d1) + 16 - b)^2 < 2368
    for a, b, _, _ in n98_sym_gt16:
        if (a, b) == (33, 16):
            continue
        d1 = b * b + 4 * a * b
        rhs = 2368 - d1 - (16 - b) * (16 - b)
        if 16 - b >= 0:
            require_exact(rhs > 0 and rhs * rhs > 4 * d1 * (16 - b) * (16 - b), "MAX98_SYM_FAIL", f"{(a,b)}")
        else:
            # sqrt(d1) - (b - 16) < sqrt(2368): either d1 <= 2368 + (b-16)^2 or...
            lhs_rem = d1 + (b - 16) * (b - 16) - 2368
            require_exact(lhs_rem < 0 or lhs_rem * lhs_rem < 4 * d1 * (b - 16) * (b - 16), "MAX98_SYM_FAIL", f"{(a,b)}")
    require_exact(le_101_int_ge17_count == 0, "INT_GE17_LT102_EXISTS", f"found {le_101_int_ge17_count} <=101v integer>=17")
    require_exact(le_102_int_ge17 == [(34, 17, 17, 34)], "UNIQUE_102_INT_FAIL", f"got {le_102_int_ge17}")

    # Negative / Boundary Controls
    # Control 1: 1-edge internal perturbation inside cell 0 breaks rank=4
    A_pert = [row[:] for row in A]
    A_pert[0][1] = 1
    A_pert[1][0] = 1
    rk_pert = rref_rank_fraction(A_pert)
    require_exact(rk_pert > 4, "PERTURBED_RANK_CONTROL_FAIL", "1-edge perturbation failed to increase rank")

    # Control 2: 96v (32,16,16,32) boundary blowup has lambda_2 = 16 <= 16 (fails to refute)
    A96 = build_p4_blowup_adj((32, 16, 16, 32))
    rk96 = rref_rank_fraction(A96)
    inert96_16 = ldl_inertia_exact([[A96[i][j] - (16 if i == j else 0) for j in range(96)] for i in range(96)])
    require_exact(rk96 == 4 and inert96_16 == (1, 1, 94), "BOUNDARY_96V_CONTROL_FAIL", "96v must hit lambda_2=16 boundary")

    return {
        "status": "PASS",
        "vertices": n,
        "edges": edges,
        "rank": rk_A,
        "lambda2": lambda2,
        "charpoly_quotient": cp_b,
        "ldl_inertia_102": observed_inertia,
        "unrestricted_p4_search_max_n": 102,
        "le_96v_gt16_count": le_96_gt16_count,
        "n97_gt16_tuple_count": len(n97_gt16),
        "n98_sym_gt16_tuple_count": len(n98_sym_gt16),
        "le_101v_integer_ge17_count": le_101_int_ge17_count,
        "unique_le_102v_integer_ge17": list(le_102_int_ge17[0]),
        "minimal_asymmetric_p4_refuter": {"sizes": [27, 19, 15, 36], "vertices": n97, "edges": edges97, "inertia_at_16": list(inert97_16)},
        "minimal_symmetric_p4_refuter": {"sizes": [33, 16, 16, 33], "vertices": n98, "edges": edges98, "inertia_at_16": list(inert98_16), "strict_max_lambda2_among_98v_sym": True},
        "negative_controls": {
            "one_edge_perturbed_rank": rk_pert,
            "boundary_96v_inertia_at_16": list(inert96_16),
        },
    }


# ---------------------------------------------------------------------------
# 2. `vandermonde-permanent`: n=37 p-adic Lift & 6-Pair (u_t, v_t) Fourier Minor
# ---------------------------------------------------------------------------

def ryser_permanent_mod(mat: list[list[int]], mod: int) -> int:
    """Gray-code Ryser permanent modulo `mod` for small matrices."""
    n, _ = _require_nonempty_int_matrix(mat, square=True)
    require_exact(
        isinstance(mod, int) and not isinstance(mod, bool) and mod >= 2,
        "INVALID_MODULUS",
        f"expected exact int mod >= 2, got {mod!r}",
    )
    row_sums = [0] * n
    gray = 0
    total = 0
    for k in range(1, 1 << n):
        g = k ^ (k >> 1)
        diff = g ^ gray
        j = (diff & -diff).bit_length() - 1
        sign = 1 if (g & (1 << j)) else -1
        for i in range(n):
            row_sums[i] = (row_sums[i] + sign * mat[i][j]) % mod
        gray = g
        prod_v = 1
        for i in range(n):
            prod_v = (prod_v * row_sums[i]) % mod
        if (n - bin(g).count("1")) & 1:
            total = (total - prod_v) % mod
        else:
            total = (total + prod_v) % mod
    return total


def _batch_coeff_u2_r0(cols_set: set[tuple[int, ...]], k: int, has_x5: bool, x5_sign: int, p: int) -> dict[tuple[int, ...], dict[tuple[int, ...], int]]:
    """Compute [prod_{t in S} u_t^2 * (x5 if has_x5)] for R0 (11 rows split into 5 pairs + x5)."""
    if k == 0 and not has_x5:
        return {(): {(): 1}}
    trie: dict[int, object] = {}
    for cs in cols_set:
        cur: dict[int, object] = trie
        for j in cs:
            nxt = cur.get(j)
            if nxt is None:
                nxt = {}
                cur[j] = nxt
            cur = nxt  # type: ignore[assignment]
        cur[-1] = cs
    n3 = 3 ** k
    pows3 = [3 ** i for i in range(k)]
    nstates = n3 * (2 if has_x5 else 1)
    out: dict[tuple[int, ...], dict[tuple[int, ...], int]] = {}
    for S in combinations(range(5), k):
        res_S: dict[tuple[int, ...], int] = {}

        def dfs(node: dict[int, object], dp: list[int]) -> None:
            for j, child in node.items():
                if j == -1:
                    res_S[child] = dp[-1] % p  # type: ignore[index]
                else:
                    coeffs = [pow(8, (S[t] + 1) * j, p) for t in range(k)]
                    ndp = [0] * nstates
                    for state, val in enumerate(dp):
                        if val == 0:
                            continue
                        if has_x5:
                            x5_used = state // n3
                            s3 = state % n3
                            if x5_used == 0:
                                ndp[state + n3] += val * x5_sign
                        else:
                            s3 = state
                        s = s3
                        for t in range(k):
                            d = s % 3
                            s //= 3
                            if d < 2:
                                ndp[state + pows3[t]] += val * coeffs[t]
                    dfs(child, [x % p for x in ndp])  # type: ignore[arg-type]

        dp0 = [0] * nstates
        dp0[0] = 1
        dfs(trie, dp0)
        out[S] = res_S
    return out


def _batch_coeff_u2_r1(cols_set: set[tuple[int, ...]], k: int, p: int) -> dict[tuple[int, ...], dict[tuple[int, ...], int]]:
    """Compute [prod_{t in S} u_t^2] for R1/R2 (12 rows split into 6 pairs)."""
    if k == 0:
        return {(): {(): 1}}
    trie: dict[int, object] = {}
    for cs in cols_set:
        cur: dict[int, object] = trie
        for j in cs:
            nxt = cur.get(j)
            if nxt is None:
                nxt = {}
                cur[j] = nxt
            cur = nxt  # type: ignore[assignment]
        cur[-1] = cs
    n3 = 3 ** k
    pows3 = [3 ** i for i in range(k)]
    out: dict[tuple[int, ...], dict[tuple[int, ...], int]] = {}
    for S in combinations(range(6), k):
        res_S: dict[tuple[int, ...], int] = {}

        def dfs(node: dict[int, object], dp: list[int]) -> None:
            for j, child in node.items():
                if j == -1:
                    res_S[child] = dp[-1] % p  # type: ignore[index]
                else:
                    coeffs = [pow(8, S[t] * j, p) for t in range(k)]
                    ndp = [0] * n3
                    for state, val in enumerate(dp):
                        if val == 0:
                            continue
                        s = state
                        for t in range(k):
                            d = s % 3
                            s //= 3
                            if d < 2:
                                ndp[state + pows3[t]] += val * coeffs[t]
                    dfs(child, [x % p for x in ndp])  # type: ignore[arg-type]

        dp0 = [0] * n3
        dp0[0] = 1
        dfs(trie, dp0)
        out[S] = res_S
    return out


def verify_vandermonde_permanent_n37() -> dict[str, object]:
    """
    Independently verify small-prime Vandermonde permanents (p=5, 13, 17), exact p=37
    Teichmuller-tangent lift A = T + 37*D (mod 1369), and 6-pair (u_t, v_t) Fourier minor M_35 = 5 mod 37.
    """
    # Small-prime direct full-matrix Ryser checks mod p^2 + explicit permutation check for n=5 (6160)
    from itertools import permutations as perms
    from math import prod
    direct_5 = sum(prod((i + 1) ** j for i, j in enumerate(order)) for order in perms(range(4)))
    require_exact(direct_5 == 6160, "DIRECT_P5_FAIL", f"direct(5)={direct_5}")
    small_mod_p2 = {}
    for p in (5, 13, 17):
        mod = p * p
        A_p = [[pow(i + 1, j, mod) for j in range(p - 1)] for i in range(p - 1)]
        small_mod_p2[str(p)] = ryser_permanent_mod(A_p, mod)
    require_exact(small_mod_p2["5"] == direct_5 % 25 == 10, "SMALL_P5_FAIL", f"P(5) mod 25 = {small_mod_p2['5']} != 10")
    # Negative control: n=13 satisfies hypotheses (13 % 4 = 1 != 2, 13 % 3 = 1) AND DOES vanish mod 169!
    require_exact(small_mod_p2["13"] == 0, "N13_ELIGIBLE_CONTROL_FAIL", "P(13) mod 169 != 0")
    require_exact(small_mod_p2["17"] == 221, "SMALL_P17_FAIL", f"P(17) mod 289 = {small_mod_p2['17']} != 221")

    # Verify exact p=37 p-adic tangent split A = T + 37*D (mod 1369)
    p = 37
    mod = p * p
    roots = [pow(i + 1, p, mod) for i in range(36)]
    deltas = [(-((pow(i + 1, 36, mod)) // p)) % mod for i in range(36)]
    for i in range(36):
        require_exact((roots[i] + p * deltas[i] * roots[i]) % mod == (i + 1) % mod, "TEICHMULLER_FAIL", f"i={i}")
        for j in range(36):
            A_ij = pow(i + 1, j, mod)
            T_ij = pow(roots[i], j, mod)
            D_ij = (deltas[i] * j * T_ij) % mod
            require_exact((T_ij + p * D_ij) % mod == A_ij, "TANGENT_SPLIT_FAIL", f"({i},{j})")

    # Doubling permutation dbl(i+1) = 2*(i+1) mod 37 proves 2*per(T) = 0 mod 1369 => per(T) = 0 mod 1369
    dbl_col_mult = 1
    for j in range(36):
        dbl_col_mult = (dbl_col_mult * pow(2, p * j, mod)) % mod
    require_exact(dbl_col_mult == mod - 1, "DBL_SIGN_FAIL", "prod 2^(37j) != -1 mod 1369")
    # Alternating sum sum_{j=0..35} j*(-1)^j = -18
    alt_sum = sum(j * ((-1) ** j) for j in range(36))
    require_exact(alt_sum == -18, "ALT_SUM_FAIL", f"alt_sum={alt_sum}")
    # First-order factor 37 * (-18) * sum_{k=0..35} (-1)^k * delta(2^k - 1) mod 1369 == 222 mod 1369
    # Wait: check exact orbit sum in Z/1369Z
    orbit_coeff = 0
    idx = 0
    for k in range(36):
        orbit_coeff = (orbit_coeff + ((-1) ** k) * deltas[idx]) % p
        idx = (2 * (idx + 1) % 37) - 1
    lift_factor = (p * (-18) * orbit_coeff) % mod
    require_exact(lift_factor == 222, "LIFT_FACTOR_FAIL", f"lift_factor={lift_factor} != 222")

    # Cross-check 6-pair (u_t, v_t) solver against direct 11x11 and 12x12 Ryser on sample multisets
    R0 = [i + 1 for i in range(35) if (i + 1) % 3 == 0]
    R1 = [i + 1 for i in range(35) if (i + 1) % 3 == 1]

    ms_A: set[tuple[int, ...]] = set()
    ms_C: set[tuple[int, ...]] = set()
    for na in range(4):
        nm = 9 - 3 * na
        for S3 in combinations(range(1, 12), na):
            rem = [b for b in range(1, 12) if b not in S3]
            for S1 in combinations(rem, nm):
                ms_A.add((0, 0) + tuple(sorted(S3 * 3 + S1)))
    for na in range(4):
        nm = 11 - 3 * na
        for S3 in combinations(range(1, 12), na):
            rem = [b for b in range(1, 12) if b not in S3]
            for S1 in combinations(rem, nm):
                ms_A.add(tuple(sorted(S3 * 3 + S1)))
    for r1 in (0, 1):
        for nc in range(5):
            nm = 12 - r1 - 3 * nc
            if nm < 0 or nc + nm > 11:
                continue
            for S3 in combinations(range(1, 12), nc):
                rem = [b for b in range(1, 12) if b not in S3]
                for S1 in combinations(rem, nm):
                    ms_C.add(((0,) if r1 else ()) + tuple(sorted(S3 * 3 + S1)))

    E0_odd: dict[int, set[tuple[int, ...]]] = {k: set() for k in range(6)}
    O0_even: dict[int, set[tuple[int, ...]]] = {k: set() for k in range(6)}
    E0_even: dict[int, set[tuple[int, ...]]] = {k: set() for k in range(6)}
    O0_odd: dict[int, set[tuple[int, ...]]] = {k: set() for k in range(6)}
    for ms in ms_A:
        ec = tuple(j for j in ms if j % 2 == 0)
        oc = tuple(j for j in ms if j % 2 == 1)
        if len(ec) % 2 == 1:
            k = (len(ec) - 1) // 2
            E0_odd[k].add(ec)
            O0_even[5 - k].add(oc)
        else:
            k = len(ec) // 2
            E0_even[k].add(ec)
            O0_odd[5 - k].add(oc)

    ev_odd = {k: _batch_coeff_u2_r0(E0_odd[k], k, True, 1, p) for k in range(6) if E0_odd[k]}
    ov_even = {k: _batch_coeff_u2_r0(O0_even[k], k, False, 0, p) for k in range(6) if O0_even[k]}
    ev_even = {k: _batch_coeff_u2_r0(E0_even[k], k, False, 0, p) for k in range(6) if E0_even[k]}
    ov_odd = {k: _batch_coeff_u2_r0(O0_odd[k], k, True, -1, p) for k in range(6) if O0_odd[k]}

    perm_A: dict[tuple[int, ...], int] = {}
    scale_2_5 = pow(2, 5, p)
    for ms in ms_A:
        ec = tuple(j for j in ms if j % 2 == 0)
        oc = tuple(j for j in ms if j % 2 == 1)
        tot = 0
        if len(ec) % 2 == 1:
            k = (len(ec) - 1) // 2
            for S in combinations(range(5), k):
                Sb = tuple(t for t in range(5) if t not in S)
                v = ev_odd[k][S][ec] * ov_even[5 - k][Sb][oc]
                tot += -v if ((5 - k) & 1) else v
        else:
            k = len(ec) // 2
            for S in combinations(range(5), k):
                Sb = tuple(t for t in range(5) if t not in S)
                v = ev_even[k][S][ec] * ov_odd[5 - k][Sb][oc]
                tot += -v if ((5 - k) & 1) else v
        perm_A[ms] = (tot * scale_2_5) % p

    E_by_k: dict[int, set[tuple[int, ...]]] = {k: set() for k in range(7)}
    O_by_k: dict[int, set[tuple[int, ...]]] = {k: set() for k in range(7)}
    for ms in ms_C:
        ec = tuple(j for j in ms if j % 2 == 0)
        if len(ec) % 2 == 1:
            continue
        oc = tuple(j for j in ms if j % 2 == 1)
        k = len(ec) // 2
        E_by_k[k].add(ec)
        O_by_k[6 - k].add(oc)

    E_vals = {k: _batch_coeff_u2_r1(E_by_k[k], k, p) for k in range(7)}
    O_vals = {k: _batch_coeff_u2_r1(O_by_k[k], k, p) for k in range(7)}
    perm_base: dict[tuple[int, ...], int] = {}
    scale_2_6 = pow(2, 6, p)
    for ms in ms_C:
        ec = tuple(j for j in ms if j % 2 == 0)
        if len(ec) % 2 == 1:
            perm_base[ms] = 0
            continue
        oc = tuple(j for j in ms if j % 2 == 1)
        k = len(ec) // 2
        tot = 0
        for S in combinations(range(6), k):
            Sb = tuple(t for t in range(6) if t not in S)
            v = E_vals[k][S][ec] * O_vals[6 - k][Sb][oc]
            tot += -v if ((6 - k) & 1) else v
        perm_base[ms] = (tot * scale_2_6) % p

    # Cross-check perm_A and perm_base against independent direct Ryser on sample multisets
    for ms in ((0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9), (1, 1, 1, 3, 3, 3, 5, 5, 5, 7, 9)):
        mat11 = [[pow(2, r * j, p) for j in ms] for r in R0]
        require_exact(ryser_permanent_mod(mat11, p) == perm_A[ms], "ROW_MOD_ZERO_RYSER_MISMATCH", f"ms={ms}")
    for ms in ((0, 1, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9), (1, 1, 1, 3, 3, 3, 5, 5, 5, 7, 7, 7)):
        mat12 = [[pow(2, r * j, p) for j in ms] for r in R1]
        exp12 = (perm_base[ms] * pow(2, sum(ms), p)) % p
        require_exact(ryser_permanent_mod(mat12, p) == exp12, "ROW_MOD_ONE_RYSER_MISMATCH", f"ms={ms}")

    quad_terms = [
        ((0, 0), (), (), 1),
        ((), (0, 0), (), 1),
        ((), (), (0, 0), 1),
        ((0,), (0,), (), p - 1),
        ((0,), (), (0,), p - 1),
        ((), (0,), (0,), p - 1),
    ]

    def sum_rec(
        b: int,
        a_list: list[int],
        c_list: list[int],
        d_list: list[int],
        ra: int,
        rc: int,
        rd: int,
        coef: int,
    ) -> int:
        if b == 12:
            if ra == 0 and rc == 0 and rd == 0:
                pa = perm_A[tuple(a_list)]
                pc = perm_base[tuple(c_list)]
                pd = perm_base[tuple(d_list)]
                tw = pow(2, sum(c_list) + 2 * sum(d_list), p)
                return (coef * pa * pc * pd * tw) % p
            return 0
        rem_blocks = 12 - b
        if ra + rc + rd != 3 * rem_blocks:
            return 0
        tot = 0
        cap = 3 * (rem_blocks - 1)
        if ra >= 3 and rc <= cap and rd <= cap:
            tot += sum_rec(b + 1, a_list + [b, b, b], c_list, d_list, ra - 3, rc, rd, coef)
        if rc >= 3 and ra <= cap and rd <= cap:
            tot += sum_rec(b + 1, a_list, c_list + [b, b, b], d_list, ra, rc - 3, rd, coef)
        if rd >= 3 and ra <= cap and rc <= cap:
            tot += sum_rec(b + 1, a_list, c_list, d_list + [b, b, b], ra, rc, rd - 3, coef)
        if ra >= 1 and rc >= 1 and rd >= 1:
            tot += sum_rec(
                b + 1, a_list + [b], c_list + [b], d_list + [b], ra - 1, rc - 1, rd - 1, (coef * (p - 3)) % p
            )
        return tot % p

    M35 = 0
    for qa, qc, qd, qcoef in quad_terms:
        M35 = (M35 + sum_rec(1, list(qa), list(qc), list(qd), 11 - len(qa), 12 - len(qc), 12 - len(qd), qcoef)) % p
    per_37_mod_1369 = (lift_factor * M35) % mod
    require_exact(M35 == 5, "FOURIER_MINOR_MISMATCH", f"expected M35=5, got {M35}")
    require_exact(per_37_mod_1369 == 1110, "PER37_MISMATCH", f"expected 1110, got {per_37_mod_1369}")

    # Perturbed minor control: replace quad_0 with pure a_0^2 (dropping -a0*c0, -a0*d0, etc.) -> M35 breaks
    M35_pert = sum_rec(1, [0, 0], [], [], 9, 12, 12, 1) % p
    require_exact(M35_pert != 5, "FOURIER_PERTURBED_CONTROL_FAIL", "perturbed quad_0 accidentally yielded 5")

    return {
        "status": "PASS",
        "small_primes_mod_p2": small_mod_p2,
        "p37_lift_factor": lift_factor,
        "fourier_minor_35x35_mod_37": M35,
        "permanent_37_mod_1369": per_37_mod_1369,
        "negative_controls": {
            "n13_eligible_vanishes_mod_169": small_mod_p2["13"] == 0,
            "perturbed_quad0_minor_mod_37": M35_pert,
        },
    }


# ---------------------------------------------------------------------------
# 3. `sun-prime-three-counterexample` (p=3, n=1, v_3 = -1)
# ---------------------------------------------------------------------------

def s_k_2_double_sum(k: int, x: Fraction) -> Fraction:
    """Raw defining double sum S_k^(2)(x) = sum_{i,j<=k} C(k,i)^2 C(k,j)^2 C(i+j,i) x^{i+j}."""
    tot = Fraction(0, 1)
    for i in range(k + 1):
        ci2 = comb(k, i) ** 2
        for j in range(k + 1):
            cj2 = comb(k, j) ** 2
            tot += ci2 * cj2 * comb(i + j, i) * (x ** (i + j))
    return tot


def verify_sun_p3() -> dict[str, object]:
    require_exact(s_k_2_double_sum(2, Fraction(-1, 1)) == 9, "SUN_EX_FAIL", "S_2(-1) != 9")

    def clause6_quotient(p: int, n: int) -> Fraction:
        x = Fraction(12, 5)
        vals = [s_k_2_double_sum(k, x) for k in range(p * n)]
        w_pn = sum((104 * k + 69) * vals[k] for k in range(p * n))
        w_n = sum((104 * k + 69) * vals[k] for k in range(n))
        return (w_pn - p * w_n) / ((p * n) ** 2)

    q_3_1 = clause6_quotient(3, 1)
    require_exact(q_3_1 == Fraction(43696784, 1875), "SUN_P3_MISMATCH", f"got {q_3_1}")
    require_exact(q_3_1.denominator % 3 == 0 and q_3_1.numerator % 3 != 0, "SUN_V3_FAIL", "expected v_3=-1")

    # Negative controls: p=7, n=1 satisfies integrality (7 does not divide denominator); p=5 has 5 | den (excluded)
    q_7_1 = clause6_quotient(7, 1)
    require_exact(q_7_1.denominator % 7 != 0, "SUN_P7_CONTROL_FAIL", "p=7 unexpectedly failed integrality")
    q_5_1 = clause6_quotient(5, 1)
    require_exact(q_5_1.denominator % 5 == 0, "SUN_P5_CONTROL_FAIL", "p=5 control check")

    return {
        "status": "PASS",
        "p3_n1_quotient": f"{q_3_1.numerator}/{q_3_1.denominator}",
        "p3_n1_v3": -1,
        "negative_controls": {
            "p7_n1_is_7_integral": q_7_1.denominator % 7 != 0,
            "p5_excluded_non_5_integral": q_5_1.denominator % 5 == 0,
        },
    }


# ---------------------------------------------------------------------------
# 4. `chromatic-cycle-clique-bound` (Even cycles fail at 9/4; odd & C4 pass)
# ---------------------------------------------------------------------------

def cycle_chrom_poly_desc(n: int) -> list[int]:
    """Chromatic polynomial P_{C_n}(x) = (x-1)^n + (-1)^n (x-1) expanded by binomial theorem."""
    # Expand (x-1)^n in ascending powers, then add (-1)^n*(x-1)
    coeffs = [comb(n, k) * ((-1) ** (n - k)) for k in range(n + 1)]
    coeffs[0] += (-1) ** n * (-1)
    coeffs[1] += (-1) ** n
    return coeffs


def eval_poly(coeffs_asc: list[int], x: Fraction) -> Fraction:
    res = Fraction(0, 1)
    for c in reversed(coeffs_asc):
        res = res * x + c
    return res


def verify_chromatic_cycle() -> dict[str, object]:
    # Direct coloring count calibration for C_3..C_6, q=0..4
    for n in range(3, 7):
        poly = cycle_chrom_poly_desc(n)
        for q in range(5):
            proper = sum(
                1 for col in product(range(q), repeat=n) if all(col[i] != col[(i + 1) % n] for i in range(n))
            )
            require_exact(eval_poly(poly, Fraction(q, 1)) == proper, "CHROM_COUNT_FAIL", f"C_{n} at q={q}")

    def gap(n: int, x: Fraction) -> Fraction:
        p = lambda y: (y - 1) ** n + ((-1) ** n) * (y - 1)
        return p(x) ** 2 - p(x - 1) * p(x + 1)

    c6_gap = gap(6, Fraction(9, 4))
    require_exact(c6_gap == Fraction(-3869325, 524288), "C6_GAP_MISMATCH", f"got {c6_gap}")
    even_count = 0
    for n in range(6, 121, 2):
        require_exact(gap(n, Fraction(9, 4)) < 0, "EVEN_CYCLE_NONNEG", f"C_{n} at 9/4 >= 0")
        even_count += 1

    # Positive / boundary controls: C_4 and odd C_n (n=3,5,...,51) at x = 9/4 and rational grid >= clique
    c4_gap = gap(4, Fraction(9, 4))
    c5_gap = gap(5, Fraction(9, 4))
    require_exact(c4_gap == Fraction(6705, 1024) and c5_gap == Fraction(1117125, 65536), "C4_C5_CONTROL_FAIL", f"C4={c4_gap}, C5={c5_gap}")
    for n in range(3, 52, 2):
        cliq = 3 if n == 3 else 2
        for num in range(cliq * 4, (n + 2) * 4):
            require_exact(gap(n, Fraction(num, 4)) >= 0, "ODD_CYCLE_FAIL", f"C_{n} at {num}/4 < 0")

    return {
        "status": "PASS",
        "c6_gap_at_9_4": f"{c6_gap.numerator}/{c6_gap.denominator}",
        "even_cycles_count": even_count,
        "even_cycles_failing_at_9_4": f"6..120 ({even_count}/{even_count})",
        "negative_controls": {
            "c4_gap_at_9_4": f"{c4_gap.numerator}/{c4_gap.denominator}",
            "c5_gap_at_9_4": f"{c5_gap.numerator}/{c5_gap.denominator}",
        },
    }


# ---------------------------------------------------------------------------
# 5 & 6. `pisano-zero-table` & `missing-pisano-orders`
# ---------------------------------------------------------------------------

def companion_mat_pow(a: int, m: int, k: int) -> tuple[int, int, int, int]:
    """Binary powering of [[0, 1], [-1, a]] mod m."""
    require_exact(
        isinstance(a, int) and not isinstance(a, bool),
        "EXACT_TYPE_REQUIRED",
        f"expected exact int a, got {type(a).__name__}",
    )
    require_exact(
        isinstance(m, int) and not isinstance(m, bool) and m >= 2,
        "INVALID_MODULUS",
        f"expected exact int m >= 2, got {m!r}",
    )
    require_exact(
        isinstance(k, int) and not isinstance(k, bool) and k >= 0,
        "INVALID_EXPONENT",
        f"expected exact int k >= 0, got {k!r}",
    )

    def mm(X: tuple[int, int, int, int], Y: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
        return (
            (X[0] * Y[0] + X[1] * Y[2]) % m,
            (X[0] * Y[1] + X[1] * Y[3]) % m,
            (X[2] * Y[0] + X[3] * Y[2]) % m,
            (X[2] * Y[1] + X[3] * Y[3]) % m,
        )

    base = (0, 1 % m, (-1) % m, a % m)
    acc = (1 % m, 0, 0, 1 % m)
    while k > 0:
        if k & 1:
            acc = mm(acc, base)
        base = mm(base, base)
        k >>= 1
    return acc


def pisano_b_minus1_zeros(a: int, m: int) -> tuple[int, int]:
    """Return (period, zero_count) for u_{j+2} = a u_{j+1} - u_j mod m (m >= 2)."""
    require_exact(
        isinstance(a, int) and not isinstance(a, bool),
        "EXACT_TYPE_REQUIRED",
        f"expected exact int a, got {type(a).__name__}",
    )
    require_exact(isinstance(m, int) and not isinstance(m, bool) and m >= 2, "INVALID_MODULUS", f"expected m >= 2, got {m!r}")
    x, y = 0, 1 % m
    period = 0
    zeros = 0
    while True:
        require_exact((y * y - a * x * y + x * x - 1) % m == 0, "INVARIANT_FAIL", "y^2 - axy + x^2 != 1")
        if x == 0:
            zeros += 1
        x, y = y, (a * y - x) % m
        period += 1
        if (x, y) == (0, 1 % m):
            break
        require_exact(period <= m * m, "PERIOD_BOUND_EXCEEDED", "period > m^2")
    require_exact(companion_mat_pow(a, m, period) == (1 % m, 0, 0, 1 % m), "MATRIX_POW_FAIL", "M^p != I")
    return period, zeros


def eventual_pisano_zero_count(a: int, b: int, m: int) -> int:
    """Count zeros in eventual period of u_{k+2} = a u_{k+1} + b u_k mod m."""
    require_exact(
        isinstance(a, int) and not isinstance(a, bool),
        "EXACT_TYPE_REQUIRED",
        f"expected exact int a, got {type(a).__name__}",
    )
    require_exact(
        isinstance(b, int) and not isinstance(b, bool),
        "EXACT_TYPE_REQUIRED",
        f"expected exact int b, got {type(b).__name__}",
    )
    require_exact(
        isinstance(m, int) and not isinstance(m, bool) and m >= 1,
        "INVALID_MODULUS",
        f"expected exact int m >= 1, got {m!r}",
    )
    if m == 1:
        return 1
    seen: dict[tuple[int, int], int] = {}
    seq: list[tuple[int, int]] = []
    x, y = 0, 1 % m
    while (x, y) not in seen:
        seen[(x, y)] = len(seq)
        seq.append((x, y))
        x, y = y, (a * y + b * x) % m
    start = seen[(x, y)]
    return sum(1 for u, _ in seq[start:] if u == 0)


def verify_pisano_pair() -> dict[str, object]:
    # 5. Pisano zero table (b=-1)
    cells = {(1, 1): 0, (1, 2): 0, (2, 1): 0, (2, 2): 0}
    triples = 0
    for a in range(-6, 7):
        for m in range(2, 25):
            if a % 2 == 0 and m % 2 == 0:
                continue
            _, zm = pisano_b_minus1_zeros(a, m)
            for n in range(2, 25):
                if a % 2 == 0 and n % 2 == 0:
                    continue
                _, zn = pisano_b_minus1_zeros(a, n)
                _, zl = pisano_b_minus1_zeros(a, lcm(m, n))
                require_exact(zl == max(zm, zn), "PISANO_LCM_MAX_FAIL", f"a={a},m={m},n={n}")
                require_exact(zm in (1, 2) and zn in (1, 2), "UNEXPECTED_ZERO_COUNT", f"zm={zm},zn={zn}")
                cells[(zm, zn)] += 1
                triples += 1
    require_exact(all(v > 0 for v in cells.values()), "EMPTY_TABLE8_CELL", f"cells={cells}")

    # Off-domain boundary control: a=4, m=2, n=3 violates hypothesis (2 | a and 2 | m) -> 1 != max(1, 2)
    _, c2 = pisano_b_minus1_zeros(4, 2)
    _, c3 = pisano_b_minus1_zeros(4, 3)
    _, c6 = pisano_b_minus1_zeros(4, 6)
    require_exact((c2, c3, c6) == (1, 2, 1) and c6 != max(c2, c3), "OFFDOMAIN_PISANO_CONTROL_FAIL", "control failed")

    # 6. Missing Pisano orders: (a=0, b=-2) never hits zero count 2 across m=1..400
    counts_0_neg2 = {eventual_pisano_zero_count(0, -2, m) for m in range(1, 401)}
    require_exact(2 not in counts_0_neg2, "MISSING_ORDER_TWO_FOUND", "found count=2 for (0,-2)")
    # Family (t^2 - t, t^3) for t=2,3 has max zero count <= 1
    for t in (2, 3):
        a_t, b_t = t * t - t, t * t * t
        for m in range(2, 121):
            require_exact(eventual_pisano_zero_count(a_t, b_t, m) <= 1, "FAMILY_EXCEEDED_ONE", f"t={t},m={m}")
    # Boundary control: (a=0, b=-3) hits zero count 2
    has_2_neg3 = any(eventual_pisano_zero_count(0, -3, m) == 2 for m in range(2, 25))
    require_exact(has_2_neg3, "PISANO_HIT2_CONTROL_FAIL", "(0,-3) failed to hit zero count 2 control")

    return {
        "status": "PASS",
        "admissible_triples_checked": triples,
        "table8_cells": {f"{k[0]},{k[1]}": v for k, v in cells.items()},
        "missing_order_two_0_neg2_m1_400_counts": sorted(counts_0_neg2),
        "negative_controls": {
            "off_domain_a4_m2_n3": [c2, c3, c6],
            "pair_0_neg3_hits_2": has_2_neg3,
        },
    }


# ---------------------------------------------------------------------------
# 7. `apery-spectrum-kb`: Independent DP Apery Sets vs Two-Floor Formula
# ---------------------------------------------------------------------------

def apery_set_dp(gens: list[int], d: int) -> list[int]:
    """Bottom-up cyclic BFS/DP (zero heapq) for minimal generated element in each residue mod d."""
    best = [-1] * d
    best[0] = 0
    changed = True
    while changed:
        changed = False
        for r in range(d):
            cur = best[r]
            if cur < 0:
                continue
            for g in gens:
                nxt = (r + g) % d
                cand = cur + g
                if best[nxt] < 0 or cand < best[nxt]:
                    best[nxt] = cand
                    changed = True
    require_exact(all(x >= 0 for x in best), "UNREACHABLE_RESIDUE", "apery DP incomplete")
    return best


def verify_apery_spectrum() -> dict[str, object]:
    def hole_mass(ok_list: list[bool]) -> int:
        tot = run = 0
        for ok in ok_list:
            run = 0 if ok else run + 1
            tot += run
        return tot

    def two_floor_spec(a: int, b: int, k: int) -> tuple[list[int], list[int], list[int]]:
        d = k * b
        p = apery_set_dp([a, b, d], d)
        q = apery_set_dp([d - a, d - b, d], d)
        us = [(s + p[(-s) % d]) // d for s in range(d)]
        vs = [(q[s] - s) // d for s in range(d)]
        beta = [hole_mass([u <= h for u in us]) for h in range(1, max(us))]
        gamma = [hole_mass([v <= h for v in vs]) for h in range(max(vs))]
        return sorted(beta + gamma, reverse=True), beta, gamma

    def direct_sumset_spec(a: int, b: int, k: int) -> tuple[list[int], list[int], list[int]]:
        d = k * b
        max_s = (b + k + 2) * d
        s_reach = [False] * (max_s + 1)
        s_reach[0] = True
        for x in range(max_s + 1):
            if s_reach[x]:
                for g in (a, b, d):
                    if x + g <= max_s:
                        s_reach[x + g] = True
        t_reach = [False] * (max_s + 1)
        t_reach[0] = True
        for x in range(max_s + 1):
            if t_reach[x]:
                for g in (d - a, d - b, d):
                    if x + g <= max_s:
                        t_reach[x + g] = True
        b_cnt = (a + k - 2) // k
        g_cnt = b + k - 3 - b_cnt
        l_vals = [hole_mass([s_reach[(h + 1) * d - s] if s > 0 else True for s in range(d)]) for h in range(b_cnt)]
        r_vals = [hole_mass([t_reach[h * d + s] for s in range(d)]) for h in range(g_cnt)]
        return sorted(l_vals + r_vals, reverse=True), l_vals, r_vals

    checked = 0
    for a in range(1, 9):
        for b in range(a + 1, 12):
            if gcd(a, b) != 1:
                continue
            for k in range(3, 6):
                d = k * b
                spec, beta, gamma = two_floor_spec(a, b, k)
                direct_spec, l_vals, r_vals = direct_sumset_spec(a, b, k)
                require_exact(beta == l_vals and gamma == r_vals and spec == direct_spec, "APERY_FULL_MISMATCH", f"({a},{b},{k})")
                require_exact(len(spec) == b + k - 3, "APERY_LEN_FAIL", f"({a},{b},{k})")
                expected_max = comb(d - b, 2) + comb(b - a, 2) + comb(a, 2)
                require_exact(spec[0] == expected_max, "APERY_MAX_FAIL", f"({a},{b},{k})")
                checked += 1

    # Negative control: non-coprime (a=2, b=4, k=3) violates coprime full-residue reachability
    unreachable = False
    try:
        apery_set_dp([2, 4, 12], 12)
    except OracleFailure:
        unreachable = True
    require_exact(unreachable, "APERY_NONCOPRIME_CONTROL_FAIL", "non-coprime (2,4,12) should fail reachability")

    return {
        "status": "PASS",
        "coprime_triples_checked": checked,
        "full_spectrum_cross_checked": True,
        "verification_scope": "bounded_114_coprime_triples",
        "noncoprime_rejected": unreachable,
    }


# ---------------------------------------------------------------------------
# 8. `trinomial-cube-ratios`: Integer DP + Holonomic Recurrence + Newton Positivity
# ---------------------------------------------------------------------------

def verify_trinomial_cube_ratios() -> dict[str, object]:
    def trinomial_cube_sum(n: int) -> int:
        # Pure-integer multinomial formula from factorials
        fn = factorial(n)
        tot = 0
        for i in range(n + 1):
            fi = factorial(i)
            for j in range(n - i + 1):
                fk = factorial(n - i - j)
                t = fn // (fi * factorial(j) * fk)
                tot += t * t * t
        return tot

    def rec_coeffs(n: int) -> tuple[int, int, int, int]:
        a = 567 * n**6 - 3213 * n**5 + 7083 * n**4 - 7920 * n**3 + 4968 * n**2 - 1680 * n + 240
        b = -3 * (3 * n - 4) * (63 * n**5 - 399 * n**4 + 1039 * n**3 - 1380 * n**2 + 920 * n - 240)
        c = 729 * (21 * n**2 - 35 * n + 15) * (n - 2) ** 4
        d = n**4 * (21 * n**2 - 77 * n + 71)
        return a, b, c, d

    vals = [trinomial_cube_sum(n) for n in range(41)]
    require_exact(vals[:4] == [1, 3, 27, 381], "TRINOMIAL_BASE_FAIL", f"base={vals[:4]}")
    for n in range(3, 41):
        a, b, c, d = rec_coeffs(n)
        require_exact(d * vals[n] == a * vals[n - 1] + b * vals[n - 2] + c * vals[n - 3], "REC_FAIL", f"n={n}")

    # Newton forward-difference polynomial sign certification (degree <= 12) for n >= 10
    def forward_diffs(seq: list[int]) -> list[int]:
        out: list[int] = []
        cur = seq
        while cur:
            out.append(cur[0])
            cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
        return out

    def env(n: int, up: bool) -> tuple[int, int]:
        return 54 * n * n - 108 * n + (108 if up else 81), 2 * n * n

    polys: list[Callable[[int], int]] = []
    for signs in product((False, True), repeat=3):
        def make_corner(s: tuple[bool, bool, bool]) -> Callable[[int], int]:
            up, prev, earlier = s
            def fn(n: int) -> int:
                a, b, c, d = rec_coeffs(n)
                x, xd = env(n - 1, prev)
                y, yd = env(n - 2, earlier)
                z, zd = env(n, up)
                margin = zd * (a * x * y + b * xd * y + c * xd * yd) - d * z * x * y
                return -margin if up else margin
            return fn
        polys.append(make_corner(signs))
    polys.append(lambda n: env(n + 1, False)[0] * env(n, True)[1] - env(n, True)[0] * env(n + 1, False)[1])
    polys.append(
        lambda n: (n * (n + 1) + 3) * env(n + 1, False)[0] * env(n + 2, True)[1]
        - n * (n + 1) * env(n + 2, True)[0] * env(n + 1, False)[1]
    )
    for fn in polys:
        diffs = forward_diffs([fn(n) for n in range(10, 25)])
        require_exact(diffs[0] > 0 and min(diffs) >= 0 and diffs[13:] == [0, 0], "NEWTON_CERT_FAIL", "sign fail")

    # Negative control: perturbed recurrence breaks equality at n=3
    a3, b3, c3, d3 = rec_coeffs(3)
    require_exact(d3 * vals[3] != a3 * vals[2] + b3 * vals[1] + (c3 + 1) * vals[0], "TRINOMIAL_PERTURBED_CONTROL_FAIL", "pert failed")

    return {"status": "PASS", "terms_verified": 41, "newton_certificates": len(polys), "perturbed_recurrence_rejected": True}


# ---------------------------------------------------------------------------
# 9. `neighboring-products-plus-one`
# ---------------------------------------------------------------------------

def verify_neighboring_products() -> dict[str, object]:
    def score(p: list[int] | tuple[int, ...]) -> int:
        return sum(u * v for u, v in zip(p, p[1:]))

    def fl(n: int) -> int:
        return (n**3 + 3 * n * n - n + 5) // 6

    def cl(n: int) -> int:
        return (2 * n**3 - 2 * n - 36) // 6

    from itertools import permutations as perms
    seeds: dict[int, dict[int, tuple[int, ...]]] = {}
    for n in (10, 11):
        rows: dict[int, tuple[int, ...]] = {}
        for mid_p in perms(range(2, n)):
            path = (1,) + mid_p + (n,)
            sc = score(path)
            if sc not in rows:
                rows[sc] = path
        require_exact(all(t in rows for t in range(fl(n), cl(n) + 1)), "SEED_GAP", f"n={n}")
        seeds[n] = rows

    def anchor(n: int, target: int) -> list[int]:
        steps: list[tuple[int, bool]] = []
        while n > 11:
            k = n - 2
            lo = (k + 1) * (k + 3)
            hi = 2 * (k + 1) ** 2
            if target <= cl(k) + lo:
                steps.append((n, True))
                target -= lo
            else:
                steps.append((n, False))
                target -= hi
            n = k
        path = list(seeds[n][target])
        for n_s, flipped in reversed(steps):
            if flipped:
                path = [1] + [x + 1 for x in reversed(path)] + [n_s]
            else:
                path.extend([n_s - 1, n_s])
        return path

    def build_free(n: int, target: int) -> list[int]:
        if fl(n - 1) + n <= target <= cl(n - 1) + n:
            return anchor(n - 1, target - n)[::-1] + [n]
        if fl(n) <= target <= cl(n):
            return anchor(n, target)
        k = n - 3
        delta = k * (k + 2) + (k + 2) * (k + 3) + (k + 3) * (k + 1)
        return anchor(k, target - delta) + [n - 1, n, n - 2]

    checked_orders = 0
    for n in range(13, 151):
        lo = (n**3 + 2 * n + 8) // 6
        hi = (2 * n**3 + 10 * n - 66) // 6
        m = (lo - 2).bit_length()
        target = (1 << m) + 1
        require_exact(lo <= target <= hi, "NO_POW2_IN_INTERVAL", f"n={n}")
        path = build_free(n, target)
        require_exact(sorted(path) == list(range(1, n + 1)), "NOT_PERMUTATION", f"n={n}")
        val = score(path) - 1
        require_exact(val > 0 and (val & (val - 1)) == 0, "NOT_POW2_PLUS_1", f"n={n}")
        checked_orders += 1

    # Negative control: invalid [1, 2, 3, 4] has score 20 (20 - 1 = 19, not a power of 2)
    bad_val = score([1, 2, 3, 4]) - 1
    require_exact((bad_val & (bad_val - 1)) != 0, "NEIGHBOR_PATH_CONTROL_FAIL", "bad path accepted")

    return {"status": "PASS", "orders_verified_13_to_150": checked_orders}


# ---------------------------------------------------------------------------
# 10. `rank-two-prime-power`: w_2(p^e) = 4*p^e - 3 Bitmask DP & Carry-Digit Check
# ---------------------------------------------------------------------------

def verify_rank_two_prime_power() -> dict[str, object]:
    def has_lifted_zero_sum(q: int, vecs: list[tuple[int, int]]) -> bool:
        mod = q * q
        mask = (1 << mod) - 1
        rows = [0] * mod
        rows[0] = 1
        for a, b in vecs:
            # Admissibility check: not both divisible by q
            require_exact((a % q != 0) or (b % q != 0), "INADMISSIBLE_VEC", f"({a},{b}) == (0,0) mod {q}")
            a %= mod
            b %= mod
            old = rows[:]
            for x, bits in enumerate(old):
                if bits:
                    rot = ((bits << b) | (bits >> (mod - b))) & mask
                    rows[(x + a) % mod] |= rot
            for x in range(0, mod, q):
                if any(rows[x] & (1 << y) for y in range(0, mod, q) if x or y):
                    return True
        return False

    def brute_zero_sum(q: int, vecs: list[tuple[int, int]]) -> bool:
        mod = q * q
        for r in range(1, len(vecs) + 1):
            for sub in combinations(vecs, r):
                sx = sum(u for u, _ in sub)
                sy = sum(v for _, v in sub)
                if sx % q == 0 and sy % q == 0 and (sx % mod != 0 or sy % mod != 0):
                    return True
        return False

    # Differential check vs brute force at q=3 on 4^4 inputs
    diff_checks = 0
    for seq in product([(1, 0), (-1, 0), (0, 1), (0, -1), (2, 2)], repeat=4):
        require_exact(has_lifted_zero_sum(3, list(seq)) == brute_zero_sum(3, list(seq)), "W2_DIFF_FAIL", str(seq))
        diff_checks += 1

    # Sharp lower & 1-term extension upper checks for q in {5, 7, 25}
    sharp_q = []
    for q in (5, 7, 25):
        tight = [v for v in ((1, 0), (-1, 0), (0, 1), (0, -1)) for _ in range(q - 1)]
        require_exact(len(tight) == 4 * q - 4, "TIGHT_LEN_FAIL", f"q={q}")
        require_exact(not has_lifted_zero_sum(q, tight), "TIGHT_SHOULD_FAIL", f"q={q}")
        for extra in ((1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (q - 1, -q - 1)):
            require_exact(has_lifted_zero_sum(q, tight + [extra]), "EXT_SHOULD_PASS", f"q={q}, ext={extra}")
        sharp_q.append(q)

    # Verify carry-digit Lucas window identity C(q*a+b, q*k+q-1) == C(a,k) if b==q-1 else 0 (mod p)
    for p, e in ((5, 1), (5, 2), (7, 1)):
        q = p ** e
        for a in range(3):
            for k in range(3):
                for b in (0, q - 2, q - 1):
                    lhs = comb(q * a + b, q * k + (q - 1)) % p
                    rhs = (comb(a, k) % p) if b == q - 1 else 0
                    require_exact(lhs == rhs, "CARRY_WINDOW_FAIL", f"p={p},e={e},a={a},b={b},k={k}")

    # Negative control: inadmissible vector (q, 0) rejected cleanly
    inadmissible_rejected = False
    try:
        has_lifted_zero_sum(5, [(5, 0)])
    except OracleFailure as exc:
        if exc.code == "INADMISSIBLE_VEC":
            inadmissible_rejected = True
    require_exact(inadmissible_rejected, "W2_INADMISSIBLE_CONTROL_FAIL", "inadmissible vector not rejected")

    return {
        "status": "PASS",
        "differential_q3_checks": diff_checks,
        "sharp_prime_powers": sharp_q,
        "inadmissible_rejected": inadmissible_rejected,
    }


# ---------------------------------------------------------------------------
# Classical Arithmetic Witnesses & Spectral Inertia Obstructions
# ---------------------------------------------------------------------------

def verify_classical_witnesses_and_obstructions() -> dict[str, object]:
    """
    Verify exact classical operator witnesses (Thabit ibn Qurra boundary, Qin Jiushao
    non-coprime CRT vs Pisano collapse, programmatic D*B_eq / A102 indefinite inertia)
    and separate machine-verified witnesses from qualitative scope notes.
    """
    # 1. Thabit ibn Qurra boundary exception: n=2,4 prime (amicable) vs n=3 composite r=287=7*41
    def thabit_tuple(n: int) -> tuple[int, int, int]:
        return (3 * (1 << n) - 1, 3 * (1 << (n - 1)) - 1, 9 * (1 << (2 * n - 1)) - 1)

    def is_prime_int(x: int) -> bool:
        if x < 2:
            return False
        for d in range(2, isqrt(x) + 1):
            if x % d == 0:
                return False
        return True

    t2 = thabit_tuple(2)
    t3 = thabit_tuple(3)
    t4 = thabit_tuple(4)
    require_exact(all(is_prime_int(v) for v in t2) and all(is_prime_int(v) for v in t4), "THABIT_2_4_FAIL", "t2/t4")
    require_exact(t3 == (23, 11, 287) and 287 == 7 * 41 and not is_prime_int(t3[2]), "THABIT_3_FAIL", "t3")

    # 2. Qin Jiushao coprime CRT vs non-coprime consistency & Pisano odd-even lcm->max collapse
    coprime_pairs = {(x % 4, x % 5) for x in range(20)}
    require_exact(len(coprime_pairs) == 20, "CRT_COPRIME_FAIL", "expected 20 distinct coprime pairs")
    noncoprime_pairs = {(x % 4, x % 6) for x in range(lcm(4, 6))}
    feasible_expected = {(r4, r6) for r4 in range(4) for r6 in range(6) if r4 % gcd(4, 6) == r6 % gcd(4, 6)}
    require_exact(noncoprime_pairs == feasible_expected and len(noncoprime_pairs) == 12, "CRT_NONCOPRIME_FAIL", "non-coprime CRT mismatch")
    _, c2 = pisano_b_minus1_zeros(4, 2)
    _, c3 = pisano_b_minus1_zeros(4, 3)
    _, c6 = pisano_b_minus1_zeros(4, 6)
    require_exact((c2, c3, c6) == (1, 2, 1) and c6 != max(c2, c3), "CRT_PISANO_COLLAPSE_FAIL", "expected (1,2,1)")

    # 3. Passive-stiffness M-matrix obstruction computed programmatically from sizes & B_eq
    sizes = (34, 17, 17, 34)
    B_eq = [
        [0, sizes[1], 0, 0],
        [sizes[0], 0, sizes[2], 0],
        [0, sizes[1], 0, sizes[3]],
        [0, 0, sizes[2], 0],
    ]
    D = [[sizes[i] if i == j else 0 for j in range(4)] for i in range(4)]
    DB = mat_mul_int(D, B_eq)
    require_exact(all(DB[i][j] == DB[j][i] for i in range(4) for j in range(4)), "DB_NOT_SYMMETRIC", "D*B_eq asymmetric")
    inert_DB = ldl_inertia_exact(DB)
    require_exact(inert_DB == (2, 0, 2) and inert_DB[2] > 0, "OBSTRUCTION_M_MAT_FAIL", "expected indefinite (2,0,2)")

    A102 = build_p4_blowup_adj(sizes)
    inert_A102 = ldl_inertia_exact(A102)
    require_exact(inert_A102 == (2, 98, 2) and inert_A102[2] > 0, "OBSTRUCTION_A102_FAIL", "expected (2,98,2)")

    return {
        "status": "PASS",
        "thabit_n2_prime": list(t2),
        "thabit_n3_composite_r287": list(t3),
        "thabit_n4_prime": list(t4),
        "qin_jiushao_crt_witness": {
            "coprime_4_5_bijection_size": len(coprime_pairs),
            "noncoprime_4_6_feasible_pairs": len(noncoprime_pairs),
            "off_domain_pisano_a4_m2_n3": [c2, c3, c6],
        },
        "quotient_obstruction_inertia": list(inert_DB),
        "full_102v_adjacency_inertia": list(inert_A102),
        "scope_notes": {
            "verification_basis": "qualitative_scope_note",
            "transfers": [
                "LuminaBenchPureInitCompanion.lean + pure-Q oracles -> constructive pure-Init arithmetic extraction pattern for Foundation-0/math0",
                "Thabit n=3 & Qin Jiushao non-coprime CRT witnesses -> Foundation-0/bayt-al-hikma",
            ],
            "structural_obstructions": [
                "Mathlib/Classical.choice proofs cannot enter zero-dependency pure-Init kernels without constructive extraction",
                "102-v indefinite adjacency (inertia (2,98,2) and D*B_eq inertia (2,0,2)) violates passive M-matrix n_neg=0 in Foundation-0/quotient-lp-bounds",
                "Finite P4-blowup & ZMod m congruence witnesses are algebraic/spectral and do not transfer to Foundation-0/incentre-lattices cross-polytope kinematics",
            ],
        },
    }


def run_all_pure_q_oracles() -> dict[str, object]:
    """Execute all 10 LuminaBench pure-Z/Q oracles + classical witness & obstruction checks."""
    return {
        "spectral_rank_bounds": verify_spectral_rank_102(),
        "vandermonde_permanent": verify_vandermonde_permanent_n37(),
        "sun_prime_three_counterexample": verify_sun_p3(),
        "chromatic_cycle_clique_bound": verify_chromatic_cycle(),
        "pisano_pair": verify_pisano_pair(),
        "apery_spectrum_kb": verify_apery_spectrum(),
        "trinomial_cube_ratios": verify_trinomial_cube_ratios(),
        "neighboring_products_plus_one": verify_neighboring_products(),
        "rank_two_prime_power": verify_rank_two_prime_power(),
        "classical_witnesses_and_obstructions": verify_classical_witnesses_and_obstructions(),
    }
