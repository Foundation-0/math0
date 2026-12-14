"""Zero-shared-code independent modular and prime-power Smith/HNF oracle.

Shares ZERO linear-algebra or group-table code with z_snf_torsion_audit.py
or qldpc_specs.py's builders:
1. Rebuilds finite groups and integral boundary matrices independently from raw
   (family, params, sa, sb) tuples.
2. Computes exact F_p ranks via dense Gauss-Jordan elimination over F_p for
   p in {2, 3, 5, 7, 11, 13, 17, 19, 23} plus every prime dividing reported
   invariant factors, checking the Universal Coefficient Theorem at every prime:
     dim_{F_p} H_1(X; F_p) == k_Q + rk_p(Tor H_1) + rk_p(Tor H_0).
3. Computes exact prime-power Smith elementary divisors directly over the finite
   principal ideal ring Z / p^e Z (minimum p-adic valuation pivoting), completely
   avoiding integer SNF, and confirms 1-to-1 equality of every prime-power
   elementary divisor for BOTH d_1 and d_2 across all 33 catalog codes, all 3
   non-abelian D_12 separation witnesses, and the PFL77 pairing-complex witness.
4. Cross-checks exact Q-rank via exact fractions.Fraction RREF on small/medium
   codes and large-prime rank p = 1000003 on all codes.
"""

from __future__ import annotations

from fractions import Fraction


class OracleError(RuntimeError):
    """Raised on any discrepancy between the primary Z-SNF engine and the oracle."""


def _need(cond: bool, msg: str) -> None:
    if not cond:
        raise OracleError(msg)


# =============================================================================
# 1. Independent Finite-Group & Integral Chain-Complex Rebuilder
# =============================================================================

def _indep_group_table(family: str, params: tuple[int, int, int]) -> tuple[int, list[list[int]], list[int]]:
    p1, p2, p3 = params
    if family == "CYCLIC":
        L = p1
        tab = [[(i + j) % L for j in range(L)] for i in range(L)]
    elif family == "BB":
        m, ell = p1, p2
        L = m * ell
        tab = [[0] * L for _ in range(L)]
        for x in range(L):
            ax, bx = divmod(x, ell)
            for y in range(L):
                ay, by = divmod(y, ell)
                tab[x][y] = ((ax + ay) % m) * ell + ((bx + by) % ell)
    elif family == "TRIV":
        a, b, c = p1, p2, p3
        L = a * b * c
        tab = [[0] * L for _ in range(L)]
        for x in range(L):
            i1, rem1 = divmod(x, b * c)
            j1, k1 = divmod(rem1, c)
            for y in range(L):
                i2, rem2 = divmod(y, b * c)
                j2, k2 = divmod(rem2, c)
                tab[x][y] = (((i1 + i2) % a) * b + ((j1 + j2) % b)) * c + ((k1 + k2) % c)
    elif family in ("SEMIDIRECT", "DIHEDRAL"):
        m = p1
        ell = 2 if family == "DIHEDRAL" else p2
        c = (m - 1) if family == "DIHEDRAL" else p3
        L = m * ell
        tab = [[0] * L for _ in range(L)]
        for x in range(L):
            ax, bx = divmod(x, ell)
            cb = pow(c, bx, m)
            for y in range(L):
                ay, by = divmod(y, ell)
                tab[x][y] = ((ax + cb * ay) % m) * ell + ((bx + by) % ell)
    elif family == "A4_X_Z3":
        # Generate even permutations of {0,1,2,3} directly
        evens = []
        for a0 in range(4):
            for a1 in range(4):
                if a1 == a0:
                    continue
                for a2 in range(4):
                    if a2 == a0 or a2 == a1:
                        continue
                    a3 = 6 - a0 - a1 - a2
                    p = (a0, a1, a2, a3)
                    cnt = 0
                    for u in range(4):
                        for v in range(u + 1, 4):
                            if p[u] > p[v]:
                                cnt += 1
                    if (cnt & 1) == 0:
                        evens.append(p)
        pmap = {p: idx for idx, p in enumerate(evens)}
        L = 36
        tab = [[0] * L for _ in range(L)]
        for x in range(L):
            px, zx = divmod(x, 3)
            epx = evens[px]
            for y in range(L):
                py, zy = divmod(y, 3)
                epy = evens[py]
                comp = (epx[epy[0]], epx[epy[1]], epx[epy[2]], epx[epy[3]])
                tab[x][y] = pmap[comp] * 3 + ((zx + zy) % 3)
    elif family == "D12_X_Z3":
        # D_12 = Z_12 rt_{-1} Z_2 (order 24) direct Z_3 (order 3) => order 72
        L = 72
        tab = [[0] * L for _ in range(L)]
        for x in range(L):
            dx, zx = divmod(x, 3)
            ax, bx = divmod(dx, 2)
            sign_x = 11 if bx == 1 else 1
            for y in range(L):
                dy, zy = divmod(y, 3)
                ay, by = divmod(dy, 2)
                dxy = ((ax + sign_x * ay) % 12) * 2 + ((bx + by) % 2)
                tab[x][y] = dxy * 3 + ((zx + zy) % 3)
    else:
        raise OracleError(f"unsupported family in oracle: {family}")

    inv = [0] * L
    for x in range(L):
        found = False
        for y in range(L):
            if tab[x][y] == 0:
                inv[x] = y
                found = True
                break
        _need(found, f"missing inverse in oracle for {family}")
    return L, tab, inv


def _indep_boundaries(
    family: str, params: tuple[int, int, int], sa: tuple[int, ...], sb: tuple[int, ...]
) -> tuple[list[list[int]], list[list[int]]]:
    L, tab, inv = _indep_group_table(family, params)
    # Build via left-multiplication L_A[x, y] = 1_{x = a*y} and R_B[x, y] = 1_{x = y*b}
    d1 = [[0] * (2 * L) for _ in range(L)]
    d2 = [[0] * L for _ in range(2 * L)]
    for y in range(L):
        for a in sa:
            x = tab[a][y]
            d1[x][y] += 1
            d2[L + x][y] += 1
        for b in sb:
            x = tab[y][b]
            d1[x][L + y] -= 1
            d2[x][y] += 1
    return d1, d2


# =============================================================================
# 2. Exact F_p Rank, Exact Z/p^eZ Prime-Power Smith Elimination, & Q-RREF
# =============================================================================

def fp_rank_dense(mat: list[list[int]], p: int) -> int:
    """Dense Gauss-Jordan rank over finite field F_p (p prime)."""
    m = len(mat)
    n = len(mat[0])
    A = [[v % p for v in row] for row in mat]
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = -1
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv < 0:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        inv_pv = pow(A[r][c], p - 2, p)
        row_r = A[r]
        for j in range(c, n):
            row_r[j] = (row_r[j] * inv_pv) % p
        for i in range(r + 1, m):
            f = A[i][c]
            if f != 0:
                ri = A[i]
                for j in range(c, n):
                    ri[j] = (ri[j] - f * row_r[j]) % p
        r += 1
    return r


def _vp(x: int, p: int) -> int:
    v = 0
    while x > 0 and x % p == 0:
        x //= p
        v += 1
    return v


def prime_power_smith_zpe(mat: list[list[int]], p: int, e: int) -> list[int]:
    """Independent dense Smith elimination directly over the finite PIR Z / p^e Z.

    Returns the sorted list of non-unit prime-power elementary divisors p^a
    with 1 <= a < e (i.e., exact p-primary torsion of the cokernel, provided
    e strictly exceeds the maximum p-adic valuation of every non-zero invariant
    factor). Zero integer swell: every entry stays strictly in [0, p^e - 1].
    """
    mod = p ** e
    m = len(mat)
    n = len(mat[0])
    if m > n:
        A = [[mat[i][j] % mod for i in range(m)] for j in range(n)]
        m, n = n, m
    else:
        A = [[v % mod for v in row] for row in mat]

    exponents: list[int] = []
    k = 0
    while k < m and k < n:
        best_v = e
        best_pos = None
        for i in range(k, m):
            row = A[i]
            for j in range(k, n):
                val = row[j]
                if val != 0:
                    vp_val = _vp(val, p)
                    if vp_val < best_v:
                        best_v = vp_val
                        best_pos = (i, j)
                        if vp_val == 0:
                            break
            if best_v == 0:
                break
        if best_pos is None:
            break
        pi, pj = best_pos
        if pi != k:
            A[k], A[pi] = A[pi], A[k]
        if pj != k:
            for i in range(k, m):
                A[i][k], A[i][pj] = A[i][pj], A[i][k]

        pa = p ** best_v
        unit = (A[k][k] // pa) % mod
        # Invert unit mod p^e via Euler phi(p^e) = p^{e-1}*(p-1)
        inv_unit = pow(unit, (p ** (e - 1)) * (p - 1) - 1, mod)
        row_k = A[k]
        for j in range(k, n):
            row_k[j] = (row_k[j] * inv_unit) % mod
        _need(row_k[k] == pa % mod, "Z/p^eZ unit normalization failed")

        # Every entry in row k and col k is divisible by pa because best_v is minimal!
        for i in range(k + 1, m):
            val = A[i][k]
            if val != 0:
                _need(val % pa == 0, "Z/p^eZ minimality invariant violated in col")
                q = (val // pa) % mod
                ri = A[i]
                for j in range(k, n):
                    ri[j] = (ri[j] - q * row_k[j]) % mod
        # Clear row k (equivalent to unimodular col ops; col k below k is already 0!)
        for j in range(k + 1, n):
            _need(row_k[j] % pa == 0, "Z/p^eZ minimality invariant violated in row")
            row_k[j] = 0

        if best_v > 0:
            exponents.append(pa)
        k += 1

    exponents.sort()
    return exponents


def q_rank_fraction_rref(mat: list[list[int]]) -> int:
    """Exact rational RREF rank using fractions.Fraction (for small/medium verification)."""
    m = len(mat)
    n = len(mat[0])
    A = [[Fraction(v) for v in row] for row in mat]
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = -1
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv < 0:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        row_r = [x / pv for x in A[r]]
        A[r] = row_r
        for i in range(r + 1, m):
            f = A[i][c]
            if f != 0:
                ri = A[i]
                for j in range(c, n):
                    ri[j] -= f * row_r[j]
        r += 1
    return r


def _prime_factors(n: int) -> dict[int, int]:
    out: dict[int, int] = {}
    d = 2
    x = n
    while d * d <= x:
        while x % d == 0:
            out[d] = out.get(d, 0) + 1
            x //= d
        d = 3 if d == 2 else d + 2
    if x > 1:
        out[x] = out.get(x, 0) + 1
    return out


# =============================================================================
# 3. Full Independent Cross-Check Against Primary Audit Output
# =============================================================================

BASE_PRIMES: tuple[int, ...] = (2, 3, 5, 7, 11, 13, 17, 19, 23)


def verify_code_against_oracle(rec: dict[str, object], run_q_rref: bool = False) -> dict[str, object]:
    """Independently cross-check a single code record from z_snf_torsion_audit."""
    name = str(rec["name"])
    family = str(rec["family"])
    params_list: list[int] = rec["params"]  # type: ignore[assignment]
    params = (int(params_list[0]), int(params_list[1]), int(params_list[2]))
    sa = tuple(int(x) for x in rec["sa"])  # type: ignore[attr-defined]
    sb = tuple(int(x) for x in rec["sb"])  # type: ignore[attr-defined]
    d1, d2 = _indep_boundaries(family, params, sa, sb)
    n_qubits = len(d1[0])
    _need(n_qubits == int(rec["n"]), f"{name}: oracle n mismatch")

    # 1. Verify Q-rank via large prime p = 1000003 (and exact Fraction RREF when requested)
    snf1: list[int] = rec["snf_d1"]  # type: ignore[assignment]
    snf2: list[int] = rec["snf_d2"]  # type: ignore[assignment]
    r1_lp = fp_rank_dense(d1, 1000003)
    r2_lp = fp_rank_dense(d2, 1000003)
    _need(r1_lp == len(snf1) and r2_lp == len(snf2), f"{name}: oracle large-prime rank mismatch")
    if run_q_rref:
        _need(q_rank_fraction_rref(d1) == len(snf1), f"{name}: exact Q-RREF d1 rank mismatch")
        _need(q_rank_fraction_rref(d2) == len(snf2), f"{name}: exact Q-RREF d2 rank mismatch")

    # 2. Collect all primes to check (base primes + every prime dividing any SNF factor)
    tor0: list[int] = rec["tor_h0"]  # type: ignore[assignment]
    tor1: list[int] = rec["tor_h1"]  # type: ignore[assignment]
    max_exp_by_p: dict[int, int] = {}
    for s in tor0 + tor1:
        for p, e in _prime_factors(s).items():
            if e > max_exp_by_p.get(p, 0):
                max_exp_by_p[p] = e

    check_primes = sorted(set(BASE_PRIMES) | set(max_exp_by_p.keys()))
    k_q = int(rec["k_q"])

    # 3. Verify UCT at EVERY prime p in check_primes
    for p in check_primes:
        r1_p = fp_rank_dense(d1, p)
        r2_p = fp_rank_dense(d2, p)
        k_p = n_qubits - r1_p - r2_p
        rk_p_0 = sum(1 for s in tor0 if s % p == 0)
        rk_p_1 = sum(1 for s in tor1 if s % p == 0)
        _need(
            k_p == k_q + rk_p_0 + rk_p_1,
            f"{name}: oracle UCT failed at p={p} (k_p={k_p}, expected {k_q + rk_p_0 + rk_p_1})",
        )

    # 4. Verify COMPLETE exact prime-power elementary divisors via Z / p^e Z elimination
    ed0_oracle: list[int] = []
    ed1_oracle: list[int] = []
    for p, max_e in sorted(max_exp_by_p.items()):
        e_lift = max_e + 2
        ed0_p = prime_power_smith_zpe(d1, p, e_lift)
        ed1_p = prime_power_smith_zpe(d2, p, e_lift)
        ed0_oracle.extend(ed0_p)
        ed1_oracle.extend(ed1_p)
    ed0_oracle.sort()
    ed1_oracle.sort()
    _need(ed0_oracle == rec["ed_h0"], f"{name}: oracle Z/p^eZ ed_h0 mismatch ({ed0_oracle} != {rec['ed_h0']})")
    _need(ed1_oracle == rec["ed_h1"], f"{name}: oracle Z/p^eZ ed_h1 mismatch ({ed1_oracle} != {rec['ed_h1']})")

    return {
        "name": name,
        "primes_checked": len(check_primes),
        "prime_power_groups_verified": len(max_exp_by_p),
        "q_rref_verified": run_q_rref,
    }


def verify_pfl77_against_oracle(pfl_mat: list[list[int]], pfl_rec: dict[str, object]) -> dict[str, object]:
    """Independently verify the PFL77 pairing-complex witness via F_p UCT jump
    (dim = 2 for p in {2, 3, 5, 7, 11, 13, 17, 19} vs dim = 4 at p = 23) and
    exact Z/23^3 Z Smith elimination.
    """
    cols = len(pfl_mat[0])
    dims_by_p: dict[int, int] = {}
    for p in BASE_PRIMES:
        rk = fp_rank_dense(pfl_mat, p)
        dims_by_p[p] = cols - rk
        expected = 4 if p == 23 else 2
        _need(dims_by_p[p] == expected, f"PFL77 oracle dim mod {p} = {dims_by_p[p]} != {expected}")
    ed_23 = prime_power_smith_zpe(pfl_mat, 23, 3)
    _need(ed_23 == [23, 23], f"PFL77 oracle Z/23^3Z divisors = {ed_23} != [23, 23]")
    _need(int(pfl_rec["free_rank"]) == 2 and pfl_rec["torsion_factors"] == [23, 23], "PFL77 record mismatch")
    return {"dims_by_p": dims_by_p, "z_mod_23_cubed_divisors": ed_23}


def run_independent_oracle(audit_out: dict[str, object], pfl_mat: list[list[int]]) -> dict[str, object]:
    catalog: list[dict[str, object]] = audit_out["catalog"]  # type: ignore[assignment]
    seps: list[dict[str, object]] = audit_out["separation_witnesses"]  # type: ignore[assignment]
    cat_checks = [
        verify_code_against_oracle(rec, run_q_rref=(int(rec["n"]) <= 72))
        for rec in catalog
    ]
    sep_checks = [verify_code_against_oracle(rec, run_q_rref=True) for rec in seps]
    pfl_check = verify_pfl77_against_oracle(pfl_mat, audit_out["pfl77_witness"])  # type: ignore[arg-type]
    return {
        "catalog_verified": len(cat_checks),
        "separation_verified": len(sep_checks),
        "q_rref_verified_count": sum(1 for c in cat_checks + sep_checks if c["q_rref_verified"]),
        "pfl77_oracle": pfl_check,
    }
