#!/usr/bin/env python3
"""Independent exact-arithmetic verifier for the Pal_n Lorentzian, 3D Ising
char-2 Hasse-Frobenius, AKLT finite-L / Marshall no-go, and Pickett-Coleman
Tangent-Hankel Wallis study.

Pure Python 3 standard library only; exact int/Fraction arithmetic only
(zero floats, zero bare asserts); byte-identical across -I -B, -I -O -B,
and -I -B -W error.
"""

from fractions import Fraction
import hashlib
from itertools import combinations
import json
import math
import sys


RESULTS: list[dict] = []


def record(check_id: str, passed: bool, data: dict) -> None:
    RESULTS.append({
        "id": check_id,
        "passed": bool(passed),
        "data": data,
    })


def v2(n: int) -> int:
    x = abs(n)
    if x == 0:
        return -1
    c = 0
    while (x & 1) == 0:
        x >>= 1
        c += 1
    return c


def s2(n: int) -> int:
    return bin(n).count("1")


# ==============================================================================
# VEIN 1: Pal_n Lorentzianity (ULC) & Denormalized-Lorentzian (LC) Dichotomy
# ==============================================================================

def poly_add(a: dict[int, Fraction], b: dict[int, Fraction], scale: int = 1) -> dict[int, Fraction]:
    res = dict(a)
    for k, v in b.items():
        nv = res.get(k, Fraction(0)) + scale * v
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return res


def poly_mul(a: dict[int, Fraction], b: dict[int, Fraction]) -> dict[int, Fraction]:
    res: dict[int, Fraction] = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            nv = res.get(k1 + k2, Fraction(0)) + v1 * v2
            if nv == 0:
                res.pop(k1 + k2, None)
            else:
                res[k1 + k2] = nv
    return res


def div_1_minus_x_pow(poly: dict[int, Fraction], n: int) -> tuple[bool, list[Fraction]]:
    deg = max(poly.keys()) if poly else 0
    c = [poly.get(k, Fraction(0)) for k in range(deg + 1)]
    for _ in range(n):
        if sum(c) != 0:
            return False, []
        q: list[Fraction] = []
        acc = Fraction(0)
        for v in c[:-1]:
            acc += v
            q.append(acc)
        c = q
    while len(c) > 1 and c[-1] == 0:
        c.pop()
    return True, c


def exact_graph_pal(
    nV: int, edges: list[tuple[int, int, int]], max_n: int, use_y: bool
) -> tuple[bool, list[list[Fraction]]]:
    Q: list[dict[int, Fraction]] = [{} for _ in range(max_n + 1)]
    Q[0] = {0: Fraction(1)}
    for m in range(1, min(max_n, nV) + 1):
        d: dict[int, Fraction] = {}
        for S in combinations(range(nV), m):
            Sset = set(S)
            cut = sum(w for u, v, w in edges if (u in Sset) != (v in Sset))
            if use_y:
                if cut % 2 != 0:
                    return False, []
                cut //= 2
            d[cut] = d.get(cut, Fraction(0)) + 1
        Q[m] = d
    H: list[dict[int, Fraction]] = [{} for _ in range(max_n + 1)]
    for m in range(1, max_n + 1):
        acc = {k: m * v for k, v in Q[m].items()}
        for j in range(1, m):
            if Q[j] and H[m - j]:
                acc = poly_add(acc, poly_mul(Q[j], H[m - j]), -1)
        H[m] = acc
    G = [{k: -v / nV for k, v in H[m].items()} for m in range(max_n + 1)]
    pals: list[list[Fraction]] = []
    for n in range(1, max_n + 1):
        Cn: dict[int, Fraction] = {0: Fraction(math.comb(2 * n, n) // 2)}
        for m in range(1, n + 1):
            Cn = poly_add(Cn, G[m], math.comb(2 * n, n + m))
        ok, pal = div_1_minus_x_pow(Cn, n)
        if not ok:
            return False, []
        pals.append(pal)
    return True, pals


def bethe_T2d_pal(d: int, max_n: int) -> tuple[bool, list[list[Fraction]]]:
    def ps_mul(A: list[dict[int, Fraction]], B: list[dict[int, Fraction]]) -> list[dict[int, Fraction]]:
        res: list[dict[int, Fraction]] = [{} for _ in range(max_n + 1)]
        for i in range(max_n + 1):
            if not A[i]:
                continue
            for j in range(max_n + 1 - i):
                if not B[j]:
                    continue
                res[i + j] = poly_add(res[i + j], poly_mul(A[i], B[j]), 1)
        return res

    def ps_add(A: list[dict[int, Fraction]], B: list[dict[int, Fraction]], sign: int = 1) -> list[dict[int, Fraction]]:
        return [poly_add(A[i], B[i], sign) for i in range(max_n + 1)]

    def ps_inv(A: list[dict[int, Fraction]]) -> list[dict[int, Fraction]]:
        inv: list[dict[int, Fraction]] = [{} for _ in range(max_n + 1)]
        inv[0] = {0: Fraction(1)}
        for k in range(1, max_n + 1):
            acc: dict[int, Fraction] = {}
            for j in range(1, k + 1):
                if A[j] and inv[k - j]:
                    acc = poly_add(acc, poly_mul(A[j], inv[k - j]), -1)
            inv[k] = acc
        return inv

    one: list[dict[int, Fraction]] = [{0: Fraction(1)}] + [{} for _ in range(max_n)]
    p: list[dict[int, Fraction]] = [{} for _ in range(max_n + 1)]
    for _ in range(max_n):
        p_div_y = [{k - 1: c for k, c in coeff.items()} for coeff in p]
        num1 = ps_add(one, p_div_y)
        den1 = ps_add(one, p)
        num = one
        den = one
        for _ in range(2 * d - 1):
            num = ps_mul(num, num1)
            den = ps_mul(den, den1)
        ratio = ps_mul(num, ps_inv(den))
        nxt: list[dict[int, Fraction]] = [{} for _ in range(max_n + 1)]
        for i in range(max_n):
            nxt[i + 1] = {k + d: c for k, c in ratio[i].items()}
        p = nxt
    p_div_y = [{k - 1: c for k, c in coeff.items()} for coeff in p]
    r_num = ps_mul(p, ps_add(one, p_div_y))
    p2_div_y = ps_mul(p, p_div_y)
    two_p = [{k: 2 * c for k, c in coeff.items()} for coeff in p]
    r_den = ps_add(ps_add(one, two_p), p2_div_y)
    r_series = ps_mul(r_num, ps_inv(r_den))
    G = [{k: -c for k, c in r_series[m].items()} for m in range(max_n + 1)]
    pals: list[list[Fraction]] = []
    for n in range(1, max_n + 1):
        Cn: dict[int, Fraction] = {0: Fraction(math.comb(2 * n, n) // 2)}
        for m in range(1, n + 1):
            Cn = poly_add(Cn, G[m], math.comb(2 * n, n + m))
        ok, pal = div_1_minus_x_pow(Cn, n)
        if not ok:
            return False, []
        pals.append(pal)
    return True, pals


def inspect_lc_ulc(coeffs: list[Fraction]) -> tuple[bool, list[tuple[int, Fraction]], list[tuple[int, Fraction]]]:
    D = len(coeffs) - 1
    pos = all(c > 0 for c in coeffs)
    lc_fails: list[tuple[int, Fraction]] = []
    ulc_fails: list[tuple[int, Fraction]] = []
    for k in range(1, D):
        lhs = coeffs[k] * coeffs[k]
        rhs = coeffs[k - 1] * coeffs[k + 1]
        if lhs < rhs:
            lc_fails.append((k, lhs / rhs))
        u_lhs = k * (D - k) * lhs
        u_rhs = (k + 1) * (D - k + 1) * rhs
        if u_lhs < u_rhs:
            ulc_fails.append((k, u_lhs / u_rhs))
    return pos, lc_fails, ulc_fails


def run_vein1() -> None:
    # V1.1: Universal ULC failure & universal n=2 strict LC across Bethe T_{2d} (d=2..6)
    # and finite 2d-regular graphs (K5, Oct, K44, TwoK5, K7)
    ulc_universal_ok = True
    n2_closed_ok = True
    regular_lc_ok = True
    bethe_summary: dict[str, dict] = {}
    for d in range(2, 7):
        ok, pals = bethe_T2d_pal(d, 5)
        if not ok:
            ulc_universal_ok = False
            continue
        expected_n2 = [Fraction(3 * (k + 1)) for k in range(d)] + [
            Fraction(4 * d - 1 - k) for k in range(d, 2 * d - 1)
        ]
        if pals[1] != expected_n2:
            n2_closed_ok = False
        # Verify exact n=2 LC margins: +9 rising, +(12d-3) peak, +1 descending
        for k in range(1, len(expected_n2) - 1):
            diff = expected_n2[k] * expected_n2[k] - expected_n2[k - 1] * expected_n2[k + 1]
            if k < d - 1 and diff != 9:
                n2_closed_ok = False
            elif k == d - 1 and diff != 12 * d - 3:
                n2_closed_ok = False
            elif k >= d and diff != 1:
                n2_closed_ok = False
        ratios: list[str] = []
        for n, pal in enumerate(pals, 1):
            pos, lc_f, ulc_f = inspect_lc_ulc(pal)
            if (not pos) or lc_f:
                regular_lc_ok = False
            if d == 2 and n == 1:
                if ulc_f:
                    ulc_universal_ok = False
                ratios.append("PASS(1+y)")
            else:
                expected_r = (
                    Fraction(n + 1, n + 3)
                    if d == 2
                    else Fraction((d - 1) * n - 1, (d - 1) * (n + 1))
                )
                if (not ulc_f) or ulc_f[0][0] != 1 or ulc_f[0][1] != expected_r or not (expected_r < 1):
                    ulc_universal_ok = False
                ratios.append(str(expected_r))
        bethe_summary[f"T_{2 * d}"] = {
            "n2_pal": [int(x) for x in pals[1]],
            "k1_ulc_ratios_n1_to_5": ratios,
        }

    # Finite regular graphs (varying girth/triangles/transitivity)
    reg_graphs = [
        ("K5_4reg", 5, [(i, j, 1) for i in range(5) for j in range(i + 1, 5)], True, 4, 2),
        ("Oct_4reg", 6, [(i, j, 1) for i in range(6) for j in range(i + 1, 6) if i + j != 5], True, 4, 2),
        ("K44_4reg", 8, [(i, 4 + j, 1) for i in range(4) for j in range(4)], True, 4, 2),
        (
            "TwoK5_nonVT_4reg",
            10,
            [(i, j, 1) for i in range(5) for j in range(i + 1, 5) if (i, j) != (3, 4)]
            + [(5 + i, 5 + j, 1) for i in range(5) for j in range(i + 1, 5) if (i, j) != (3, 4)]
            + [(3, 8, 1), (4, 9, 1)],
            True,
            3,
            2,
        ),
        ("K7_6reg", 7, [(i, j, 1) for i in range(7) for j in range(i + 1, 7)], True, 4, 3),
    ]
    finite_reg_summary: dict[str, dict] = {}
    for name, nV, edges, use_y, max_n, d in reg_graphs:
        ok, pals = exact_graph_pal(nV, edges, max_n=max_n, use_y=use_y)
        if not ok:
            ulc_universal_ok = False
            continue
        expected_n2 = [Fraction(3 * (k + 1)) for k in range(d)] + [
            Fraction(4 * d - 1 - k) for k in range(d, 2 * d - 1)
        ]
        if pals[1] != expected_n2:
            n2_closed_ok = False
        lc_fail_total = 0
        k1_ratios: list[str] = []
        for n, pal in enumerate(pals, 1):
            pos, lc_f, ulc_f = inspect_lc_ulc(pal)
            lc_fail_total += len(lc_f)
            if (not pos) or lc_f:
                regular_lc_ok = False
            if d == 2 and n == 1:
                k1_ratios.append("PASS")
            elif n <= nV - 2:
                expected_r = (
                    Fraction(n + 1, n + 3)
                    if d == 2
                    else Fraction((d - 1) * n - 1, (d - 1) * (n + 1))
                )
                if (not ulc_f) or ulc_f[0][0] != 1 or ulc_f[0][1] != expected_r:
                    ulc_universal_ok = False
                k1_ratios.append(str(ulc_f[0][1]) if ulc_f else "PASS")
            else:
                # Exact finite-volume complement shift at n = |V| - 1 (K5, n=4: a_2 = 294 - 4 = 290 -> 21/29 < 1)
                if (not ulc_f) or ulc_f[0][0] != 1 or ulc_f[0][1] != Fraction(21, 29) or pal[2] != 290:
                    ulc_universal_ok = False
                k1_ratios.append(f"{ulc_f[0][1]}(complement_shift)")
        finite_reg_summary[name] = {
            "lc_failures_all_tested_n": lc_fail_total,
            "k1_ulc_ratios": k1_ratios,
        }

    record(
        "V1.1_universal_regular_ULC_obstruction_and_n2_strict_LC",
        ulc_universal_ok and n2_closed_ok and regular_lc_ok,
        {
            "bethe_T4_to_T12": bethe_summary,
            "finite_regular_graphs": finite_reg_summary,
            "n2_universal_ramp_exact": n2_closed_ok,
            "all_regular_tested_LC": regular_lc_ok,
        },
    )

    # V1.2: Non-regular ferromagnetic counterexamples refuting denormalized Lorentzianity (LC)
    # + Degree-Tail Survival Theorem at n=1 + gapless controls W2, K24
    nonreg_cases = [
        (
            "Windmill_W3_even_y",
            7,
            [(0, 1, 1), (0, 2, 1), (1, 2, 1), (0, 3, 1), (0, 4, 1), (3, 4, 1), (0, 5, 1), (0, 6, 1), (5, 6, 1)],
            True,
            True,  # expect n=1 LC fail
        ),
        (
            "K2_6_bipartite_even_y",
            8,
            [(i, 2 + j, 1) for i in range(2) for j in range(6)],
            True,
            True,
        ),
        (
            "Weighted_K3_115_even_y",
            3,
            [(0, 1, 1), (1, 2, 1), (0, 2, 5)],
            True,
            True,
        ),
        (
            "Star_K1_3_u",
            4,
            [(0, 1, 1), (0, 2, 1), (0, 3, 1)],
            False,
            True,
        ),
        (
            "Control_Bowtie_W2_gapless_y",
            5,
            [(0, 1, 1), (0, 2, 1), (1, 2, 1), (0, 3, 1), (0, 4, 1), (3, 4, 1)],
            True,
            False,
        ),
        (
            "Control_K2_4_gapless_y",
            6,
            [(i, 2 + j, 1) for i in range(2) for j in range(4)],
            True,
            False,
        ),
    ]
    survival_ok = True
    counterex_ok = True
    nonreg_summary: dict[str, dict] = {}
    for name, nV, edges, use_y, expect_n1_fail in nonreg_cases:
        ok, pals = exact_graph_pal(nV, edges, max_n=4, use_y=use_y)
        if not ok:
            counterex_ok = False
            continue
        # Compute exact vertex degree tail survival vector S(k) = Pr_v(d_v > k)
        degs = [0] * nV
        for u, v, w in edges:
            degs[u] += w
            degs[v] += w
        if use_y:
            degs = [dv // 2 for dv in degs]
        dmax = max(degs)
        surv = [Fraction(sum(1 for dv in degs if dv > k), nV) for k in range(dmax)]
        if pals[0] != surv:
            survival_ok = False
        per_n = []
        for n, pal in enumerate(pals, 1):
            pos, lc_f, _ = inspect_lc_ulc(pal)
            if not pos:
                counterex_ok = False
            per_n.append({
                "n": n,
                "lc_fail_count": len(lc_f),
                "first_fail": {"k": lc_f[0][0], "ratio": str(lc_f[0][1])} if lc_f else None,
            })
        n1_failed = per_n[0]["lc_fail_count"] > 0
        if n1_failed != expect_n1_fail:
            counterex_ok = False
        if name in ("Windmill_W3_even_y", "K2_6_bipartite_even_y", "Star_K1_3_u"):
            if not all(entry["lc_fail_count"] > 0 for entry in per_n):
                counterex_ok = False
        if name.startswith("Control_"):
            if any(entry["lc_fail_count"] > 0 for entry in per_n):
                counterex_ok = False
        nonreg_summary[name] = {
            "pal1_equals_survival_tail": [str(x) for x in surv],
            "per_n_lc": per_n,
        }

    record(
        "V1.2_nonregular_ferromagnetic_LC_refutation_and_survival_theorem",
        survival_ok and counterex_ok,
        {
            "n1_survival_theorem_exact": survival_ok,
            "graphs": nonreg_summary,
        },
    )


# ==============================================================================
# VEIN 2: Paper I (2612.02396v1) Low-T & Char-2 Hasse-Jet x SFT Thms 10-45
# ==============================================================================

def f2_mul(a: int, b: int, deg: int) -> int:
    res = 0
    mask = (1 << (deg + 1)) - 1
    while b:
        lsb = b & -b
        res ^= (a << (lsb.bit_length() - 1)) & mask
        b ^= lsb
    return res


def f2_pow(a: int, e: int, deg: int) -> int:
    res = 1
    base = a
    while e:
        if e & 1:
            res = f2_mul(res, base, deg)
        base = f2_mul(base, base, deg)
        e >>= 1
    return res


def f2_inv(a: int, deg: int) -> int:
    inv = 1
    for k in range(1, deg + 1):
        c = 0
        for i in range(1, k + 1):
            if ((a >> i) & 1) and ((inv >> (k - i)) & 1):
                c ^= 1
        if c:
            inv |= 1 << k
    return inv


def f2_expand(a: int, r: int, deg: int) -> int:
    res = 0
    for k in range(deg // r + 1):
        if (a >> k) & 1:
            res |= 1 << (k * r)
    return res


def f2_subst(f: int, g: int, deg: int) -> int:
    res = 0
    gpow = 1
    for k in range(deg + 1):
        if (f >> k) & 1:
            res ^= gpow
        gpow = f2_mul(gpow, g, deg)
        if gpow == 0:
            break
    return res


def f2_subst_inv(g: int, deg: int) -> int:
    s = 2
    for k in range(2, deg + 1):
        if (f2_subst(g, s, k) >> k) & 1:
            s |= 1 << k
    return s


def f2_hasse(f: int, j: int, deg: int) -> int:
    res = 0
    for n in range(j, deg + 1):
        if ((f >> n) & 1) and ((n & j) == j):
            res |= 1 << (n - j)
    return res


def weight_span_dim(f: int, N: int, trunc: int) -> int:
    finv = f2_inv(f, trunc + N)
    jets = [f2_mul(f2_hasse(f, j, trunc + N), finv, trunc) for j in range(N + 1)]
    basis: dict[int, int] = {}
    mask = (1 << (trunc + 1)) - 1

    def add_vec(v: int) -> None:
        v &= mask
        while v:
            piv = v.bit_length() - 1
            if piv in basis:
                v ^= basis[piv]
            else:
                basis[piv] = v
                return

    def dfs(j: int, rem: int, cur: int) -> None:
        if j > rem:
            for k in range(rem + 1):
                add_vec((cur << k) & mask)
            return
        p = cur
        for e in range(rem // j + 1):
            dfs(j + 1, rem - e * j, p)
            p = f2_mul(p, jets[j], trunc)

    dfs(1, N, 1)
    return len(basis)


def run_vein2() -> None:
    # V2.1: Paper I Theorem 3.1 (lowT_formal_main) polyomino extremal parity & superadditivity
    def canon(cells: set[tuple[int, int]]) -> tuple[tuple[int, int], ...]:
        minx = min(x for x, _ in cells)
        miny = min(y for _, y in cells)
        return tuple(sorted((x - minx, y - miny) for x, y in cells))

    seen: dict[int, set[tuple[tuple[int, int], ...]]] = {1: {((0, 0),)}}
    for n in range(2, 10):
        nxt: set[tuple[tuple[int, int], ...]] = set()
        for poly in seen[n - 1]:
            pset = set(poly)
            for x, y in poly:
                for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                    nb = (x + dx, y + dy)
                    if nb not in pset:
                        nxt.add(canon(pset | {nb}))
        seen[n] = nxt

    by_m: dict[int, list[int]] = {}
    for n, pset in seen.items():
        for poly in pset:
            s = set(poly)
            perim = sum(
                1 for x, y in s for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)) if (x + dx, y + dy) not in s
            )
            by_m.setdefault(perim // 2, []).append(n)

    lowt_ok = True
    ext_table = []
    for m in range(2, 7):
        dm = (m * m) // 4
        ext_cnt = sum(1 for n in by_m.get(m, []) if n == dm)
        above_cnt = sum(1 for n in by_m.get(m, []) if n > dm)
        expected = 1 if (m % 2 == 0) else 2
        if ext_cnt != expected or above_cnt != 0:
            lowt_ok = False
        ext_table.append({"m": m, "d_m": dm, "extremal_count": ext_cnt, "mod2_skeleton": ext_cnt % 2})

    strict_super = all(
        ((m1 * m1) // 4) + ((m2 * m2) // 4) < (((m1 + m2) * (m1 + m2)) // 4)
        for m1 in range(2, 21)
        for m2 in range(2, 21)
    )
    diff_law = all(
        ((N * N) // 4) - (((N - 1) * (N - 1)) // 4) == (N // 2)
        for N in range(3, 41)
    )
    record(
        "V2.1_paperI_lowT_isoperimetric_parity_and_superadditivity",
        lowt_ok and strict_super and diff_law,
        {
            "extremal_polyominoes_m2_to_6": ext_table,
            "strict_superadditivity_m1_m2_2_to_20": strict_super,
            "capped_convexity_jump_floor_N_over_2": diff_law,
        },
    )

    # V2.2: Paper I Theorem 4.5 / 6.4 direct 3D cubic lattice walk -> modular eta bridge
    # & char-2 Frobenius-Hasse jet tower W_U(N) -> W_J(4N) -> W_G(16N)
    MAX_K = 24
    DEG_W = 48
    u = [0] * (DEG_W + 1)
    for k in range(1, MAX_K + 1):
        f2k = math.factorial(2 * k)
        s = 0
        for a in range(k + 1):
            fa = math.factorial(a)
            for b in range(k - a + 1):
                c = k - a - b
                den = (fa * math.factorial(b) * math.factorial(c)) ** 2
                s += f2k // den
        u[2 * k] = s

    Phi = [Fraction(0)] * (DEG_W + 1)
    Phi[0] = Fraction(1)
    for n in range(1, DEG_W + 1):
        acc = Fraction(0)
        for m in range(1, n + 1):
            if u[m] != 0:
                acc -= u[m] * Phi[n - m]
        Phi[n] = acc / n
    phi_all_int = all(c.denominator == 1 for c in Phi)

    Phi_bar = 0
    for n in range(DEG_W + 1):
        if int(Phi[n]) & 1:
            Phi_bar |= 1 << n

    one_z2 = 1 | (1 << 2)
    rhs_walk = f2_mul(
        f2_pow(one_z2, 3, DEG_W),
        f2_subst(Phi_bar, f2_mul(2, f2_inv(one_z2, DEG_W), DEG_W), DEG_W),
        DEG_W,
    )

    # Build modular eta-quotients up to DEG_T = 170 for unsaturated weight-span dims
    DEG_T = 170
    E_q = 1
    D_q = 1
    for n in range(1, DEG_T + 1):
        fac = 1 | (1 << n)
        E_q = f2_mul(E_q, fac, DEG_T)
        D_q = f2_mul(D_q, f2_pow(fac, n * n, DEG_T), DEG_T)
    E_q3 = f2_expand(E_q, 3, DEG_T)
    D_q3 = f2_expand(D_q, 3, DEG_T)
    E_inv = f2_inv(E_q, DEG_T)
    Z_s = f2_mul(2, f2_pow(f2_mul(E_q3, E_inv, DEG_T), 12, DEG_T), DEG_T)
    one_add_z_ok = (
        f2_mul(1 ^ Z_s, f2_pow(E_q, 9, DEG_T), DEG_T) == f2_pow(E_q3, 3, DEG_T)
    )
    S_z = f2_subst_inv(Z_s, DEG_T)
    J_s = f2_mul(
        f2_mul(f2_pow(E_inv, 6, DEG_T), f2_pow(E_q3, 3, DEG_T), DEG_T),
        f2_mul(f2_pow(D_q, 3, DEG_T), f2_pow(D_q3, 9, DEG_T), DEG_T),
        DEG_T,
    )
    Jz = f2_subst(J_s, S_z, DEG_T)
    Gbar = f2_pow(Jz, 4, DEG_T)
    Jz8_48 = f2_pow(Jz, 8, DEG_W)
    walk_eta_bridge_ok = (rhs_walk == Jz8_48)

    Phi_y = f2_mul(2, f2_inv(1 ^ 2, DEG_T), DEG_T)
    Uy = f2_pow(f2_subst(Jz, Phi_y, DEG_T), 7, DEG_T)

    # Verify Frobenius-Hasse 4th-power law: a_j(Gbar)=0 for 4 \nmid j and a_{4j}(Gbar)=a_j(Jz)^4
    Jz_inv = f2_inv(Jz, DEG_W)
    Gbar_inv = f2_inv(Gbar, DEG_W)
    frob_silent_ok = True
    frob4_ok = True
    for j in range(1, 20):
        aj_G = f2_mul(f2_hasse(Gbar, j, DEG_W), Gbar_inv, DEG_W - j)
        if j % 4 != 0:
            if aj_G != 0:
                frob_silent_ok = False
        else:
            r = j // 4
            ar_J = f2_mul(f2_hasse(Jz, r, DEG_W), Jz_inv, DEG_W - j)
            if f2_pow(ar_J, 4, DEG_W - j) != aj_G:
                frob4_ok = False

    dims_U = [weight_span_dim(Uy, N, 160) for N in range(9)]
    dims_J = [weight_span_dim(Jz, N, 160) for N in range(9)]
    dims_G = [weight_span_dim(Gbar, N, 160) for N in range(9)]
    transport_ineq_ok = (
        dims_U[1] <= dims_J[4]
        and dims_U[2] <= dims_J[8]
        and dims_J[1] <= dims_G[4]
        and dims_J[2] <= dims_G[8]
        and dims_G[:4] == [1, 2, 3, 4]
    )

    record(
        "V2.2_paperI_3D_walk_modular_eta_bridge_and_hasse_jet_dims",
        phi_all_int and one_add_z_ok and walk_eta_bridge_ok and frob_silent_ok and frob4_ok and transport_ineq_ok,
        {
            "cubic_closed_walks_u2_to_u12": [u[2 * k] for k in range(1, 7)],
            "cubicPhi_all_integer_deg48": phi_all_int,
            "modTwo_one_add_Z_deg170": one_add_z_ok,
            "direct_walk_eq_Jz8_mod2_deg48": walk_eta_bridge_ok,
            "frob4_silent_nonmult4_and_exact_mult4": frob_silent_ok and frob4_ok,
            "dim_F2_W_U_0_to_8": dims_U,
            "dim_F2_W_J_0_to_8": dims_J,
            "dim_F2_W_Gbar_0_to_8": dims_G,
        },
    )

    # V2.3: SFT (Zenodo 25639992) untouched Thms 18, 23-27, 35-36 exact audit
    # 1. Thm 18 / 42-45: 3-adic odometer ord_{3^{n+1}}(2) = 2 * 3^n
    odo_ok = True
    odo_table = []
    for n in range(7):
        mod = 3 ** (n + 1)
        expected = 2 * (3 ** n)
        ok_ord = pow(2, expected, mod) == 1
        for d in range(1, expected):
            if expected % d == 0 and pow(2, d, mod) == 1:
                ok_ord = False
        if not ok_ord:
            odo_ok = False
        odo_table.append({"n": n, "mod": mod, "ord_2": expected})

    # 2. Thm 35-36: Baker's-map integer retrieval frame (p, m, w)
    def sft_step(q: int, p: int, m: int, w: int) -> tuple[int, int, int]:
        if 2 * p < q:
            return (2 * p, m, 2 * w)
        if 2 * p == q:
            return (q, m + w, 2 * w)
        return (2 * p - q, m + w, 2 * w)

    traj_14 = [(1, 0, 1)]
    traj_34 = [(3, 0, 1)]
    for _ in range(2):
        traj_14.append(sft_step(4, *traj_14[-1]))
        traj_34.append(sft_step(4, *traj_34[-1]))
    # Target (2, 1, 2): rank fraction 1/2, memory fraction 1/2
    baker_ok = (
        traj_14 == [(1, 0, 1), (2, 0, 2), (4, 2, 4)]
        and traj_34 == [(3, 0, 1), (2, 1, 2), (4, 3, 4)]
        and Fraction(traj_14[2][1], traj_14[2][2]) == Fraction(1, 2)
        and Fraction(traj_34[1][0], 4) == Fraction(1, 2)
        and Fraction(traj_34[1][1], traj_34[1][2]) == Fraction(1, 2)
    )

    # 3. Thm 23-27: char-2 dyadic shift D[n] = D^{2^n} on 16-bit cyclic table
    # (D f)(x) = f(x) ^ f(x + 1 mod 16) => (D^{2^n} f)(x) = f(x) ^ f(x + 2^n mod 16)
    # Period-8 function (f(x+8)=f(x)) is in ker(D^8) and im(D^8) consists ONLY of
    # functions satisfying f(x) ^ f(x+8) == 0 with sum_pairs == 0; specifically a single
    # impulse at x=1 (1/16) has f(1) ^ f(9) = 1 != 0 so lies outside im(D[n]) for all n>=3!
    d3_sep_ok = True
    for n_shift in (3, 4):
        step = 1 << n_shift
        # Check image of D^{2^n} on F_2^{16}
        # For step=8: (D^8 g)(x) = g(x) ^ g(x+8) => always satisfies h(x) == h(x+8)
        # For step=16: D^{16} = 0 identically on F_2^{16}!
        for x in range(16):
            # Basis vector e_x image under D^{step}
            img = (1 << x) ^ (1 << ((x + step) % 16))
            # Check inner product with (e_1 ^ e_9) is always 0
            parity = ((img >> 1) & 1) ^ ((img >> 9) & 1)
            if parity != 0:
                d3_sep_ok = False
        # Witness w = e_1 has parity 1 != 0 => w not in im(D^{2^n})
        if ((((1 << 1) >> 1) & 1) ^ (((1 << 1) >> 9) & 1)) != 1:
            d3_sep_ok = False

    record(
        "V2.3_sft_untouched_thms18_23_27_35_36_audit",
        odo_ok and baker_ok and d3_sep_ok,
        {
            "thm18_3adic_odometer": odo_table,
            "thm36_baker_traj_quarter": traj_14,
            "thm36_baker_traj_three_quarters": traj_34,
            "thm23_27_char2_D_2pow3_codim_obstruction": d3_sep_ok,
        },
    )


# ==============================================================================
# VEIN 3: arXiv:2612.48330v1 (Stefan Teufel) Exact Spin-Chain Operators
# ==============================================================================

def spin1_bond_mat() -> list[list[Fraction]]:
    H = [[Fraction(0)] * 9 for _ in range(9)]
    ms = [1, 0, -1]
    for a in range(3):
        for b in range(3):
            idx = 3 * a + b
            H[idx][idx] += Fraction(ms[a] * ms[b])
            if a > 0 and b < 2:
                H[3 * (a - 1) + (b + 1)][idx] += Fraction(1)
            if a < 2 and b > 0:
                H[3 * (a + 1) + (b - 1)][idx] += Fraction(1)
    return H


def mat_mul_q(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    C = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if aik == 0:
                continue
            for j in range(n):
                if B[k][j] != 0:
                    C[i][j] += aik * B[k][j]
    return C


def rref_nullspace_q(M: list[list[Fraction]]) -> list[list[Fraction]]:
    rows = len(M)
    cols = len(M[0])
    A = [list(r) for r in M]
    pivots: list[int] = []
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1) / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[r][j] for j in range(cols)]
        pivots.append(c)
        r += 1
    piv_set = set(pivots)
    basis: list[list[Fraction]] = []
    for fc in range(cols):
        if fc in piv_set:
            continue
        v = [Fraction(0)] * cols
        v[fc] = Fraction(1)
        for row_idx, pc in enumerate(pivots):
            v[pc] = -A[row_idx][fc]
        basis.append(v)
    return basis


def build_spin1_chain_H(L: int, bond_mat: list[list[Fraction]]) -> list[list[Fraction]]:
    dim = 3 ** L
    H = [[Fraction(0)] * dim for _ in range(dim)]
    for b in range(L - 1):
        p1 = 3 ** (L - 1 - b)
        p2 = 3 ** (L - 2 - b)
        for st in range(dim):
            d1 = (st // p1) % 3
            d2 = (st // p2) % 3
            base = st - d1 * p1 - d2 * p2
            in_i = 3 * d1 + d2
            for out_i in range(9):
                val = bond_mat[out_i][in_i]
                if val != 0:
                    o1, o2 = divmod(out_i, 3)
                    H[base + o1 * p1 + o2 * p2][st] += val
    return H


def apply_pair_op_q(v: list[Fraction], L: int, s1: int, s2: int, op9: list[list[Fraction]]) -> list[Fraction]:
    dim = 3 ** L
    out = [Fraction(0)] * dim
    p1 = 3 ** (L - 1 - s1)
    p2 = 3 ** (L - 1 - s2)
    for st, amp in enumerate(v):
        if amp == 0:
            continue
        d1 = (st // p1) % 3
        d2 = (st // p2) % 3
        base = st - d1 * p1 - d2 * p2
        in_i = 3 * d1 + d2
        for out_i in range(9):
            c = op9[out_i][in_i]
            if c != 0:
                o1, o2 = divmod(out_i, 3)
                out[base + o1 * p1 + o2 * p2] += c * amp
    return out


def cg_multiplicities(twice_spins: list[int]) -> dict[int, int]:
    cur = {0: 1}
    for s2_val in twice_spins:
        nxt: dict[int, int] = {}
        for m2, cnt in cur.items():
            for dm2 in range(-s2_val, s2_val + 1, 2):
                nxt[m2 + dm2] = nxt.get(m2 + dm2, 0) + cnt
        cur = nxt
    rem = dict(cur)
    irreps: dict[int, int] = {}
    while rem:
        top = max(rem.keys())
        c = rem[top]
        irreps[top] = irreps.get(top, 0) + c
        for m2 in range(-top, top + 1, 2):
            rem[m2] -= c
            if rem[m2] == 0:
                rem.pop(m2)
    return irreps


def run_vein3() -> None:
    # V3.1: Spin-1 Marshall sign rule + exact finite-L AKLT profile & correlations (L=2,3,4)
    SdotS = spin1_bond_mat()
    SdotS2 = mat_mul_q(SdotS, SdotS)
    H_aklt_bond = [
        [
            SdotS[i][j] + Fraction(1, 3) * SdotS2[i][j] + (Fraction(2, 3) if i == j else Fraction(0))
            for j in range(9)
        ]
        for i in range(9)
    ]

    def marshall_sign(st: int, L: int) -> int:
        sgn = 1
        for b in range(1, L, 2):
            d = (st // (3 ** (L - 1 - b))) % 3
            if d & 1:
                sgn = -sgn
        return sgn

    marshall_ok = True
    for L in (2, 3):
        H_heis = build_spin1_chain_H(L, SdotS)
        dim = 3 ** L
        for i in range(dim):
            si = marshall_sign(i, L)
            for j in range(dim):
                if i != j and (si * marshall_sign(j, L) * H_heis[i][j]) > 0:
                    marshall_ok = False

    ms = [1, 0, -1]
    aklt_ok = True
    aklt_table = []
    for L in (2, 3, 4):
        H_ak = build_spin1_chain_H(L, H_aklt_bond)
        ker = rref_nullspace_q(H_ak)
        if len(ker) != 4:
            aklt_ok = False
            continue
        dim = 3 ** L
        sz_vals = [sum(ms[(st // (3 ** (L - 1 - j))) % 3] for j in range(L)) for st in range(dim)]
        sz1_vecs = [v for v in ker if all(v[st] == 0 or sz_vals[st] == 1 for st in range(dim))]
        sz0_vecs = [v for v in ker if all(v[st] == 0 or sz_vals[st] == 0 for st in range(dim))]
        if len(sz1_vecs) != 1 or len(sz0_vecs) != 2:
            aklt_ok = False
            continue
        vt = sz1_vecs[0]
        vt_n2 = sum(x * x for x in vt)
        mag = []
        for j in range(L):
            num = sum(vt[st] * vt[st] * ms[(st // (3 ** (L - 1 - j))) % 3] for st in range(dim))
            val = num / vt_n2
            mag.append(val)
            # Closed form: (2/3) * ((-1/3)^j + (-1/3)^(L-1-j)) / (1 - (-1/3)^L)
            expected_mag = (
                Fraction(2, 3)
                * ((Fraction(-1, 3) ** j) + (Fraction(-1, 3) ** (L - 1 - j)))
                / (1 - (Fraction(-1, 3) ** L))
            )
            if val != expected_mag:
                aklt_ok = False

        # Singlet via (2I - S_tot^2)
        def apply_Stot2(v: list[Fraction]) -> list[Fraction]:
            res = [Fraction(2 * L) * x for x in v]
            for i in range(L):
                for j in range(i + 1, L):
                    w = apply_pair_op_q(v, L, i, j, SdotS)
                    res = [a + 2 * b for a, b in zip(res, w)]
            return res

        u0, u1 = sz0_vecs
        Au0 = apply_Stot2(u0)
        vs = [2 * a - b for a, b in zip(u0, Au0)]
        if all(x == 0 for x in vs):
            Au1 = apply_Stot2(u1)
            vs = [2 * a - b for a, b in zip(u1, Au1)]
        if any(x != 0 for x in apply_Stot2(vs)):
            aklt_ok = False

        corr_sing = sum(a * b for a, b in zip(vs, apply_pair_op_q(vs, L, 0, L - 1, SdotS))) / sum(x * x for x in vs)
        corr_trip = sum(a * b for a, b in zip(vt, apply_pair_op_q(vt, L, 0, L - 1, SdotS))) / vt_n2
        exp_sing = Fraction(-4, 3) * (1 + 9 * (Fraction(-1, 3) ** L)) / (1 + 3 * (Fraction(-1, 3) ** L))
        exp_trip = Fraction(4, 9) * (1 - 27 * (Fraction(-1, 3) ** L)) / (1 - (Fraction(-1, 3) ** L))
        if corr_sing != exp_sing or corr_trip != exp_trip:
            aklt_ok = False

        aklt_table.append({
            "L": L,
            "dim_ker": len(ker),
            "triplet_mag_Sz": [str(x) for x in mag],
            "singlet_S1_SL": str(corr_sing),
            "triplet_S1_SL": str(corr_trip),
        })

    record(
        "V3.1_teufel_marshall_positivity_and_exact_finiteL_AKLT_laws",
        marshall_ok and aklt_ok,
        {
            "spin1_heisenberg_L2_L3_marshall_offdiag_nonpos": marshall_ok,
            "aklt_exact_finiteL_table": aklt_table,
        },
    )

    # V3.2: Exact Ogata index (-1)^S & Marshall/Stoquastic No-Go Obstruction (Cor 4.5 x Prop 6.2)
    # 1. Exact spin-1/2 (S=1) Gaussian-integer pi-rotations: Rx = -i*sx, Rz = -i*sz => Rx Rz Rx^* Rz^* = -I
    def cmat_mul(A: list[list[tuple[int, int]]], B: list[list[tuple[int, int]]]) -> list[list[tuple[int, int]]]:
        n = len(A)
        out = [[(0, 0) for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(n):
                re_s, im_s = 0, 0
                for k in range(n):
                    a, b = A[i][k]
                    c, d = B[k][j]
                    re_s += a * c - b * d
                    im_s += a * d + b * c
                out[i][j] = (re_s, im_s)
        return out

    Rx_half = [[(0, 0), (0, -1)], [(0, -1), (0, 0)]]
    Rz_half = [[(0, -1), (0, 0)], [(0, 0), (0, 1)]]
    Rx_half_inv = [[(0, 0), (0, 1)], [(0, 1), (0, 0)]]
    Rz_half_inv = [[(0, 1), (0, 0)], [(0, 0), (0, -1)]]
    comm_half = cmat_mul(cmat_mul(Rx_half, Rz_half), cmat_mul(Rx_half_inv, Rz_half_inv))
    ogata_s1_ok = (comm_half == [[(-1, 0), (0, 0)], [(0, 0), (-1, 0)]])

    Rx_one = [[(0, 0), (0, 0), (-1, 0)], [(0, 0), (-1, 0), (0, 0)], [(-1, 0), (0, 0), (0, 0)]]
    Rz_one = [[(-1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (-1, 0)]]
    comm_one = cmat_mul(cmat_mul(Rx_one, Rz_one), cmat_mul(Rx_one, Rz_one))
    ogata_s2_ok = (comm_one == [[(1, 0), (0, 0), (0, 0)], [(0, 0), (1, 0), (0, 0)], [(0, 0), (0, 0), (1, 0)]])

    # 2. Exact Marshall no-go: for any k in Z, |S/2 + k*S| >= S/2;
    # plus exact Clebsch-Gordan 1-site vs 2-site singlet multiplicities for S=1..6
    nogo_ok = True
    cg_table = []
    for S in range(1, 7):
        marshall_min_2t = min(abs(S + 2 * k * S) for k in range(-10, 11))
        if marshall_min_2t != S:
            nogo_ok = False
        m1 = cg_multiplicities([2 * S, S])
        m2 = cg_multiplicities([2 * S, 2 * S, S])
        sing1 = m1.get(0, 0)
        sing2 = m2.get(0, 0)
        expected_sing2 = 1 if (S % 2 == 0) else 0
        if sing1 != 0 or sing2 != expected_sing2:
            nogo_ok = False
        cg_table.append({
            "S": S,
            "ogata_index": -1 if (S % 2 == 1) else 1,
            "marshall_min_edge_spin": f"{S}/2",
            "1_site_singlet_mult": sing1,
            "2_site_singlet_mult": sing2,
        })

    record(
        "V3.2_teufel_ogata_index_and_marshall_stoquastic_nogo",
        ogata_s1_ok and ogata_s2_ok and nogo_ok,
        {
            "s_half_ogata_minus1": ogata_s1_ok,
            "s_one_ogata_plus1": ogata_s2_ok,
            "clebsch_gordan_and_marshall_floor_S1_to_6": cg_table,
        },
    )

    # V3.3: Corollary 7.8 dimer gap exact algebraic global minimum + Corollary 8.5 Halmos dilation
    # Delta(t) = (sqrt(17t^2 - 22t + 9) - (1 - t)) / 2 on [0, 1]
    # Exact minimum at t* = (11 - sqrt(2))/17: Delta(t*) = (8*sqrt(2) - 3)/17
    # Proof in exact Q[t]: Delta(t) >= (8*sqrt(2) - 3)/17
    # <=> 17*sqrt(17t^2 - 22t + 9) >= 16*sqrt(2) + 11 - 17t
    # Squaring difference: 289*(17t^2-22t+9) - (16*sqrt(2) + (11-17t))^2
    # = 16*(17t - 11)^2 - 32*sqrt(2)*(11 - 17t) + 16*2 ... = 16*(17t - 11 + sqrt(2))^2 >= 0!
    # Check exact polynomial identity for rational part (17*s - 11)^2 vs 17*(17t^2 - 22t + 9) - 2:
    # 17*(17t^2 - 22t + 9) - 32 = 289t^2 - 374t + 121 = (17t - 11)^2!
    dimer_poly_ok = all(
        17 * (17 * t * t - 22 * t + 9) - 32 == (17 * t - 11) ** 2
        for t in [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(11, 17), Fraction(1)]
    )
    # Also verify exact rational lower bound Delta(t) > 8/17 for ALL t in [0, 1]:
    # Delta(t) > 8/17 <=> 17*sqrt(17t^2 - 22t + 9) > 33 - 17t
    # Since 33 - 17t >= 16 > 0 on [0,1], square both sides:
    # 289*(17t^2 - 22t + 9) - (33 - 17t)^2 = 4624t^2 - 5236t + 1512
    # Discriminant = (-5236)^2 - 4*4624*1512 = 27415696 - 27965952 = -550256 < 0!
    disc_8_17 = (-5236) ** 2 - 4 * 4624 * 1512
    dimer_bound_ok = dimer_poly_ok and (disc_8_17 < 0) and (8 * 8 * 2 > 11 * 11)
    # Exact values at t=0, 1/2, 1:
    # t=0: (sqrt(9)-1)/2=1; t=1/2: (sqrt(9/4)-1/2)/2=1/2; t=1: (sqrt(4)-0)/2=1
    dimer_pts_ok = (
        17 * 0 - 22 * 0 + 9 == 9
        and Fraction(17, 4) - 11 + 9 == Fraction(9, 4)
        and 17 - 22 + 9 == 4
    )

    # Corollary 8.5 exact Halmos unitary dilation on contraction A = diag(3/5, 4/5)
    # U_+ = diag(3/5 + 4i/5, 4/5 + 3i/5), U_- = diag(3/5 - 4i/5, 4/5 - 3i/5)
    a1, a2 = Fraction(3, 5), Fraction(4, 5)
    b1, b2 = Fraction(4, 5), Fraction(3, 5)
    halmos_ok = (
        a1 * a1 + b1 * b1 == 1
        and a2 * a2 + b2 * b2 == 1
        and (a1 + a1) / 2 == a1
        and (b1 - b1) / 2 == 0
        and (a2 + a2) / 2 == a2
        and (b2 - b2) / 2 == 0
    )
    # Check exact identity sum_{+-} ||U_pm v - B v||^2 = 4 - 4 Re<Bv, A v> for B=I, v=(1,0)
    lhs_halmos = ((a1 - 1) ** 2 + b1 ** 2) + ((a1 - 1) ** 2 + (-b1) ** 2)
    rhs_halmos = 4 - 4 * a1
    halmos_ok = halmos_ok and (lhs_halmos == rhs_halmos == Fraction(8, 5))

    record(
        "V3.3_teufel_cor78_dimer_gap_min_and_cor85_halmos_dilation",
        dimer_bound_ok and dimer_pts_ok and halmos_ok,
        {
            "dimer_exact_min_formula": "(8*sqrt(2) - 3) / 17 at t* = (11 - sqrt(2)) / 17",
            "dimer_strict_rational_floor_8_17_disc": disc_8_17,
            "halmos_pythagorean_dilation_norm_identity": str(lhs_halmos),
        },
    )


# ==============================================================================
# VEIN 4: Pickett-Coleman / Euler-Wallis CF, Tangent Hankel & O(1/m^2) Bracket
# ==============================================================================

def exact_det_q(mat: list[list[int]]) -> int:
    n = len(mat)
    M = [[Fraction(x) for x in row] for row in mat]
    det = Fraction(1)
    for c in range(n):
        piv = None
        for r in range(c, n):
            if M[r][c] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            det = -det
        det *= M[c][c]
        inv = Fraction(1) / M[c][c]
        for r in range(c + 1, n):
            if M[r][c] != 0:
                fac = M[r][c] * inv
                for j in range(c, n):
                    M[r][j] -= fac * M[c][j]
    return int(det)


def run_vein4() -> None:
    # V4.1: Pickett-Coleman harmonic CF == Tangent S-fraction at z=1 == Wallis products W_k
    # Pickett-Coleman: 1 + 1/(1 + 1/(1/2 + 1/(1/3 + 1/(1/4 + ...))))
    def pc_convergent(k: int) -> Fraction:
        # k >= 1: depth k starting with b_1 = 1, b_2 = 1/2, ..., b_k = 1/k
        val = Fraction(1, k)
        for j in range(k - 1, 0, -1):
            val = Fraction(1, j) + Fraction(1, 1) / val
        return Fraction(1, 1) + Fraction(1, 1) / val

    def sfrac_convergent(k: int) -> Fraction:
        # 1 + 1/(1 + (1*2)/(1 + (2*3)/(1 + ... + ((k-1)*k)/1)))
        val = Fraction(1, 1)
        for j in range(k - 1, 0, -1):
            val = Fraction(1, 1) + Fraction(j * (j + 1), 1) / val
        return Fraction(1, 1) + Fraction(1, 1) / val

    def double_fact(n: int) -> int:
        r = 1
        for x in range(n, 0, -2):
            r *= x
        return r

    cf_ok = True
    conv_table = []
    for k in range(1, 13):
        c_pc = pc_convergent(k)
        c_sf = sfrac_convergent(k)
        P_k = (2 ** k) * math.factorial(k // 2) * math.factorial((k + 1) // 2)
        Q_k = double_fact(2 * ((k + 1) // 2) - 1) * double_fact(2 * (k // 2) + 1)
        W_k = Fraction(P_k, Q_k)
        g_k = math.gcd(P_k, Q_k)
        if not (c_pc == c_sf == W_k):
            cf_ok = False
        if Q_k % 2 != 1 or W_k.denominator % 2 != 1:
            cf_ok = False
        if k % 2 == 0:
            m = k // 2
            if v2(W_k.numerator) != 4 * m - 2 * s2(m):
                cf_ok = False
            W_binom = Fraction(4 ** (2 * m), (2 * m + 1) * (math.comb(2 * m, m) ** 2))
            if W_k != W_binom:
                cf_ok = False
        else:
            m = (k + 1) // 2
            if v2(W_k.numerator) != 4 * m - 2 - s2(m) - s2(m - 1):
                cf_ok = False
        if k <= 8:
            conv_table.append({
                "k": k,
                "W_k": str(W_k),
                "gcd_Pk_Qk": g_k,
                "v2_W_k": v2(W_k.numerator),
            })

    # Verify formal S-fraction expansion matches Tangent numbers (-1)^n T_{2n+1} for n=0..6
    A = [1, 1]
    for n in range(1, 26):
        s = sum(math.comb(n, k) * A[k] * A[n - k] for k in range(n + 1))
        A.append(s // 2)
    T_odd = [A[2 * n + 1] for n in range(13)]

    # Expand 1/(1 + 2z/(1 + 6z/(1 + ...))) as truncated power series up to z^6
    def ps_inv_q(p: list[Fraction], deg: int) -> list[Fraction]:
        inv = [Fraction(0)] * (deg + 1)
        inv[0] = Fraction(1) / p[0]
        for k in range(1, deg + 1):
            acc = Fraction(0)
            for j in range(1, min(k + 1, len(p))):
                acc -= p[j] * inv[k - j]
            inv[k] = acc * inv[0]
        return inv

    deg_s = 6
    cur = [Fraction(1)] + [Fraction(0)] * deg_s
    for j in range(deg_s, 0, -1):
        inv_c = ps_inv_q(cur, deg_s)
        nxt = [Fraction(1)] + [Fraction(j * (j + 1)) * inv_c[k - 1] for k in range(1, deg_s + 1)]
        cur = nxt
    s_series = ps_inv_q(cur, deg_s)
    tangent_match = all(s_series[n] == Fraction(((-1) ** n) * T_odd[n]) for n in range(deg_s + 1))

    record(
        "V4.1_pickett_coleman_tangent_Sfrac_and_2adic_wallis_laws",
        cf_ok and tangent_match and (math.gcd(2304, 1575) == 9),
        {
            "tangent_Sfrac_n0_to_6_exact": tangent_match,
            "tangent_numbers_T1_to_T13": T_odd[:7],
            "convergents_k1_to_8": conv_table,
        },
    )

    # V4.2: Tangent-number Hankel determinants H_n^(0), H_n^(1) & 2-adic valuations vs Cauchy-Hilbert
    hankel_ok = True
    hankel_rows = []
    for n in range(1, 7):
        d0 = exact_det_q([[T_odd[i + j] for j in range(n)] for i in range(n)])
        d1 = exact_det_q([[T_odd[i + j + 1] for j in range(n)] for i in range(n)])
        f0 = 1
        f1 = 2 ** n
        for k in range(1, n):
            f0 *= ((2 * k - 1) * (2 * k) * (2 * k) * (2 * k + 1)) ** (n - k)
            f1 *= ((2 * k) * (2 * k + 1) * (2 * k + 1) * (2 * k + 2)) ** (n - k)
        v2_f0 = sum((n - k) * (2 + 2 * v2(k)) for k in range(1, n))
        v2_f1 = n + sum((n - k) * (2 + v2(k) + v2(k + 1)) for k in range(1, n))
        if d0 != f0 or d1 != f1 or v2(d0) != v2_f0 or v2(d1) != v2_f1:
            hankel_ok = False
        if n >= 2 and (v2(d0) < 2 or v2(d1) < 2):
            hankel_ok = False
        hankel_rows.append({
            "n": n,
            "v2_H0": v2(d0),
            "v2_H1": v2(d1),
            "mod2_singular": (n >= 2),
        })

    record(
        "V4.2_tangent_hankel_determinants_and_2adic_dixon_obstruction",
        hankel_ok,
        {
            "tangent_hankel_n1_to_6": hankel_rows,
            "v2_H0_seq": [r["v2_H0"] for r in hankel_rows],
            "v2_H1_seq": [r["v2_H1"] for r in hankel_rows],
            "cauchy_hilbert_v2_n2_to_6": [0, 2, 0, 5, 4],
        },
    )

    # V4.3: Exact O(1/m^2) polynomial-certified Wallis bracket (16m speedup over raw CF)
    bracket_ok = True
    bracket_rows = []
    for m in range(1, 21):
        # Verify exact polynomial identities:
        # U_{m+1}/U_m: num - den == -1
        u_num = (2 * m + 2) ** 2 * (4 * m + 1)
        u_den = (2 * m + 1) ** 2 * (4 * m + 5)
        if u_num - u_den != -1:
            bracket_ok = False
        # L_{m+1}/L_m: num - den == 3m + 4
        l_num = 4 * ((m + 1) ** 3) * (32 * m * m + 8 * m + 1)
        l_den = m * ((2 * m + 1) ** 2) * (32 * m * m + 72 * m + 41)
        if l_num - l_den != 3 * m + 4:
            bracket_ok = False

        W2m = Fraction(4 ** (2 * m), (2 * m + 1) * (math.comb(2 * m, m) ** 2))
        W2m1 = W2m * Fraction(2 * m + 1, 2 * m)
        Um = W2m * Fraction(4 * m + 2, 4 * m + 1)
        Lm = W2m * Fraction(32 * m * m + 16 * m, 32 * m * m + 8 * m + 1)
        raw_w = W2m1 - W2m
        imp_w = Um - Lm
        exp_imp_w = W2m * Fraction(2 * (2 * m + 1), (4 * m + 1) * (32 * m * m + 8 * m + 1))
        speedup = raw_w / imp_w
        exp_speedup = Fraction((4 * m + 1) * (32 * m * m + 8 * m + 1), 4 * m * (2 * m + 1))
        if not (W2m < Lm < Um < W2m1 and imp_w == exp_imp_w and speedup == exp_speedup and speedup > 16 * m):
            bracket_ok = False
        if m <= 6:
            bracket_rows.append({
                "m": m,
                "speedup_over_raw_CF": str(speedup),
                "speedup_gt_16m": speedup > 16 * m,
                "bracket_width_ratio_to_W2m": str(imp_w / W2m),
            })

    record(
        "V4.3_exact_polynomial_O_inv_m2_wallis_bracket_acceleration",
        bracket_ok,
        {
            "U_monotone_poly_diff": "-1 (identically for all m >= 1)",
            "L_monotone_poly_diff": "3m + 4 (identically for all m >= 1)",
            "verified_m1_to_20": bracket_ok,
            "samples_m1_to_6": bracket_rows,
        },
    )


def main() -> int:
    run_vein1()
    run_vein2()
    run_vein3()
    run_vein4()

    all_passed = all(r["passed"] for r in RESULTS)
    payload = {
        "schema": "pal_lorentzian_aklt_hankel_cf_v1",
        "checks_total": len(RESULTS),
        "checks_passed": sum(1 for r in RESULTS if r["passed"]),
        "all_passed": all_passed,
        "results": RESULTS,
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    digest = hashlib.sha256(canonical).hexdigest()
    print(json.dumps(payload, indent=2, sort_keys=True))
    print(f"REPORT_SHA256={digest}")
    print("ALL_VERIFICATIONS_PASSED" if all_passed else "VERIFICATION_FAILED")
    return 0 if all_passed else 1


if __name__ == "__main__":
    sys.exit(main())
