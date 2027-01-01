#!/usr/bin/env python3
"""Independent exact-arithmetic verifier for the resolution of Erdős Problem #811
(the Axenovich-Clemen conjecture on rainbow cliques).

Strict exact-arithmetic discipline:
  - Uses only exact `int` and `fractions.Fraction` (zero floating point).
  - Contains zero `assert` statements (all checks raise RuntimeError on failure).
  - Deterministic, byte-identical stdout across `-I -B`, `-I -O -B`, and `-I -B -W error`.
  - Runs positive verification AND negative boundary/perturbation controls.
"""

from __future__ import annotations

import itertools
import math
import re
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ---------------------------------------------------------------------------
# 1. Exact parser for Erdős #811 tables & certificates in Erdos811CertCore.lean
# ---------------------------------------------------------------------------

def _eval_row_bst(expr: str, u: int) -> int:
    """Evaluate a Lean row-BST expression `(if u <= k then A else B)` exactly."""
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        wraps = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i != len(s) - 1:
                    wraps = False
                    break
        if wraps:
            s = s[1:-1].strip()
        else:
            break
    if s.isdigit():
        return int(s)
    m = re.match(r"^if\s+u\s*≤\s*(\d+)\s+then\s+", s)
    if not m:
        raise RuntimeError(f"Unexpected BST node: {s[:60]}")
    k = int(m.group(1))
    rest = s[m.end():]
    depth = 0
    split_pos = -1
    i = 0
    while i < len(rest):
        ch = rest[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif depth == 0 and rest.startswith(" else ", i):
            split_pos = i
            break
        i += 1
    if split_pos < 0:
        raise RuntimeError(f"Missing else in BST node: {s[:60]}")
    then_branch = rest[:split_pos].strip()
    else_branch = rest[split_pos + 6:].strip()
    return _eval_row_bst(then_branch if u <= k else else_branch, u)


def parse_packed_table(lean_src: str, fn_name: str, n: int) -> List[List[int]]:
    pat = re.compile(rf"def\s+{fn_name}\s*\(u\s*:\s*Nat\)\s*:\s*Nat\s*:=\s*\n([^\n]+)")
    m = pat.search(lean_src)
    require(m is not None, f"Could not find {fn_name} in Erdos811CertCore.lean")
    expr = m.group(1).strip()
    table: List[List[int]] = []
    for u in range(n):
        row_int = _eval_row_bst(expr, u)
        row = [(row_int // (16 ** v)) % 16 for v in range(n)]
        table.append(row)
    return table


def parse_cert(s: str) -> Tuple[object, int]:
    """Parse a Lean `Cert` term into nested tuples and return `(tree, node_count)`."""
    tokens = re.findall(r"\.ds|\.da|\.dc|\.br|\d+|\[|\]|,", s)
    pos = 0

    def parse_node() -> Tuple[object, int]:
        nonlocal pos
        tok = tokens[pos]
        pos += 1
        if tok == ".ds":
            return ("ds",), 1
        if tok == ".da":
            return ("da",), 1
        if tok == ".dc":
            c = int(tokens[pos])
            pos += 1
            return ("dc", c), 1
        if tok == ".br":
            c = int(tokens[pos])
            pos += 1
            require(tokens[pos] == "[", "Expected '[' after .br c")
            pos += 1
            kids: List[object] = []
            cnt = 1
            while tokens[pos] != "]":
                kid, kcnt = parse_node()
                kids.append(kid)
                cnt += kcnt
                if tokens[pos] == ",":
                    pos += 1
            pos += 1  # consume ']'
            return ("br", c, kids), cnt
        raise RuntimeError(f"Unexpected cert token: {tok}")

    tree, count = parse_node()
    require(pos == len(tokens), f"Trailing tokens in cert: {tokens[pos:]}")
    return tree, count


def extract_cert(lean_src: str, name: str) -> Tuple[object, int]:
    pat = re.compile(rf"def\s+{name}\s*:\s*Cert\s*:=\s*([^\n]+)")
    m = pat.search(lean_src)
    require(m is not None, f"Could not find cert {name}")
    return parse_cert(m.group(1).strip())


def extract_nat_def(lean_src: str, name: str) -> int:
    pat = re.compile(rf"def\s+{name}\s*:\s*Nat\s*:=\s*(\d+)")
    m = pat.search(lean_src)
    require(m is not None, f"Could not find nat def {name}")
    return int(m.group(1))


# ---------------------------------------------------------------------------
# 2. Exact colouring helpers & exhaustive clique checkers
# ---------------------------------------------------------------------------

def check_balanced_table(table: Sequence[Sequence[int]], n: int, m: int, deg: int) -> bool:
    if len(table) != n:
        return False
    for u in range(n):
        if len(table[u]) != n:
            return False
        counts = [0] * m
        for v in range(n):
            if u == v:
                continue
            c = table[u][v]
            if c != table[v][u] or not (0 <= c < m):
                return False
            counts[c] += 1
        if any(cnt != deg for cnt in counts):
            return False
    return True


def count_rainbow_cliques(table: Sequence[Sequence[int]], n: int, q: int) -> int:
    m_need = q * (q - 1) // 2
    found = 0
    for comb in itertools.combinations(range(n), q):
        seen = 0
        ok = True
        for i in range(q):
            ui = comb[i]
            row = table[ui]
            for j in range(i + 1, q):
                bit = 1 << row[comb[j]]
                if seen & bit:
                    ok = False
                    break
                seen |= bit
            if not ok:
                break
        if ok and seen.bit_count() == m_need:
            found += 1
    return found


def col_odd_sum(ell: int, u: int, v: int) -> int:
    if u == ell:
        return (2 * v) % ell
    if v == ell:
        return (2 * u) % ell
    return (u + v) % ell


def col_two_layer(m: int, s1: int, u: int, v: int) -> int:
    if u == 2 * m:
        return (2 * v) % m if v < m else (2 * (v - m) + s1) % m
    if v == 2 * m:
        return (2 * u) % m if u < m else (2 * (u - m) + s1) % m
    if u < m:
        return (u + v) % m if v < m else (u + (v - m)) % m
    return ((u - m) + v) % m if v < m else ((u - m) + (v - m) + s1) % m


# ---------------------------------------------------------------------------
# 3. Exact Python replay of the Lean `checkCert` kernel verifier
# ---------------------------------------------------------------------------

def replay_cert_checker(
    q: int,
    m: int,
    n: int,
    min_a: int,
    col_fn,
    orb_ok,
    edges_of_col: Dict[int, List[Tuple[int, int]]],
    init_pair: Optional[Tuple[int, int]],
    cert: object,
) -> bool:
    def add_one(v: int, ch: List[int], um: int) -> Optional[Tuple[List[int], int]]:
        cur_um = um
        for u in ch:
            if not orb_ok(u, v):
                return None
            c = col_fn(u, v)
            if (cur_um >> c) & 1:
                return None
            cur_um |= 1 << c
        return ch + [v], cur_um

    def compat_w(w: int, ch: List[int], um: int) -> bool:
        seen = um
        for u in ch:
            if not orb_ok(u, w):
                return False
            c = col_fn(u, w)
            if (seen >> c) & 1:
                return False
            seen |= 1 << c
        return True

    def try_add(u: int, v: int, ch: List[int], chm: int, um: int, am: int):
        if (chm >> u) & 1:
            ch1, chm1, um1 = ch, chm, um
        else:
            res = add_one(u, ch, um)
            if res is None:
                return None
            ch1, um1 = res
            chm1 = chm | (1 << u)
        if (chm1 >> v) & 1:
            ch2, chm2, um2 = ch1, chm1, um1
        else:
            res = add_one(v, ch1, um1)
            if res is None:
                return None
            ch2, um2 = res
            chm2 = chm1 | (1 << v)
        if len(ch2) > q:
            return None
        am2 = am & ~(1 << u) & ~(1 << v)
        return ch2, chm2, um2, am2

    def check_node(ch: List[int], chm: int, um: int, am: int, node: object) -> bool:
        tag = node[0]
        if tag == "ds":
            avail = sum(1 for w in range(n) if ((am >> w) & 1) and compat_w(w, ch, um))
            return len(ch) + avail < q
        if tag == "da":
            cur_a = sum(1 for u in ch if u < m)
            avail_a = sum(1 for w in range(m) if ((am >> w) & 1) and compat_w(w, ch, um))
            return cur_a + avail_a < min_a
        if tag == "dc":
            c = node[1]
            if not (0 <= c < m) or ((um >> c) & 1):
                return False
            for u, v in edges_of_col[c]:
                u_ok = bool(((chm >> u) & 1) or ((am >> u) & 1))
                v_ok = bool(((chm >> v) & 1) or ((am >> v) & 1))
                if not (u_ok and v_ok):
                    continue
                if try_add(u, v, ch, chm, um, am) is not None:
                    return False
            return True
        if tag == "br":
            c, kids = node[1], node[2]
            if not (0 <= c < m) or ((um >> c) & 1):
                return False
            cur_am = am
            ki = 0
            for u, v in edges_of_col[c]:
                u_ch = bool((chm >> u) & 1)
                v_ch = bool((chm >> v) & 1)
                if not (u_ch or ((cur_am >> u) & 1)) or not (v_ch or ((cur_am >> v) & 1)):
                    continue
                res = try_add(u, v, ch, chm, um, cur_am)
                if res is None:
                    continue
                if ki >= len(kids):
                    return False
                ch2, chm2, um2, am2 = res
                if not check_node(ch2, chm2, um2, am2, kids[ki]):
                    return False
                ki += 1
                if u_ch and not v_ch:
                    cur_am &= ~(1 << v)
                elif v_ch and not u_ch:
                    cur_am &= ~(1 << u)
            return ki == len(kids)
        return False

    full_am = (1 << n) - 1
    if init_pair is None:
        return check_node([], 0, 0, full_am, cert)
    res0 = try_add(init_pair[0], init_pair[1], [], 0, 0, full_am)
    if res0 is None:
        return True
    return check_node(*res0, cert)


# ---------------------------------------------------------------------------
# 4. Exact verification suite
# ---------------------------------------------------------------------------

def main() -> None:
    study_dir = Path(__file__).resolve().parent
    cert_src = study_dir.joinpath("Erdos811CertCore.lean").read_text(encoding="utf-8")

    # --- CHECK 1: K4 witness on K_13 (6 colours, degree 2) ---
    t4 = parse_packed_table(cert_src, "colK4Row", 13)
    require(check_balanced_table(t4, 13, 6, 2), "K4 table is not 2-balanced")
    rb4 = count_rainbow_cliques(t4, 13, 4)
    require(rb4 == 0, f"K4 table contains {rb4} rainbow K_4")

    # Negative controls for K4
    t4_bad_bal = [row[:] for row in t4]
    t4_bad_bal[0][1] = (t4_bad_bal[0][1] + 1) % 6
    t4_bad_bal[1][0] = t4_bad_bal[0][1]
    require(not check_balanced_table(t4_bad_bal, 13, 6, 2), "Negative control 1a failed")

    t4_planted = [row[:] for row in t4]
    planted_c = 0
    for i in range(4):
        for j in range(i + 1, 4):
            t4_planted[i][j] = planted_c
            t4_planted[j][i] = planted_c
            planted_c += 1
    require(count_rainbow_cliques(t4_planted, 13, 4) >= 1, "Negative control 1b failed")

    # Negative control 1c: q = 3 positive rainbow control (K_4 with 3 colours)
    t3 = [[0 if u == v else col_odd_sum(3, u, v) for v in range(4)] for u in range(4)]
    require(check_balanced_table(t3, 4, 3, 1), "q=3 cyclic colouring should be 1-balanced")
    rb3 = count_rainbow_cliques(t3, 4, 3)
    require(rb3 == 4, f"Expected 4 rainbow K_3 in C_3 on K_4, got {rb3}")
    print(f"[PASS] Check 1 (K4 on K_13): balanced=deg2, rainbow_K4={rb4}/715, neg_controls=3/3 (q=3 rb={rb3})")

    # --- CHECK 2: K5 witness on K_21 (10 colours, degree 2) ---
    t5 = parse_packed_table(cert_src, "colK5Row", 21)
    require(check_balanced_table(t5, 21, 10, 2), "K5 table is not 2-balanced")
    rb5 = count_rainbow_cliques(t5, 21, 5)
    require(rb5 == 0, f"K5 table contains {rb5} rainbow K_5")

    t5_planted = [row[:] for row in t5]
    planted_c = 0
    for i in range(5):
        for j in range(i + 1, 5):
            t5_planted[i][j] = planted_c
            t5_planted[j][i] = planted_c
            planted_c += 1
    require(count_rainbow_cliques(t5_planted, 21, 5) >= 1, "Negative control 2 failed")
    print(f"[PASS] Check 2 (K5 on K_21): balanced=deg2, rainbow_K5={rb5}/20349, neg_control=1/1")

    # --- CHECK 3: Odd-m cyclic sum colouring & strengthened Axenovich-Clemen ---
    for ell in range(3, 47, 2):
        tbl = [[0 if u == v else col_odd_sum(ell, u, v) for v in range(ell + 1)] for u in range(ell + 1)]
        require(check_balanced_table(tbl, ell + 1, ell, 1), f"oddSum({ell}) not 1-balanced")
    # Exhaustive check for q = 6 (m = 15, K_16, 8008 6-subsets)
    t6 = [[0 if u == v else col_odd_sum(15, u, v) for v in range(16)] for u in range(16)]
    rb6 = count_rainbow_cliques(t6, 16, 6)
    require(rb6 == 0, f"oddSum(15) on K_16 contains {rb6} rainbow K_6")
    # Strengthened Axenovich-Clemen vs original threshold for all odd ell in [3, 1001]
    ac_strict_improvements = 0
    for ell in range(3, 1002, 2):
        # Exact floor(sqrt(ell) + 7/2): p_ac = floor((2*sqrt(ell) + 7)/2)
        s_floor = math.isqrt(4 * ell)
        p_ac = (s_floor + 7) // 2
        require(p_ac >= 4 and p_ac * p_ac - 3 * p_ac >= ell, f"AC bound failed at ell={ell}")
        # Smallest p >= 4 with p^2 - 3p >= ell
        p_min = 4
        while p_min * p_min - 3 * p_min < ell:
            p_min += 1
        require(p_min <= p_ac, f"p_min > p_ac at ell={ell}")
        if p_min < p_ac:
            ac_strict_improvements += 1
    require(ac_strict_improvements == 470, f"Expected 470 strict improvements for odd ell <= 1001, got {ac_strict_improvements}")
    # Verify q=6 (ell=15) and q=7 (ell=21) fall under our strengthened bound p^2 - 3p >= ell
    require(6 * 6 - 3 * 6 >= 15 and 7 * 7 - 3 * 7 >= 21, "K6/K7 strengthened AC check failed")
    print(f"[PASS] Check 3 (Odd-m & AC): oddSum balanced ell=3..45, rainbow_K6(K_16)={rb6}/8008, AC_improved={ac_strict_improvements}/500")

    # --- CHECK 4: Even-m 2-layer balancedness, convolution identity & antipodal bound ---
    for m in range(4, 82, 2):
        shifts = [1]
        if (m // 2) % 2 == 1:
            shifts.append(m // 2)
        if m % 4 == 0 and (m // 4) % 2 == 1:
            shifts.append(m // 4)
        for s1 in shifts:
            tbl = [[0 if u == v else col_two_layer(m, s1, u, v) for v in range(2 * m + 1)] for u in range(2 * m + 1)]
            require(check_balanced_table(tbl, 2 * m + 1, m, 2), f"C_{m},{s1} not 2-balanced")
    # Negative control 4: even shift s1 = 2 breaks apex balance
    tbl_even_s = [[0 if u == v else col_two_layer(6, 2, u, v) for v in range(13)] for u in range(13)]
    require(not check_balanced_table(tbl_even_s, 13, 6, 2), "Negative control 4 failed")

    # Exact convolution identity & antipodal bound on ALL rainbow K_4 in C_{6,1}, C_{6,3}
    # and ALL rainbow K_5 in C_{10,1}, C_{10,5}
    conv_checked = 0
    eps1_checked = 0
    overlap_checked = 0
    for q, m, shifts in [(4, 6, [1, 3]), (5, 10, [1, 5])]:
        n = 2 * m + 1
        for s1 in shifts:
            tbl = [[0 if u == v else col_two_layer(m, s1, u, v) for v in range(n)] for u in range(n)]
            for comb in itertools.combinations(range(n), q):
                seen = 0
                ok = True
                for i in range(q):
                    for j in range(i + 1, q):
                        bit = 1 << tbl[comb[i]][comb[j]]
                        if seen & bit:
                            ok = False
                            break
                        seen |= bit
                    if not ok:
                        break
                if not ok:
                    continue
                conv_checked += 1
                a_set = {v for v in comb if v < m}
                b_set = {v - m for v in comb if m <= v < 2 * m}
                eps = 1 if (2 * m) in comb else 0
                if eps == 1:
                    eps1_checked += 1
                if a_set & b_set:
                    overlap_checked += 1
                sigma = 1 - 2 * eps
                d_vals = [0] * m
                for c in range(m):
                    da = sum(1 for x in a_set if (2 * x) % m == c)
                    db = sum(1 for y in b_set if (2 * y + s1) % m == c)
                    d_vals[c] = da + db
                    lhs = (
                        sum(1 for x in a_set if (c - x) % m in a_set)
                        + 2 * sum(1 for x in a_set if (c - x) % m in b_set)
                        + sum(1 for x in b_set if (c - s1 - x) % m in b_set)
                    )
                    require(lhs == 2 + sigma * d_vals[c], f"Conv identity failed at q={q}, m={m}, s1={s1}, c={c}")
                s_fin = len(a_set) + len(b_set)
                require(sum(d * d for d in d_vals) <= s_fin + 4 * (1 - eps), "Antipodal bound failed")
    require(conv_checked > 0 and eps1_checked > 0 and overlap_checked > 0, "Insufficient rainbow samples")
    print(f"[PASS] Check 4 (2-Layer & Conv): balanced m=4..80, conv_instances={conv_checked} (eps1={eps1_checked}, overlap={overlap_checked}), neg_control=1/1")

    # --- CHECK 5: Exact rational trig-free identities & cleared-denominator thresholds ---
    # 5a. dagger_sq on exact rational Pythagorean triples (C, S) with C^2 + S^2 = 1
    pyth_pairs = [(3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (0, 1, 1), (1, 0, 1)]
    dag_checked = 0
    for a_p, b_p, c_p in pyth_pairs:
        for sign_c in (1, -1):
            C = Fraction(sign_c * a_p, c_p)
            S = Fraction(b_p, c_p)
            require(C * C + S * S == 1, "Pythagorean triple invalid")
            z1 = C * C - S * S
            z2 = 2 * C * S
            for u1, u2, v1, v2 in [
                (Fraction(1), Fraction(-2), Fraction(3), Fraction(5)),
                (Fraction(2, 3), Fraction(1, 5), Fraction(-4, 7), Fraction(3, 11)),
                (Fraction(-1), Fraction(1), Fraction(1), Fraction(-1)),
            ]:
                G = (
                    (u1 + v1) ** 2 + (u2 + v2) ** 2
                    + (v1 + z1 * u1 - z2 * u2) ** 2 + (v2 + z1 * u2 + z2 * u1) ** 2
                    - 2 * S * (u1 ** 2 + u2 ** 2 + v1 ** 2 + v2 ** 2)
                )
                p1 = v1 ** 2 - v2 ** 2
                p2 = 2 * v1 * v2
                Q1 = u1 ** 2 - u2 ** 2 + 2 * (u1 * v1 - u2 * v2) + z1 * p1 + z2 * p2
                Q2 = 2 * u1 * u2 + 2 * (u1 * v2 + u2 * v1) + z1 * p2 - z2 * p1
                R = u1 ** 2 + u2 ** 2 - v1 ** 2 - v2 ** 2 + 2 * (C * (u2 * v1 - u1 * v2) + S * (u1 * v1 + u2 * v2))
                lhs = 4 * (1 - S) * (Q1 ** 2 + Q2 ** 2) - G ** 2
                rhs = 4 * S * (1 - S) * R ** 2
                require(lhs == rhs and rhs >= 0, "dagger_sq exact SOS identity failed")
                dag_checked += 1

    # 5b. weight_factor, weight_majorant, mu_sq_bound on S = k/200 in [0, 1]
    for k in range(201):
        S = Fraction(k, 200)
        z_re = 1 - 2 * S * S
        z2_re = 2 * z_re * z_re - 1
        W = Fraction(4, 3) - Fraction(7, 9) * z_re - Fraction(1, 9) * z2_re
        fac = Fraction(2, 9) * (2 * S - 1) ** 2 * (S + 2) * (1 - S)
        require(W - 2 * S == fac and fac >= 0, f"weight_factor failed at S={S}")
        require(4 * (1 - S) <= 2 * (1 + z_re), f"mu_sq_bound failed at S={S}")
        if S in (Fraction(1, 2), Fraction(1)):
            require(W == 2 * S, f"Tight touchpoint failed at S={S}")

    # 5c. Cleared-denominator inequalities + sharp threshold negative controls
    for q in range(10, 501):
        require(2 * (q ** 2 - q - 4) * (q ** 2 + q - 4) < q ** 3 * (q - 5) ** 2, f"final_3a_eps0 failed at q={q}")
        require(2 * (q ** 2 - q - 4) * (q - 2) < (q - 1) ** 2 * (q - 4) ** 2, f"final_3a_eps1 failed at q={q}")
    for q in range(16, 501):
        require(9 * (q ** 2 - q - 4) * (q ** 2 + q - 4) < 2 * q ** 3 * (q - 7) ** 2, f"final_3b_eps0 failed at q={q}")
        require(9 * (q ** 2 - q - 4) * (q - 2) < 2 * (q - 1) ** 2 * (q - 6) ** 2, f"final_3b_eps1 failed at q={q}")
    # Sharp boundary negative controls: q=9 fails 3a_eps0, q=15 fails 3b_eps0
    q9, q15 = 9, 15
    require(not (2 * (q9 ** 2 - q9 - 4) * (q9 ** 2 + q9 - 4) < q9 ** 3 * (q9 - 5) ** 2), "q=9 threshold control failed")
    require(not (9 * (q15 ** 2 - q15 - 4) * (q15 ** 2 + q15 - 4) < 2 * q15 ** 3 * (q15 - 7) ** 2), "q=15 threshold control failed")
    print(f"[PASS] Check 5 (Trig-Free Exact Rationals): dagger_sq={dag_checked}, weight_grid=201, final_3a/3b=491/485, neg_thresholds=2/2")

    # --- CHECK 6: Independent replay of ALL Lean certificates (K4, K5, K8, K9) + symmetry audit ---
    def edges_from_fn(n: int, m: int, fn) -> Dict[int, List[Tuple[int, int]]]:
        eoc: Dict[int, List[Tuple[int, int]]] = {c: [] for c in range(m)}
        for u in range(n):
            for v in range(u + 1, n):
                eoc[fn(u, v)].append((u, v))
        return eoc

    cert4, n4 = extract_cert(cert_src, "certK4")
    eoc4 = edges_from_fn(13, 6, lambda u, v: t4[u][v])
    require(replay_cert_checker(4, 6, 13, 0, lambda u, v: t4[u][v], lambda _u, _v: True, eoc4, None, cert4), "certK4 replay failed")
    # Negative control 6a: corrupted K4 cert must fail
    require(not replay_cert_checker(4, 6, 13, 0, lambda u, v: t4[u][v], lambda _u, _v: True, eoc4, None, ("ds",)), "Negative control 6a failed")

    cert5, n5 = extract_cert(cert_src, "certK5")
    eoc5 = edges_from_fn(21, 10, lambda u, v: t5[u][v])
    require(replay_cert_checker(5, 10, 21, 0, lambda u, v: t5[u][v], lambda _u, _v: True, eoc5, None, cert5), "certK5 replay failed")
    require(not replay_cert_checker(5, 10, 21, 0, lambda u, v: t5[u][v], lambda _u, _v: True, eoc5, None, ("dc", 0)), "Negative control 6b failed")

    # K8 (C_{28, 7}) & K9 (C_{36, 9}) symmetry & certificate replay
    def check_twolayer_certs(q: int, m: int, s1: int, units: List[int], reps: List[int], prefix: str) -> int:
        n = 2 * m + 1
        for u in units:
            require(math.gcd(u, m) == 1 and (u * s1) % m == s1 % m, f"Invalid unit {u} for m={m}, s1={s1}")
        def orb_min(x: int) -> int:
            return min((u * x) % m for u in units)
        for d in range(1, m):
            om = orb_min(d)
            for u in units:
                require(orb_min((u * d) % m) == om, f"Orbit invariance failed for m={m}")
            if om <= orb_min(m - d):
                require(om in reps, f"Missing orbit rep {om} for m={m}")
        eoc = edges_from_fn(n, m, lambda u, v: col_two_layer(m, s1, u, v))
        total_nodes = 0
        for r in reps:
            omask = extract_nat_def(cert_src, f"orbMask{prefix}_{r}")
            for d in range(1, m):
                require(bool((omask >> d) & 1) == (orb_min(d) >= r), f"orbMask{prefix}_{r} mismatch at d={d}")
            cert_r, nr = extract_cert(cert_src, f"certK{prefix}_{r}")
            total_nodes += nr
            def orb_ok_r(a: int, b: int, om=omask) -> bool:
                if a < m and b < m:
                    return bool(((om >> ((b + m - a) % m)) & 1) and ((om >> ((a + m - b) % m)) & 1))
                return True
            ok = replay_cert_checker(q, m, n, 4, lambda a, b: col_two_layer(m, s1, a, b), orb_ok_r, eoc, (0, r), cert_r)
            require(ok, f"certK{prefix}_{r} replay failed")
        # Negative control: trivial .ds cert for r=1 must fail
        omask1 = extract_nat_def(cert_src, f"orbMask{prefix}_1")
        def orb_ok_1(a: int, b: int) -> bool:
            if a < m and b < m:
                return bool(((omask1 >> ((b + m - a) % m)) & 1) and ((omask1 >> ((a + m - b) % m)) & 1))
            return True
        require(not replay_cert_checker(q, m, n, 4, lambda a, b: col_two_layer(m, s1, a, b), orb_ok_1, eoc, (0, 1), ("ds",)),
                f"Negative control for K{prefix} failed")
        return total_nodes

    n8 = check_twolayer_certs(8, 28, 7, [1, 5, 9, 13, 17, 25], [1, 2, 4, 7, 14], "8")
    n9 = check_twolayer_certs(9, 36, 9, [1, 5, 13, 17, 25, 29], [1, 2, 3, 4, 6, 9, 12, 18], "9")
    print(f"[PASS] Check 6 (Kernel Cert Replay): K4={n4}, K5={n5}, K8={n8}, K9={n9} nodes, neg_controls=4/4")

    # --- CHECK 7: Lexicographic power blow-up balancedness (13^2 = 169) & degree recurrence ---
    n169 = 13 * 13
    t169 = [
        [
            0 if u == v else (t4[u // 13][v // 13] if (u // 13) != (v // 13) else t4[u % 13][v % 13])
            for v in range(n169)
        ]
        for u in range(n169)
    ]
    require(check_balanced_table(t169, n169, 6, 28), "Lex power K_{13^2} not 28-balanced")
    for m, d in [(6, 2), (10, 2), (15, 1), (28, 2), (36, 2)]:
        base_n = d * m + 1
        cur_d = d
        for k in range(1, 8):
            require(cur_d * m == (base_n ** k) - 1, f"Blow-up degree recurrence failed for m={m}, k={k}")
            cur_d = d * (base_n ** k) + cur_d
    print(f"[PASS] Check 7 (Lex Blow-up): K_169 balanced=deg28, recurrence verified k=1..7")
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
