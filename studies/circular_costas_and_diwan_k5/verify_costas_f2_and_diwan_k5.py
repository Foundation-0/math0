#!/usr/bin/env python3
"""Exact standard-library checks for circular Costas permutations and
Diwan Question 2 at k=5, including finite enumerations and mutation controls.

Uses exact integer and rational arithmetic with no external dependencies.
"""

import hashlib
import itertools
import json
import math
from fractions import Fraction


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def prime_factors(n):
    res = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            res[d] = res.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res


def is_square(n):
    r = math.isqrt(n)
    return r * r == n


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def mult_order(a, m):
    if math.gcd(a, m) != 1:
        return 0
    o = 1
    x = a % m
    while x != 1:
        x = (x * a) % m
        o += 1
    return o


def v2(n):
    c = 0
    while n > 0 and n % 2 == 0:
        n //= 2
        c += 1
    return c


def mobius(n):
    pf = prime_factors(n)
    for e in pf.values():
        if e > 1:
            return 0
    return -1 if len(pf) % 2 == 1 else 1


def euler_phi(n):
    res = n
    for p in prime_factors(n):
        res = (res // p) * (p - 1)
    return res


def poly_mul_mod_xm_minus_1(a, b, m):
    res = [0] * m
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj == 0:
                continue
            res[(i + j) % m] += ai * bj
    return res


def poly_mod_phi_p(poly, p):
    # Reduce mod Phi_p(X) = 1 + X + ... + X^{p-1}
    top = poly[p - 1]
    return [poly[i] - top for i in range(p - 1)]


def is_circular_costas(f, m):
    n = m - 1
    if len(f) != n:
        return False
    if len(set(f)) != n or 0 in f:
        return False
    for d in range(1, n):
        seen = set()
        for i in range(n):
            diff = (f[(i + d) % n] - f[i]) % m
            if diff == 0 or diff in seen:
                return False
            seen.add(diff)
    return True


def is_welch_perm(f, p):
    n = p - 1
    a = f[0]
    inv_a = pow(a, p - 2, p)
    g = (f[1] * inv_a) % p
    for i in range(n):
        if (a * pow(g, i, p)) % p != f[i]:
            return False
    return True


def primitive_root(p):
    phi = p - 1
    factors = list(prime_factors(phi).keys())
    for g in range(1, p):
        ok = True
        for q in factors:
            if pow(g, phi // q, p) == 1:
                ok = False
                break
        if ok:
            return g
    return 0


# ============================================================================
# PART 1: COMPLETE ORDER CLASSIFICATION & RIGIDITY FOR IsCircularCostas
# ============================================================================

def check_cc1_even_m_parity():
    bad_evens = []
    for m in range(4, 202, 2):
        # Sum of all nonzero residues mod m is m*(m-1)/2 == m/2 != 0 mod m
        s = sum(range(1, m)) % m
        if s != m // 2 or s == 0:
            bad_evens.append(m)
    # m = 2 (n = 1) vacuously holds
    m2_ok = is_circular_costas((1,), 2)
    return {
        "passed": (len(bad_evens) == 0) and m2_ok,
        "even_m_checked_range": [4, 200],
        "even_m_count": 99,
        "m2_vacuous_pass": m2_ok,
    }


def check_cc2_autocorr_and_paley_exhaustion():
    summary = {}
    all_ok = True
    for m in [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27]:
        half = (m - 1) // 2
        eta = 1 if (m % 4 == 1) else -1
        sols = []
        if eta == -1:
            # Fix eps(1) = +1 (up to global sign flip)
            for bits in itertools.product((1, -1), repeat=half - 1):
                eps = [0] * m
                eps[1] = 1
                eps[m - 1] = -1
                for idx, b in enumerate(bits, 2):
                    eps[idx] = b
                    eps[m - idx] = -b
                ok = True
                for t in range(1, m):
                    c = sum(eps[z] * eps[(z + t) % m] for z in range(m))
                    if c != -1:
                        ok = False
                        break
                if ok:
                    sols.append(eps)
        else:
            # Fix eps(1) = +1 -> choose (half//2 - 1) more +1 pairs from 2..half
            for comb in itertools.combinations(range(2, half + 1), half // 2 - 1):
                cset = set(comb)
                cset.add(1)
                eps = [0] * m
                for i in range(1, half + 1):
                    b = 1 if i in cset else -1
                    eps[i] = b
                    eps[m - i] = b
                ok = True
                for t in range(1, m):
                    c = sum(eps[z] * eps[(z + t) % m] for z in range(m))
                    if c != -1:
                        ok = False
                        break
                if ok:
                    sols.append(eps)
        prime_flag = is_prime(m)
        if prime_flag:
            leg = [0] + [legendre(x, m) for x in range(1, m)]
            unique_leg = (len(sols) == 1) and (sols[0] == leg)
            # Also verify exact counting identity 4*lambda(t) and exact cyclotomic square S_p^2 = eta*p mod Phi_p(X)
            s_plus = {x for x in range(1, m) if leg[x] == 1}
            count_id_ok = True
            for t in range(1, m):
                lam = sum(1 for x in s_plus if (x + t) % m in s_plus)
                rhs = m - 1 - 2 * ((1 if t in s_plus else 0) + (1 if (m - t) in s_plus else 0))
                if 4 * lam != rhs:
                    count_id_ok = False
                    break
            sq_raw = poly_mul_mod_xm_minus_1(leg, leg, m)
            sq_red = poly_mod_phi_p(sq_raw, m)
            expected_red = [eta * m] + [0] * (m - 2)
            sq_ok = (sq_red == expected_red)
            ok_m = unique_leg and count_id_ok and sq_ok
        else:
            ok_m = (len(sols) == 0)
        if not ok_m:
            all_ok = False
        summary[str(m)] = {
            "is_prime": prime_flag,
            "solutions_mod_sign": len(sols),
            "ok": ok_m,
        }
    return {
        "passed": all_ok,
        "orders_exhaustively_checked": summary,
    }


def classify_odd_composite_nogo(m):
    pf = prime_factors(m)
    primes = sorted(pf.keys())
    if is_square(m):
        rt = math.isqrt(m)
        omega = len(primes)
        bound = Fraction(2 ** omega - 1, rt)
        if bound < Fraction(1, 1):
            return ("B_ramanujan_square", str(bound))
        return ("UNPROVED", "")
    # Not a square: check unique quadratic subfield of Q(zeta_p) across all p | m
    if len(primes) >= 2:
        # Needs m/p square for EVERY p | m simultaneously -> impossible when >= 2 distinct primes!
        p1, p2 = primes[0], primes[1]
        if (not is_square(m // p1)) or (not is_square(m // p2)):
            return ("A_quad_subfield_multi_prime", f"{p1},{p2}")
        return ("UNPROVED", "")
    # Single prime power p^(2k+1) with k >= 1
    p = primes[0]
    e = pf[p]
    if e >= 3 and e % 2 == 1:
        k = (e - 1) // 2
        bound = Fraction(1, p ** k)
        if bound < Fraction(1, 1):
            return ("C_gauss_prime_power", str(bound))
    return ("UNPROVED", "")


def f2_frobenius_kills(m):
    pf = prime_factors(m)
    # 1. Self-conjugacy at prime p | m
    for p in pf:
        for q, e in pf.items():
            if e % 2 == 1 and q != p:
                o = mult_order(q, p)
                if o % 2 == 0 and pow(q, o // 2, p) == p - 1:
                    return True
    # 2. F_2[Z/MZ] Frobenius multiplier laws
    if m % 8 == 7:
        for p in pf:
            if mult_order(2, p) % 2 == 0:
                return True
    elif m % 8 == 3:
        for p in pf:
            if v2(mult_order(2, p)) != 1:
                return True
    elif m % 8 == 5:
        for p in pf:
            if v2(mult_order(2, p)) <= 1:
                return True
    # 3. Odd perfect squares (Ramanujan)
    if is_square(m):
        return True
    return False


def check_cc3_complete_odd_composite_nogo():
    counts_500 = {"A_quad_subfield_multi_prime": 0, "B_ramanujan_square": 0, "C_gauss_prime_power": 0, "UNPROVED": 0}
    counts_2001 = {"A_quad_subfield_multi_prime": 0, "B_ramanujan_square": 0, "C_gauss_prime_power": 0, "UNPROVED": 0}
    f2_killed_500 = 0
    f2_surv_500 = []
    f2_sqf_killed_500 = 0
    sqf_total_500 = 0
    odd_comp_500 = 0
    odd_comp_2001 = 0
    for m in range(9, 2002, 2):
        if is_prime(m):
            continue
        odd_comp_2001 += 1
        cat, _ = classify_odd_composite_nogo(m)
        counts_2001[cat] += 1
        if m <= 500:
            odd_comp_500 += 1
            counts_500[cat] += 1
            pf = prime_factors(m)
            sqf = all(e == 1 for e in pf.values())
            if sqf:
                sqf_total_500 += 1
            if f2_frobenius_kills(m):
                f2_killed_500 += 1
                if sqf:
                    f2_sqf_killed_500 += 1
            else:
                f2_surv_500.append(m)

    # Exact polynomial verification of twisted Gauss sum vanishing mod Phi_{p^j}(X) for j >= 2:
    # sum_{1 <= a < p^j, gcd(a,p)=1} (a/p) X^a is divisible by Phi_{p^j}(X) = sum_{t=0}^{p-1} X^{t * p^{j-1}}
    gauss_vanish = {}
    gauss_ok = True
    for p, j in [(3, 2), (3, 3), (5, 2), (5, 3), (7, 2), (7, 3)]:
        m = p ** j
        step = p ** (j - 1)
        coeffs = [0] * m
        for a in range(1, m):
            if a % p != 0:
                coeffs[a] = legendre(a, p)
        # Divisible by Phi_{p^j}(X) iff coeffs[r + t*step] is constant in t for every 0 <= r < step
        div_ok = True
        for r in range(step):
            first = coeffs[r]
            for t in range(1, p):
                if coeffs[r + t * step] != first:
                    div_ok = False
                    break
            if not div_ok:
                break
        gauss_vanish[f"{p}^{j}"] = div_ok
        if not div_ok:
            gauss_ok = False

    # Exact integer verification of Ramanujan sum c_d(1) = mu(d) via Mobius inversion:
    # sum_{e | d} c_e(1) == [d == 1] using exact cyclic roots sum in Z[X]/(X^d - 1)
    # Specifically, c_d(1) = sum_{1<=u<=d, gcd(u,d)=1} z_d^{-u} satisfies sum_{e|d} c_e(1) = sum_{r=0}^{d-1} z_d^{-r} = (1 if d==1 else 0),
    # hence c_d(1) == mu(d) uniquely by Mobius inversion! Verify Mobius inversion identity directly on d <= 60.
    mobius_inv_ok = True
    for d in range(1, 61):
        s = sum(mobius(e) for e in range(1, d + 1) if d % e == 0)
        if s != (1 if d == 1 else 0):
            mobius_inv_ok = False
            break

    # Cross-check F_2 Frobenius multiplier on actual prime Paley sets p <= 47
    f2_prime_ok = True
    for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]:
        s_plus = {x for x in range(1, p) if legendre(x, p) == 1}
        s_minus = {x for x in range(1, p) if legendre(x, p) == -1}
        doubled = {(2 * x) % p for x in s_plus}
        r8 = p % 8
        if r8 in (1, 7):
            ok_p = (doubled == s_plus)
        else:
            ok_p = (doubled == s_minus)
        if not ok_p:
            f2_prime_ok = False
            break

    passed = (
        counts_500["UNPROVED"] == 0
        and counts_2001["UNPROVED"] == 0
        and gauss_ok
        and mobius_inv_ok
        and f2_prime_ok
        and f2_sqf_killed_500 == sqf_total_500
    )
    return {
        "passed": passed,
        "odd_composites_le_500": odd_comp_500,
        "killed_le_500": odd_comp_500 - counts_500["UNPROVED"],
        "breakdown_le_500": counts_500,
        "odd_composites_le_2001": odd_comp_2001,
        "killed_le_2001": odd_comp_2001 - counts_2001["UNPROVED"],
        "breakdown_le_2001": counts_2001,
        "f2_frobenius_le_500": {
            "killed": f2_killed_500,
            "total": odd_comp_500,
            "squarefree_killed": f2_sqf_killed_500,
            "squarefree_total": sqf_total_500,
            "non_squarefree_survivors_closed_by_case_A": f2_surv_500,
        },
        "gauss_vanishing_mod_phi_pj": gauss_vanish,
        "mobius_inversion_le_60_ok": mobius_inv_ok,
        "f2_prime_paley_laws_ok": f2_prime_ok,
    }


def build_projective_plane_from_perm(f, m):
    n = m - 1
    points = []
    for x in range(n):
        for y in range(m):
            points.append(("A", x, y))
    for y in range(m):
        points.append(("V", y))
    for a in range(n):
        points.append(("S", a))
    points.append(("S0",))
    points.append(("SINF",))

    lines = []
    # Costas shifted curves L_{a,b}
    for a in range(n):
        for b in range(m):
            pts = {("A", x, (f[(x + a) % n] + b) % m) for x in range(n)}
            pts.add(("V", b))
            pts.add(("S", a))
            lines.append(("L", a, b, frozenset(pts)))
    # Horizontal lines H_b
    for b in range(m):
        pts = {("A", x, b) for x in range(n)}
        pts.add(("V", b))
        pts.add(("S0",))
        lines.append(("H", b, frozenset(pts)))
    # Vertical grid lines V_x
    for x in range(n):
        pts = {("A", x, y) for y in range(m)}
        pts.add(("SINF",))
        lines.append(("Vx", x, frozenset(pts)))
    # Vertical axis V_inf
    vinf = {("V", y) for y in range(m)}
    vinf.add(("SINF",))
    lines.append(("VINF", frozenset(vinf)))
    # Line at infinity L_inf
    linf = {("S", a) for a in range(n)}
    linf.add(("S0",))
    linf.add(("SINF",))
    lines.append(("LINF", frozenset(linf)))
    return points, lines


def verify_projective_plane(points, lines, m):
    expected = m * m + m + 1
    if len(points) != expected or len(lines) != expected:
        return False
    line_sets = [ln[-1] for ln in lines]
    if any(len(ls) != m + 1 for ls in line_sets):
        return False
    # Every pair of distinct lines intersects in exactly 1 point
    for i in range(len(line_sets)):
        li = line_sets[i]
        for j in range(i + 1, len(line_sets)):
            if len(li & line_sets[j]) != 1:
                return False
    # Every pair of distinct points lies on a unique line
    pt_to_lines = {pt: set() for pt in points}
    for idx, ls in enumerate(line_sets):
        for pt in ls:
            pt_to_lines[pt].add(idx)
    if any(len(s) != m + 1 for s in pt_to_lines.values()):
        return False
    pts_list = list(points)
    for i in range(len(pts_list)):
        si = pt_to_lines[pts_list[i]]
        for j in range(i + 1, len(pts_list)):
            if len(si & pt_to_lines[pts_list[j]]) != 1:
                return False
    return True


def check_cc4_welch_rigidity_and_plane():
    welch_counts = {}
    all_welch_ok = True
    for p in [3, 5, 7, 11, 13]:
        n = p - 1
        qrs = [x for x in range(1, p) if legendre(x, p) == 1]
        qnrs = [x for x in range(1, p) if legendre(x, p) == -1]
        qrs_rest = [x for x in qrs if x != 1]
        f = [0] * n
        f[0] = 1
        used_qr = {1}
        used_qnr = set()
        total = [0]
        non_welch = [0]

        def bt(pos):
            if pos == n:
                if is_circular_costas(f, p):
                    total[0] += 1
                    if not is_welch_perm(f, p):
                        non_welch[0] += 1
                return
            pool = qrs_rest if (pos % 2 == 0) else qnrs
            used = used_qr if (pos % 2 == 0) else used_qnr
            for v in pool:
                if v in used:
                    continue
                f[pos] = v
                ok = True
                for d in range(1, pos + 1):
                    diff = (v - f[pos - d]) % p
                    for j in range(pos - d):
                        if (f[j + d] - f[j]) % p == diff:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    used.add(v)
                    bt(pos + 1)
                    used.remove(v)

        bt(1)
        phi_n = euler_phi(n)
        ok_p = (total[0] == phi_n) and (non_welch[0] == 0)
        if not ok_p:
            all_welch_ok = False
        welch_counts[str(p)] = {
            "circ_costas_f0_eq_1": total[0],
            "phi_p_minus_1": phi_n,
            "non_welch": non_welch[0],
            "ok": ok_p,
        }

    # Constructive Lenz-Barlotti projective plane verification for p = 3, 5, 7
    planes = {}
    planes_ok = True
    for p in [3, 5, 7]:
        g = primitive_root(p)
        f = tuple(pow(g, i, p) for i in range(p - 1))
        pts, lns = build_projective_plane_from_perm(f, p)
        pp_ok = verify_projective_plane(pts, lns, p)
        # Verify elation (y -> y + 1 mod p) and homology (x -> x + 1 mod p-1, S_a -> S_{a-1}) preserve line set!
        line_set = {ln[-1] for ln in lns}

        def elation(pt):
            tag = pt[0]
            if tag == "A":
                return ("A", pt[1], (pt[2] + 1) % p)
            if tag == "V":
                return ("V", (pt[1] + 1) % p)
            return pt

        def homology(pt):
            tag = pt[0]
            if tag == "A":
                return ("A", (pt[1] + 1) % (p - 1), pt[2])
            if tag == "S":
                return ("S", (pt[1] - 1) % (p - 1))
            return pt

        el_ok = all(frozenset(elation(pt) for pt in ls) in line_set for ls in line_set)
        hom_ok = all(frozenset(homology(pt) for pt in ls) in line_set for ls in line_set)
        ok_p = pp_ok and el_ok and hom_ok
        if not ok_p:
            planes_ok = False
        planes[str(p)] = {
            "points": len(pts),
            "lines": len(lns),
            "projective_plane_axioms": pp_ok,
            "elation_Z_p_collineation": el_ok,
            "homology_Z_p_minus_1_collineation": hom_ok,
        }

    return {
        "passed": all_welch_ok and planes_ok,
        "welch_rigidity": welch_counts,
        "lenz_barlotti_planes": planes,
    }


# ============================================================================
# PART 2: DIWAN QUESTION 2, k = 5 (arXiv:2407.01198)
# ============================================================================

def check_d1_abelian_no_pure_edge_stall():
    groups = [
        ("Z2", (2,)),
        ("Z3", (3,)),
        ("Z4", (4,)),
        ("Z5", (5,)),
        ("Z6", (6,)),
        ("Z7", (7,)),
        ("Z8", (8,)),
        ("Z9", (9,)),
        ("Z10", (10,)),
        ("Z2xZ2", (2, 2)),
        ("Z2xZ2xZ2", (2, 2, 2)),
        ("Z4xZ2", (4, 2)),
        ("Z4xZ2xZ2", (4, 2, 2)),
        ("Z4xZ4", (4, 4)),
        ("Z3xZ3", (3, 3)),
        ("Z6xZ2", (6, 2)),
    ]
    results = {}
    all_ok = True
    for name, mods in groups:
        elems = list(itertools.product(*(range(m) for m in mods)))
        order = len(elems)

        def add(a, b):
            return tuple((x + y) % m for x, y, m in zip(a, b, mods))

        def neg(a):
            return tuple((-x) % m for x, m in zip(a, mods))

        def sub(a, b):
            return tuple((x - y) % m for x, y, m in zip(a, b, mods))

        zero = tuple(0 for _ in mods)
        a2_size = sum(1 for a in elems if add(a, a) == zero)
        stalls = 0
        for ex in elems:
            for ey in elems:
                s = add(ex, ey)
                target = neg(s)
                if target not in (s, sub(ey, ex), sub(ex, ey)):
                    stalls += 1
        formula = (order - a2_size) * (order - 2 * a2_size)
        no_stall_actual = (stalls == 0)
        no_stall_pred = (order // a2_size <= 2)
        ok_g = (stalls == formula) and (no_stall_actual == no_stall_pred)
        if not ok_g:
            all_ok = False
        results[name] = {
            "order": order,
            "A2_order": a2_size,
            "index_A_mod_A2": order // a2_size,
            "stalls": stalls,
            "formula": formula,
            "no_pure_edge_stall": no_stall_actual,
        }
    return {
        "passed": all_ok and (results["Z5"]["stalls"] == 12),
        "groups_checked": len(groups),
        "z5_stall_fraction": str(Fraction(results["Z5"]["stalls"], 25)),
        "groups": results,
    }


def precompute_cycles_at(n, edges):
    m = len(edges)
    adj = [[] for _ in range(n)]
    for ei, (u, v) in enumerate(edges):
        adj[u].append((v, ei))
        adj[v].append((u, ei))
    cycles_at = [[] for _ in range(m)]
    for max_e in range(m):
        u0, v0 = edges[max_e]
        stack = [(u0, 1 << u0, [])]
        while stack:
            curr, mask, path = stack.pop()
            for nxt, ei in adj[curr]:
                if ei >= max_e:
                    continue
                if nxt == v0:
                    cycles_at[max_e].append(tuple(path + [ei]))
                elif not (mask & (1 << nxt)):
                    stack.append((nxt, mask | (1 << nxt), path + [ei]))
    return cycles_at


def count_zero_mod5_cycles_independent(n, edges, weights):
    adj = [[] for _ in range(n)]
    for (u, v), wt in zip(edges, weights):
        adj[u].append((v, wt))
        adj[v].append((u, wt))
    total_cycles = 0
    zero_cycles = 0
    for start in range(n):
        # Canonical undirected cycle: start is minimum vertex, second vertex < last vertex
        stack = [(start, 1 << start, 0, 0, -1)]
        while stack:
            curr, mask, length, wsum, first_step = stack.pop()
            for nxt, wt in adj[curr]:
                if nxt == start:
                    if length >= 2 and curr > first_step:
                        total_cycles += 1
                        if (wsum + wt) % 5 == 0:
                            zero_cycles += 1
                elif nxt > start and not (mask & (1 << nxt)):
                    fs = nxt if length == 0 else first_step
                    stack.append((nxt, mask | (1 << nxt), length + 1, (wsum + wt) % 5, fs))
    return total_cycles, zero_cycles


def extend_k5_from_prefix(n, edges, prefix_len, reps, limit_sols=None):
    cyc = precompute_cycles_at(n, edges)
    m = len(edges)
    w = [0] * m
    sols = []
    nodes = [0]

    def dfs(ei):
        nodes[0] += 1
        if ei == m:
            sols.append(tuple(w))
            return
        forb = 0
        for c in cyc[ei]:
            s = 0
            for e in c:
                s += w[e]
            forb |= (1 << ((-s) % 5))
            if forb == 31:
                return
        for val in range(5):
            if not (forb & (1 << val)):
                w[ei] = val
                dfs(ei + 1)
                if limit_sols is not None and len(sols) >= limit_sols:
                    return

    for rep in reps:
        for i in range(prefix_len):
            w[i] = rep[i]
        dfs(prefix_len)
        if limit_sols is not None and len(sols) >= limit_sols:
            break
    return sols, nodes[0]


def canonical_complete(n, w):
    edges = [(u, v) for v in range(1, n) for u in range(v)]
    idx = {e: i for i, e in enumerate(edges)}
    best = None
    for perm in itertools.permutations(range(n)):
        base = tuple(
            w[idx[(min(perm[u], perm[v]), max(perm[u], perm[v]))]]
            for u, v in edges
        )
        for c in (1, 2, 3, 4):
            cand = tuple((c * x) % 5 for x in base)
            if best is None or cand < best:
                best = cand
    return best


def partitions_ge3(n, min_v=3):
    if n == 0:
        yield ()
        return
    for x in range(min_v, n + 1):
        for rest in partitions_ge3(n - x, x):
            yield (x,) + rest


def check_d2_complete_n_le_9_proof():
    # Step 0: Verify odd-k pure-edge reduction bijection for k=5 (2^{-1} == 3 mod 5)
    inv2_ok = ((2 * 3) % 5 == 1)

    # Step 1: Compute ALL valid K_4 weightings once (3276 total)
    e4 = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)]
    e4_idx = {e: i for i, e in enumerate(e4)}
    cyc4 = precompute_cycles_at(4, e4)
    k4_valid = []
    for w in itertools.product(range(5), repeat=6):
        ok = True
        for ei in range(6):
            for c in cyc4[ei]:
                if (w[ei] + sum(w[e] for e in c)) % 5 == 0:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            k4_valid.append(w)

    # Full S_4 x (Z/5Z)* orbits of K_4
    k4_orbs_full = sorted({canonical_complete(4, w) for w in k4_valid})

    # Step 2: K_5 -> K_6 -> K_7 (unique delta=6 graph on n=7)
    e5 = [(u, v) for v in range(1, 5) for u in range(v)]
    sols5, nodes5 = extend_k5_from_prefix(5, e5, 6, k4_orbs_full)
    k5_orbs = sorted({canonical_complete(5, s) for s in sols5})

    e6 = [(u, v) for v in range(1, 6) for u in range(v)]
    sols6, nodes6 = extend_k5_from_prefix(6, e6, 10, k5_orbs)
    k6_orbs = sorted({canonical_complete(6, s) for s in sols6})

    e7 = [(u, v) for v in range(1, 7) for u in range(v)]
    sols7, nodes7 = extend_k5_from_prefix(7, e7, 15, k6_orbs)

    # Step 3: K_8 - M (unique edge-maximal Delta(Gbar)<=1 complement on n=8)
    # Complement matching {(0,7),(1,6),(2,5),(3,4)} -> EVERY perm of K_4={0,1,2,3} extends to Aut(K_8 - M)!
    match_rm = {(0, 7), (1, 6), (2, 5), (3, 4)}
    e8m = [(u, v) for v in range(1, 8) for u in range(v) if (u, v) not in match_rm]
    sols8m, nodes8m = extend_k5_from_prefix(8, e8m, 6, k4_orbs_full)

    # Step 4: Enumerate ALL edge-maximal Delta(Gbar)<=2 complements on n=9 (must be 9 total!)
    max_d2_specs = []
    for s in (0, 1, 2):
        for p in partitions_ge3(9 - s):
            max_d2_specs.append((p, s))

    n9_results = {}
    all_n9_zero = True

    # 4a. K_{3,3,3} = K_9 - (C_3 U C_3 U C_3) (K_4-free -> uses exact Aut(K_{2,2,2}) orbits of octahedron!)
    oct_verts = [0, 1, 3, 4, 6, 7]
    oct_order = [(0, 3), (0, 6), (3, 6), (1, 3), (1, 6), (0, 4), (1, 4), (4, 6), (0, 7), (1, 7), (3, 7), (4, 7)]
    v2i = {v: i for i, v in enumerate(oct_verts)}
    oct_edges_idx = [(v2i[u], v2i[v]) for u, v in oct_order]
    k3_orbs = sorted({
        min(tuple((s * x) % 5 for x in perm) for perm in itertools.permutations((a, b, c)) for s in (1, 2, 3, 4))
        for a in range(5) for b in range(5) for c in range(5)
        if (a + b + c) % 5 != 0
    })
    oct_sols, nodes_oct = extend_k5_from_prefix(6, oct_edges_idx, 3, k3_orbs)
    oct_aut = []
    for p_ord in itertools.permutations([0, 1, 2]):
        for fl0 in ([0, 1], [1, 0]):
            for fl1 in ([0, 1], [1, 0]):
                for fl2 in ([0, 1], [1, 0]):
                    fls = [fl0, fl1, fl2]
                    mp = {}
                    for pi in range(3):
                        mp[3 * pi] = 3 * p_ord[pi] + fls[pi][0]
                        mp[3 * pi + 1] = 3 * p_ord[pi] + fls[pi][1]
                    oct_aut.append(mp)
    oct_e2i = {(min(u, v), max(u, v)): i for i, (u, v) in enumerate(oct_order)}
    oct_orbs = set()
    for sol in oct_sols:
        best = None
        for mp in oct_aut:
            base = tuple(sol[oct_e2i[(min(mp[u], mp[v]), max(mp[u], mp[v]))]] for u, v in oct_order)
            for s in (1, 2, 3, 4):
                cand = tuple((s * x) % 5 for x in base)
                if best is None or cand < best:
                    best = cand
        oct_orbs.add(best)
    oct_orbs = sorted(oct_orbs)

    e333 = list(oct_order)
    for u in [3, 4, 6, 7]:
        e333.append((2, u))
    for u in [0, 1, 2, 6, 7]:
        e333.append((min(5, u), max(5, u)))
    for u in [0, 1, 2, 3, 4, 5]:
        e333.append((u, 8))
    sols333, nodes333 = extend_k5_from_prefix(9, e333, 12, oct_orbs)
    if len(sols333) != 0:
        all_n9_zero = False
    n9_results["K_9-(C3+C3+C3)=K_{3,3,3}"] = {
        "edges": len(e333),
        "prefix": "K_{2,2,2}",
        "prefix_orbits": len(oct_orbs),
        "solutions": len(sols333),
        "nodes": nodes333,
    }

    # 4b. The remaining 8 maximal Delta(Gbar)<=2 complements on n=9 (all contain K_4)
    n9_k4_specs = [
        ("K_9-C9", [(i, (i + 1) % 9) for i in range(9)]),
        ("K_9-(C6+C3)", [(i, (i + 1) % 6) for i in range(6)] + [(6, 7), (7, 8), (8, 6)]),
        ("K_9-(C5+C4)", [(i, (i + 1) % 5) for i in range(5)] + [(5, 6), (6, 7), (7, 8), (8, 5)]),
        ("K_9-(C8+P1)", [(i, (i + 1) % 8) for i in range(8)]),
        ("K_9-(C5+C3+P1)", [(i, (i + 1) % 5) for i in range(5)] + [(5, 6), (6, 7), (7, 5)]),
        ("K_9-(C4+C4+P1)", [(i, (i + 1) % 4) for i in range(4)] + [(4 + i, 4 + ((i + 1) % 4)) for i in range(4)]),
        ("K_9-(C7+P2)", [(i, (i + 1) % 7) for i in range(7)] + [(7, 8)]),
        ("K_9-(C4+C3+P2)", [(i, (i + 1) % 4) for i in range(4)] + [(4, 5), (5, 6), (6, 4), (7, 8)]),
    ]
    for name, non_edges in n9_k4_specs:
        non_set = {(min(u, v), max(u, v)) for u, v in non_edges}
        # Find a K_4 (preferring one inside a K_5 if present)
        k4 = None
        for comb in itertools.combinations(range(9), 5):
            if all((comb[i], comb[j]) not in non_set for i in range(5) for j in range(i + 1, 5)):
                k4 = list(comb[:4])
                break
        if k4 is None:
            for comb in itertools.combinations(range(9), 4):
                if all((comb[i], comb[j]) not in non_set for i in range(4) for j in range(i + 1, 4)):
                    k4 = list(comb)
                    break
        placed = list(k4)
        rest = [v for v in range(9) if v not in placed]
        while rest:
            best_v = max(rest, key=lambda v: sum(1 for u in placed if (min(v, u), max(v, u)) not in non_set))
            placed.append(best_v)
            rest.remove(best_v)
        pos = {v: i for i, v in enumerate(placed)}
        edges_ord = []
        for i in range(1, 9):
            for j in range(i):
                u, v = placed[j], placed[i]
                if (min(u, v), max(u, v)) not in non_set:
                    edges_ord.append((j, i))
        # Compute EXACT subgroup of S_4 that extends to Aut(G)!
        rel_non = {(min(pos[u], pos[v]), max(pos[u], pos[v])) for u, v in non_set}
        ext_perms = []
        for p4 in itertools.permutations(range(4)):
            ok_ext = False
            for p5 in itertools.permutations(range(4, 9)):
                full = p4 + p5
                if all((min(full[u], full[v]), max(full[u], full[v])) in rel_non for u, v in rel_non):
                    ok_ext = True
                    break
            if ok_ext:
                ext_perms.append(p4)
        k4_orbs_g = set()
        for w in k4_valid:
            best = None
            for p4 in ext_perms:
                base = tuple(w[e4_idx[(min(p4[u], p4[v]), max(p4[u], p4[v]))]] for u, v in e4)
                for s in (1, 2, 3, 4):
                    cand = tuple((s * x) % 5 for x in base)
                    if best is None or cand < best:
                        best = cand
            k4_orbs_g.add(best)
        k4_orbs_g = sorted(k4_orbs_g)
        sols_g, nodes_g = extend_k5_from_prefix(9, edges_ord, 6, k4_orbs_g)
        if len(sols_g) != 0:
            all_n9_zero = False
        n9_results[name] = {
            "edges": len(edges_ord),
            "ext_stab_K4": len(ext_perms),
            "K4_orbits": len(k4_orbs_g),
            "solutions": len(sols_g),
            "nodes": nodes_g,
        }

    passed = (
        inv2_ok
        and len(k4_valid) == 3276
        and len(k4_orbs_full) == 55
        and len(k5_orbs) == 55
        and len(k6_orbs) == 11
        and len(sols7) == 0
        and len(sols8m) == 0
        and len(max_d2_specs) == 9
        and len(n9_results) == 9
        and all_n9_zero
    )
    return {
        "passed": passed,
        "k4_valid_total": len(k4_valid),
        "k4_orbits": len(k4_orbs_full),
        "k5_orbits": len(k5_orbs),
        "k6_orbits": len(k6_orbs),
        "K_7": {"edges": 21, "solutions": len(sols7), "nodes": nodes7},
        "K_8_minus_M": {"edges": 24, "solutions": len(sols8m), "nodes": nodes8m},
        "maximal_Delta_le_2_count_n9": len(max_d2_specs),
        "n9_all_9_minimal_delta6": n9_results,
    }, k6_orbs


def check_d3_sharp_delta5_witnesses(k6_orbs):
    # 1. Classify all 11 K_6 orbits into vertex-induced vs pure-edge
    e6 = [(u, v) for v in range(1, 6) for u in range(v)]
    e6_idx = {e: i for i, e in enumerate(e6)}
    vi_count = 0
    pure_edge_count = 0
    for rep in k6_orbs:
        a0 = (3 * (rep[e6_idx[(0, 1)]] + rep[e6_idx[(0, 2)]] - rep[e6_idx[(1, 2)]])) % 5
        a = [a0] + [(rep[e6_idx[(0, v)]] - a0) % 5 for v in range(1, 6)]
        if all((a[u] + a[v]) % 5 == rep[e6_idx[(u, v)]] for u, v in e6):
            vi_count += 1
        else:
            pure_edge_count += 1

    # 2. Verify K_7 - e (20 edges, delta = 5) explicit witness independently on ALL simple cycles!
    e7 = [(u, v) for v in range(1, 7) for u in range(v)]
    e7_me = [e for e in e7 if e != (5, 6)]
    w_k7me = (0, 0, 1, 0, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 0)
    tot_k7me, zero_k7me = count_zero_mod5_cycles_independent(7, e7_me, w_k7me)

    # 3. Verify K_{5,5} (10v, 25e, delta=5, triangle-free bipartite!) and K_{5,6} (11v, 30e, delta=5!)
    # General construction: w(u, v) = 1 for u in {0,1,2,3}, w(4, v) = 0 for all v in R!
    e_k55 = [(u, 5 + v) for u in range(5) for v in range(5)]
    w_k55 = tuple(1 if u < 4 else 0 for u in range(5) for _ in range(5))
    tot_k55, zero_k55 = count_zero_mod5_cycles_independent(10, e_k55, w_k55)

    e_k56 = [(u, 5 + v) for u in range(5) for v in range(6)]
    w_k56 = tuple(1 if u < 4 else 0 for u in range(5) for _ in range(6))
    tot_k56, zero_k56 = count_zero_mod5_cycles_independent(11, e_k56, w_k56)

    passed = (
        vi_count == 1
        and pure_edge_count == 10
        and tot_k7me > 0
        and zero_k7me == 0
        and tot_k55 == 3940
        and zero_k55 == 0
        and tot_k56 > 0
        and zero_k56 == 0
    )
    return {
        "passed": passed,
        "K_6_orbits": {"vertex_induced": vi_count, "genuinely_pure_edge": pure_edge_count},
        "K_7_minus_e": {"edges": 20, "total_simple_cycles": tot_k7me, "zero_mod_5_cycles": zero_k7me},
        "K_5_5_bipartite": {"edges": 25, "total_simple_cycles": tot_k55, "zero_mod_5_cycles": zero_k55},
        "K_5_6_bipartite": {"edges": 30, "total_simple_cycles": tot_k56, "zero_mod_5_cycles": zero_k56},
    }, (e7_me, w_k7me)


# ============================================================================
# NEGATIVE & MUTATION TRAPS T1..T6
# ============================================================================

def check_traps(k7me_data):
    e7_me, w_k7me = k7me_data

    # T1: Singer (15, 7, 3) difference set is NOT skew-Hadamard & FAILS C_eps(t) = -1!
    d_singer = {1, 2, 3, 5, 6, 9, 11}
    lams = {sum(1 for x in d_singer if (x + t) % 15 in d_singer) for t in range(1, 15)}
    eps_s = [0] + [1 if x in d_singer else -1 for x in range(1, 15)]
    autocorrs = sorted({sum(eps_s[z] * eps_s[(z + t) % 15] for z in range(15)) for t in range(1, 15)})
    t1_caught = (lams == {3}) and (autocorrs != [-1]) and (6 in d_singer and (15 - 6) in d_singer)

    # T2: Swapping two adjacent entries of Welch at p=7 breaks BOTH IsCircularCostas AND Projective Plane axioms!
    g7 = primitive_root(7)
    w7 = [pow(g7, i, 7) for i in range(6)]
    w7_mut = list(w7)
    w7_mut[0], w7_mut[1] = w7_mut[1], w7_mut[0]
    pts_mut, lns_mut = build_projective_plane_from_perm(tuple(w7_mut), 7)
    t2_caught = (is_circular_costas(tuple(w7), 7) and (not is_circular_costas(tuple(w7_mut), 7)) and (not verify_projective_plane(pts_mut, lns_mut, 7)))

    # T3: Exhaustive permutation check at M=4 (6 perms) & M=6 (120 perms) confirms 0 circular Costas perms!
    c4 = sum(1 for p in itertools.permutations(range(1, 4)) if is_circular_costas(p, 4))
    c6 = sum(1 for p in itertools.permutations(range(1, 6)) if is_circular_costas(p, 6))
    t3_caught = (c4 == 0) and (c6 == 0)

    # T4: Restoring the single missing edge (5, 6) to the K_7 - e witness creates a 0 mod 5 cycle for ALL 5 weights!
    e7_full = list(e7_me) + [(5, 6)]
    z_by_val = []
    for val in range(5):
        _, zc = count_zero_mod5_cycles_independent(7, e7_full, list(w_k7me) + [val])
        z_by_val.append(zc)
    t4_caught = all(zc > 0 for zc in z_by_val)

    # T5: Setting all weights of K_{5,5} to 1 (removing the 0-row) creates 1440 zero-mod-5 Hamiltonian 10-cycles!
    e_k55 = [(u, 5 + v) for u in range(5) for v in range(5)]
    _, z_all1 = count_zero_mod5_cycles_independent(10, e_k55, [1] * 25)
    t5_caught = (z_all1 == 1440)

    # T6: Naive spanning-tree gauge-fixing w(u,v) -> w(u,v) + phi(u) + phi(v) BREAKS cycle sums mod 5!
    # Take valid K_5 weighting (0,0,1,0,1,1,0,1,1,1) (0 zero-mod-5 cycles) and shift phi = [1,0,0,0,0]:
    e5 = [(u, v) for v in range(1, 5) for u in range(v)]
    w5_good = (0, 0, 1, 0, 1, 1, 0, 1, 1, 1)
    _, z5_before = count_zero_mod5_cycles_independent(5, e5, w5_good)
    phi = [1, 0, 0, 0, 0]
    w5_shifted = tuple((wt + phi[u] + phi[v]) % 5 for (u, v), wt in zip(e5, w5_good))
    _, z5_after = count_zero_mod5_cycles_independent(5, e5, w5_shifted)
    t6_caught = (z5_before == 0) and (z5_after > 0)

    traps = {
        "T1_singer_15_not_skew": {"caught": t1_caught, "autocorrs": autocorrs},
        "T2_welch_mut_breaks_plane": {"caught": t2_caught},
        "T3_even_M_exhaustive_zero": {"caught": t3_caught, "M4": c4, "M6": c6},
        "T4_K7_minus_e_restore_edge_all5_fail": {"caught": t4_caught, "zero_cycles_by_weight": z_by_val},
        "T5_K55_all_ones_hamiltonian_trap": {"caught": t5_caught, "zero_10_cycles": z_all1},
        "T6_naive_gauge_shift_invalid_mod5": {"caught": t6_caught, "before": z5_before, "after": z5_after},
    }
    passed = all(v["caught"] for v in traps.values())
    return {"passed": passed, "traps": traps}


def main():
    cc1 = check_cc1_even_m_parity()
    cc2 = check_cc2_autocorr_and_paley_exhaustion()
    cc3 = check_cc3_complete_odd_composite_nogo()
    cc4 = check_cc4_welch_rigidity_and_plane()
    d1 = check_d1_abelian_no_pure_edge_stall()
    d2, k6_orbs = check_d2_complete_n_le_9_proof()
    d3, k7me_data = check_d3_sharp_delta5_witnesses(k6_orbs)
    traps = check_traps(k7me_data)

    checks = {
        "CC1_even_M_parity": cc1,
        "CC2_autocorr_paley_exhaustion": cc2,
        "CC3_complete_odd_composite_nogo": cc3,
        "CC4_welch_rigidity_and_plane": cc4,
        "D1_abelian_no_pure_edge_stall": d1,
        "D2_complete_n_le_9_diwan_k5": d2,
        "D3_sharp_delta5_witnesses": d3,
    }
    passed_checks = sum(1 for v in checks.values() if v["passed"])
    total_checks = len(checks)
    traps_caught = sum(1 for v in traps["traps"].values() if v["caught"])
    total_traps = len(traps["traps"])
    all_passed = (passed_checks == total_checks) and traps["passed"]

    payload = {
        "suite": "circular_costas_character_and_diwan_k5",
        "all_passed": all_passed,
        "checks_passed": passed_checks,
        "checks_total": total_checks,
        "traps_caught": traps_caught,
        "traps_total": total_traps,
        "checks": checks,
        "traps": traps,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    digest = hashlib.sha256(canon.encode("utf-8")).hexdigest()[:12]
    out = {
        "payload_sha256_12": digest,
        "summary": {
            "all_passed": all_passed,
            "checks": f"{passed_checks}/{total_checks}",
            "traps": f"{traps_caught}/{total_traps}",
        },
        "payload": payload,
    }
    print(json.dumps(out, sort_keys=True, indent=2))
    raise SystemExit(0 if all_passed else 1)


if __name__ == "__main__":
    main()
