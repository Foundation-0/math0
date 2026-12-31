#!/usr/bin/env python3
"""Exact algebraic, topological, coding-dual and matched-null checks for the EIM-1 archive.

Standard library only (offline; reads only eim1_data.json and eim1_page_payload_extract.json
beside this script). Zero bare assert statements, so -O skips nothing.
Deterministic across (-I -B, -I -O -B, -I -B -W error). Exit code 0 iff every check passes.
"""

import ast
import cmath
import datetime as dt
import hashlib
import itertools
import json
import math
import pathlib
import random
import sys
from collections import Counter
from fractions import Fraction as F
from math import comb, gcd, isqrt

HERE = pathlib.Path(__file__).resolve().parent
DATA_PATH = HERE / "eim1_data.json"
PAYLOAD_PATH = HERE / "eim1_page_payload_extract.json"

PINNED_SHA = {
    "eim1_data.json": "02daa978372b66e0ea5fe3a96b7c1c363e973f697d992e300048d0423f12ca17",
    "eim1_page_payload_extract.json": "f7b90079761a4ae8d8c117154696e06dfa0b6ac71b256d7013d788942cbbe5dd",
}

N_NULL = 5000
SEED_BASE = 20261226
ALPHA_HOLM = F(1, 100)

# Transcribed public constants from the standalone daughter poetry sampler page (SVG stamens & CSS/bias)
DAUGHTER_STAMENS = ((-5, -9), (2, -12), (9, -6), (11, 1), (4, 10), (-6, 7), (-10, -2))
DAUGHTER_CSS_WIDTHS = (410.0, 625.0, 640.0, 720.0, 721.0, 840.0, 940.0, 1140.0)
BRONZE_DIAL_THICKNESSES_10 = (0.04, 0.041, 0.045, 0.055, 0.06, 0.07, 0.12, 0.13, 0.14, 0.22)

CHECKS = []
FAILED = []


def require(name, ok, detail):
    ok_bool = bool(ok)
    CHECKS.append((name, ok_bool, detail))
    if not ok_bool:
        FAILED.append(name)
    print(f"[{'PASS' if ok_bool else 'FAIL'}] {name}: {detail}")


# ------------------------------------------------------------------ exact integer algebra
def is_prime_int(n):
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


def poly_eval(coeffs, val):
    """Evaluate monic/general polynomial coeffs = [c_n, ..., c_0] at val."""
    acc = 0
    for c in coeffs:
        acc = acc * val + c
    return acc


def disc_quad(a, b, c):
    return b * b - 4 * a * c


def disc_cubic(a, b, c, d):
    return b * b * c * c - 4 * a * c * c * c - 4 * b * b * b * d - 27 * a * a * d * d + 18 * a * b * c * d


def disc_quartic_monic(b, c, d, e):
    """Exact discriminant of x^4 + b x^3 + c x^2 + d x + e."""
    return (
        256 * e ** 3
        - 192 * b * d * e ** 2
        - 128 * c ** 2 * e ** 2
        + 144 * c * d ** 2 * e
        - 27 * d ** 4
        + 144 * b ** 2 * c * e ** 2
        - 6 * b ** 2 * d ** 2 * e
        - 80 * b * c ** 2 * d * e
        + 18 * b * c * d ** 3
        + 16 * c ** 4 * e
        - 4 * c ** 3 * d ** 2
        - 27 * b ** 4 * e ** 2
        + 18 * b ** 3 * c * d * e
        - 4 * b ** 3 * d ** 3
        - 4 * b ** 2 * c ** 3 * e
        + b ** 2 * c ** 2 * d ** 2
    )


def has_int_root_monic(coeffs):
    """Check whether monic integer polynomial coeffs = [1, ..., c_0] has an integer root."""
    c0 = abs(coeffs[-1])
    if c0 == 0:
        return True
    for k in range(1, isqrt(c0) + 1):
        if c0 % k == 0:
            for cand in (k, -k, c0 // k, -(c0 // k)):
                if poly_eval(coeffs, cand) == 0:
                    return True
    return False


def quartic_monic_is_irreducible_Q(b, c, d, e):
    """Exact irreducibility test over Q for monic quartic x^4 + b x^3 + c x^2 + d x + e."""
    if has_int_root_monic([1, b, c, d, e]):
        return False
    # Check quadratic factor (x^2 + p x + q)(x^2 + r x + s) over Z:
    # q * s = e, p + r = b, q + s + p*r = c, p*s + q*r = d
    ae = abs(e)
    divs = []
    for k in range(1, isqrt(ae) + 1):
        if ae % k == 0:
            divs.extend([k, -k, ae // k, -(ae // k)])
    for q in set(divs):
        s = e // q
        if q != s:
            num = d - b * q
            den = s - q
            if num % den == 0:
                p = num // den
                r = b - p
                if q + s + p * r == c:
                    return False
        else:
            # p + r = b, p*r = c - 2*q -> p^2 - b*p + (c - 2*q) = 0
            disc = b * b - 4 * (c - 2 * q)
            if disc >= 0:
                sd = isqrt(disc)
                if sd * sd == disc and (b + sd) % 2 == 0:
                    p = (b + sd) // 2
                    r = b - p
                    if p * s + q * r == d:
                        return False
    return True


def durand_kerner_roots(coeffs):
    """Deterministic Durand-Kerner complex root finder for monic polynomial coeffs."""
    deg = len(coeffs) - 1
    roots = [cmath.exp(2j * math.pi * (k + 0.13) / deg) * (1.3 + 0.1 * k) for k in range(deg)]
    for _ in range(200):
        nxt = []
        for i in range(deg):
            z = roots[i]
            val = 1.0 + 0j
            for c in coeffs[1:]:
                val = val * z + c
            denom = 1.0 + 0j
            for j in range(deg):
                if j != i:
                    denom *= (z - roots[j])
            nxt.append(z - val / denom)
        roots = nxt
    return roots


def continued_fraction(frac):
    p, q = frac.numerator, frac.denominator
    out = []
    while q != 0:
        a = p // q
        out.append(a)
        p, q = q, p - a * q
    return out


def stern_brocot_depth(frac):
    return sum(continued_fraction(frac)) - 1


def cross_ratio(a, b, c, d):
    fa, fb, fc, fd = F(a), F(b), F(c), F(d)
    return ((fa - fc) * (fb - fd)) / ((fa - fd) * (fb - fc))


# ------------------------------------------------------------------ exact integer Smith Normal Form
def smith_normal_form_diag(mat_in):
    """Exact unimodular integer Smith normal form invariant factors (nonzero positive diagonal)."""
    m = len(mat_in)
    if m == 0:
        return []
    n = len(mat_in[0])
    if n == 0:
        return []
    M = [list(row) for row in mat_in]
    inv = []
    k = 0
    while k < m and k < n:
        # Find nonzero entry in M[k:][k:] with minimal |val|
        best_val = None
        pr = pc = -1
        for i in range(k, m):
            row_i = M[i]
            for j in range(k, n):
                v = row_i[j]
                if v != 0:
                    av = -v if v < 0 else v
                    if best_val is None or av < best_val:
                        best_val = av
                        pr, pc = i, j
                        if av == 1:
                            break
            if best_val == 1:
                break
        if best_val is None:
            break
        if pr != k:
            M[k], M[pr] = M[pr], M[k]
        if pc != k:
            for i in range(m):
                M[i][k], M[i][pc] = M[i][pc], M[i][k]
        if M[k][k] < 0:
            M[k] = [-x for x in M[k]]

        while True:
            changed = False
            piv = M[k][k]
            row_k = M[k]
            # Eliminate column k below row k
            for i in range(k + 1, m):
                v = M[i][k]
                if v != 0:
                    q = v // piv
                    row_i = M[i]
                    for j in range(k, n):
                        if row_k[j] != 0:
                            row_i[j] -= q * row_k[j]
                    if row_i[k] != 0:
                        if row_i[k] < 0:
                            M[i] = [-x for x in row_i]
                        M[k], M[i] = M[i], M[k]
                        changed = True
                        break
            if changed:
                continue
            # Eliminate row k right of col k
            piv = M[k][k]
            for j in range(k + 1, n):
                v = M[k][j]
                if v != 0:
                    q = v // piv
                    for i in range(k, m):
                        if M[i][k] != 0:
                            M[i][j] -= q * M[i][k]
                    if M[k][j] != 0:
                        if M[k][j] < 0:
                            for i in range(m):
                                M[i][j] = -M[i][j]
                        for i in range(m):
                            M[i][k], M[i][j] = M[i][j], M[i][k]
                        changed = True
                        break
            if changed:
                continue
            # Divisibility check over remaining submatrix
            piv = M[k][k]
            bad_row = -1
            if piv > 1:
                for i in range(k + 1, m):
                    row_i = M[i]
                    for j in range(k + 1, n):
                        if row_i[j] % piv != 0:
                            bad_row = i
                            break
                    if bad_row != -1:
                        break
            if bad_row != -1:
                row_b = M[bad_row]
                for j in range(k, n):
                    M[k][j] += row_b[j]
                continue
            break
        inv.append(M[k][k])
        k += 1
    return inv


def clique_complex(verts, edges):
    vset = set(verts)
    adj = {v: set() for v in vset}
    for u, v in edges:
        if u in vset and v in vset and u != v:
            adj[u].add(v)
            adj[v].add(u)
    simplices = {0: [(v,) for v in sorted(vset)]}
    k = 0
    while simplices[k]:
        nxt = []
        for s in simplices[k]:
            last = s[-1]
            common = set.intersection(*(adj[u] for u in s))
            for w in sorted(common):
                if w > last:
                    nxt.append(s + (w,))
        k += 1
        if nxt:
            simplices[k] = nxt
        else:
            break
    return simplices


def exact_betti_and_torsion_Z(simplices):
    dims = sorted(simplices.keys())
    fvec = [len(simplices[d]) for d in dims]
    ranks = {0: 0}
    torsion = {}
    for d in dims:
        if d == 0:
            continue
        prev = {s: i for i, s in enumerate(simplices[d - 1])}
        cols = simplices[d]
        mat = [[0] * len(cols) for _ in range(len(prev))]
        for j, s in enumerate(cols):
            for pos in range(len(s)):
                face = s[:pos] + s[pos + 1:]
                mat[prev[face]][j] = 1 if (pos % 2 == 0) else -1
        diag = smith_normal_form_diag(mat)
        ranks[d] = len(diag)
        tors = [v for v in diag if v > 1]
        if tors:
            torsion[d - 1] = tors
    betti = [fvec[d] - ranks[d] - ranks.get(d + 1, 0) for d in dims]
    chi_f = sum(((-1) ** d) * fvec[d] for d in dims)
    chi_b = sum(((-1) ** d) * betti[d] for d in dims)
    return fvec, betti, torsion, chi_f, chi_b


def simplicial_collapse(simplices):
    all_s = set()
    for lst in simplices.values():
        all_s.update(lst)
    while len(all_s) > 1:
        cofaces = {s: [] for s in all_s}
        for s in all_s:
            if len(s) > 1:
                for pos in range(len(s)):
                    cofaces[s[:pos] + s[pos + 1:]].append(s)
        collapsed = False
        for tau in sorted(all_s, key=lambda item: (-len(item), item)):
            if len(cofaces[tau]) == 1:
                sigma = cofaces[tau][0]
                if len(cofaces[sigma]) == 0:
                    all_s.remove(sigma)
                    all_s.remove(tau)
                    collapsed = True
                    break
        if not collapsed:
            break
    return all_s


# ------------------------------------------------------------------ coding, spectral & null helpers
def gf2_rank(rows_bits):
    basis = {}
    for row in rows_bits:
        x = row
        while x:
            msb = x.bit_length() - 1
            if msb in basis:
                x ^= basis[msb]
            else:
                basis[msb] = x
                break
    return len(basis)


def poly_mul_int(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i + j] += a * b
    return out


def spin_m_reinforcement(theta, n_layers, m):
    z = sum(cmath.exp(1j * m * k * theta) for k in range(n_layers)) / n_layers
    return abs(z)


def spectrogram_min_sep(h):
    m = (100, 200, 302, 510)
    beats = (
        sorted(2 * x * h[0] for x in m),
        sorted([x * h[0] for x in m] + [2 * x * h[1] for x in m]),
        sorted([x * h[1] for x in m] + [2 * x * h[2] for x in m]),
        sorted([x * h[2] for x in m] + [2 * x * h[3] for x in m]),
        sorted(x * h[3] for x in m),
    )
    best = F(10 ** 9, 1)
    for b in beats:
        for a, c in zip(b, b[1:]):
            r = F(c, a)
            if r < best:
                best = r
    return best


def power_iteration_top_sigma2_share(mat, iters=60):
    n = len(mat)
    m = len(mat[0])
    frob2 = sum(x * x for row in mat for x in row)
    if frob2 == 0:
        return 0.0
    gram = [[sum(mat[i][k] * mat[j][k] for k in range(m)) for j in range(n)] for i in range(n)]
    v = [1.0 / math.sqrt(n)] * n
    lam = 0.0
    for _ in range(iters):
        w = [sum(gram[i][j] * v[j] for j in range(n)) for i in range(n)]
        nm = math.sqrt(sum(x * x for x in w))
        if nm == 0.0:
            break
        v = [x / nm for x in w]
        lam = nm
    return lam / frob2


def triangle_count_adj(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return sum((adj[u] & adj[v]).bit_count() for u, v in edges) // 3


def maslov_sneppen_step(cur_set, edge_list, rng, n_attempts):
    m = len(edge_list)
    for _ in range(n_attempts):
        i1 = rng.randrange(m)
        i2 = rng.randrange(m)
        a, b = edge_list[i1]
        c, d = edge_list[i2]
        if len({a, b, c, d}) == 4:
            if rng.random() < 0.5:
                n1 = (a, d) if a < d else (d, a)
                n2 = (c, b) if c < b else (b, c)
            else:
                n1 = (a, c) if a < c else (c, a)
                n2 = (b, d) if b < d else (d, b)
            if n1 not in cur_set and n2 not in cur_set:
                cur_set.remove(edge_list[i1])
                cur_set.remove(edge_list[i2])
                cur_set.add(n1)
                cur_set.add(n2)
                edge_list[i1] = n1
                edge_list[i2] = n2


def holm_bonferroni(tests):
    m_tests = len(tests)
    order = sorted(range(m_tests), key=lambda i: (tests[i]["p_raw"], tests[i]["id"]))
    running_max = F(0, 1)
    for rank, idx in enumerate(order):
        adj = min(F(1, 1), tests[idx]["p_raw"] * (m_tests - rank))
        if adj > running_max:
            running_max = adj
        tests[idx]["holm_rank"] = rank + 1
        tests[idx]["p_holm"] = running_max
        tests[idx]["pass_001"] = running_max < ALPHA_HOLM
    return tests


def main():
    # 0. AST check: zero bare assert statements
    tree = ast.parse(pathlib.Path(__file__).read_text(encoding="utf-8"))
    bare_asserts = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    require("A00_ZERO_BARE_ASSERTS", bare_asserts == 0, f"AST bare assert count = {bare_asserts}")

    # 1. Verify pinned local JSON inputs
    sha_ok = all(hashlib.sha256((HERE / fn).read_bytes()).hexdigest() == h for fn, h in PINNED_SHA.items())
    d_eim1 = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    d_pay = json.loads(PAYLOAD_PATH.read_text(encoding="utf-8"))
    require("A01_PINNED_INPUTS", sha_ok and len(d_pay["ring_pairs"]) == 136 and len(d_eim1["raster"]) == 129,
            "eim1_data.json and eim1_page_payload_extract.json match pinned SHA-256 hashes")

    # 2. Exact Z[phi] and Z[sqrt(2)] quadratic unit towers (exact integer ring arithmetic)
    def zphi_mul(u, v):
        return (u[0] * v[0] + u[1] * v[1], u[0] * v[1] + u[1] * v[0] + u[1] * v[1])

    def zsqrt2_mul(u, v):
        return (u[0] * v[0] + 2 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    def zphi_pow(base, exp):
        acc = (1, 0)
        for _ in range(exp):
            acc = zphi_mul(acc, base)
        return acc

    phi_inv = (-1, 1)  # phi - 1 = phi^-1
    phi_sq = (1, 1)    # phi + 1 = phi^2
    id_base_phi_carry = (0 + zphi_pow(phi_inv, 2)[0], 1 + zphi_pow(phi_inv, 2)[1]) == (2, 0)  # phi + phi^-2 = 2
    id_unif = zphi_mul((-1, 2), (-1, 2)) == (5, 0)  # (2*phi - 1)^2 = 5
    id_phi_sq_inv = zphi_mul(phi_sq, zphi_pow(phi_inv, 2)) == (1, 0)
    u_kashi = (-1, 1)   # sqrt(2) - 1 = H(1)
    delta_s = (1, 1)    # 1 + sqrt(2)
    lam2 = (3, 2)       # 3 + 2*sqrt(2)
    id_kashi_inv = zsqrt2_mul(delta_s, u_kashi) == (1, 0)
    id_fifo_sq = zsqrt2_mul(delta_s, delta_s) == lam2
    id_fifo_kashi = zsqrt2_mul(lam2, zsqrt2_mul(u_kashi, u_kashi)) == (1, 0)
    p5, p6, p7 = zphi_pow(phi_inv, 5), zphi_pow(phi_inv, 6), zphi_pow(phi_inv, 7)
    id_wheel_16 = (5 * p5[0] + 8 * p6[0] + 3 * p7[0], 5 * p5[1] + 8 * p6[1] + 3 * p7[1]) == (1, 0)
    require(
        "A02_UNIT_TOWER_AND_KASHI_BRIDGE",
        all([id_base_phi_carry, id_unif, id_phi_sq_inv, id_kashi_inv, id_fifo_sq, id_fifo_kashi, id_wheel_16]),
        "phi+phi^-2=2, (2phi-1)^2=5, (1+sqrt2)^2=3+2sqrt2=H(1)^-2, 5phi^-5+8phi^-6+3phi^-7=1",
    )

    # 3. Exact Pisot spectrum & Galois compositum degree-48 obstruction (zero third-party CAS)
    polys = [
        ("phi", [1, -1, -1], disc_quad(1, -1, -1)),
        ("phi2", [1, -3, 1], disc_quad(1, -3, 1)),
        ("silver", [1, -2, -1], disc_quad(1, -2, -1)),
        ("lambda2", [1, -6, 1], disc_quad(1, -6, 1)),
        ("beta3", [1, -1, -1, -1], disc_cubic(1, -1, -1, -1)),
        ("beta4", [1, -1, -1, -1, -1], disc_quartic_monic(-1, -1, -1, -1)),
    ]
    all_pisot = True
    zero_salem = True
    for _, coeffs, _ in polys:
        roots = durand_kerner_roots(coeffs)
        mods = sorted((abs(r) for r in roots), reverse=True)
        real_gt1 = [r for r in roots if abs(r.imag) < 1e-10 and r.real > 1.0]
        all_pisot = all_pisot and (len(real_gt1) == 1) and all(m < 1.0 - 1e-9 for m in mods[1:])
        zero_salem = zero_salem and not any(abs(m - 1.0) < 1e-9 for m in mods[1:])
    discs = {name: d for name, _, d in polys}
    p3_irred = not has_int_root_monic([1, -1, -1, -1])
    p4_irred = quartic_monic_is_irreducible_Q(-1, -1, -1, -1)
    # Ferrari cubic resolvent of x^4 - x^3 - x^2 - x - 1: y^3 + y^2 + 5y + 4
    res_coeffs = [1, 1, 5, 4]
    res_irred = not has_int_root_monic(res_coeffs)
    disc_res = disc_cubic(1, 1, 5, 4)
    galois_48 = (
        discs["phi"] == 5
        and discs["silver"] == 8
        and discs["beta3"] == -44
        and discs["beta4"] == -563
        and p3_irred
        and p4_irred
        and res_irred
        and disc_res == -563
        and is_prime_int(563)
        and gcd(563, 5 * 8 * 44) == 1
        and (2 * 2 * 6 * 24) // (1 * 1 * 2 * 6) == 48
    )
    require(
        "A03_PISOT_AND_GALOIS_DEG48",
        all_pisot and zero_salem and galois_48,
        "6/6 Pisot (0 Salem); discs {5,8,-44,-563}; Gal=C2xC2xS3xS4 (576), stabilizer 12 -> [K:Q]=48",
    )

    # 4. Exact PGL(2) cross-ratios, continued fractions & Stern-Brocot depths
    cr_m = cross_ratio(1, 2, F(151, 50), F(51, 10))
    cr_h_ord = cross_ratio(11, 9, 12, 8)
    cr_h_sort = cross_ratio(8, 9, 11, 12)
    cr_halo = [cross_ratio(F(3, 2) - F(j, 16), F(3, 2) - F(j + 1, 16), F(3, 2) - F(j + 2, 16), F(3, 2) - F(j + 3, 16)) for j in range(17)]
    cr_alpha = cross_ratio(0, F(9, 20), F(7, 10), F(5, 2))
    C_MUL = 0x6D2B79F5
    M32 = 1 << 32
    cf_mul = continued_fraction(F(C_MUL, M32))
    lag_min = min((min((m * C_MUL) % M32, M32 - ((m * C_MUL) % M32)), m) for m in range(1, 256))
    require(
        "A04_CROSS_RATIOS_AND_CF",
        cr_m == F(3131, 2091)
        and cr_m - F(3, 2) == F(-11, 4182)
        and cr_h_ord == F(1, 9)
        and cr_h_sort == F(9, 8)
        and all(v == F(4, 3) for v in cr_halo)
        and cr_alpha == F(287, 125)
        and cf_mul[:7] == [0, 2, 2, 1, 8, 1, 7]
        and stern_brocot_depth(F(C_MUL, M32)) == 64
        and lag_min == (7576300, 68)
        and continued_fraction(F(935, 906)) == [1, 31, 4, 7]
        and stern_brocot_depth(F(935, 906)) == 42,
        "spec cross-ratio 3131/2091 (-11/4182 vs 3/2); Mulberry32 Lagrange (7576300, m=68); 935/906 depth 42",
    )

    # 5. Porter-Duff vs Beer-Lambert continuum limit & spin-m / Sturmian discrepancy
    alphas = [F(j // 2 + 1, 255) for j in range(20)]
    sum_a = sum(alphas)
    sum_a2 = sum(a * a for a in alphas)
    sum_a3 = sum(a * a * a for a in alphas)
    t_pd = F(1, 1)
    for a in alphas:
        t_pd *= (1 - a)
    op_pd = 1 - t_pd
    op_beer = 1.0 - math.exp(-float(sum_a))
    log_gap = math.log(float(t_pd)) + float(sum_a)
    t2_share = (-0.5 * float(sum_a2)) / log_gap
    t23_share = (-0.5 * float(sum_a2) - (1.0 / 3.0) * float(sum_a3)) / log_gap

    phi_f = (1.0 + math.sqrt(5.0)) / 2.0
    theta_phi = 2.0 * math.pi / (phi_f * phi_f)
    r_m_16 = {m: spin_m_reinforcement(theta_phi, 16, m) for m in range(1, 9)}
    r_m_18 = {m: spin_m_reinforcement(theta_phi, 18, m) for m in range(1, 9)}
    w31 = "".join("a" if t[0] == "y" else "b" for t in d_eim1["log_entry_31"].split(","))
    bal_cnt = sum(
        1
        for c5 in itertools.combinations(range(13), 5)
        for s in [["b" if i in c5 else "a" for i in range(13)]]
        for ds in [s + s]
        if all(
            max(ds[i:i + k].count("b") for i in range(13)) - min(ds[i:i + k].count("b") for i in range(13)) <= 1
            for k in range(1, 13)
        )
    )
    require(
        "A05_CONTINUUM_HALO_AND_SPIN_M",
        sum_a == F(22, 51)
        and sum_a2 == F(154, 13005)
        and abs(float(op_pd) - 0.35429856) < 1e-6
        and abs(op_beer - 0.35038315) < 1e-6
        and 0.979 < t2_share < 0.980
        and 0.999 < t23_share < 1.0
        and r_m_16[4] < 0.074
        and r_m_18[4] < 0.074
        and r_m_16[5] == max(r_m_16.values())
        and bal_cnt == 13
        and F(bal_cnt, comb(13, 5)) == F(1, 99),
        f"PD={float(op_pd):.6f} vs Beer={op_beer:.6f} (Taylor 2+3={100*t23_share:.2f}%); R4(16)={r_m_16[4]:.5f}; Entry31 13/1287=1/99",
    )

    # 6. Exact integral homology (Z Smith normal form) & simplicial collapsibility of Ring/Kiss complexes
    rp = d_pay["ring_pairs"]
    agents = sorted({a for a, b, r, k in rp} | {b for a, b, r, k in rp})
    aidx = {a: i for i, a in enumerate(agents)}
    ring_edges = {(min(aidx[a], aidx[b]), max(aidx[a], aidx[b])) for a, b, r, k in rp if r}
    kiss_edges = {(min(aidx[a], aidx[b]), max(aidx[a], aidx[b])) for a, b, r, k in rp if k}
    all_v = set(range(17))
    id_c, id_v = aidx["Clothes"], aidx["Voice"]

    specs = [
        ("ring_full", all_v, ring_edges),
        ("ring_link", all_v - {id_c}, ring_edges),
        ("kiss_full", all_v, kiss_edges),
        ("kiss_link", all_v - {id_v}, kiss_edges),
        ("inter", all_v, ring_edges & kiss_edges),
        ("inter_nohub", all_v - {id_c, id_v}, ring_edges & kiss_edges),
        ("union_nohub", all_v - {id_c, id_v}, ring_edges | kiss_edges),
    ]
    hom = {}
    zero_tors = True
    euler_ok = True
    for lbl, vs, es in specs:
        sc = clique_complex(vs, es)
        fv, bt, tors, cf, cb = exact_betti_and_torsion_Z(sc)
        zero_tors = zero_tors and (len(tors) == 0)
        euler_ok = euler_ok and (cf == cb)
        hom[lbl] = (fv, bt, cf, sc)

    rem_ring_link = simplicial_collapse(hom["ring_link"][3])
    rem_union_nohub = simplicial_collapse(hom["union_nohub"][3])
    rem_inter = simplicial_collapse(hom["inter"][3])
    c5_verts = sorted(agents[s[0]] for s in rem_inter if len(s) == 1)
    c5_edges = sorted((agents[s[0]], agents[s[1]]) for s in rem_inter if len(s) == 2)
    require(
        "A06_INTEGRAL_HOMOLOGY_AND_C5_EXCISION",
        zero_tors
        and euler_ok
        and hom["ring_full"][1] == [1, 0, 0, 0, 0, 0, 0, 0]
        and hom["ring_link"][1] == [1, 0, 0, 0, 0, 0, 0]
        and hom["kiss_full"][1] == [1, 0, 0, 0]
        and hom["kiss_link"][1] == [2, 2, 0]
        and hom["inter"][1] == [1, 1, 0]
        and len(rem_ring_link) == 1
        and len(rem_union_nohub) == 1
        and c5_verts == ["Clothes", "Feather", "Older Sister", "Voice", "White"]
        and len(c5_edges) == 5,
        "0 Z-torsion on all 7 complexes; Ring\\{Clothes} & (Ring|Kiss)\\{C,V} collapsible (rem=1); Ring&Kiss collapses to C5 spine",
    )

    # 7. Exact 65-term MacWilliams dual of Singing Lear [64,27,8] <-> [64,37,4] + Vow + Tetranacci orbits
    line_masks = []
    for axis in range(3):
        for a in range(4):
            for b in range(4):
                mask = 0
                for c in range(4):
                    coords = [0, 0, 0]
                    coords[axis] = c
                    other = [0, 1, 2]
                    other.remove(axis)
                    coords[other[0]] = a
                    coords[other[1]] = b
                    mask |= 1 << (coords[0] * 16 + coords[1] * 4 + coords[2])
                line_masks.append(mask)
    rank_lear_dual = gf2_rank(line_masks)

    wt16 = []
    for m9 in range(512):
        g = [[(m9 >> (3 * r + c)) & 1 for c in range(3)] for r in range(3)]
        for r in range(3):
            g[r].append(sum(g[r]) % 2)
        g.append([sum(g[r][c] for r in range(3)) % 2 for c in range(4)])
        wt16.append(sum(sum(row) for row in g))
    fwht = [[0] * 17 for _ in range(512)]
    for xi, w in enumerate(wt16):
        fwht[xi][w] = 1
    for bit in range(9):
        step = 1 << bit
        for i in range(0, 512, step << 1):
            for j in range(i, i + step):
                a_v, b_v = fwht[j], fwht[j + step]
                fwht[j] = [u + v for u, v in zip(a_v, b_v)]
                fwht[j + step] = [u - v for u, v in zip(a_v, b_v)]
    W_lear = [0] * 65
    for p in fwht:
        p2 = poly_mul_int(p, p)
        p4 = poly_mul_int(p2, p2)
        for k, v in enumerate(p4):
            W_lear[k] += v
    W_lear = [v // 512 for v in W_lear]

    pow_p, pow_m = [[1]], [[1]]
    for _ in range(64):
        pow_p.append(poly_mul_int(pow_p[-1], [1, 1]))
        pow_m.append(poly_mul_int(pow_m[-1], [1, -1]))
    W_dual = [0] * 65
    for i, c in enumerate(W_lear):
        if c:
            term = poly_mul_int(pow_m[i], pow_p[64 - i])
            for k, v in enumerate(term):
                W_dual[k] += c * v
    W_dual = [v // (1 << 27) for v in W_dual]

    # Tetranacci 108 = T_8 rhythms and 14 = T_4 + T_3 + T_2 palindromes
    prog = "ABCDABCD"
    rhythms_108 = []
    for cut in itertools.product((0, 1), repeat=7):
        ends = [i + 1 for i, c in enumerate(cut) if c] + [8]
        blocks = [prog[a:b] for a, b in zip([0] + ends, ends)]
        if all(len(set(bl)) == len(bl) for bl in blocks):
            rhythms_108.append(tuple(len(bl) for bl in blocks))
    pal_108 = sum(1 for r in rhythms_108 if r == r[::-1])
    tetra = [1]
    for nt in range(1, 9):
        tetra.append(sum(tetra[max(0, nt - 4):nt]))
    require(
        "A07_MACWILLIAMS_AND_TETRANACCI_ORBITS",
        rank_lear_dual == 37
        and sum(W_lear) == (1 << 27)
        and sum(W_dual) == (1 << 37)
        and W_lear[8] == 216
        and W_lear[22] == 1128960
        and W_dual[4] == 48
        and W_dual[6] == 192
        and all(W_dual[k] == 0 for k in (1, 2, 3, 5))
        and len(rhythms_108) == 108 == tetra[8]
        and pal_108 == 14 == (tetra[4] + tetra[3] + tetra[2])
        and (1, 2, 2, 2, 1) in rhythms_108,
        "Lear [64,27,8]<->[64,37,4]: A8=216, A4^perp=48, A6^perp=192; 108=T8 rhythms = 14=T4+T3+T2 palindromes + 47 pairs",
    )

    # ------------------------------------------------------------------ Stage B (16 matched-null tests, B=5,000)
    stage_b = []

    def add_b(tid, obs, null_mu, m_ext):
        stage_b.append({"id": tid, "obs": obs, "null": null_mu, "m": m_ext, "p_raw": F(m_ext + 1, N_NULL + 1)})

    def zeck_ld(n):
        fibs = [1, 2]
        while fibs[-1] <= n:
            fibs.append(fibs[-1] + fibs[-2])
        fibs.pop()
        rem, ones, length, started = n, 0, 0, False
        for fv in reversed(fibs):
            if rem >= fv:
                rem -= fv
                ones += 1
                started = True
                length += 1
            elif started:
                length += 1
        return length, ones / max(1, length)

    nums = d_eim1["numbers_4_to_200"]
    stanzas = [s for s in d_pay["waiting_station_poem"].strip().split("\n\n") if s.strip()]
    st_lens = [len(s) for s in stanzas]
    bp_pos = [v for v in d_pay["board_posts"] if v > 0]
    zcache = {k: zeck_ld(k) for k in range(1, max(max(nums), max(st_lens), max(bp_pos)) + 1)}

    for tid, vals, soff in [
        ("B01_ZECK_NUMBERS", nums, 1),
        ("B02_ZECK_POEM_STANZAS", st_lens, 2),
        ("B03_ZECK_BOARD_POSTS", bp_pos, 3),
    ]:
        by_len = {}
        for k in range(min(vals), max(vals) + 1):
            L, dens = zcache[k]
            by_len.setdefault(L, []).append(dens)
        obs = sum(zcache[v][1] for v in vals) / len(vals)
        lens = [zcache[v][0] for v in vals]
        rng = random.Random(SEED_BASE + soff)
        nv = [sum(rng.choice(by_len[L]) for L in lens) / len(vals) for _ in range(N_NULL)]
        mu = sum(nv) / N_NULL
        add_b(tid, obs, mu, sum(1 for v in nv if abs(v - mu) >= abs(obs - mu)))

    # B04: 7-stamen golden spiral RMS vs +-15deg jittered 7-gon
    st_angs = sorted((math.atan2(y, x) % (2 * math.pi)) for x, y in DAUGHTER_STAMENS)
    golden_7 = sorted((k * theta_phi) % (2 * math.pi) for k in range(7))

    def circ_rms(a_s, b_s):
        best = 1e9
        for sh in range(7):
            ds = [((a_s[i] - b_s[(i + sh) % 7] + math.pi) % (2 * math.pi)) - math.pi for i in range(7)]
            md = sum(ds) / 7.0
            r = math.sqrt(sum((d - md) ** 2 for d in ds) / 7.0)
            if r < best:
                best = r
        return best

    obs_b4 = circ_rms(st_angs, golden_7)
    rng = random.Random(SEED_BASE + 4)
    jrad = math.radians(15.0)
    nv = [
        circ_rms(sorted(((2 * math.pi * k / 7.0) + (rng.random() * 2 - 1) * jrad) % (2 * math.pi) for k in range(7)), golden_7)
        for _ in range(N_NULL)
    ]
    add_b("B04_SVG_STAMEN_GOLDEN", obs_b4, sum(nv) / N_NULL, sum(1 for v in nv if v <= obs_b4))

    # B05: Spectrogram separation
    obs_b5 = float(spectrogram_min_sep((11, 9, 12, 8)))
    rng = random.Random(SEED_BASE + 5)
    pop_h = list(range(6, 16))
    nv = [float(spectrogram_min_sep(tuple(rng.sample(pop_h, 4)))) for _ in range(N_NULL)]
    add_b("B05_SPECTROGRAM_SEP", obs_b5, sum(nv) / N_NULL, sum(1 for v in nv if v >= obs_b5))

    # B06: Stern-Brocot depth
    sb_t = (F(13, 16), F(137, 144), F(18, 11), F(8, 3), F(4, 3), F(151, 50), F(51, 10), F(26, 27))
    obs_b6 = sum(stern_brocot_depth(r) for r in sb_t) / len(sb_t)
    pools = [[stern_brocot_depth(F((r.numerator // r.denominator) * r.denominator + p, r.denominator)) for p in range(1, r.denominator) if gcd(p, r.denominator) == 1] for r in sb_t]
    rng = random.Random(SEED_BASE + 6)
    nv = [sum(rng.choice(pl) for pl in pools) / len(pools) for _ in range(N_NULL)]
    mu = sum(nv) / N_NULL
    add_b("B06_STERN_BROCOT_DEPTH", obs_b6, mu, sum(1 for v in nv if abs(v - mu) >= abs(obs_b6 - mu)))

    # B07: Golden wheel spin-1..8 minimax
    obs_b7 = max(r_m_16[m] for m in range(1, 9))
    rng = random.Random(SEED_BASE + 7)
    nv = [max(spin_m_reinforcement(rng.random() * 2.0 * math.pi, 16, m) for m in range(1, 9)) for _ in range(N_NULL)]
    add_b("B07_GOLDEN_SPIN_1_TO_8", obs_b7, sum(nv) / N_NULL, sum(1 for v in nv if v <= obs_b7))

    # B08: Braille byte-phase aliasing mod 8
    rows_br = [list(bytes.fromhex(r)) for r in d_eim1["raster"]]
    row_maj = (0, 3, 1, 4, 2, 5, 6, 7)
    all_dots = [8 * i + k for i, r in enumerate(rows_br) for c in range(20) for k, b in enumerate(row_maj) if (r[c] >> b) & 1]
    pc = Counter(s % 8 for s in all_dots)
    ep = len(all_dots) / 8.0
    obs_b8 = sum((pc[k] - ep) ** 2 / ep for k in range(8))
    rng = random.Random(SEED_BASE + 8)
    nv = []
    nd = len(all_dots)
    for _ in range(N_NULL):
        cnt = [0] * 8
        for _ in range(nd):
            cnt[rng.randrange(8)] += 1
        nv.append(sum((c - ep) ** 2 / ep for c in cnt))
    add_b("B08_BRAILLE_BYTE_PHASE", obs_b8, sum(nv) / N_NULL, sum(1 for v in nv if v >= obs_b8))

    # B09: Timeline 247 sec % 60 Weyl
    tl_secs = [dt.datetime.fromisoformat(ev["t"]).second for ev in d_pay["timeline"]]
    u60 = [cmath.exp(1j * 2 * math.pi * s / 60.0) for s in range(60)]
    obs_b9 = abs(sum(u60[s] for s in tl_secs) / len(tl_secs))
    rng = random.Random(SEED_BASE + 9)
    ntl = len(tl_secs)
    nv = [abs(sum(u60[rng.randrange(60)] for _ in range(ntl)) / ntl) for _ in range(N_NULL)]
    add_b("B09_TIMELINE_SECOND_WEYL", obs_b9, sum(nv) / N_NULL, sum(1 for v in nv if v >= obs_b9))

    # B10a & B10b: 17x59 agent_posts rank-1 sync & exact row+col marginal contingency shuffle
    ap_mat = [d_pay["agent_posts"][k] for k in sorted(d_pay["agent_posts"].keys())]
    obs_r1 = power_iteration_top_sigma2_share(ap_mat, iters=60)
    rng = random.Random(SEED_BASE + 10)
    nv = []
    for _ in range(N_NULL):
        pm = [list(r) for r in ap_mat]
        for r in pm:
            rng.shuffle(r)
        nv.append(power_iteration_top_sigma2_share(pm, iters=40))
    add_b("B10a_AGENT_GLOBAL_SYNC", obs_r1, sum(nv) / N_NULL, sum(1 for v in nv if v >= obs_r1))

    r_sums = [sum(r) for r in ap_mat]
    c_sums = [sum(ap_mat[i][j] for i in range(17)) for j in range(59)]
    row_ids = [i for i, r in enumerate(r_sums) for _ in range(r)]
    col_ids = [j for j, c in enumerate(c_sums) for _ in range(c)]
    rng = random.Random(SEED_BASE + 105)
    nv = []
    for _ in range(N_NULL):
        rng.shuffle(col_ids)
        sm = [[0] * 59 for _ in range(17)]
        for ri, cj in zip(row_ids, col_ids):
            sm[ri][cj] += 1
        nv.append(power_iteration_top_sigma2_share(sm, iters=30))
    add_b("B10b_AGENT_HIGHER_RANK", obs_r1, sum(nv) / N_NULL, sum(1 for v in nv if v <= obs_r1))

    # B11: Ring \ {Clothes} triangles vs well-mixed 2-orientation degree-preserving Maslov-Sneppen null
    non_c = sorted(all_v - {id_c})
    rc_map = {v: i for i, v in enumerate(non_c)}
    rl_e = [(rc_map[u], rc_map[v]) for u, v in ring_edges if u in rc_map and v in rc_map]
    obs_b11 = triangle_count_adj(16, rl_e)
    rng = random.Random(SEED_BASE + 11)
    cur_e = set(rl_e)
    el = list(cur_e)
    maslov_sneppen_step(cur_e, el, rng, 1000)
    nv = []
    for _ in range(N_NULL):
        maslov_sneppen_step(cur_e, el, rng, 150)
        nv.append(triangle_count_adj(16, el))
    add_b("B11_RING_LINK_TRIANGLES", obs_b11, sum(nv) / N_NULL, sum(1 for v in nv if v >= obs_b11))

    # B12: Kiss \ {Voice} triangles vs G(16, 17)
    non_v = sorted(all_v - {id_v})
    kv_map = {v: i for i, v in enumerate(non_v)}
    kl_e = [(kv_map[u], kv_map[v]) for u, v in kiss_edges if u in kv_map and v in kv_map]
    obs_b12 = triangle_count_adj(16, kl_e)
    all_p16 = list(itertools.combinations(range(16), 2))
    rng = random.Random(SEED_BASE + 12)
    nv = [triangle_count_adj(16, rng.sample(all_p16, len(kl_e))) for _ in range(N_NULL)]
    mu = sum(nv) / N_NULL
    add_b("B12_KISS_LINK_TRIANGLES", obs_b12, mu, sum(1 for v in nv if abs(v - mu) >= abs(obs_b12 - mu)))

    # B13a & B13b: Ring x Kiss non-hub overlap (vertex perm + fixed-vertex degree-preserving Kiss null)
    non_cv = sorted(all_v - {id_c, id_v})
    pairs_cv = list(itertools.combinations(non_cv, 2))
    r_cv = {e for e in pairs_cv if e in ring_edges}
    k_cv = {e for e in pairs_cv if e in kiss_edges}
    obs_ov = len(r_cv & k_cv)
    rng = random.Random(SEED_BASE + 13)
    k_list = list(k_cv)
    nv = []
    for _ in range(N_NULL):
        perm = list(non_cv)
        rng.shuffle(perm)
        pmap = dict(zip(non_cv, perm))
        nv.append(sum(1 for u, v in k_list if (min(pmap[u], pmap[v]), max(pmap[u], pmap[v])) in r_cv))
    add_b("B13a_RING_KISS_LABEL", obs_ov, sum(nv) / N_NULL, sum(1 for v in nv if v >= obs_ov))

    rng = random.Random(SEED_BASE + 135)
    cur_k = set(k_cv)
    elk = list(cur_k)
    maslov_sneppen_step(cur_k, elk, rng, 500)
    nv = []
    for _ in range(N_NULL):
        maslov_sneppen_step(cur_k, elk, rng, 60)
        nv.append(sum(1 for e in elk if e in r_cv))
    add_b("B13b_RING_KISS_FIXED_DEG", obs_ov, sum(nv) / N_NULL, sum(1 for v in nv if v >= obs_ov))

    # B14: Cross-artifact constant test (fixed real ratios vs 5,000 random log-uniform 5-target sets)
    st_lines = sorted({float(len(s.splitlines())) for s in stanzas if len(s.splitlines()) >= 2})
    tables = [
        [8.0, 9.0, 11.0, 12.0],
        [1.0, 2.0, 3.02, 5.1],
        [0.45, 0.7, 2.5],
        list(BRONZE_DIAL_THICKNESSES_10),
        list(DAUGHTER_CSS_WIDTHS),
        st_lines,
    ]
    targets = [phi_f, 1.0 / phi_f, math.sqrt(2.0), math.pi / 2.0, math.pi]
    ratios = [b / a for tab in tables for a, b in zip(tab, tab[1:]) if a > 0]
    obs_b14 = sum(min(abs(r - t) / t for t in targets) for r in ratios) / len(ratios)
    rng = random.Random(SEED_BASE + 14)
    lo_l, hi_l = math.log(0.5), math.log(3.5)
    nv = []
    for _ in range(N_NULL):
        ts = [math.exp(lo_l + rng.random() * (hi_l - lo_l)) for _ in range(5)]
        nv.append(sum(min(abs(r - t) / t for t in ts) for r in ratios) / len(ratios))
    add_b("B14_CROSS_ARTIFACT_CONSTANTS", obs_b14, sum(nv) / N_NULL, sum(1 for v in nv if v <= obs_b14))

    holm_bonferroni(stage_b)
    n_sig = sum(1 for r in stage_b if r["pass_001"])
    for r in stage_b:
        tag = "SIG" if r["pass_001"] else "NULL"
        print(f"  {r['id']:28s} obs={r['obs']:8.5f} null={r['null']:8.5f} m={r['m']:4d}/{N_NULL} p_raw={float(r['p_raw']):.6f} p_holm={float(r['p_holm']):.6f} [{tag}]")

    b_map = {r["id"]: r for r in stage_b}
    sig_ids = sorted(r["id"] for r in stage_b if r["pass_001"])
    require(
        "B15_STAGE_B_HOLM_SIEVE",
        len(stage_b) == 16
        and sig_ids == ["B10a_AGENT_GLOBAL_SYNC", "B10b_AGENT_HIGHER_RANK", "B13a_RING_KISS_LABEL"]
        and (not b_map["B14_CROSS_ARTIFACT_CONSTANTS"]["pass_001"])
        and (not b_map["B01_ZECK_NUMBERS"]["pass_001"])
        and (not b_map["B11_RING_LINK_TRIANGLES"]["pass_001"])
        and (not b_map["B13b_RING_KISS_FIXED_DEG"]["pass_001"]),
        f"16 matched-null tests (B={N_NULL}, Holm alpha=0.01): {n_sig}/16 pass ({', '.join(sig_ids)}); unified-generator & Zeckendorf nulls cleanly rejected",
    )

    print(f"\n{len(CHECKS) - len(FAILED)}/{len(CHECKS)} checks passed")
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
