#!/usr/bin/env python3
"""Independent zero-shared-code exact verifier (R4 3-mode parity, zero bare asserts).

Verifies all four mathematical pillars formalized in TenTraditionEquantKishnawiSona.lean:
1. Vicarious equant Fourier-logarithm jet through O(e^5), Kepler residuals, and cubic curve obstruction.
2. al-Kishnawi affine SRAM swizzle coprimality characterization (N = 1..64, N = 32 vs N = 31).
3. Babylonian prime-5 vs prime-3 SO(2, Z[1/6]) collapse, infinite-order (3/5, 4/5), SO(3, Z[1/25]),
   and universal rational Cayley SO(3, Q) exact orthogonality and determinant.
4. Chokwe Sona 45-degree billiard crossing-vs-smoothing separation (2x3: 15 vs 16, 3x3: 192 vs 240)
   cross-checked against an independent full-state undirected cycle counter and exact Bareiss det(L').
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import math
import sys


def require(cond: bool, code: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED:{code}")


def verify_equant() -> dict:
    # Exact bivariate truncated Fourier-power series in (e, M) with Fraction coefficients in alpha
    def pa_add(p: dict, q: dict, s: Fraction = Fraction(1)) -> dict:
        r = dict(p)
        for k, v in q.items():
            nv = r.get(k, Fraction(0)) + s * v
            if nv == 0:
                r.pop(k, None)
            else:
                r[k] = nv
        return r

    def pa_mul(p: dict, q: dict) -> dict:
        r: dict[int, Fraction] = {}
        for k1, v1 in p.items():
            for k2, v2 in q.items():
                r[k1 + k2] = r.get(k1 + k2, Fraction(0)) + v1 * v2
        return {k: v for k, v in r.items() if v != 0}

    def pa_pow(p: dict, n: int) -> dict:
        r = {0: Fraction(1)}
        for _ in range(n):
            r = pa_mul(r, p)
        return r

    def pa_eval(p: dict, a: Fraction) -> Fraction:
        return sum((v * (a ** k) for k, v in p.items()), Fraction(0))

    max_e = 5

    def tp_zero() -> list[dict]:
        return [{} for _ in range(max_e + 1)]

    def tp_add(A: list[dict], B: list[dict], s: Fraction = Fraction(1)) -> list[dict]:
        R = tp_zero()
        for d in range(max_e + 1):
            for m in set(A[d]) | set(B[d]):
                ac, as_ = A[d].get(m, ({}, {}))
                bc, bs = B[d].get(m, ({}, {}))
                nc = pa_add(ac, bc, s)
                ns = pa_add(as_, bs, s)
                if nc or ns:
                    R[d][m] = (nc, ns)
        return R

    def tp_mul(A: list[dict], B: list[dict]) -> list[dict]:
        R = tp_zero()
        h = Fraction(1, 2)
        nh = Fraction(-1, 2)
        for d1 in range(max_e + 1):
            if not A[d1]:
                continue
            for d2 in range(max_e + 1 - d1):
                if not B[d2]:
                    continue
                Rd = R[d1 + d2]
                for m1, (c1, s1) in A[d1].items():
                    for m2, (c2, s2) in B[d2].items():
                        cc = pa_mul(c1, c2) if c1 and c2 else {}
                        ss = pa_mul(s1, s2) if s1 and s2 else {}
                        cs = pa_mul(c1, s2) if c1 and s2 else {}
                        sc = pa_mul(s1, c2) if s1 and c2 else {}

                        def put(m: int, cp: dict, sp: dict) -> None:
                            if not cp and not sp:
                                return
                            oc, os_ = Rd.get(m, ({}, {}))
                            nc = pa_add(oc, cp) if cp else oc
                            ns = pa_add(os_, sp) if sp else os_
                            if nc or ns:
                                Rd[m] = (nc, ns)
                            else:
                                Rd.pop(m, None)

                        put(m1 + m2, pa_add(pa_add({}, cc, h), ss, nh), pa_add(pa_add({}, cs, h), sc, h))
                        dm = m1 - m2
                        if dm >= 0:
                            put(dm, pa_add(pa_add({}, cc, h), ss, h),
                                pa_add(pa_add({}, sc, h), cs, nh) if dm > 0 else {})
                        else:
                            put(-dm, pa_add(pa_add({}, cc, h), ss, h), pa_add(pa_add({}, cs, h), sc, nh))
        return R

    def tp_scale(A: list[dict], p: dict) -> list[dict]:
        R = tp_zero()
        for d in range(max_e + 1):
            for m, (c, s) in A[d].items():
                nc, ns = pa_mul(c, p), pa_mul(s, p)
                if nc or ns:
                    R[d][m] = (nc, ns)
        return R

    def cos_sin_small(X: list[dict]) -> tuple[list[dict], list[dict]]:
        one = tp_zero()
        one[0][0] = ({0: Fraction(1)}, {})
        C, S, Xp = one, tp_zero(), one
        fact = 1
        for n in range(1, max_e + 1):
            Xp = tp_mul(Xp, X)
            fact *= n
            if n % 2 == 0:
                sgn = 1 if (n // 2) % 2 == 0 else -1
                C = tp_add(C, Xp, Fraction(sgn, fact))
            else:
                sgn = 1 if ((n - 1) // 2) % 2 == 0 else -1
                S = tp_add(S, Xp, Fraction(sgn, fact))
        return C, S

    def sin_k_shifted(k: int, delta: list[dict]) -> list[dict]:
        cd, sd = cos_sin_small(tp_scale(delta, {0: Fraction(k)}))
        sk = tp_zero()
        sk[0][k] = ({}, {0: Fraction(1)})
        ck = tp_zero()
        ck[0][k] = ({0: Fraction(1)}, {})
        return tp_add(tp_mul(sk, cd), tp_mul(ck, sd))

    beta_p = {0: Fraction(2), 1: Fraction(-1)}
    alpha_p = {1: Fraction(1)}
    delta = tp_zero()
    for deg in range(1, max_e + 1):
        fv = tp_zero()
        for k in range(1, deg + 1):
            sk = sin_k_shifted(k, delta)
            cp = pa_mul({0: Fraction((-1) ** k, k)}, pa_pow(beta_p, k))
            sh = tp_zero()
            for d in range(max_e + 1 - k):
                for m, (c, s) in sk[d].items():
                    nc, ns = pa_mul(c, cp), pa_mul(s, cp)
                    if nc or ns:
                        sh[d + k][m] = (nc, ns)
            fv = tp_add(fv, sh)
        for m, (c, s) in fv[deg].items():
            delta[deg][m] = (pa_add({}, c, Fraction(-1)), pa_add({}, s, Fraction(-1)))

    theta = [dict(d) for d in delta]
    for k in range(1, max_e + 1):
        sk = sin_k_shifted(k, delta)
        cp = pa_mul({0: Fraction(1, k)}, pa_pow(alpha_p, k))
        sh = tp_zero()
        for d in range(max_e + 1 - k):
            for m, (c, s) in sk[d].items():
                nc, ns = pa_mul(c, cp), pa_mul(s, cp)
                if nc or ns:
                    sh[d + k][m] = (nc, ns)
        theta = tp_add(theta, sh)

    expected_poly = {
        (1, 1): {0: Fraction(2)},
        (2, 2): {1: Fraction(1)},
        (3, 1): {0: Fraction(1), 1: Fraction(-3), 2: Fraction(5, 4)},
        (3, 3): {0: Fraction(-1, 3), 1: Fraction(1), 2: Fraction(1, 4)},
        (4, 2): {2: Fraction(-2), 3: Fraction(1)},
        (4, 4): {2: Fraction(1)},
        (5, 1): {0: Fraction(3, 2), 1: Fraction(-5), 2: Fraction(33, 4), 3: Fraction(-21, 4), 4: Fraction(35, 32)},
        (5, 3): {0: Fraction(-3, 4), 1: Fraction(5, 2), 2: Fraction(-37, 8), 3: Fraction(9, 8), 4: Fraction(21, 64)},
        (5, 5): {0: Fraction(3, 20), 1: Fraction(-1, 2), 2: Fraction(9, 8), 3: Fraction(3, 8), 4: Fraction(-1, 64)},
    }
    for (d, m), poly in expected_poly.items():
        c, s = theta[d][m]
        require(not c and s == poly, f"equant_poly_mismatch_{d}_{m}")

    kepler = {
        (1, 1): Fraction(2),
        (2, 2): Fraction(5, 4),
        (3, 1): Fraction(-1, 4),
        (3, 3): Fraction(13, 12),
        (4, 2): Fraction(-11, 24),
        (4, 4): Fraction(103, 96),
        (5, 1): Fraction(5, 96),
        (5, 3): Fraction(-43, 64),
        (5, 5): Fraction(1097, 960),
    }

    res_ptol = {f"e{d}_s{m}": str(pa_eval(expected_poly[(d, m)], Fraction(1)) - kepler[(d, m)])
                for (d, m) in sorted(expected_poly)}
    res_k53 = {f"e{d}_s{m}": str(pa_eval(expected_poly[(d, m)], Fraction(5, 4)) - kepler[(d, m)])
               for (d, m) in sorted(expected_poly)}
    require(res_ptol["e2_s2"] == "-1/4", "ptol_e2")
    require(res_k53["e2_s2"] == "0", "k53_e2")
    require(res_k53["e3_s1"] == "-35/64" and res_k53["e3_s3"] == "43/192", "k53_e3")
    require(res_k53["e4_s2"] == "-137/192" and res_k53["e4_s4"] == "47/96", "k53_e4")
    require(res_k53["e5_s1"] == "12409/24576" and res_k53["e5_s3"] == "-19355/16384"
            and res_k53["e5_s5"] == "205057/245760", "k53_e5")

    # Independent direct float64 geometry cross-check at e = 0.01, M = 0.73
    e_val, M_val = 0.01, 0.73
    beta_val = 0.75
    psi = M_val
    for _ in range(30):
        f = (math.atan2(math.sin(psi), math.cos(psi) + beta_val * e_val) - M_val + math.pi) % (2 * math.pi) - math.pi
        df = (1.0 + beta_val * e_val * math.cos(psi)) / (1.0 + 2 * beta_val * e_val * math.cos(psi) + (beta_val * e_val) ** 2)
        psi -= f / df
    th_geom = math.atan2(math.sin(psi), math.cos(psi) - 1.25 * e_val) - M_val
    th_ser = sum(
        (e_val ** d) * float(pa_eval(expected_poly[(d, m)], Fraction(5, 4))) * math.sin(m * M_val)
        for (d, m) in expected_poly
    )
    require(abs(th_geom - th_ser) < 5e-12, "equant_geom_crosscheck")

    return {"ptolemy_residuals": res_ptol, "kepler53_residuals": res_k53}


def verify_kishnawi() -> dict:
    def max_conflict_tuple(N: int, a: int) -> tuple[int, int, int, int]:
        def max_mult(vals: list[int]) -> int:
            counts: dict[int, int] = {}
            for v in vals:
                counts[v] = counts.get(v, 0) + 1
            return max(counts.values())

        row = max_mult([(c + a * 0) % N for c in range(N)])
        col = max_mult([(0 + a * r) % N for r in range(N)])
        diag = max_mult([(k + a * k) % N for k in range(N)])
        anti = max_mult([((N - 1 - k) + a * k) % N for k in range(N)])
        return (row, col, diag, anti)

    for N in range(1, 65):
        has_four_way = any(max_conflict_tuple(N, a) == (1, 1, 1, 1) for a in range(1, N))
        expected = (math.gcd(N, 6) == 1) if N > 1 else True
        if N > 1:
            require(has_four_way == expected, f"kishnawi_N_{N}")

    t32_1 = max_conflict_tuple(32, 1)
    t32_3 = max_conflict_tuple(32, 3)
    t31_2 = max_conflict_tuple(31, 2)
    require(t32_1 == (1, 1, 2, 32), "sram_32_a1")
    require(t32_3 == (1, 1, 4, 2), "sram_32_a3")
    require(t31_2 == (1, 1, 1, 1), "sram_31_a2")
    return {"N32_a1": list(t32_1), "N32_a3": list(t32_3), "N31_a2": list(t31_2), "verified_N_range": [2, 64]}


def verify_babylonian_and_cayley() -> dict:
    # 1. Exhaustive small check of SO(2, Z[1/6]) collapse for 2^m * 3^n <= 216
    checked_z6 = 0
    for m in range(4):
        for n in range(4):
            D = (2 ** m) * (3 ** n)
            D2 = D * D
            sols = []
            for x in range(-D, D + 1):
                y2 = D2 - x * x
                y = math.isqrt(y2)
                if y * y == y2:
                    sols.append((x, y))
                    if y > 0:
                        sols.append((x, -y))
            require(all(x == 0 or y == 0 for x, y in sols) and len(sols) == 4, f"z6_collapse_{m}_{n}")
            checked_z6 += 1

    # 2. Prime-5 infinite-order witness (3 + 4i)^k for k = 1..40
    c, s = 1, 0
    for k in range(1, 41):
        c, s = 3 * c - 4 * s, 4 * c + 3 * s
        require(c * c + s * s == 5 ** (2 * k), f"rot5_norm_{k}")
        require(c % 5 == 3 and s % 5 == 4 and s != 0, f"rot5_mod5_{k}")

    # 3. Exact SO(3, Z[1/25]) and Cayley SO(3, Q) exact tests
    def mmul(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

    def mtr(A):
        return [[A[j][i] for j in range(3)] for i in range(3)]

    def mdet(A):
        return (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
                - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
                + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))

    rxy = [[3, -4, 0], [4, 3, 0], [0, 0, 5]]
    ryz = [[5, 0, 0], [0, 3, -4], [0, 4, 3]]
    r3 = mmul(rxy, ryz)
    eye625 = [[625 if i == j else 0 for j in range(3)] for i in range(3)]
    require(mmul(mtr(r3), r3) == eye625 and mdet(r3) == 15625, "rot3_z25")

    samples = [
        (Fraction(1, 1000), Fraction(-3, 2000), Fraction(7, 5000)),
        (Fraction(3, 5), Fraction(-4, 7), Fraction(2, 11)),
        (Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(-13, 17), Fraction(5, 19), Fraction(-23, 29)),
    ]
    eye = [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)]
    for ux, uy, uz in samples:
        d = 1 + ux * ux + uy * uy + uz * uz
        R = [
            [(1 + ux * ux - uy * uy - uz * uz) / d, (2 * ux * uy - 2 * uz) / d, (2 * ux * uz + 2 * uy) / d],
            [(2 * ux * uy + 2 * uz) / d, (1 - ux * ux + uy * uy - uz * uz) / d, (2 * uy * uz - 2 * ux) / d],
            [(2 * ux * uz - 2 * uy) / d, (2 * uy * uz + 2 * ux) / d, (1 - ux * ux - uy * uy + uz * uz) / d],
        ]
        require(mmul(mtr(R), R) == eye and mdet(R) == Fraction(1), "cayley_so3")

    return {"z6_pairs_checked": checked_z6, "rot5_powers_checked": 40, "cayley_samples": len(samples)}


def verify_sona() -> dict:
    # Independent full-state undirected cycle counter (no shared orbit shortcut!)
    def full_cycle_count(m: int, n: int, mask: int, is_tl: bool) -> int:
        nv = (m - 1) * n
        states = []
        for i in range(m + 1):
            for j in range(n):
                x, y = 2 * i, 2 * j + 1
                for dx in (-1, 1):
                    if 0 <= x + dx <= 2 * m:
                        for dy in (-1, 1):
                            states.append((x, y, dx, dy))
        for i in range(m):
            for j in range(n + 1):
                x, y = 2 * i + 1, 2 * j
                for dy in (-1, 1):
                    if 0 <= y + dy <= 2 * n:
                        for dx in (-1, 1):
                            states.append((x, y, dx, dy))

        def step(st):
            x, y, dx, dy = st
            nx, ny = x + dx, y + dy
            ndx, ndy = dx, dy
            if nx % 2 == 0:
                i, j = nx // 2, (ny - 1) // 2
                if i == 0 or i == m:
                    ndx = -ndx
                else:
                    bit = (mask >> ((i - 1) * n + j)) & 1
                    if bit == 0:
                        ndx = -ndx
                    elif is_tl:
                        ndy = -ndy
            else:
                i, j = (nx - 1) // 2, ny // 2
                if j == 0 or j == n:
                    ndy = -ndy
                else:
                    bit = (mask >> (nv + i * (n - 1) + (j - 1))) & 1
                    if bit == 0:
                        ndy = -ndy
                    elif is_tl:
                        ndx = -ndx
            return (nx, ny, ndx, ndy)

        visited = set()
        dir_cycles = 0
        for st in states:
            if st in visited:
                continue
            cur = st
            while cur not in visited:
                visited.add(cur)
                cur = step(cur)
            dir_cycles += 1
        require(dir_cycles % 2 == 0, "sona_even_dir_cycles")
        return dir_cycles // 2

    def det_fraction(mat: list[list[int]]) -> int:
        n = len(mat)
        M = [[Fraction(x) for x in row] for row in mat]
        det = Fraction(1)
        for i in range(n):
            piv = next((r for r in range(i, n) if M[r][i] != 0), None)
            require(piv is not None, "singular_laplacian")
            if piv != i:
                M[i], M[piv] = M[piv], M[i]
                det = -det
            det *= M[i][i]
            for r in range(i + 1, n):
                f = M[r][i] / M[i][i]
                for c in range(i, n):
                    M[r][c] -= f * M[i][c]
        require(det.denominator == 1, "int_det")
        return det.numerator

    def grid_reduced_laplacian(m: int, n: int) -> list[list[int]]:
        V = m * n
        L = [[0] * V for _ in range(V)]
        for r in range(m):
            for c in range(n):
                u = r * n + c
                for dr, dc in ((1, 0), (0, 1)):
                    nr, nc = r + dr, c + dc
                    if nr < m and nc < n:
                        v = nr * n + nc
                        L[u][u] += 1
                        L[v][v] += 1
                        L[u][v] -= 1
                        L[v][u] -= 1
        return [row[:-1] for row in L[:-1]]

    res = {}
    for m, n, exp_tl, exp_so in [(2, 3, 15, 16), (3, 3, 192, 240)]:
        nbits = (m - 1) * n + m * (n - 1)
        tl_cnt = sum(1 for mask in range(1 << nbits) if full_cycle_count(m, n, mask, True) == 1)
        so_cnt = sum(1 for mask in range(1 << nbits) if full_cycle_count(m, n, mask, False) == 1)
        k_det = det_fraction(grid_reduced_laplacian(m, n))
        require(tl_cnt == exp_tl and tl_cnt == k_det, f"tl_{m}x{n}")
        require(so_cnt == exp_so and so_cnt > tl_cnt, f"sona_{m}x{n}")
        res[f"{m}x{n}"] = {"tl": tl_cnt, "sona": so_cnt, "kirchhoff_det": k_det}
    return res


def main() -> int:
    payload = {
        "equant": verify_equant(),
        "kishnawi": verify_kishnawi(),
        "babylonian_cayley": verify_babylonian_and_cayley(),
        "sona": verify_sona(),
    }
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    digest = hashlib.sha256(blob).hexdigest()
    print(json.dumps({"status": "PASS", "sha256": digest, "summary": {
        "equant_k53_e2": payload["equant"]["kepler53_residuals"]["e2_s2"],
        "equant_k53_e3": [payload["equant"]["kepler53_residuals"]["e3_s1"], payload["equant"]["kepler53_residuals"]["e3_s3"]],
        "kishnawi_32_vs_31": [payload["kishnawi"]["N32_a3"], payload["kishnawi"]["N31_a2"]],
        "sona_2x3": payload["sona"]["2x3"],
        "sona_3x3": payload["sona"]["3x3"],
    }}, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
