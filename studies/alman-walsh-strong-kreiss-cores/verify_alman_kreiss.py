#!/usr/bin/env python3
"""
Exact Python verifier for modular Walsh-Hadamard factorizations and
Hilbert-space Kreiss algebraic certificates.

Uses only the Python standard library (fractions.Fraction, int, json, math).
Contains zero bare assert statements so running under python3 -O preserves
all checks. Must produce byte-identical output across:
  python3 -I -B verify_alman_kreiss.py
  python3 -I -O -B verify_alman_kreiss.py
  python3 -I -B -W error verify_alman_kreiss.py
"""

from fractions import Fraction
import json
import math


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    r = math.isqrt(n)
    d = 3
    while d <= r:
        if n % d == 0:
            return False
        d += 2
    return True


def verify_suite1_projected_walsh():
    """Verify the projected three-pass involution identity across a = 1..8
    (77,604 band pairs) and the integral Walsh factorization H_n = Z diag((-2)^|S|) Z^T."""
    total_pairs = 0
    band_summary = []

    for a in range(1, 9):
        dim = 1 << a
        full = dim - 1
        in_band = [((2 * s.bit_count() - a) ** 2 <= 4 * a) for s in range(dim)]
        band_indices = [s for s in range(dim) if in_band[s]]
        u = max(s.bit_count() for s in band_indices)
        u_expected = min(a, (a + math.isqrt(4 * a)) // 2)
        check(u == u_expected, f"a={a}: u={u} != {u_expected}")
        check(4 * len(band_indices) >= 3 * dim, f"a={a}: Chebyshev fraction < 3/4")

        if a <= 5:
            # Explicit group-ring dictionary {tag_mask: int_coeff} per state coordinate.
            for src in band_indices:
                v1 = {}
                for mid in band_indices:
                    if (src & mid) == src:
                        tag = mid ^ src
                        sign = -1 if (tag.bit_count() & 1) else 1
                        v1[mid] = {tag: sign}
                v2 = {}
                for mid, d_mid in v1.items():
                    bot = mid
                    while True:
                        step_tag = mid ^ bot
                        bucket = v2.setdefault(bot, {})
                        for old_tag, coef in d_mid.items():
                            nt = old_tag ^ step_tag
                            bucket[nt] = bucket.get(nt, 0) + coef
                        if bot == 0:
                            break
                        bot = (bot - 1) & mid
                for bot, bucket in v2.items():
                    if bot.bit_count() & 1:
                        for t in list(bucket.keys()):
                            bucket[t] = -bucket[t]
                for out in band_indices:
                    pre_f = out ^ full
                    acc = {}
                    bot = pre_f
                    while True:
                        if bot in v2:
                            step_tag = pre_f ^ bot
                            for old_tag, coef in v2[bot].items():
                                if coef == 0:
                                    continue
                                nt = old_tag ^ step_tag
                                acc[nt] = acc.get(nt, 0) + coef
                        if bot == 0:
                            break
                        bot = (bot - 1) & pre_f
                    nonzero = {t: c for t, c in acc.items() if c != 0}
                    if out == src:
                        check(nonzero == {full: 1}, f"a={a} src={src} out={out}: got {nonzero}")
                    else:
                        check(nonzero == {}, f"a={a} src={src} out={out}: expected empty, got {nonzero}")
                    total_pairs += 1
        else:
            # Exact integral subset/superset zeta transforms for a = 6, 7, 8.
            for src in band_indices:
                v1 = [0] * dim
                for mid in band_indices:
                    if (src & mid) == src:
                        v1[mid] = -1 if ((mid ^ src).bit_count() & 1) else 1
                v2 = list(v1)
                for bit in range(a):
                    step = 1 << bit
                    for mask in range(dim):
                        if not (mask & step):
                            v2[mask] += v2[mask | step]
                v3 = [(-val if (m.bit_count() & 1) else val) for m, val in enumerate(v2)]
                v4 = list(v3)
                for bit in range(a):
                    step = 1 << bit
                    for mask in range(dim):
                        if mask & step:
                            v4[mask] += v4[mask ^ step]
                for out in band_indices:
                    val = v4[out ^ full]
                    expected = 1 if out == src else 0
                    check(val == expected, f"a={a} src={src} out={out}: got {val} != {expected}")
                    total_pairs += 1
        band_summary.append({"a": a, "u": u, "band_size": len(band_indices), "pairs": len(band_indices) ** 2})

    check(total_pairs == 77604, f"Expected 77604 projected band pairs, got {total_pairs}")

    walsh_entries = 0
    for n in range(1, 7):
        N = 1 << n
        for row in range(N):
            for col in range(N):
                inter = row & col
                s_val = 0
                s = inter
                while True:
                    s_val += (-2) ** s.bit_count()
                    if s == 0:
                        break
                    s = (s - 1) & inter
                expected = -1 if (inter.bit_count() & 1) else 1
                check(s_val == expected, f"Walsh integral identity failed at n={n}, row={row}, col={col}")
                walsh_entries += 1

    return {"projected_pairs_verified": total_pairs, "walsh_integral_entries": walsh_entries, "bands": band_summary}


def verify_suite2_modular_and_cyclic():
    """Verify byte-prime Taylor cutoff a_251 = 460, characteristic-p nilpotency of D_-^p,
    2x2 shear denominator support {2, 3, 5}, cyclic DFT invertibility over Z/p^e Z,
    and signed-shift ring inverses in F_p[X]/(X^M + 1)."""
    for p in range(2, 260):
        if not is_prime(p):
            continue
        first_a = None
        for a in range(1, 600):
            u = min(a, (a + math.isqrt(4 * a)) // 2)
            if u >= p:
                first_a = a
                break
        check(first_a is not None, f"Failed to find a_p for p={p}")
        if p == 251:
            check(first_a == 460, f"a_251 expected 460, got {first_a}")
            u459 = min(459, (459 + math.isqrt(4 * 459)) // 2)
            u460 = min(460, (460 + math.isqrt(4 * 460)) // 2)
            check(u459 == 250 and u460 == 251, f"u(459)={u459}, u(460)={u460}")

    byte_primes = [q for q in range(2, 256) if is_prime(q)]
    check(len(byte_primes) == 54 and max(byte_primes) == 251, f"Byte primes count={len(byte_primes)}")
    L256 = math.lcm(*range(1, 257))
    L255 = math.lcm(*range(1, 256))
    check(L256.bit_length() == 363 and L256 == 2 * L255, "lcm(1..256) bit length check failed")

    for p in (2, 3, 5):
        a = next(x for x in range(1, 30) if min(x, (x + math.isqrt(4 * x)) // 2) >= p)
        dim = 1 << a
        u = min(a, (a + math.isqrt(4 * a)) // 2)
        v = [0] * dim
        top = (1 << u) - 1
        v[top] = 1
        for _ in range(p):
            nv = [0] * dim
            for s in range(dim):
                if v[s]:
                    for i in range(a):
                        if s & (1 << i):
                            nv[s ^ (1 << i)] = (nv[s ^ (1 << i)] + v[s]) % p
            v = nv
        check(all(x == 0 for x in v), f"D_-^{p} not zero mod {p}")
        target = (1 << (u - p)) - 1
        check((target & top) == target and (top ^ target).bit_count() == p, "D_-^[p] witness failed")

    H1 = [[Fraction(1), Fraction(1)], [Fraction(1), Fraction(-1)]]
    def matmul(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    A_shear = matmul(H1, matmul([[Fraction(3), Fraction(0)], [Fraction(0), Fraction(1)]],
                     matmul(H1, matmul([[Fraction(1), Fraction(0)], [Fraction(0), Fraction(2)]], H1))))
    check(A_shear == [[Fraction(8), Fraction(0)], [Fraction(10), Fraction(-6)]], f"A_shear={A_shear}")
    normed = matmul([[Fraction(1, 8), Fraction(0)], [Fraction(0), Fraction(1, 10)]],
             matmul(A_shear, [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(-5, 3)]]))
    check(normed == [[Fraction(1), Fraction(0)], [Fraction(1), Fraction(1)]], "Shear normalization failed")

    pos_cases = [(17, 8, 2), (25, 4, 7), (49, 6, 19), (121, 10, 112), (257, 16, 2)]
    for m, N, w in pos_cases:
        check(pow(w, N, m) == 1, f"w^N != 1 mod {m}")
        invN = pow(N, -1, m)
        for i in range(N):
            for j in range(N):
                val = sum(pow(w, -i * k, m) * pow(w, k * j, m) for k in range(N)) * invN % m
                check(val == (1 if i == j else 0), f"Cyclic DFT inverse failed at m={m}, N={N}")
    check(pow(4, 3, 9) == 1, "4^3 != 1 mod 9")
    check((1 + 4 + 16) % 9 == 3 and math.gcd(3, 9) == 3, "Negative control mod 9 failed")

    for p, M, e1, e2 in [(3, 256, 9, 6), (5, 512, 9, 6)]:
        inv_neg2 = pow(-2, -1, p)
        inv_poly = [0] * M
        for k in range(M):
            exp = (3 * k - e2) % (2 * M)
            if exp < M:
                inv_poly[exp] = (inv_poly[exp] + inv_neg2) % p
            else:
                inv_poly[exp - M] = (inv_poly[exp - M] - inv_neg2) % p
        prod = [0] * M
        for idx, coeff in enumerate(inv_poly):
            if coeff == 0:
                continue
            for deg, sgn in ((e1, 1), (e2, -1)):
                e = (idx + deg) % (2 * M)
                if e < M:
                    prod[e] = (prod[e] + sgn * coeff) % p
                else:
                    prod[e - M] = (prod[e - M] - sgn * coeff) % p
        check(prod == [1] + [0] * (M - 1), f"Signed-shift inverse failed for p={p}, M={M}")

    return {"a_251": 460, "byte_primes": 54, "lcm_256_bits": L256.bit_length(), "cyclic_pos": len(pos_cases)}


def verify_exact_shift_witness(N, k, d0, m, b_num=8, b_den=9, k_num=5, k_den=3):
    """Exact integer evaluator for weighted shift S e_j = sqrt(1 + (b_num/b_den)/j) e_{j+1}
    at s = 1/d0, R = (d0 + 1)/d0, test vector x_j = P_j^{-1/2} (0 <= j < m)."""
    P_num = [1] * N
    P_den = [1] * N
    for j in range(1, N):
        g = math.gcd(P_num[j - 1] * (b_den * j + b_num), P_den[j - 1] * (b_den * j))
        P_num[j] = (P_num[j - 1] * (b_den * j + b_num)) // g
        P_den[j] = (P_den[j - 1] * (b_den * j)) // g

    L_c = 1
    for j in range(m):
        L_c = math.lcm(L_c, P_num[j])
    B = [(L_c // P_num[j]) * P_den[j] * ((d0 + 1) ** j) if j < m else 0 for j in range(N)]
    for _ in range(k):
        for j in range(1, N):
            B[j] += d0 * B[j - 1]

    L_Pden = 1
    for j in range(N):
        L_Pden = math.lcm(L_Pden, P_den[j])
    old_int = sum((L_c // P_num[j]) * P_den[j] for j in range(m)) * L_c * L_Pden * ((d0 + 1) ** (2 * (N - 1 + k)))
    new_int = sum(P_num[j] * (L_Pden // P_den[j]) * (B[j] ** 2) * ((d0 + 1) ** (2 * (N - 1 - j))) for j in range(N))

    check(k_den * k_den * new_int > k_num * k_num * old_int,
          f"Witness ({N},{k},1/{d0},{m}) did not exceed K={k_num}/{k_den}")
    lo_millionths = math.isqrt((new_int * (10 ** 12)) // old_int)
    check(lo_millionths * lo_millionths * old_int <= new_int * (10 ** 12) < (lo_millionths + 1) ** 2 * old_int,
          "Truncated lower bound rounding check failed")
    return {"N": N, "k": k, "d0": d0, "m": m, "lower_millionths": lo_millionths}


def verify_suite3_shift_witnesses():
    """Verify four K = 5/3 (b = 8/9) shift witnesses and two compact unit-s witnesses."""
    targets = [
        (128, 10, 7, 64, 1683390),
        (512, 10, 26, 200, 1875181),
        (512, 40, 8, 128, 2389338),
        (512, 120, 3, 100, 2839401),
    ]
    out = []
    for N, k, d0, m, expected_lo in targets:
        res = verify_exact_shift_witness(N, k, d0, m)
        check(res["lower_millionths"] == expected_lo,
              f"Witness ({N},{k},1/{d0},{m}): got {res['lower_millionths']} != {expected_lo}")
        out.append(res)
    out.append(verify_exact_shift_witness(24, 8, 1, 16, b_num=5, b_den=9, k_num=13, k_den=12))
    out.append(verify_exact_shift_witness(32, 10, 1, 16, b_num=3, b_den=4, k_num=5, k_den=4))
    return out


def verify_suite4_kreiss_algebra():
    """Verify exact rational Kreiss parametrizations, constrained second-variation curvatures,
    Strong-Kreiss variance identities, gap bounds, the two-power half-sum refutation and
    c = d/2 rescue, tent-kernel Gram positivity, and a nilpotent Parseval window bound."""
    params = [(1, 10), (1, 5), (1, 3), (1, 2), (2, 3), (3, 4), (9, 10)]
    checked = []
    for u, v in params:
        r = Fraction(u, v)
        K = (1 + r * r) / (1 - r * r)
        d = 2 * r / (1 + r * r)
        D = (1 + r) / (1 - r)
        b = 1 - 1 / (D * D)
        p = 2 / (1 + b)
        check(K * K * (1 - d * d) == 1, "K^2(1-d^2) != 1")
        check(b == 2 * d / (1 + d), "b != 2d/(1+d)")
        check((2 - b) * d == b, "(2-b)d != b")

        def g_fn(exp_r):
            return ((exp_r - 1) * (1 + b) ** 2 + (1 - b) ** 2) / 2
        check(g_fn(p) == 1 - b, "g_p != 1-b")
        check(g_fn(2) == 1 + b * b, "g_2 != 1+b^2")
        check(g_fn(2) - g_fn(p) == b * (1 + b), "g_2 - g_p != b(1+b)")

        for v_sq, z_sq, ip in [(Fraction(3), Fraction(5), Fraction(-2)), (Fraction(7, 2), Fraction(1, 3), Fraction(4, 5))]:
            lhs = K * K * (v_sq + 2 * d * ip + d * d * z_sq) - v_sq
            rhs = (K * K * d * (1 - d) / 2) * (D * D * (v_sq + 2 * ip + z_sq) - (v_sq - 2 * ip + z_sq))
            check(lhs == rhs, "Strong-Kreiss variance identity failed")

        for x in [Fraction(1, 7), Fraction(2, 3), Fraction(5, 2)]:
            P = 1 / (1 + x)
            B = 1 / (1 + (d / 2) * x)
            check(1 - P == (1 + (2 / d - 1) * P) * (1 - B), "Operator factorization failed")

        C = 8 * (1 + (2 / d - 1) * K) ** 2 * K * K * d * (1 - d)
        delta_K = min(b / 2, 1 / (2 * D * D * (4 / (b * b) + C * D * D)))
        gamma = b - delta_K
        check(0 < delta_K < b, "delta_K out of (0, b)")
        check(delta_K * (1 / (gamma * gamma) + C * D * D) <= 1 / (2 * D * D),
              "Cauchy-Schwarz contradiction bound failed")

        # Strict bound ||(I + Q_0) / 2||_2 < K for every D > 1:
        # (4K - D)^2 - (D^2 + 4) = 4 / D^2 > 0.
        diff_half_sum = (4 * K - D) ** 2 - (D * D + 4)
        check(diff_half_sum == Fraction(4) / (D * D) and diff_half_sum > 0,
              "Half-sum strict bound identity failed")

        # Pointwise two-power resolvent rescue at c = d / 2:
        # ||(P'_{0, d/2})^2||_2 > K since a_m^2 + K * b_m - K^2 > 0.
        c_res = d / 2
        a_m = 1 / ((1 + c_res) ** 2)
        b_m = (4 * c_res * D) / ((1 + c_res) ** 3)
        margin = a_m * a_m + K * b_m - K * K
        expected_margin = (d * d * (8 + 8 * d - d * d)) / (16 * (1 - d * d) * ((1 + c_res) ** 4))
        check(margin == expected_margin and margin > 0, "Two-power rescue at c=d/2 failed")
        checked.append({"K": str(K), "D": str(D), "b": str(b), "delta_K": str(delta_K), "rescue_margin_pos": True})

    grids = [
        ([Fraction(0), Fraction(1, 5), Fraction(2, 5), Fraction(7, 10), Fraction(1)],
         [Fraction(3), Fraction(-7), Fraction(4), Fraction(2), Fraction(-5)]),
        ([Fraction(1, 10), Fraction(1, 3), Fraction(1, 2), Fraction(4, 5)],
         [Fraction(-2, 3), Fraction(5, 4), Fraction(-1, 2), Fraction(7, 6)]),
    ]
    for xs, ws in grids:
        B_quad = sum(ws[i] * ws[j] * (1 - abs(xs[i] - xs[j])) for i in range(len(xs)) for j in range(len(xs)))
        pts = sorted(set([Fraction(0), Fraction(1)] + xs))
        B_int = Fraction(0)
        for lo, hi in zip(pts[:-1], pts[1:]):
            mid = (lo + hi) / 2
            L = sum(w for x, w in zip(xs, ws) if x <= mid)
            R = sum(w for x, w in zip(xs, ws) if x > mid)
            B_int += (hi - lo) * (L * L + R * R)
        check(B_quad == B_int and B_quad >= 0, f"Tent-kernel Gram mismatch: {B_quad} vs {B_int}")

    for lam, t in [(Fraction(1), Fraction(3, 2)), (Fraction(2), Fraction(1, 3))]:
        lhs_poly = 1 + (1 + t) ** 2 * lam * lam
        op_ub_sq = (1 + t * lam) ** 2
        check(lhs_poly <= op_ub_sq * (1 + lam * lam), "Parseval Poisson-window check failed")

    return {"kreiss_params_checked": len(checked), "gram_grids_checked": len(grids), "samples": checked[:4]}


def main():
    s1 = verify_suite1_projected_walsh()
    s2 = verify_suite2_modular_and_cyclic()
    s3 = verify_suite3_shift_witnesses()
    s4 = verify_suite4_kreiss_algebra()
    summary = {
        "status": "ALMAN_KREISS_EXACT_PASS",
        "suite1_walsh": s1,
        "suite2_modular_cyclic": s2,
        "suite3_shift_witnesses": s3,
        "suite4_kreiss_algebra": s4,
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
