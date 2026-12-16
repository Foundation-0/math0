"""Exact Z/Q verification of Theorem A (Morita Gamma_p Depth-2 Shadow Formula),
Vanishing linear term of Q_{4,7}, Theorem B (Divisor-Refinement &
Odd-Doubling Top-Bucket Law), and Finite Hypergeometric/Invariant Probe.

Definitions:
  V(N, m, s) = sum_{k=0}^N C(N,k) * (-4)^(N-k) * C(2k,k) * C(m*N + s*k, s*k),
    with C(M + t, t) = prod_{j=1}^t (M + j) / t! for all M in Z (negative M
    gives (-1)^t * C(-M - 1, t) if t <= -M - 1 else 0).
  Delta_1(s, p, m) = V(p, m, s) - V(1, m, s) in Z.
  w_k = C(2k, k) / (k * 4^(k-1)) in Q,  a_k(s, p) = floor(s*k / p).
  B_v(s, p) = sum_{1 <= k <= (p-1)/2, floor(s*k/p) = v} w_k.
  P_{s,p}(m) = (Delta_1(s, p, m) / p) mod p = sum_{v>=1} B_v(s,p) (C(m+v,v) - 1).
  At uniform-lift primes (P_{s,p} == 0 mod p):
    Q_{s,p}(m) = (Delta_1(s, p, m) / p^2) mod p.
  Upper-half double-carry weights:
    tilde_w_k = (C(p,k) * (-4)^(p-k) * C(2k,k) / p^2) mod p
              = 2 * 4^j / (j^2 * C(2j, j)) mod p   (j = p - k, 1 <= j <= (p-1)/2).

Standard library only. All checks use require().
"""
import hashlib
import json
from fractions import Fraction
from math import comb
from pathlib import Path

CHECKS = [0]
FAILURES = [0]
HERE = Path(__file__).resolve().parent
CERT_PATH = HERE / "MORITA_DEPTH2_DOUBLING_CERT.json"


def require(ok, evidence):
    CHECKS[0] += 1
    if not ok:
        FAILURES[0] += 1
        raise RuntimeError("VERIFICATION FAILED: " + str(evidence))


def primes_upto(hi, lo=5):
    sieve = bytearray(b"\x01") * (hi + 1)
    if hi >= 0:
        sieve[0:1] = b"\x00"
    if hi >= 1:
        sieve[1:2] = b"\x00"
    n = 2
    while n * n <= hi:
        if sieve[n]:
            sieve[n * n:hi + 1:n] = b"\x00" * (((hi - n * n) // n) + 1)
        n += 1
    return [i for i in range(max(lo, 2), hi + 1) if sieve[i]]


def inv_list_mod_p(p):
    inv = [0] * (p + 1)
    inv[1] = 1
    for i in range(2, p + 1):
        inv[i] = p - (p // i) * inv[p % i] % p
    return inv


def harmonic_mod_p(p):
    inv = inv_list_mod_p(p)
    H = [0] * p
    for i in range(1, p):
        H[i] = (H[i - 1] + inv[i]) % p
    return H


def fermat_quotient(a, p):
    num = pow(a, p - 1, p * p) - 1
    require(num % p == 0, ("fermat_quotient_div", a, p))
    return (num // p) % p


def binom_gen(M, t):
    """Exact integer C(M + t, t) for any integer M and t >= 0."""
    if t == 0:
        return 1
    if M >= 0:
        return comb(M + t, t)
    L = -M
    if t > L - 1:
        return 0
    return (-1 if (t & 1) else 1) * comb(L - 1, t)


def eval_exact_int(N, m, s):
    M = m * N
    total = 0
    for k in range(N + 1):
        t = s * k
        total += comb(N, k) * ((-4) ** (N - k)) * comb(2 * k, k) * binom_gen(M, t)
    return total


def _split_pa(a, p, mod):
    v = 0
    a = abs(a)
    while a % p == 0:
        a //= p
        v += 1
    return v, a % mod


def _mul_int_pa(term, a, p, mod):
    if term is None or a == 0:
        return None
    v, u = _split_pa(a, p, mod)
    if a < 0:
        u = (-u) % mod
    return (term[0] + v, term[1] * u % mod)


def _div_int_pa(term, a, p, mod):
    if term is None:
        return None
    v, u = _split_pa(a, p, mod)
    return (term[0] - v, term[1] * pow(u, -1, mod) % mod)


def v_mod_pe(N, m, s, p, E):
    """V(N, m, s) mod p^E via exact (valuation, unit mod p^E) term stepping."""
    mod = p ** E
    ppow = [p ** i for i in range(E + 1)]
    term = (0, (-pow(4, N, mod)) % mod) if (N % 2 == 1) else (0, pow(4, N, mod))
    M = m * N
    neg_L = -M if M < 0 else None
    total = 0
    dead = False
    inv_m4 = pow(mod - 4, -1, mod)
    for k in range(N + 1):
        if not dead:
            val, unit = term
            require(val >= 0, ("neg_val", N, m, s, k, val))
            if val < E:
                total = (total + ppow[val] * (unit % ppow[E - val])) % mod
        if k == N:
            break
        if dead:
            continue
        t = _mul_int_pa(term, N - k, p, mod)
        t = _div_int_pa(t, k + 1, p, mod)
        t = (t[0], t[1] * inv_m4 % mod)
        t = _mul_int_pa(t, 2 * (2 * k + 1), p, mod)
        t = _div_int_pa(t, k + 1, p, mod)
        if M >= 0:
            for j in range(1, s + 1):
                t = _mul_int_pa(t, M + s * k + j, p, mod)
            for j in range(1, s + 1):
                t = _div_int_pa(t, s * k + j, p, mod)
        else:
            factors = [neg_L - s * k - j for j in range(1, s + 1)]
            if any(f == 0 for f in factors):
                dead = True
                term = None
                continue
            require(s * k + s <= neg_L - 1, ("neg_binom_range", N, m, s, k))
            if s % 2 == 1:
                t = (t[0], (-t[1]) % mod)
            for f in factors:
                t = _mul_int_pa(t, f, p, mod)
            for j in range(1, s + 1):
                t = _div_int_pa(t, s * k + j, p, mod)
        term = t
    return total


def delta1_mod(s, p, m, E):
    return (v_mod_pe(p, m, s, p, E) - v_mod_pe(1, m, s, p, E)) % (p ** E)


def poly_add(a, b, p):
    n = max(len(a), len(b))
    out = [0] * n
    for i, c in enumerate(a):
        out[i] = (out[i] + c) % p
    for i, c in enumerate(b):
        out[i] = (out[i] + c) % p
    return out


def poly_scale(a, c, p):
    return [(x * c) % p for x in a]


def poly_eval(coeffs, x, p):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * (x % p) + c) % p
    return acc


def poly_trim(coeffs):
    out = list(coeffs)
    while out and out[-1] == 0:
        out.pop()
    return out


def binom_poly_coeffs(v, p, inv=None):
    """Coefficients [c_0, ..., c_v] of C(m + v, v) in F_p[m] (v < p)."""
    if inv is None:
        inv = inv_list_mod_p(p)
    poly = [1 % p]
    for j in range(1, v + 1):
        nxt = [0] * (len(poly) + 1)
        ij = inv[j]
        for idx, c in enumerate(poly):
            nxt[idx] = (nxt[idx] + c * j % p * ij) % p
            nxt[idx + 1] = (nxt[idx + 1] + c * ij) % p
        poly = nxt
    return poly


def euler_even_mod_p(nmax, p):
    fact = [1] * (nmax + 1)
    for i in range(1, nmax + 1):
        fact[i] = fact[i - 1] * i % p
    invf = [1] * (nmax + 1)
    invf[nmax] = pow(fact[nmax], -1, p)
    for i in range(nmax, 0, -1):
        invf[i - 1] = invf[i] * i % p
    E = {0: 1 % p}
    for m in range(1, nmax // 2 + 1):
        nn = 2 * m
        tot = 0
        for j in range(m):
            c = fact[nn] * invf[2 * j] % p * invf[nn - 2 * j] % p
            tot = (tot + c * E[2 * j]) % p
        E[nn] = (-tot) % p
    return E


def bernoulli_mod_p(nmax, p):
    fact = [1] * (nmax + 2)
    for i in range(1, nmax + 2):
        fact[i] = fact[i - 1] * i % p
    invf = [1] * (nmax + 2)
    invf[nmax + 1] = pow(fact[nmax + 1], -1, p)
    for i in range(nmax + 1, 0, -1):
        invf[i - 1] = invf[i] * i % p
    B = [0] * (nmax + 1)
    B[0] = 1 % p
    for m in range(1, nmax + 1):
        tot = 0
        fm1 = fact[m + 1]
        for j in range(m):
            c = fm1 * invf[j] % p * invf[m + 1 - j] % p
            tot = (tot + c * B[j]) % p
        B[m] = (-tot) * pow(m + 1, -1, p) % p
    return B


def morita_three_source_decompose(s, p):
    """Exact 0-free-parameter 3-source Morita Gamma_p decomposition of Q_{s,p}(m)
    at a uniform-lift pair (s, p) with 1 <= s < p (or returns general Q_ii + Q_iii)."""
    mod2 = p * p
    inv = inv_list_mod_p(p)
    H = harmonic_mod_p(p)
    q2 = fermat_quotient(2, p)
    half = (p - 1) // 2
    four_pm1 = pow(4, p - 1, mod2)
    inv2_m2 = pow(2, -1, mod2)

    bminus1 = {}
    mb = {}
    for v in range(s):
        bp = binom_poly_coeffs(v, p, inv)
        bm = list(bp)
        bm[0] = (bm[0] - 1) % p
        bminus1[v] = bm
        mb[v] = [0] + bp

    u_mod2 = inv2_m2
    prod_1mpj = 1
    bucket_W_mod2 = [0] * s
    bucket_w_mod2 = [0] * s
    bucket_w_modp = [0] * s
    bucket_wHprev = [0] * s
    q_ii_by_ak = [[0] * (s + 1) for _ in range(s)]
    Q_ii = [0] * (s + 1)

    for k in range(1, half + 1):
        if k > 1:
            u_mod2 = u_mod2 * (2 * k - 1) % mod2 * pow(2 * k, -1, mod2) % mod2
            prod_1mpj = prod_1mpj * (1 - p * pow(k - 1, -1, mod2)) % mod2
        wk_mod2 = 4 * u_mod2 % mod2 * pow(k, -1, mod2) % mod2
        Wk_mod2 = wk_mod2 * four_pm1 % mod2 * prod_1mpj % mod2
        wk_p = wk_mod2 % p
        # Cross-check O(p) expansion of W_k against explicit product
        Wk_formula = (wk_mod2 + p * (wk_p * ((2 * q2 - H[k - 1]) % p) % p)) % mod2
        require(Wk_mod2 == Wk_formula, ("Wk_Op_expansion", s, p, k))

        ak = (s * k) // p
        rk = (s * k) % p
        bucket_W_mod2[ak] = (bucket_W_mod2[ak] + Wk_mod2) % mod2
        bucket_w_mod2[ak] = (bucket_w_mod2[ak] + wk_mod2) % mod2
        bucket_w_modp[ak] = (bucket_w_modp[ak] + wk_p) % p
        bucket_wHprev[ak] = (bucket_wHprev[ak] + wk_p * H[k - 1]) % p

        coeff_ii = wk_p * H[rk] % p
        term_ii = poly_scale(mb[ak], coeff_ii, p)
        q_ii_by_ak[ak] = poly_add(q_ii_by_ak[ak], term_ii, p)
        Q_ii = poly_add(Q_ii, term_ii, p)

    # Check uniform-lift condition B_v == 0 mod p for all v >= 1
    is_uniform = all(bucket_W_mod2[v] % p == 0 for v in range(1, s))
    Q_i = [0] * (s + 1)
    Q_ia = [0] * (s + 1)
    Q_ib = [0] * (s + 1)
    if is_uniform:
        for v in range(1, s):
            require(bucket_w_mod2[v] % p == 0, ("Bv_mod_p_zero", s, p, v))
            dW = (bucket_W_mod2[v] // p) % p
            dw = (bucket_w_mod2[v] // p) % p
            dH = (-bucket_wHprev[v]) % p
            # 2*q_p(2)*B_v vanishes mod p because B_v == 0 mod p
            require((2 * q2 * bucket_w_modp[v]) % p == 0, ("2q2Bv_zero", s, p, v))
            require((dw + dH) % p == dW, ("Qi_split_exact", s, p, v, dw, dH, dW))
            Q_i = poly_add(Q_i, poly_scale(bminus1[v], dW, p), p)
            Q_ia = poly_add(Q_ia, poly_scale(bminus1[v], dw, p), p)
            Q_ib = poly_add(Q_ib, poly_scale(bminus1[v], dH, p), p)

    # Upper half: k = p - j, j = 1..(p-1)/2
    Q_iii = [0] * (s + 1)
    upper_buckets = [0] * s
    u_p = inv[2]
    for j in range(1, half + 1):
        if j > 1:
            u_p = u_p * (2 * j - 1) % p * inv[2 * j] % p
        k = p - j
        tw = 2 * pow(j * j % p * u_p % p, -1, p) % p
        ak = (s * k) // p
        upper_buckets[ak] = (upper_buckets[ak] + tw) % p
        Q_iii = poly_add(Q_iii, poly_scale(bminus1[ak], tw, p), p)

    Q_tot = poly_add(poly_add(Q_i, Q_ii, p), Q_iii, p) if is_uniform else None
    return {
        "is_uniform": is_uniform,
        "bucket_W_mod2": bucket_W_mod2,
        "bucket_w_mod2": bucket_w_mod2,
        "Q_i": Q_i,
        "Q_ia": Q_ia,
        "Q_ib": Q_ib,
        "Q_ii": Q_ii,
        "Q_ii_by_ak": q_ii_by_ak,
        "Q_iii": Q_iii,
        "upper_buckets": upper_buckets,
        "Q_tot": Q_tot,
    }


def verify_theorem_a():
    """Verify Theorem A: exact 3-source Morita Gamma_p depth-2 shadow formula,
    Wolstenholme/Kazandzidis boundary cancellations, degree bound deg Q <= s-1,
    and s=1,2 genus-0 vanishing identities."""
    # Exact m=0 constant identity sum_{k=0}^N C(N,k)(-4)^(N-k)C(2k,k) = (-1)^N C(2N,N)
    for N in range(1, 16):
        lhs = sum(comb(N, k) * ((-4) ** (N - k)) * comb(2 * k, k) for k in range(N + 1))
        rhs = ((-1) ** N) * comb(2 * N, N)
        require(lhs == rhs, ("m0_identity", N, lhs, rhs))

    # Exact Wolstenholme/Kazandzidis k=p & m=0 cancellations in Z for p in {5,7,11,13}
    wolstenholme_checks = 0
    for p in (5, 7, 11, 13):
        p3 = p ** 3
        require((comb(2 * p, p) - 2) % p3 == 0, ("wolstenholme_2p", p))
        for s in range(1, 7):
            require(eval_exact_int(p, 0, s) - eval_exact_int(1, 0, s) == -(comb(2 * p, p) - 2),
                    ("delta1_m0_exact", s, p))
            for m in range(-2, 5):
                kp_diff = comb(2 * p, p) * binom_gen(m * p, s * p) - 2 * binom_gen(m, s)
                require(kp_diff % p3 == 0, ("kazandzidis_kp_mod_p3", s, p, m, kp_diff))
                wolstenholme_checks += 1

    # Also verify k=p Wolstenholme/Kazandzidis cancellation at p=3109, s=3 via exact p-adic stepping
    p3109 = 3109
    mod3_3109 = p3109 ** 3
    # Compute C(2p, p) mod p^3 via (2p)! / (p!)^2 = 2 * prod_{j=1}^{p-1} (p + j) / j
    c2p_3109 = 2
    for j in range(1, p3109):
        c2p_3109 = c2p_3109 * (p3109 + j) % mod3_3109 * pow(j, -1, mod3_3109) % mod3_3109
    require((c2p_3109 - 2) % mod3_3109 == 0, ("wolstenholme_2p_3109", c2p_3109))
    for m in (-2, -1, 0, 1, 2, 7, 137, 2026):
        # C((m+3)p, 3p) = C(m+3, 3) * prod_{1<=j<=3p, p not| j} (1 + m*p/j)
        base_b = binom_gen(m, 3)
        prod_kp = 1
        for r in range(3):
            for t in range(1, p3109):
                j = r * p3109 + t
                prod_kp = prod_kp * ((j + m * p3109) % mod3_3109) % mod3_3109 * pow(j, -1, mod3_3109) % mod3_3109
        kp_val = (c2p_3109 * (base_b % mod3_3109) % mod3_3109 * prod_kp - 2 * base_b) % mod3_3109
        require(kp_val == 0, ("kazandzidis_kp_3109", m, kp_val))
        wolstenholme_checks += 1

    # Independent check of upper-half weight duality tilde_w_{p-j} == 2*4^j/(j^2*C(2j,j)) mod p
    # and universal sum sum tilde_w_k == 8 * (-1/p) * E_{p-3} == 4 * H_alt2 mod p
    upper_duality_checks = 0
    for p in primes_upto(47):
        half = (p - 1) // 2
        inv = inv_list_mod_p(p)
        sum_tw = 0
        for j in range(1, half + 1):
            k = p - j
            exact_num = comb(p, k) * ((-4) ** j) * comb(2 * k, k)
            require(exact_num % (p * p) == 0, ("upper_val_ge2", p, k))
            tw_exact = (exact_num // (p * p)) % p
            tw_dual = (2 * pow(4, j, p) * pow(j * j * comb(2 * j, j), -1, p)) % p
            require(tw_exact == tw_dual, ("upper_weight_duality", p, j, tw_exact, tw_dual))
            sum_tw = (sum_tw + tw_exact) % p
            upper_duality_checks += 1
        E_tab = euler_even_mod_p(p - 3, p)
        leg = 1 if p % 4 == 1 else -1
        e_pred = (8 * leg * E_tab[p - 3]) % p
        H_alt2 = sum(((-1 if j % 2 else 1) * inv[j] * inv[j]) for j in range(1, half + 1)) % p
        require(sum_tw == e_pred, ("upper_sum_euler", p, sum_tw, e_pred))
        require(sum_tw == (4 * H_alt2) % p, ("upper_sum_Halt2", p, sum_tw, H_alt2))

    # Independent check of Morita Gamma_p-digamma factorization mod p^2 in Z
    digamma_checks = 0
    for p in (5, 7, 11, 13):
        H = harmonic_mod_p(p)
        for s in range(1, 7):
            for k in range(1, p):
                ak = (s * k) // p
                rk = (s * k) % p
                for m in range(-2, 4):
                    lhs = binom_gen(m * p, s * k) % (p * p)
                    base = binom_gen(m, ak)
                    rhs = (base * (1 + m * p * H[rk])) % (p * p)
                    require(lhs == rhs, ("morita_digamma_binom", p, s, k, m, lhs, rhs))
                    digamma_checks += 1

    # Full 3-source decomposition at (s=4, p=7) and (s=3, p=3109)
    dec7 = morita_three_source_decompose(4, 7)
    require(dec7["is_uniform"], ("dec7_uniform",))
    require(poly_trim(dec7["Q_i"]) == [0, 2], ("dec7_Qi", dec7["Q_i"]))
    require(poly_trim(dec7["Q_ia"]) == [0, 6], ("dec7_Qia", dec7["Q_ia"]))
    require(poly_trim(dec7["Q_ib"]) == [0, 3], ("dec7_Qib", dec7["Q_ib"]))
    require(poly_trim(dec7["Q_ii"]) == [0, 3], ("dec7_Qii", dec7["Q_ii"]))
    require(poly_trim(dec7["Q_iii"]) == [0, 2, 3, 3], ("dec7_Qiii", dec7["Q_iii"]))
    require(poly_trim(dec7["Q_tot"]) == [0, 0, 3, 3], ("dec7_Qtot", dec7["Q_tot"]))
    require(dec7["upper_buckets"] == [0, 0, 5, 4], ("dec7_upper", dec7["upper_buckets"]))
    for m in range(-3, 14):
        d_exact = eval_exact_int(7, m, 4) - eval_exact_int(1, m, 4)
        require(d_exact % 49 == 0, ("dec7_exact_div49", m, d_exact))
        q_exact = (d_exact // 49) % 7
        q_pred = poly_eval(dec7["Q_tot"], m, 7)
        require(q_exact == q_pred, ("dec7_eval_match", m, q_exact, q_pred))

    dec3109 = morita_three_source_decompose(3, 3109)
    require(dec3109["is_uniform"], ("dec3109_uniform",))
    require(poly_trim(dec3109["Q_i"]) == [0, 386], ("dec3109_Qi", dec3109["Q_i"]))
    require(poly_trim(dec3109["Q_ia"]) == [0, 1224], ("dec3109_Qia", dec3109["Q_ia"]))
    require(poly_trim(dec3109["Q_ib"]) == [0, 2271], ("dec3109_Qib", dec3109["Q_ib"]))
    require(poly_trim(dec3109["Q_ii"]) == [0, 1043, 2056], ("dec3109_Qii", dec3109["Q_ii"]))
    require(poly_trim(dec3109["Q_iii"]) == [0, 702, 200], ("dec3109_Qiii", dec3109["Q_iii"]))
    require(poly_trim(dec3109["Q_tot"]) == [0, 2131, 2256], ("dec3109_Qtot", dec3109["Q_tot"]))
    require(dec3109["upper_buckets"] == [0, 102, 400], ("dec3109_upper", dec3109["upper_buckets"]))
    # Check sum of upper buckets at 3109 == 4 * H_alt2 mod 3109
    inv3109 = inv_list_mod_p(3109)
    H_alt2_3109 = sum(((-1 if j % 2 else 1) * inv3109[j] * inv3109[j]) for j in range(1, 1555)) % 3109
    require(sum(dec3109["upper_buckets"]) % 3109 == (4 * H_alt2_3109) % 3109,
            ("dec3109_upper_sum_Halt2", sum(dec3109["upper_buckets"]) % 3109, (4 * H_alt2_3109) % 3109))
    require(sum(dec3109["upper_buckets"]) % 3109 == 502, ("dec3109_upper_sum_502",))
    for m in (-2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 137, 2026):
        d3 = delta1_mod(3, 3109, m, 3)
        require(d3 % (3109 * 3109) == 0, ("dec3109_div_p2", m, d3))
        q_dir = (d3 // (3109 * 3109)) % 3109
        q_pred = poly_eval(dec3109["Q_tot"], m, 3109)
        require(q_dir == q_pred, ("dec3109_eval_match", m, q_dir, q_pred))

    # Universal mod-p^3 residual formula & general degree bound deg <= s - 1
    # For EVERY prime 5<=p<=23 and EVERY 1<=s<p:
    # (Delta_1(s,p,m) - p * sum_{k=1}^{(p-1)/2} W_k^exact (C(m+a_k,a_k)-1)) / p^2
    # == Q_ii(m) + Q_iii(m) (mod p), of degree <= s - 1!
    general_residual_checks = 0
    for p in primes_upto(23):
        mod3 = p ** 3
        for s in range(1, p):
            dec = morita_three_source_decompose(s, p)
            q_rem = poly_add(dec["Q_ii"], dec["Q_iii"], p)
            trimmed = poly_trim(q_rem)
            deg_rem = len(trimmed) - 1 if trimmed else 0
            require(deg_rem <= s - 1, ("deg_bound_residual", s, p, deg_rem))
            for m in range(-2, min(p, 7)):
                d3 = delta1_mod(s, p, m, 3)
                # Compute p * sum_{v=1}^{s-1} bucket_W_mod2[v] * (C(m+v,v) - 1) mod p^3
                p_term = 0
                for v in range(1, s):
                    bm1 = (binom_gen(m, v) - 1) % (p * p)
                    p_term = (p_term + p * (dec["bucket_W_mod2"][v] * bm1 % (p * p))) % mod3
                diff = (d3 - p_term) % mod3
                require(diff % (p * p) == 0, ("general_residual_div_p2", s, p, m, diff))
                lhs = (diff // (p * p)) % p
                rhs = poly_eval(q_rem, m, p)
                require(lhs == rhs, ("general_residual_match", s, p, m, lhs, rhs))
                general_residual_checks += 1

    # Symbolic degree-bound verification for all 5<=p<=61, 1<=s<p
    deg_bound_checks = 0
    for p in primes_upto(61):
        half = (p - 1) // 2
        for s in range(1, p):
            max_lo = max((s * k) // p for k in range(1, half + 1))
            max_hi = max((s * k) // p for k in range(half + 1, p))
            require(max_lo == (s - 1) // 2, ("max_lo_ak", s, p, max_lo))
            require(max_hi == s - 1, ("max_hi_ak", s, p, max_hi))
            if s >= 2:
                require(max_lo + 1 <= s - 1, ("deg_ii_le_sm1", s, p, max_lo + 1))
            deg_bound_checks += 1

    # Genus-0 s=1,2 vanishing & dual harmonic-Euler congruences for 5<=p<=61
    genus0_checks = 0
    for p in primes_upto(61):
        H = harmonic_mod_p(p)
        inv = inv_list_mod_p(p)
        half = (p - 1) // 2
        d1 = morita_three_source_decompose(1, p)
        d2 = morita_three_source_decompose(2, p)
        require(poly_trim(d1["Q_tot"]) == [], ("s1_Q_zero", p, d1["Q_tot"]))
        require(poly_trim(d2["Q_tot"]) == [], ("s2_Q_zero", p, d2["Q_tot"]))
        # Explicit harmonic sums
        u = inv[2]
        sum_wHk = 0
        sum_wH2k = 0
        for k in range(1, half + 1):
            if k > 1:
                u = u * (2 * k - 1) % p * inv[2 * k] % p
            wk = 4 * u % p * inv[k] % p
            sum_wHk = (sum_wHk + wk * H[k]) % p
            sum_wH2k = (sum_wH2k + wk * H[2 * k]) % p
        E_tab = euler_even_mod_p(p - 3, p)
        leg = 1 if p % 4 == 1 else -1
        require(sum_wHk == 0, ("s1_sum_wHk_zero", p, sum_wHk))
        require(sum_wH2k == (-8 * leg * E_tab[p - 3]) % p, ("s2_sum_wH2k_euler", p, sum_wH2k))
        genus0_checks += 1

    return {
        "wolstenholme_kazandzidis_checks": wolstenholme_checks,
        "upper_weight_duality_checks": upper_duality_checks,
        "morita_digamma_checks": digamma_checks,
        "general_mod_p3_residual_checks": general_residual_checks,
        "degree_bound_checks": deg_bound_checks,
        "genus0_s1_s2_harmonic_euler_checks": genus0_checks,
        "Q_4_7": {
            "Q_i": poly_trim(dec7["Q_i"]),
            "Q_ia_B1_lift_div_p": poly_trim(dec7["Q_ia"]),
            "Q_ib_neg_wHprev": poly_trim(dec7["Q_ib"]),
            "Q_ii_morita_digamma": poly_trim(dec7["Q_ii"]),
            "Q_ii_by_ak": [poly_trim(x) for x in dec7["Q_ii_by_ak"][:2]],
            "Q_iii_upper_double_carry": poly_trim(dec7["Q_iii"]),
            "upper_buckets": dec7["upper_buckets"],
            "Q_tot": poly_trim(dec7["Q_tot"]),
            "formula": "3*m^3 + 3*m^2 (mod 7)",
        },
        "Q_3_3109": {
            "Q_i": poly_trim(dec3109["Q_i"]),
            "Q_ia_B1_lift_div_p": poly_trim(dec3109["Q_ia"]),
            "Q_ib_neg_wHprev": poly_trim(dec3109["Q_ib"]),
            "Q_ii_morita_digamma": poly_trim(dec3109["Q_ii"]),
            "Q_ii_by_ak": [poly_trim(x) for x in dec3109["Q_ii_by_ak"][:2]],
            "Q_iii_upper_double_carry": poly_trim(dec3109["Q_iii"]),
            "upper_buckets": dec3109["upper_buckets"],
            "upper_sum_mod_3109": sum(dec3109["upper_buckets"]) % 3109,
            "H_alt2_3109": H_alt2_3109,
            "E_3106_from_Halt2": (H_alt2_3109 * inv3109[2]) % 3109,
            "Q_tot": poly_trim(dec3109["Q_tot"]),
            "formula": "2256*m^2 + 2131*m (mod 3109)",
        },
    }


def verify_q47_special_cancellation():
    """exact resolution of why [m^1] Q_{4,7}(m) = 0 and Q_{4,7}(-1) = 0 (mod 7)."""
    # 1. Structural part: [m^2] Q_ii(4,7) = 0 via harmonic reflection H_{p-1-r} == H_r (mod p)
    for p in primes_upto(47):
        H = harmonic_mod_p(p)
        for r in range(1, p - 1):
            require(H[p - 1 - r] == H[r], ("harmonic_reflection", p, r, H[p - 1 - r], H[r]))
    # At (4, 7): a_k=1 has k in {2, 3}, remainders r_2=1, r_3=5=7-1-1 => H_5 == H_1 == 1 mod 7
    H7 = harmonic_mod_p(7)
    require((4 * 2) % 7 == 1 and (4 * 3) % 7 == 5 and H7[1] == 1 and H7[5] == 1, ("q47_rem_refl",))

    # 2. Exact rational upper-half coincidence: c_2 - c_3 = 196/45 = 4 * 7^2 / 45
    tw_j1 = Fraction(2 * 4, 1 * 1 * comb(2, 1))
    tw_j2 = Fraction(2 * 16, 4 * comb(4, 2))
    tw_j3 = Fraction(2 * 64, 9 * comb(6, 3))
    require(tw_j1 == Fraction(4, 1), ("tw_j1", tw_j1))
    require(tw_j2 == Fraction(4, 3), ("tw_j2", tw_j2))
    require(tw_j3 == Fraction(32, 45), ("tw_j3", tw_j3))
    c2_minus_c3_Q = Fraction(1, 2) * (tw_j2 + tw_j3) + Fraction(5, 6) * tw_j1
    require(c2_minus_c3_Q == Fraction(196, 45), ("c2_minus_c3_196_45", c2_minus_c3_Q))
    require(c2_minus_c3_Q.numerator == 4 * 7 * 7, ("c2_minus_c3_div49", c2_minus_c3_Q))

    # 3. General p/2 < s < p closed form for Delta_1(s, p, -1) mod p^3:
    #    Delta_1(s, p, -1) == p*(2 - 4*Q_4) + 2*p^2*(Q_4 - H_s) (mod p^3), Q_4 = (4^(p-1)-1)/p
    neg1_hits_val2 = []
    neg1_hits_val3 = []
    half_range_checks = 0
    for p in primes_upto(53):
        mod3 = p ** 3
        H = harmonic_mod_p(p)
        Q4 = (pow(4, p - 1, mod3) - 1) // p
        for s in range((p + 1) // 2, p):
            d_neg1 = delta1_mod(s, p, -1, 3)
            formula = (p * (2 - 4 * Q4) + 2 * p * p * (Q4 - H[s])) % mod3
            require(d_neg1 == formula, ("neg1_half_range_formula", s, p, d_neg1, formula))
            half_range_checks += 1
            if d_neg1 % (p * p) == 0:
                neg1_hits_val2.append((s, p))
                if d_neg1 == 0:
                    neg1_hits_val3.append((s, p))
    # Verify exact sporadic hits: q_p(2) == 1/4 mod p at p=7 (s=4..6 val>=2, s=4 val>=3)
    # and p=17 (s=9..16 val>=2, s=10 val>=3, NOT s=9!)
    require((4, 7) in neg1_hits_val3 and (10, 17) in neg1_hits_val3 and (9, 17) not in neg1_hits_val3,
            ("neg1_sporadic_7_17", neg1_hits_val3))
    # Explicit p=7 formula check: Delta_1(s, 7, -1)/49 == 3 - 2*H_s (mod 7) for s in {4, 5, 6}
    for s in (4, 5, 6):
        q_val = (delta1_mod(s, 7, -1, 3) // 49) % 7
        require(q_val == (3 - 2 * H7[s]) % 7, ("p7_neg1_3m2Hs", s, q_val))

    # 4. Full scan 5<=p<=101, 3<=s<p for v_p([m^1] Delta_1) >= 3
    c1_val2 = []
    c1_val3 = []
    for p in primes_upto(101):
        inv = inv_list_mod_p(p)
        H = harmonic_mod_p(p)
        half = (p - 1) // 2
        mod2 = p * p
        four_pm1 = pow(4, p - 1, mod2)
        u_mod2 = pow(2, -1, mod2)
        prod_1mpj = 1
        W_lo = [0] * (half + 1)
        w_lo = [0] * (half + 1)
        for k in range(1, half + 1):
            if k > 1:
                u_mod2 = u_mod2 * (2 * k - 1) % mod2 * pow(2 * k, -1, mod2) % mod2
                prod_1mpj = prod_1mpj * (1 - p * pow(k - 1, -1, mod2)) % mod2
            wk_mod2 = 4 * u_mod2 % mod2 * pow(k, -1, mod2) % mod2
            W_lo[k] = wk_mod2 * four_pm1 % mod2 * prod_1mpj % mod2
            w_lo[k] = wk_mod2 % p
        tw_hi = [0] * p
        u_p = inv[2]
        for j in range(1, half + 1):
            if j > 1:
                u_p = u_p * (2 * j - 1) % p * inv[2 * j] % p
            tw_hi[p - j] = 2 * pow(j * j % p * u_p % p, -1, p) % p
        H_mod2 = [0] * p
        for a in range(1, p):
            H_mod2[a] = (H_mod2[a - 1] + pow(a, -1, mod2)) % mod2
        for s in range(3, p):
            tot = 0
            for k in range(1, half + 1):
                ak = (s * k) // p
                rk = (s * k) % p
                tot = (tot + W_lo[k] * H_mod2[ak] + p * w_lo[k] * H[rk]) % mod2
            for k in range(half + 1, p):
                ak = (s * k) // p
                tot = (tot + p * tw_hi[k] * H[ak]) % mod2
            if tot % p == 0:
                c1_val2.append([s, p, tot // p])
                if tot == 0:
                    c1_val3.append([s, p])
    require(c1_val3 == [[4, 7]], ("c1_val3_unique_4_7_le101", c1_val3))
    # Verify non-universality at (3, 3109)
    require((2256 - 2131) % 3109 == 125 and 2131 % 3109 != 0, ("p3109_nonvanishing_c1_neg1",))

    return {
        "structural_m2_Qii_cancellation": "H_5 == H_1 == 1 (mod 7) forces [m^2] Q_ii(4,7) = H_1 * B_1(4,7) == 0 (mod 7)",
        "rational_c2_minus_c3": str(c2_minus_c3_Q) + " = 4 * 7^2 / 45 (mod 7 == 0, even mod 49 == 0)",
        "half_range_neg1_checks": half_range_checks,
        "half_range_neg1_val3_hits_le53": [list(x) for x in neg1_hits_val3],
        "c1_val2_count_s_ge3_p_le101": len(c1_val2),
        "c1_val3_hits_s_ge3_p_le101": c1_val3,
        "verdict": "HYBRID_COLLISION_NON_UNIVERSAL: [m^2]Q_ii=0 is structural (harmonic reflection), "
                   "c2-c3=196/45=4*7^2/45 is finite-rational p=7 coincidence, and Q(-1)=3-2*H_4=0 mod 7 "
                   "is sporadic (same law hits (10,17), not (9,17)); together they force c1=(c2-c3)-Q(-1)=0 mod 7 "
                   "(3 sources 2+3+2=7=0). Falsified as universal by (3,3109) where c1=2131!=0 and Q(-1)=125!=0.",
    }


def buckets_Q(s, p):
    half = (p - 1) // 2
    vmax = (s * half) // p
    out = [Fraction(0)] * (vmax + 1)
    for k in range(1, half + 1):
        wk = Fraction(comb(2 * k, k), k * (4 ** (k - 1)))
        v = (s * k) // p
        out[v] += wk
    return out


def buckets_Fp(s, p):
    inv = inv_list_mod_p(p)
    half = (p - 1) // 2
    vmax = (s * half) // p
    out = [0] * (vmax + 1)
    u = inv[2]
    for k in range(1, half + 1):
        if k > 1:
            u = u * (2 * k - 1) % p * inv[2 * k] % p
        wk = 4 * u % p * inv[k] % p
        v = (s * k) // p
        out[v] = (out[v] + wk) % p
    return out


def verify_theorem_b():
    """Verify Theorem B: exact divisor-refinement B_v(s,p) = sum_{j=0}^{d-1} B_{dv+j}(ds,p)
    in Q and F_p, exact odd-doubling top-bucket law B_{2m}(2s,p) = B_m(s,p) for odd s=2m+1,
    parity/multiplier sharpness negative controls, and deg P_{6,3109}(m) = 1."""
    # Exact Q divisor-refinement (5<=p<=47, s=1..8, d=2..4)
    div_Q_checks = 0
    for p in primes_upto(47):
        for s in range(1, 9):
            bs = buckets_Q(s, p)
            for d in (2, 3, 4):
                bds = buckets_Q(d * s, p)
                for v in range(len(bs)):
                    rhs = Fraction(0)
                    for j in range(d):
                        idx = d * v + j
                        if idx < len(bds):
                            rhs += bds[idx]
                    require(bs[v] == rhs, ("div_refinement_Q", p, s, d, v))
                    div_Q_checks += 1

    # Exact F_p divisor-refinement (5<=p<=100, s=1..8, d=2..4)
    div_Fp_checks = 0
    for p in primes_upto(100):
        for s in range(1, 9):
            bs = buckets_Fp(s, p)
            for d in (2, 3, 4):
                bds = buckets_Fp(d * s, p)
                for v in range(len(bs)):
                    rhs = 0
                    for j in range(d):
                        idx = d * v + j
                        if idx < len(bds):
                            rhs = (rhs + bds[idx]) % p
                    require(bs[v] == rhs, ("div_refinement_Fp", p, s, d, v))
                    div_Fp_checks += 1

    # Odd-doubling top-bucket law: B_{2m}(2s,p) == B_m(s,p) in Q (p<=53) and F_p (p<=100)
    odd_double_Q_checks = 0
    odd_double_Fp_checks = 0
    for s in (3, 5, 7, 9):
        m_top = (s - 1) // 2
        for p in primes_upto(53):
            bs = buckets_Q(s, p)
            b2s = buckets_Q(2 * s, p)
            # Check empty upper sub-bucket 2*m_top + 1
            require(len(b2s) <= 2 * m_top + 1, ("odd_double_empty_upper_Q", s, p, len(b2s)))
            val_s = bs[m_top] if m_top < len(bs) else Fraction(0)
            val_2s = b2s[2 * m_top] if 2 * m_top < len(b2s) else Fraction(0)
            require(val_s == val_2s, ("odd_double_Q", s, p, val_s, val_2s))
            odd_double_Q_checks += 1
        for p in primes_upto(100):
            bs = buckets_Fp(s, p)
            b2s = buckets_Fp(2 * s, p)
            require(len(b2s) <= 2 * m_top + 1, ("odd_double_empty_upper_Fp", s, p, len(b2s)))
            val_s = bs[m_top] if m_top < len(bs) else 0
            val_2s = b2s[2 * m_top] if 2 * m_top < len(b2s) else 0
            require(val_s == val_2s, ("odd_double_Fp", s, p, val_s, val_2s))
            odd_double_Fp_checks += 1

    # Sharpness negative controls:
    # For even s_even = 2m, sub-bucket width is p / (2*s_even) > 1 whenever p > 2*s_even,
    # guaranteeing BOTH sub-buckets 2*v_top and 2*v_top+1 are nonempty.
    # For odd s_odd = 2m+1 with d=3, the upper sub-bucket 3*v_top+1 has width p/(6*s_odd)
    # inside [1, (p-1)/2], guaranteeing nonempty split whenever p > 6*s_odd.
    # (Below threshold, e.g. s_even=4, p=5 < 2*4=8, sub-bucket 2 is empty and only 3 is occupied.)
    split_controls = 0
    for p in primes_upto(101):
        half = (p - 1) // 2
        for s_even in (2, 4, 6, 8):
            if p > 2 * s_even:
                v_top = (s_even * half) // p
                sub_counts = [sum(1 for k in range(1, half + 1) if (2 * s_even * k) // p == 2 * v_top + j)
                              for j in (0, 1)]
                require(sub_counts[0] > 0 and sub_counts[1] > 0, ("even_double_splits", s_even, p, sub_counts))
                split_controls += 1
        for s_odd in (3, 5, 7, 9):
            if p > 6 * s_odd:
                v_top = (s_odd * half) // p
                sub_counts = [sum(1 for k in range(1, half + 1) if (3 * s_odd * k) // p == 3 * v_top + j)
                              for j in (0, 1)]
                require(sub_counts[0] > 0 and sub_counts[1] > 0, ("odd_triple_splits", s_odd, p, sub_counts))
                split_controls += 1

    # Explicit boundary & splitting witnesses:
    # (4,5) -> (8,5): p=5 < 2*4=8 so B_2(8,5)=0, B_3(8,5)=B_1(4,5)
    # (4,7) -> (8,7): splits into TWO nonempty sub-buckets B_2(8,7)=6, B_3(8,7)=1 (sum=0=B_1(4,7) mod 7)
    b4_5 = buckets_Fp(4, 5)
    b8_5 = buckets_Fp(8, 5)
    require(b8_5[2] == 0 and b8_5[3] == b4_5[1], ("boundary_4_5_to_8_5", b4_5, b8_5))
    b4_7 = buckets_Fp(4, 7)
    b8_7 = buckets_Fp(8, 7)
    require(b4_7 == [2, 0] and b8_7 == [0, 2, 6, 1] and (b8_7[2] + b8_7[3]) % 7 == b4_7[1],
            ("even_split_4_7_to_8_7", b4_7, b8_7))

    # Direct verification of deg P_{6, 3109}(m) = 1 at m in {0, 1, 2, 3, -1, 7}
    p = 3109
    buckets3_3109 = buckets_Fp(3, p)
    b6_3109 = buckets_Fp(6, p)
    require(buckets3_3109 == [2349, 0], ("buckets3_3109", buckets3_3109))
    require(b6_3109 == [2827, 2631, 0], ("b6_3109", b6_3109))
    require((b6_3109[0] + b6_3109[1]) % p == buckets3_3109[0], ("b6_sum_buckets3_0",))
    require(b6_3109[2] == buckets3_3109[1] == 0, ("b6_top_eq_buckets3_top_0",))
    p6_3109_evals = {}
    for m in (0, 1, 2, 3, -1, 7):
        d2 = delta1_mod(6, p, m, 2)
        require(d2 % p == 0, ("delta1_6_3109_div_p", m, d2))
        pval = (d2 // p) % p
        pred = (2631 * m) % p
        require(pval == pred, ("P6_3109_linear", m, pval, pred))
        p6_3109_evals[str(m)] = {"Delta1_mod_p2": d2, "P_6_3109": pval}

    # Negative control at p = 3119: deg P_{6, 3119} == 2 (non-zero second difference)
    p_ctrl = 3119
    b6_ctrl = buckets_Fp(6, p_ctrl)
    require(b6_ctrl[2] != 0, ("ctrl_3119_top_nonzero", b6_ctrl))
    p6_ctrl = []
    for m in (0, 1, 2, 3):
        d2 = delta1_mod(6, p_ctrl, m, 2)
        require(d2 % p_ctrl == 0, ("ctrl_3119_div_p", m, d2))
        p6_ctrl.append((d2 // p_ctrl) % p_ctrl)
    second_diff_ctrl = (p6_ctrl[2] - 2 * p6_ctrl[1] + p6_ctrl[0]) % p_ctrl
    require(second_diff_ctrl == b6_ctrl[2], ("ctrl_3119_deg2_second_diff", second_diff_ctrl, b6_ctrl[2]))
    second_diff_3109 = (p6_3109_evals["2"]["P_6_3109"] - 2 * p6_3109_evals["1"]["P_6_3109"]
                        + p6_3109_evals["0"]["P_6_3109"]) % p
    require(second_diff_3109 == 0, ("p3109_deg1_second_diff_zero", second_diff_3109))

    return {
        "divisor_refinement_Q_checks": div_Q_checks,
        "divisor_refinement_Fp_checks": div_Fp_checks,
        "odd_doubling_Q_checks": odd_double_Q_checks,
        "odd_doubling_Fp_checks": odd_double_Fp_checks,
        "sharpness_split_controls": split_controls,
        "even_split_witness_4_7_to_8_7": {"B_4_7": b4_7, "B_8_7": b8_7},
        "P_6_3109": {
            "B_3_3109": buckets3_3109,
            "B_6_3109": b6_3109,
            "evals": p6_3109_evals,
            "formula": "2631*m (mod 3109), degree 1 (dropped from generic degree 2)",
            "second_diff_mod_3109": second_diff_3109,
        },
        "control_P_6_3119": {
            "B_6_3119": b6_ctrl,
            "P_values_m0_3": p6_ctrl,
            "second_diff_mod_3119": second_diff_ctrl,
            "degree": 2,
        },
    }


def cm_ap_E3(p):
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + 1) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return p + 1 - cnt


def cm_ap_E4(p):
    cnt = 1
    for x in range(p):
        rhs = (x * x * x - x) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return p + 1 - cnt


def verify_invariants():
    """Finite invariant tests:
    1. Exact formal power-series identity 2*ln(2/(1+sqrt(1-x))) = sum_{k>=1} C(2k,k)/(k*4^k) x^k.
    2. Exact mod-p binomial shadow C(2k,k)/(k*4^k) == ((-1)^k/k)*C((p-1)/2,k) (mod p)
       and check of Tauraso sum == -H_{(p-1)/2} == 2*q_p(2) (mod p).
    3. Extended residue-class-split (p mod 12) non-reduction audit for B_1(3,p) and B_1(4,p)
       against classical Fermat/harmonic/Bernoulli/Euler/CM-elliptic invariants."""
    # 1. Exact formal power series check through degree N=24:
    # Let u(x) = (1 - sqrt(1 - x)) / 2 = sum_{k>=1} C(2k-2, k-1) / (k * 4^k * 2^-1 ... )
    # Explicitly: sqrt(1 - x) = 1 - sum_{k>=1} (C(2k,k) / ((2k-1)*4^k)) x^k.
    # Let y(x) = (1 + sqrt(1 - x)) / 2 = 1 - sum_{k>=1} (C(2k,k) / (2*(2k-1)*4^k)) x^k = 1 - g(x).
    # Then 2*ln(2/(1+sqrt(1-x))) = -2*ln(1 - g(x)) = 2 * sum_{m>=1} g(x)^m / m.
    N = 24
    g = [Fraction(0)] * (N + 1)
    for k in range(1, N + 1):
        g[k] = Fraction(comb(2 * k, k), 2 * (2 * k - 1) * (4 ** k))
    # Verify (1 - 2*g)^2 == 1 - x through degree N!
    sq = [Fraction(0)] * (N + 1)
    one_m_2g = [Fraction(1) if k == 0 else -2 * g[k] for k in range(N + 1)]
    for i in range(N + 1):
        for j in range(N + 1 - i):
            sq[i + j] += one_m_2g[i] * one_m_2g[j]
    require(sq[0] == 1 and sq[1] == -1 and all(sq[k] == 0 for k in range(2, N + 1)),
            ("sqrt_1_minus_x_series", sq[:6]))
    # Compute 2 * sum_{m=1}^N g(x)^m / m truncated to degree N
    log_series = [Fraction(0)] * (N + 1)
    gpow = [Fraction(1) if k == 0 else Fraction(0) for k in range(N + 1)]
    for m in range(1, N + 1):
        nxt = [Fraction(0)] * (N + 1)
        for i in range(N + 1):
            if gpow[i] == 0:
                continue
            for j in range(1, N + 1 - i):
                nxt[i + j] += gpow[i] * g[j]
        gpow = nxt
        for k in range(1, N + 1):
            log_series[k] += Fraction(2, m) * gpow[k]
    for k in range(1, N + 1):
        target = Fraction(comb(2 * k, k), k * (4 ** k))
        require(log_series[k] == target, ("algebraic_log_series_coeff", k, log_series[k], target))

    # 2. Exact mod-p binomial shadow & 2-line Tauraso proof for 5 <= p <= 100
    shadow_checks = 0
    for p in primes_upto(100):
        half = (p - 1) // 2
        inv = inv_list_mod_p(p)
        H = harmonic_mod_p(p)
        u = inv[2]
        binom_half = 1
        sum_tot = 0
        sum_s3 = 0
        sum_s4 = 0
        for k in range(1, half + 1):
            if k > 1:
                u = u * (2 * k - 1) % p * inv[2 * k] % p
            binom_half = binom_half * ((half - k + 1) % p) % p * inv[k] % p
            lhs = u * inv[k] % p
            rhs = ((-1 if (k & 1) else 1) * binom_half * inv[k]) % p
            require(lhs == rhs, ("binom_shadow_mod_p", p, k, lhs, rhs))
            sum_tot = (sum_tot + lhs) % p
            if k <= p // 3:
                sum_s3 = (sum_s3 + lhs) % p
            if k <= p // 4:
                sum_s4 = (sum_s4 + lhs) % p
            shadow_checks += 1
        q2 = fermat_quotient(2, p)
        require(sum_tot == (-H[half]) % p, ("tauraso_eq_neg_H_half", p, sum_tot, H[half]))
        require(sum_tot == (2 * q2) % p, ("tauraso_eq_2q2", p, sum_tot, q2))
        buckets3 = buckets_Fp(3, p)
        b4 = buckets_Fp(4, p)
        require(buckets3[1] == (8 * q2 - 4 * sum_s3) % p, ("B1_3_truncated", p))
        require(b4[1] == (8 * q2 - 4 * sum_s4) % p, ("B1_4_truncated", p))

    # 3. Extended residue-class-split (p mod 12) invariant non-reduction audit, 7 <= p <= 250
    rows_by_mod12 = {1: [], 5: [], 7: [], 11: []}
    for p in primes_upto(250, lo=7):
        inv = inv_list_mod_p(p)
        H = harmonic_mod_p(p)
        buckets3 = buckets_Fp(3, p)
        b4 = buckets_Fp(4, p)
        E_tab = euler_even_mod_p(p - 3, p)
        B_tab = bernoulli_mod_p(p - 3, p)
        n3, n4 = p // 3, p // 4
        c3 = comb(2 * n3, n3) * pow(4, -n3, p) % p
        c4 = comb(2 * n4, n4) * pow(4, -n4, p) % p
        rows_by_mod12[p % 12].append({
            "p": p,
            "B1_3": buckets3[1],
            "B1_4": b4[1],
            "q2": fermat_quotient(2, p),
            "q3": fermat_quotient(3, p),
            "q5": fermat_quotient(5, p),
            "H3": H[n3],
            "H4": H[n4],
            "H6": H[p // 6],
            "E_pm3": E_tab[p - 3],
            "B_pm3": B_tab[p - 3],
            "ap3": cm_ap_E3(p) % p,
            "ap4": cm_ap_E4(p) % p,
            "c3": c3,
            "c4": c4,
        })
        require(len(buckets3) == 2 and len(b4) == 2, ("bucket_lengths", p))

    feat_names = ["q2", "q3", "q5", "H3", "H4", "H6", "E_pm3", "B_pm3", "ap3", "ap4", "c3", "c4"]
    coeffs = sorted(set(Fraction(a, d) for d in (1, 2, 3, 4, 6) for a in range(-6, 7)))
    non_reduction = {}
    for mod12, rows in rows_by_mod12.items():
        nrows = len(rows)
        # Precompute coeff residues mod p
        c_res = [[(c.numerator % r["p"]) * pow(c.denominator, -1, r["p"]) % r["p"] for c in coeffs]
                 for r in rows]
        rec = {"n_primes": nrows}
        for target in ("B1_3", "B1_4"):
            tvals = [r[target] for r in rows]
            best_cnt = -1
            best_desc = ""
            for i1 in range(len(feat_names)):
                f1 = feat_names[i1]
                v1 = [r[f1] for r in rows]
                for i2 in range(i1, len(feat_names)):
                    f2 = feat_names[i2]
                    v2 = [r[f2] for r in rows]
                    for ci1, c1 in enumerate(coeffs):
                        if c1 == 0 and i1 != i2:
                            continue
                        resid = [(tvals[ri] - c_res[ri][ci1] * v1[ri]) % rows[ri]["p"]
                                 for ri in range(nrows)]
                        if i1 == i2:
                            cnt = sum(1 for x in resid if x == 0)
                            if cnt > best_cnt:
                                best_cnt = cnt
                                best_desc = f"{c1}*{f1}"
                        else:
                            for ci2, c2 in enumerate(coeffs):
                                if c2 == 0:
                                    continue
                                cnt = 0
                                for ri in range(nrows):
                                    if (c_res[ri][ci2] * v2[ri]) % rows[ri]["p"] == resid[ri]:
                                        cnt += 1
                                if cnt > best_cnt:
                                    best_cnt = cnt
                                    best_desc = f"{c1}*{f1} + {c2}*{f2}"
            require(best_cnt < nrows, ("unexpected_classical_reduction", mod12, target, best_desc))
            rec[target] = {"best_count": best_cnt, "n_primes": nrows, "best": best_desc}
        non_reduction[f"p_mod12_eq_{mod12}"] = rec

    return {
        "algebraic_log_series_verified_degree": N,
        "binomial_shadow_and_tauraso_checks": shadow_checks,
        "residue_class_mod12_non_reduction_7_250": non_reduction,
        "feature_set": feat_names,
        "coeff_set_size": len(coeffs),
        "verdict": "FINITE_SEARCH: exact series is 2*ln(2/(1+sqrt(1-x))), whose full half-sum "
                   "collapses via (-1)^k C((p-1)/2,k)/k to -H_{(p-1)/2} == 2*q_p(2) (mod p), while "
                   "incomplete truncations at floor(p/3) and floor(p/4) resist all 1- and 2-feature "
                   "rational combinations of q_p(2,3,5), H_{p/3,p/4,p/6}, E_{p-3}, B_{p-3}, a_p(E_3,E_4), "
                   "and C(2*floor(p/s),floor(p/s))/4^floor(p/s) even when split by p mod 12.",
    }


def main():
    res_a = verify_theorem_a()
    res_cancellation = verify_q47_special_cancellation()
    res_b = verify_theorem_b()
    res_invariants = verify_invariants()

    require(FAILURES[0] == 0, ("nonzero_failures", FAILURES[0]))

    cert = {
        "title": "Morita Gamma_p Depth-2 Shadow, Q(4,7), Odd-Doubling, & Invariant Tests",
        "checks": CHECKS[0],
        "failures": FAILURES[0],
        "theorem_a_morita_depth2": res_a,
        "q47_cancellation": res_cancellation,
        "theorem_b_divisor_and_odd_doubling": res_b,
        "invariant_tests": res_invariants,
        "verdict": "CERTIFIED",
    }
    raw = json.dumps(cert, indent=2, sort_keys=True) + "\n"
    CERT_PATH.write_text(raw, encoding="utf-8")
    cert_sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()

    files = [Path(__file__).resolve(), CERT_PATH]
    files.extend(HERE / name for name in (
        ".gitignore", "README.md", "EXPOSITION.md", "lean/Morita.lean", "lean/VerifyAxioms.lean",
        "lean/lakefile.toml", "lean/lean-toolchain", "lean/lake-manifest.json",
    ) if (HERE / name).is_file())
    (HERE / "SHA256SUMS").write_text("".join(
        f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {path.relative_to(HERE).as_posix()}\n" for path in sorted(files)
    ), encoding="ascii")
    print(f"CHECKS={CHECKS[0]} FAILURES={FAILURES[0]} CERT_SHA256={cert_sha} VERDICT=CERTIFIED")


if __name__ == "__main__":
    main()
