"""OEIS A278847: exact mod p^2 and mod p^3 lifts.

Matrix (1-based): M_{n,r}(d) = per[i^(2r) + d*j^(2r)]_{1<=i,j<=n}.
Exact integer arithmetic only. Failed checks raise RuntimeError.
"""
import hashlib
import json
import math
from fractions import Fraction

PASSED = 0
TOTAL = 0


def check(cond, label):
    global PASSED, TOTAL
    TOTAL += 1
    if not cond:
        raise RuntimeError("CHECK FAILED: " + label)
    PASSED += 1


def per_ryser(mat):
    n = len(mat)
    if n == 0:
        return 1
    size = 1 << n
    row_sums = [[0] * size for _ in range(n)]
    for mask in range(1, size):
        lsb = mask & (-mask)
        bit = lsb.bit_length() - 1
        prev = mask ^ lsb
        for i in range(n):
            row_sums[i][mask] = row_sums[i][prev] + mat[i][bit]
    total = 0
    for mask in range(size):
        bits = bin(mask).count("1")
        prod = 1
        for i in range(n):
            prod *= row_sums[i][mask]
            if prod == 0:
                break
        term = prod if ((n - bits) % 2 == 0) else -prod
        total += term
    return total


def per_brute(mat):
    n = len(mat)
    if n == 0:
        return 1
    total = 0
    for perm in _permutations(n):
        prod = 1
        for i in range(n):
            prod *= mat[i][perm[i]]
        total += prod
    return total


def _permutations(n):
    # deterministic recursive permutations of range(n)
    if n == 0:
        yield []
        return
    for rest in _permutations(n - 1):
        for pos in range(n):
            yield rest[:pos] + [n - 1] + rest[pos:]


def elem_sym(vals):
    e = [1] + [0] * len(vals)
    for v in vals:
        for k in range(len(vals), 0, -1):
            e[k] += v * e[k - 1]
    return e


def coeffs_sym(a, b):
    n = len(a)
    ea = elem_sym(a)
    eb = elem_sym(b)
    return [math.factorial(k) * math.factorial(n - k) * ea[n - k] * eb[k]
            for k in range(n + 1)]


def eval_coeffs(c, d):
    total = 0
    for k in range(len(c) - 1, -1, -1):
        total = total * d + c[k]
    return total


def vp_int(x, p):
    if x == 0:
        return None
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def matrix_even_pow(n, r, d):
    return [[(i + 1) ** (2 * r) + d * (j + 1) ** (2 * r)
             for j in range(n)] for i in range(n)]


def bernoulli_numbers(N):
    # Akiyama-Tanigawa, exact Fractions
    A = [Fraction(0)] * (N + 1)
    B = []
    for m in range(N + 1):
        A[m] = Fraction(1, m + 1)
        for j in range(m, 0, -1):
            A[j - 1] = j * (A[j - 1] - A[j])
        B.append(A[0])
    return B


def bern_mod(idx, p, B):
    f = B[idx]
    return (f.numerator % p) * pow(f.denominator % p, -1, p) % p


def main():
    cert = {}

    # ---- A. OEIS A278847 identification (r=1, d=1, 1-based) ----
    oeis_expected = {1: 2, 2: 41, 3: 3176, 4: 620964,
                     5: 246796680, 6: 174252885732}
    oeis_got = {}
    for n in sorted(oeis_expected):
        val = per_ryser(matrix_even_pow(n, 1, 1))
        oeis_got[n] = val
        check(val == oeis_expected[n], "OEIS A278847 n=%d" % n)
    # Sharpness values at n=4: per[i^e + j^e], e=0 -> 384, e=1 -> 12052
    for e_exp, exp_val in [(0, 384), (1, 12052)]:
        mat = [[(i + 1) ** e_exp + (j + 1) ** e_exp for j in range(4)]
               for i in range(4)]
        val = per_ryser(mat)
        check(val == exp_val, "n=4 exponent %d value" % e_exp)
    cert["oeis_a278847_r1_d1"] = {str(k): oeis_got[k] for k in sorted(oeis_got)}

    # ---- B. Symmetric-factorisation identity vs brute/Ryser ----
    # per[a_i + d*b_j] = sum_k d^k k!(n-k)! e_{n-k}(a) e_k(b), exact identity.
    test_vecs = [
        ([2], [3]),
        ([1, 4], [5, -2]),
        ([3, -1, 7], [2, 0, -5]),
        ([1, 2, 3, 4], [4, 3, 2, 1]),
        ([5, -3, 2, 6, -1], [1, -4, 7, 0, 3]),
    ]
    sym_cases = 0
    for (a, b) in test_vecs:
        n = len(a)
        c = coeffs_sym(a, b)
        for d in (-3, -1, 0, 1, 2, 5):
            mat = [[a[i] + d * b[j] for j in range(n)] for i in range(n)]
            want = per_brute(mat) if n <= 4 else per_ryser(mat)
            got = eval_coeffs(c, d)
            check(got == want, "sym identity arbitrary n=%d d=%d" % (n, d))
            sym_cases += 1
    cert["symmetric_identity_arbitrary_cases"] = sym_cases

    # Ryser vs symmetric formula for the actual even-power matrices, n<=11,
    # plus selected n=14 (p=29) cross-checks.
    primes_main = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
    ryser_cases = 0
    for p in primes_main:
        n = (p - 1) // 2
        if n > 11:
            continue
        for r in (1, 2, 3):
            vals = [i ** (2 * r) for i in range(1, n + 1)]
            c = coeffs_sym(vals, vals)
            for d in (-2, -1, 1, 2):
                want = per_ryser(matrix_even_pow(n, r, d))
                got = eval_coeffs(c, d)
                check(got == want, "ryser-vs-sym p=%d r=%d d=%d" % (p, r, d))
                ryser_cases += 1
    for r in (1, 2):
        vals = [i ** (2 * r) for i in range(1, 15)]
        c = coeffs_sym(vals, vals)
        for d in (-1, 1, 2):
            want = per_ryser(matrix_even_pow(14, r, d))
            got = eval_coeffs(c, d)
            check(got == want, "ryser-vs-sym p=29 r=%d d=%d" % (r, d))
            ryser_cases += 1
    cert["ryser_vs_symmetric_cases"] = ryser_cases

    # ---- C. Block collapse, mod p / p^2 / p^3 laws, Wilson, Bernoulli ----
    B = bernoulli_numbers(44)
    prime_records = {}
    minus1_n_even_exceptions = []

    for p in primes_main:
        n = (p - 1) // 2
        p2 = p * p
        p3 = p2 * p
        r_set = sorted(set(list(range(1, 13)) + [n - 1, n, n + 1]))
        r_set = [r for r in r_set if r >= 1]
        rec = {"n": n, "r_records": {}}
        fact_n = math.factorial(n)
        A_exact = fact_n * fact_n
        s_sign = -1 if (n % 2 == 0) else 1  # (-1)^(n+1)

        # Wilson / Fermat / harmonic ingredients
        w_p = ((math.factorial(p - 1) + 1) // p) % p
        W2 = ((math.factorial(p - 1) + 1) // p) % (p * p)
        q_p2 = ((pow(2, p - 1) - 1) // p) % p
        H_n_modp = sum(pow(i, -1, p) for i in range(1, n + 1)) % p
        H1_modp2 = sum(pow(i, -1, p * p) for i in range(1, n + 1)) % (p * p)
        H2_modp = sum(pow(i * i, -1, p) for i in range(1, n + 1)) % p
        rec["wilson_quotient_mod_p"] = w_p
        rec["fermat_quotient_q_p_2_mod_p"] = q_p2
        rec["H_n_mod_p"] = H_n_modp

        # A = (n!)^2 mod p^2 : s*(1+p*(H_n - w_p))
        pred_A_p2 = (s_sign * (1 + p * ((H_n_modp - w_p) % p))) % p2
        check(A_exact % p2 == pred_A_p2, "wilson A mod p^2 p=%d" % p)
        check(H_n_modp == (-2 * q_p2) % p, "H_n = -2 q_p(2) mod p=%d" % p)
        pred_A_p2b = (s_sign * (1 - p * ((w_p + 2 * q_p2) % p))) % p2
        check(A_exact % p2 == pred_A_p2b, "wilson A bridged mod p^2 p=%d" % p)
        rec["A_nfact2_mod_p2_ok"] = True
        rec["A_nfact2_mod_p2"] = A_exact % p2

        # mod p^3: T = prod(1-p/i) = 1 - p H1 + p^2 (H1^2-H2)/2 in Z/p^3
        inv2_p3 = pow(2, -1, p3)
        T_expand = (1 - p * H1_modp2
                    + p2 * (((H1_modp2 * H1_modp2 - H2_modp) % p3) * inv2_p3 % p3)) % p3
        T_direct = 1
        for i in range(1, n + 1):
            T_direct = T_direct * (1 - p * pow(i, -1, p3)) % p3
        check(T_expand == T_direct, "T expansion mod p^3 p=%d" % p)
        check(H2_modp == 0, "H_n^(2) = 0 mod p p=%d" % p)
        # (-1)^n A T = -1 + p W2  =>  A = s (1-p W2) T^{-1}  (mod p^3), s=(-1)^(n+1)
        pred_A_p3 = (s_sign * (1 - p * W2) % p3) * pow(T_expand, -1, p3) % p3
        check(A_exact % p3 == pred_A_p3, "wilson A mod p^3 p=%d" % p)
        rec["A_nfact2_mod_p3_ok"] = True
        rec["A_nfact2_mod_p3"] = A_exact % p3

        d_set = sorted(set([-3, -2, -1, 0, 1, 2, 3, 5, p]))
        for r in r_set:
            g = math.gcd(2 * r, p - 1) // 2
            m = n // g
            vals = [i ** (2 * r) for i in range(1, n + 1)]
            e = elem_sym(vals)
            c = coeffs_sym(vals, vals)
            vp_e = [vp_int(x, p) for x in e]
            vp_c = [vp_int(x, p) for x in c]

            # Block collapse mod p: e_k = 0 mod p iff m does not divide k;
            # surviving e_{t m} = (-1)^{t(m+1)} C(g,t) mod p.
            for k in range(n + 1):
                if k % m == 0:
                    t = k // m
                    pred = ((-1) ** (t * (m + 1))) * math.comb(g, t) % p
                    check(e[k] % p == pred,
                          "surviving e p=%d r=%d k=%d" % (p, r, k))
                    check(vp_e[k] == 0,
                          "surviving e unit p=%d r=%d k=%d" % (p, r, k))
                else:
                    check(e[k] % p == 0,
                          "vanishing e p=%d r=%d k=%d" % (p, r, k))
                    check(vp_e[k] is not None and vp_e[k] >= 1,
                          "vanishing e vp>=1 p=%d r=%d k=%d" % (p, r, k))
            # Coefficient valuations: vp(c_k)=0 iff m|k; else vp>=2.
            for k in range(n + 1):
                if k % m == 0:
                    check(vp_c[k] == 0,
                          "surviving c unit p=%d r=%d k=%d" % (p, r, k))
                else:
                    check(vp_c[k] is not None and vp_c[k] >= 2,
                          "nonsurviving c vp>=2 p=%d r=%d k=%d" % (p, r, k))

            # Mod p closed form and mod p^2 surviving-sum law.
            for d in d_set:
                Mv = eval_coeffs(c, d)
                surv_modp = 0
                for t in range(g + 1):
                    k = t * m
                    # e_k * e_{n-k}: both surviving, C(g,t)^2, sign (-1)^(g(m+1))
                    surv_modp += (math.factorial(k) * math.factorial(n - k)
                                  * math.comb(g, t) ** 2
                                  * ((-1) ** (g * (m + 1))) * (d ** k))
                check(Mv % p == surv_modp % p,
                      "mod p law p=%d r=%d d=%d" % (p, r, d))
                surv_exact = sum(c[k] * (d ** k) for k in range(n + 1)
                                 if k % m == 0)
                check(Mv % p2 == surv_exact % p2,
                      "mod p^2 surviving law p=%d r=%d d=%d" % (p, r, d))

            rrec = {"g": g, "m": m, "vp_e": vp_e, "vp_c": vp_c}
            # d = -1 record
            M_minus1 = eval_coeffs(c, -1)
            if n % 2 == 1:
                # n odd: matrix a_i - a_j is skew, exact permanent zero.
                check(M_minus1 == 0, "M(-1) exact zero p=%d r=%d" % (p, r))
                rrec["vp_M_minus1"] = "EXACT_ZERO"
                surv_m1 = sum(c[k] * ((-1) ** k) for k in range(n + 1)
                              if k % m == 0)
                check(surv_m1 % p2 == 0,
                      "surviving sum at -1 vanishes mod p^2 p=%d r=%d" % (p, r))
            else:
                v_m1 = vp_int(M_minus1, p)
                rrec["vp_M_minus1"] = v_m1
                if v_m1 is None or v_m1 >= 1:
                    minus1_n_even_exceptions.append(
                        {"p": p, "r": r, "g": g, "m": m,
                         "vp_M_minus1": v_m1})
                    surv_modp_m1 = 0
                    for t in range(g + 1):
                        k = t * m
                        surv_modp_m1 += (math.factorial(k)
                                         * math.factorial(n - k)
                                         * math.comb(g, t) ** 2
                                         * ((-1) ** (g * (m + 1)))
                                         * ((-1) ** k))
                    check(surv_modp_m1 % p == 0,
                          "n even -1 exception explained mod p p=%d r=%d"
                          % (p, r))
            rrec["vp_M_plus1"] = vp_int(eval_coeffs(c, 1), p)
            rec["r_records"][str(r)] = rrec

            # ---- g = 1 specialisation: endpoints mod p^2, interior mod p^3 ----
            if g == 1:
                endpoint_unit = fact_n * (fact_n ** (2 * r))  # n! (n!)^(2r)
                for d in d_set:
                    Mv = eval_coeffs(c, d)
                    pred_p2 = endpoint_unit * (1 + d ** n)
                    check(Mv % p2 == pred_p2 % p2,
                          "g1 endpoint mod p^2 p=%d r=%d d=%d" % (p, r, d))
                    # (n!)^(2r) = ((n!)^2)^r, and (n!)^2 = s(1+p(Hn-w)) mod p^2
                    unit_p2 = (s_sign ** r) * ((1 + p * ((H_n_modp - w_p) % p)) ** r) % p2
                    check((fact_n ** (2 * r)) % p2 == unit_p2,
                          "g1 (n!)^(2r) wilson mod p^2 p=%d r=%d" % (p, r))
                # Interior E_k = e_k/p mod p (exact division), Newton relation.
                E_list = []
                for k in range(1, n):
                    check(e[k] % p == 0, "g1 interior e div p p=%d r=%d k=%d"
                          % (p, r, k))
                    E_list.append((e[k] // p) % p)
                for k in range(1, n):
                    Pk = sum(i ** (2 * r * k) for i in range(1, n + 1))
                    check(Pk % p == 0, "g1 power sum div p p=%d r=%d k=%d"
                          % (p, r, k))
                    pi_k = (Pk // p) % p
                    lhs = k * E_list[k - 1] % p
                    rhs = (((-1) ** (k - 1)) * pi_k) % p
                    check(lhs == rhs, "g1 Newton E_k p=%d r=%d k=%d" % (p, r, k))
                # p^3 law: endpoints exact mod p^3 plus p^2 * interior sum.
                for d in d_set:
                    Mv = eval_coeffs(c, d)
                    interior = 0
                    for k in range(1, n):
                        interior += (d ** k) * math.factorial(k) \
                            * math.factorial(n - k) \
                            * E_list[n - k - 1] * E_list[k - 1]
                    pred_p3 = (endpoint_unit * (1 + d ** n) + p2 * interior) % p3
                    check(Mv % p3 == pred_p3,
                          "g1 mod p^3 law p=%d r=%d d=%d" % (p, r, d))
                if r == 1:
                    rec["r1_E_interior"] = E_list
                    rec["r1_vp_M_minus1"] = rec["r_records"]["1"]["vp_M_minus1"]

        # ---- Bernoulli bridge for r=1 ----
        bern_ok = True
        vals1 = [i * i for i in range(1, n + 1)]
        e1 = elem_sym(vals1)
        for t in range(1, n):
            S_full = sum(i ** (2 * t) for i in range(1, p))
            # S_full = p * B_{2t} (mod p^2)
            check(S_full % p == 0, "bern sum div p p=%d t=%d" % (p, t))
            check(S_full % p2 == (p * bern_mod(2 * t, p, B)) % p2,
                  "bern S=pB mod p^2 p=%d t=%d" % (p, t))
            Pt = sum(i ** (2 * t) for i in range(1, n + 1))
            check(Pt % p == 0, "half power sum div p p=%d t=%d" % (p, t))
            pi_t = (Pt // p) % p
            O_t = sum(pow(i, 2 * t - 1, p) for i in range(1, n + 1)) % p
            pred_pi = (bern_mod(2 * t, p, B) * pow(2, -1, p)
                       + t * O_t) % p
            check(pi_t == pred_pi,
                  "bern pi = B/2 + t*O p=%d t=%d" % (p, t))
            E_t = (e1[t] // p) % p
            check(E_t == (((-1) ** (t - 1)) * pi_t * pow(t, -1, p)) % p,
                  "bern Newton E p=%d t=%d" % (p, t))
        rec["bernoulli_bridge_ok"] = bern_ok
        prime_records[p] = rec

    cert["primes"] = {str(p): prime_records[p] for p in primes_main}
    cert["minus1_n_even_exceptions"] = minus1_n_even_exceptions
    cert["definition"] = ("M_{n,r}(d)=per[i^(2r)+d*j^(2r)]_{1<=i,j<=n}, "
                          "p=2n+1 prime; A278847 is r=1,d=1")
    cert["symmetric_identity"] = ("per[a_i+d b_j] = sum_k d^k k!(n-k)! "
                                  "e_{n-k}(a) e_k(b), exact over Z")
    cert["block_law"] = ("g=gcd(2r,p-1)/2, m=n/g: e_k(i^(2r))=0 mod p iff "
                         "m does not divide k; e_{tm}=(-1)^(t(m+1))C(g,t) mod p; "
                         "surviving c_{tm}=(tm)!(n-tm)!C(g,t)^2(-1)^(g(m+1)) mod p")
    cert["mod_p2_law"] = ("for k not divisible by m, v_p(c_k)>=2; "
                          "M(d) = sum_{m|k} c_k d^k (mod p^2); "
                          "g=1: M(d) = n!(n!)^(2r)(1+d^n) (mod p^2)")
    cert["mod_p3_law"] = ("g=1: M(d) = n!(n!)^(2r)(1+d^n) "
                          "+ p^2 sum_{k=1}^{n-1} d^k k!(n-k)! E_{n-k}E_k "
                          "(mod p^3), E_k=(e_k/p) mod p")
    cert["minus1_law"] = ("n odd (p=3 mod 4): M_{n,r}(-1)=0 exactly, all r,d "
                          "weight -1 (skew matrix a_i-a_j); n even: surviving "
                          "sum mod p^2, exceptions recorded")
    cert["wilson_bridge"] = ("(n!)^2 = (-1)^(n+1)(1+p(H_n-w_p)) mod p^2, "
                             "H_n=-2 q_p(2) mod p; mod p^3 via "
                             "T=1-pH1+p^2(H1^2-H2)/2, A=s(1-pW2)T^-1")
    cert["bernoulli_bridge"] = ("sum_{i<p} i^(2t)=p B_{2t} mod p^2; "
                                "pi_t=(sum_{i<=n} i^(2t))/p mod p satisfies "
                                "pi_t=B_{2t}/2+t*sum_{i<=n} i^(2t-1) mod p; "
                                "E_k=(-1)^(k-1) pi_k/k mod p (r=1)")

    cert["checks_passed"] = PASSED
    cert["checks_total"] = TOTAL

    cert_path = "A278847_P2_LIFT_CERT.json"
    with open(cert_path, "w") as fh:
        json.dump(cert, fh, indent=1, sort_keys=True)
        fh.write("\n")
    with open(cert_path, "rb") as fh:
        sha = hashlib.sha256(fh.read()).hexdigest()
    print("CHECKS_PASSED=%d/%d" % (PASSED, TOTAL))
    print("CERT_SHA256=%s" % sha)


if __name__ == "__main__":
    main()
