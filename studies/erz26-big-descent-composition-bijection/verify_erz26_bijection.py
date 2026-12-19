"""Independent integer checks for the big-descent coefficients. JSON on stdout."""

import hashlib
import itertools
import json
from math import comb

N_DP = 250
N_BRUTE = 9
N_WORD = 13


def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def get(p, i):
    return p[i] if 0 <= i < len(p) else 0


def padd(a, b):
    return trim([get(a, i) + get(b, i) for i in range(max(len(a), len(b)))])


def psub(a, b):
    return trim([get(a, i) - get(b, i) for i in range(max(len(a), len(b)))])


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] += x * y
    return trim(r)


def pscale(a, s):
    return trim([x * s for x in a])


def mul_t(a):
    return [0] + list(a)


def nonneg(a):
    return all(x >= 0 for x in a)


def lc_margins(c):
    return [c[k] * c[k] - c[k - 1] * c[k + 1] for k in range(1, len(c) - 1)]


def is_lc(c):
    return nonneg(c) and all(m >= 0 for m in lc_margins(c))


# LR: P <=_LR Q  iff  p_k q_{k+1} >= p_{k+1} q_k for all k (zero-padded).
def lr_leq(p, q):
    top = max(len(p), len(q)) + 1
    for k in range(top):
        if get(p, k) * get(q, k + 1) < get(p, k + 1) * get(q, k):
            return False
    return True


def has_patterns(p):
    n = len(p)
    for i in range(n):
        for j in range(i + 1, n):
            if p[i] < p[j]:
                for k in range(j + 1, n):
                    if p[i] < p[j] < p[k] or p[i] < p[k] < p[j]:
                        return True
    return False


def fast_avoids(p):
    # avoids {123,132} iff every entry has <=1 larger entry to its right
    n = len(p)
    for i in range(n):
        cnt = 0
        pi = p[i]
        for j in range(i + 1, n):
            if p[j] > pi:
                cnt += 1
                if cnt >= 2:
                    return False
    return True


def bdes(p):
    return sum(1 for a, b in zip(p, p[1:]) if a > b + 1)


def brute():
    eq_ok = True
    for n in range(1, 8):
        for p in itertools.permutations(range(1, n + 1)):
            if fast_avoids(p) == has_patterns(p):
                eq_ok = False
    B = {0: [1]}
    E = {0: [0]}
    decomp_ok = True
    first_entry_ok = True
    for n in range(1, N_BRUTE + 1):
        cb = {}
        ce = {}
        for p in itertools.permutations(range(1, n + 1)):
            if not fast_avoids(p):
                continue
            pos = p.index(n)
            left, right = p[:pos], p[pos + 1:]
            m = len(right)
            if list(left) != list(range(n - 1, m, -1)) or sorted(right) != list(range(1, m + 1)):
                decomp_ok = False
            d = bdes(p)
            cb[d] = cb.get(d, 0) + 1
            if p[0] == n:
                ce[d] = ce.get(d, 0) + 1
        B[n] = trim([cb.get(k, 0) for k in range(max(cb) + 1)])
        E[n] = trim([ce.get(k, 0) for k in range(max(ce) + 1)]) if ce else [0]
        if any(x < 0 for x in psub(B[n], E[n])):
            first_entry_ok = False
    return B, E, decomp_ok, first_entry_ok, eq_ok


def compositions(n):
    if n == 0:
        yield ()
        return
    for k in range(1, n + 1):
        for tail in compositions(n - k):
            yield (k,) + tail


def comp_to_perm(comp):
    if not comp:
        return []
    n = sum(comp)
    k1 = comp[0]
    block = list(range(n - 1, n - k1, -1)) + [n]
    return block + comp_to_perm(comp[1:])


def comp_to_word(comp):
    if not comp:
        return ""
    parts = []
    for i, k in enumerate(comp):
        parts.append("0" * (k - 1) + ("1" if i < len(comp) - 1 else ""))
    return "".join(parts)


def word_bdes_run(w):
    aug = "1" + w + "1"
    total = 0
    run = 0
    for ch in aug + "0":
        if ch == "1":
            run += 1
        else:
            total += min(run, 2)
            run = 0
    return total - 2


def word_bdes_neighbor(w):
    aug = "1" + w + "1"
    return sum(1 for j in range(1, len(aug) - 1)
               if aug[j] == "1" and (aug[j - 1] == "0" or aug[j + 1] == "0"))


def word_state_weight(w):
    # process padded leading 1 then w; leading run closed with min(L,2)-1,
    # interior runs with min(L,2); trailing run left open (state A/C/F/P).
    seen0 = False
    run = 1
    e = 0
    for ch in w:
        if ch == "1":
            run += 1
        else:
            e += min(run, 2) - (0 if seen0 else 1)
            seen0 = True
            run = 0
    if not seen0:
        return ("P", 0)
    if run == 0:
        return ("A", e)
    if run == 1:
        return ("C", e)
    return ("F", e)


def verify_bijection(Bdp, Edp, Adp, Cdp, Fdp):
    perm_ok = formula_ok = agg_ok = e_ok = wc_ok = True
    neighbor_ok = state_ok = True
    for n in range(1, N_WORD + 1):
        cb = {}
        ce = {}
        ca = {}
        cc = {}
        cf = {}
        seen_words = set()
        seen_perms = set()
        for comp in compositions(n):
            p = comp_to_perm(comp)
            if sorted(p) != list(range(1, n + 1)):
                perm_ok = False
            if has_patterns(p):
                perm_ok = False
            d = bdes(p)
            w = comp_to_word(comp)
            if len(w) != n - 1:
                wc_ok = False
            seen_words.add(w)
            seen_perms.add(tuple(p))
            if word_bdes_run(w) != d:
                formula_ok = False
            if word_bdes_neighbor(w) != d:
                neighbor_ok = False
            st, e = word_state_weight(w)
            if st == "P":
                if e != 0 or w != "1" * (n - 1):
                    state_ok = False
            else:
                tgt = {"A": ca, "C": cc, "F": cf}[st]
                tgt[e] = tgt.get(e, 0) + 1
                close = 0 if st == "A" else 1
                if e + close != d:
                    state_ok = False
            cb[d] = cb.get(d, 0) + 1
            if comp[0] == 1:
                ce[d] = ce.get(d, 0) + 1
        if len(seen_words) != len(seen_perms) or len(seen_words) != 2 ** (n - 1):
            wc_ok = False
        bn = trim([cb.get(k, 0) for k in range(max(cb) + 1)])
        en = trim([ce.get(k, 0) for k in range(max(ce) + 1)]) if ce else [0]
        if bn != Bdp[n]:
            agg_ok = False
        if en != Edp[n]:
            e_ok = False
        if n >= 2:
            for dct, ref in ((ca, Adp[n]), (cc, Cdp[n]), (cf, Fdp[n])):
                poly = trim([dct.get(k, 0) for k in range(max(dct) + 1)]) if dct else [0]
                if poly != ref:
                    state_ok = False
    return perm_ok, formula_ok, agg_ok, e_ok, wc_ok, neighbor_ok, state_ok


def run_dp():
    B = {0: [1], 1: [1], 2: [2]}
    E = {0: [0], 1: [1], 2: [1]}
    D = {1: [0], 2: [1]}
    e, d, c = [1], [1], [1]
    for n in range(2, N_DP + 1):
        en = padd(e, mul_t(d))
        dn = padd(d, mul_t(c))
        bn = padd(e, d)
        B[n] = bn
        E[n] = e
        D[n] = d
        e, d, c = en, dn, bn
    return B, E, D


def run_automaton():
    A = {2: [1]}
    C = {2: [0]}
    F = {2: [0]}
    a, c, f = [1], [0], [0]
    for n in range(2, N_DP + 1):
        A[n], C[n], F[n] = a, c, f
        an = padd(padd(a, mul_t(c)), padd(mul_t(mul_t(f)), [0, 1]))
        cn = a
        fn = padd(c, f)
        a, c, f = an, cn, fn
    return A, C, F


def recurrence_gf_ok(B):
    ok = True
    for n in range(4, N_DP + 1):
        rhs = padd(padd(pscale(B[n - 1], 2), pmul([-1, 1], B[n - 2])),
                   pmul([0, -1, 1], B[n - 3]))
        if trim(rhs) != B[n]:
            ok = False
    q = [[1], [-2], [1, -1], [0, 1, -1]]
    p = [[1], [-1], [1, -1], [-1, 2, -1]]
    for n in range(0, N_DP + 1):
        acc = [0]
        for j in range(0, min(3, n) + 1):
            acc = padd(acc, pmul(q[j], B[n - j]))
        want = p[n] if n <= 3 else [0]
        if trim(acc) != trim(want):
            ok = False
    return ok


def closed_forms(B, E, D):
    # Pascal rows with a zero tail. The bounds omit only vanishing terms.
    table = [[comb(a, b) for b in range(N_DP + 3)] for a in range(N_DP + 3)]
    kernel = [[1], [2], [3, 1]]
    for n in range(3, N_DP + 1):
        kernel.append(padd(pscale(kernel[-1], 2),
                           padd(pmul([-1, 1], kernel[-2]), pmul([0, -1, 1], kernel[-3]))))
    for n in range(2, N_DP + 1):
        for k in range(n + 1):
            b = e = d = c = 0
            for m in range(k // 2, min(k + 1, n - k) + 1):
                j = k - m
                if m < n:
                    b += table[m+1][j+1] * table[n-1-m][k]
                if j >= 0:
                    if m < n:
                        e += table[m][j] * table[n-1-m][k]
                    if m+2 <= n:
                        d += table[m+1][j] * table[n-2-m][k]
                    c += table[m][j] * table[n+1-m][k+1]
            if (b, e, d, c) != (get(B[n], k), get(E[n], k), get(D[n], k), get(kernel[n], k)):
                return False
    return kernel[8][:3] == [9, 28, 91] and not is_lc(kernel[8])


def cross(p, q, k):
    return get(p, k)*get(q, k) - get(p, k-1)*get(q, k+1)


def margins(B, E, D, A, C, F):
    least = min((v, n, k) for n in range(1, N_DP + 1)
                for k, v in enumerate(lc_margins(B[n]), 1))
    if least != (23, 4, 1):
        return False
    for n in range(2, N_DP + 1):
        e, d = E[n], D[n]
        if not all(is_lc(p[n]) for p in (B, E, D, A, C, F)):
            return False
        if not (lr_leq(e, mul_t(d)) and lr_leq(d, mul_t(e)) and lr_leq(B[n-1], B[n])):
            return False
        for k in range(len(B[n])):
            if cross(B[n], B[n], k) != cross(e, e, k) + cross(d, d, k) + cross(e, d, k) + cross(d, e, k):
                return False
    return True


def barriers(B, E, D):
    def term(n, k, i):
        if i < 0 or i > k+1 or i >= n:
            return 0
        return comb(i+1, k+1-i)*comb(n-1-i, k)

    def products(p, q, k):
        return get(p, k)*get(q, k+1), get(p, k+1)*get(q, k)

    def shifted(n, k, i, j, s):
        return term(n, k, i)*term(n, k, j), term(n, k-1, i+s)*term(n, k+1, j-s)

    def fixed(k, l):
        return sum(term(4, k, i)*term(4, l, 1-i) for i in range(2))

    p = B[11]
    degree = len(p)-1
    deficit = p[1]**2 * comb(degree, 2) - p[0]*p[2]*degree**2
    return all((
        products(D[4], E[4], 0) == (2, 3),
        products(E[4], D[4], 1) == (0, 3),
        products(B[10], D[11], 1) == (1771, 1802),
        deficit == -12,
        psub(pmul(B[1], B[1]), pmul(B[0], B[2])) == [-1],
        psub(pmul(B[2], B[2]), pmul(B[1], B[3])) == [2, -2],
        term(4, 1, 0)*term(4, 1, 1) < term(4, 0, 0)*term(4, 2, 1),
        term(4, 1, 1)*term(4, 2, 2) < term(4, 1, 2)*term(4, 2, 1),
        term(3, 0, 1)*term(3, 1, 0) < term(3, 0, 0)*term(3, 1, 1),
        2*term(8, 2, 1)*term(8, 2, 3) == 180 < 192 ==
        term(8, 1, 1)*term(8, 3, 3) + term(8, 1, 3)*term(8, 3, 1),
        shifted(7, 2, 1, 3, 0) == (30, 40),
        shifted(6, 2, 1, 3, 1) == (6, 9),
        shifted(10, 4, 2, 5, 2) == (35, 240),
        (fixed(1, 1), fixed(0, 2)) == (0, 1),
    ))


N_FORM = 120          # closed-form parity vs recurrence
N_LC = 250            # LC via recurrence
N_ROUTE = 60          # exhaustive Route A / C tests (b,c)
N_ROUTE_ED = 30       # Route C tests (e,d)
N_LEMMA = 120         # algebraic lemma grid


def C(a, b):
    # coefficient-extraction convention: 0 unless 0<=b<=a (matches [x^m](1-x)^-p support)
    if b < 0 or a < 0 or b > a:
        return 0
    return comb(a, b)


def run_kernel(N):
    # c_n = [x^n] 1/D : c_0=1, c_n = 2c_{n-1}+(t-1)c_{n-2}+t(t-1)c_{n-3}
    c = {0: [1]}
    for n in range(1, N + 1):
        acc = pscale(c[n - 1], 2)
        if n >= 2:
            acc = padd(acc, pmul([-1, 1], c[n - 2]))
        if n >= 3:
            acc = padd(acc, pmul([0, -1, 1], c[n - 3]))
        c[n] = acc
    return c


# ---------------- GF numerators by exact series division ---------------------
# D = 1 - 2x - (t-1)x^2 - t(t-1)x^3 ; D_j = low-to-high t-coeffs of [x^j]D.
# Signs: [x^2]D = 1-t, [x^3]D = t-t^2 (NOT t-1 / t^2-t).
D_COEFF = [[1], [-2], [1, -1], [0, 1, -1]]


def numerator(series, N, deg_bound):
    # N_n = sum_j D_j * series_{n-j}; must vanish for n > deg_bound
    num = {}
    tail_zero = True
    for n in range(0, N + 1):
        acc = [0]
        for j in range(0, 4):
            if n - j >= 0 and n - j in series:
                acc = padd(acc, pmul(D_COEFF[j], series[n - j]))
        if n <= deg_bound:
            num[n] = trim(acc)
        elif trim(acc) != [0]:
            tail_zero = False
    return num, tail_zero


def num_to_list(num, deg):
    return [num.get(n, [0]) for n in range(deg + 1)]


def num_mul_1mx(num, deg):
    # numerator of (1-x)*G over D, given numerator of G over D (degree deg)
    return {n: psub(num.get(n, [0]), num.get(n - 1, [0])) for n in range(deg + 2)}


# ---------------- single-sum closed forms ------------------------------------
def c_form(n, k):
    return sum(C(k - j, j) * C(n - k + j + 1, k + 1) for j in range(0, k + 1))


def b_form(n, k):
    return sum(C(m + 1, k + 1 - m) * C(n - 1 - m, k) for m in range(0, k + 2))


def e_form(n, k):
    return sum(C(k - j, j) * C(n - k + j - 1, k) for j in range(0, k + 1))


def d_form(n, k):
    return sum(C(m + 1, k - m) * C(n - 2 - m, k) for m in range(0, k + 2))


def c_form_m(n, k):
    # reparameterization m = k - j
    return sum(C(m, k - m) * C(n + 1 - m, k + 1) for m in range(0, k + 1))


def c_form_s(n, k):
    # reparameterization s = 2k - j  (j = 2k - s)
    return sum(C(s - k, 2 * k - s) * C(n + k - s + 1, k + 1) for s in range(k, 2 * k + 1))


def b_summand_list(n, k):
    return [C(m + 1, k + 1 - m) * C(n - 1 - m, k) for m in range(0, k + 2)]


def c_summand_list(n, k):
    return [C(k - j, j) * C(n - k + j + 1, k + 1) for j in range(0, k + 1)]


def e_summand_list(n, k):
    return [C(k - j, j) * C(n - k + j - 1, k) for j in range(0, k + 1)]


def d_summand_list(n, k):
    return [C(m + 1, k - m) * C(n - 2 - m, k) for m in range(0, k + 2)]


# ---------------- tiny bivariate polynomial (dict (i,j)->int) for L2 ---------
def bp_mul(a, b):
    r = {}
    for (i1, j1), c1 in a.items():
        for (i2, j2), c2 in b.items():
            key = (i1 + i2, j1 + j2)
            r[key] = r.get(key, 0) + c1 * c2
    return {k: v for k, v in r.items() if v}


def bp_add(a, b, s=1):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + s * v
    return {k: v for k, v in r.items() if v}


def bp_lin(i, j, c):
    return {(1, 0): i, (0, 1): j, (0, 0): c} if (i or j or c) else {}


def slice_tests(tables, kmax_by_n, seq):
    # [y^S](Phi_k^2 - Phi_{k-1}Phi_{k+1}) >= 0 for all S; also verify total == margin
    first_fail = None
    total_ok = True
    for n, kmax in kmax_by_n:
        tb = tables[n]
        for k in range(1, kmax + 1):
            Fk = tb[k]
            Fkm = tb.get(k - 1, [])
            Fkp = tb.get(k + 1, [])
            P = pmul(Fk, Fk)
            Q = pmul(Fkm, Fkp)
            top = max(len(P), len(Q))
            diff_sum = 0
            for s in range(top):
                dv = get(P, s) - get(Q, s)
                diff_sum += dv
                if dv < 0 and first_fail is None:
                    first_fail = (n, k, s, get(P, s), get(Q, s))
            sk = sum(Fk)
            margin = sk * sk - sum(Fkm) * sum(Fkp)
            if diff_sum != margin:
                total_ok = False
            # cross-check against actual sequence margin
            if n in seq and k < len(seq[n]) - 1:
                real = seq[n][k] ** 2 - get(seq[n], k - 1) * get(seq[n], k + 1)
                if margin != real:
                    total_ok = False
    return first_fail, total_ok



def binomial_checks(B, E, D, A, Cc, F):
    results = {}

    def check(condition, name):
        results[name] = condition

    B = {n: row for n, row in B.items() if n}
    kern = run_kernel(N_LC)
    check(all(padd(E[n], D[n]) == B[n] for n in range(1, N_LC + 1)), "B=E+D all n")
    check(all(A[n] == D[n] for n in range(2, N_LC + 1)), "A_n = D_n all n>=2")
    check(all(Cc[n] == A[n - 1] for n in range(3, N_LC + 1)), "C_n = A_{n-1}")
    check(all(padd(padd(A[n], mul_t(Cc[n])), padd(mul_t(F[n]), [1])) == B[n]
              for n in range(2, N_LC + 1)), "B=A+tC+tF+1")
    check(all(kern[n] == padd(padd(pscale(kern[n - 1], 2),
                                  pmul([-1, 1], kern[n - 2]) if n >= 2 else [0]),
                             pmul([0, -1, 1], kern[n - 3]) if n >= 3 else [0])
              for n in range(1, 40)), "kernel recurrence sanity")

    # numerators: G_P = N_P / D  (F uses (1-x)D)
    numB, okB = numerator(B, N_FORM, 3)
    numE, okE = numerator(E, N_FORM, 2)
    numD, okD = numerator(D, N_FORM, 3)
    numA, okA = numerator(A, N_FORM, 3)
    numC, okC = numerator(Cc, N_FORM, 4)
    # F over (1-x)D: multiply series by (1-x) first then divide by D
    Fshift = {n: psub(F[n], F[n - 1] if n - 1 in F else [0]) for n in F}
    numF, okF = numerator(Fshift, N_FORM, 5)
    check(okB and okE and okD and okA and okC and okF, "all numerator tails vanish")
    # Inhomogeneous automaton A'=A+tC+t^2F+t has forcing +t, so a priori A,C,F live
    # over (1-x)D. For A,C the (1-x) cancels (G_A*D=x^2(1-x)+tx^3, A_n=D_n); verify
    # the (1-x)D representation explicitly as a cross-check, and N_F = x^2*N_A.
    Ashift = {n: psub(A[n], A[n - 1] if n - 1 in A else [0]) for n in A}
    Cshift = {n: psub(Cc[n], Cc[n - 1] if n - 1 in Cc else [0]) for n in Cc}
    numAsh, okAsh = numerator(Ashift, N_FORM, 4)
    numCsh, okCsh = numerator(Cshift, N_FORM, 5)
    check(okAsh and okCsh, "A,C over (1-x)D: numerator tails vanish")
    check(numAsh == num_mul_1mx(numA, 3), "(1-x)D numerator of A == (1-x)*N_A")
    check(numCsh == num_mul_1mx(numC, 4), "(1-x)D numerator of C == (1-x)*N_C")
    check(num_to_list(numF, 5) == [[0], [0]] + num_to_list(numA, 3),
          "N_F over (1-x)D == x^2*N_A")
    # closed-form numerator cross-checks
    check(num_to_list(numB, 3) == [[0], [1], [0], [-1, 1]], "N_B = x+(t-1)x^3")
    check(num_to_list(numE, 2) == [[0], [1], [-1]], "N_E = x(1-x)")
    check(num_to_list(numD, 3) == [[0], [0], [1], [-1, 1]], "N_D = x^2+(t-1)x^3")
    check(num_to_list(numA, 3) == [[0], [0], [1], [-1, 1]], "N_A = x^2(1-x+tx)")
    check(num_to_list(numC, 4) == [[0], [0], [0], [1], [-1, 1]], "N_C = x^3(1-x+tx)")
    check(num_to_list(numF, 5) == [[0], [0], [0], [0], [1], [-1, 1]],
          "N_F over (1-x)D = x^4(1-x+tx)")
    # D = (1-x)^2 - t x^2(1-x) - t^2 x^3 as bivariate identity (coeff-wise in x)
    D_alt = [[1], [-2], [1, -1], [0, 1, -1]]
    check(D_alt == D_COEFF, "D=(1-x)^2 - t x^2(1-x) - t^2 x^3")

    kern_ok = b_ok = e_ok = d_ok = reparam_ok = ed_ok = True
    for n in range(0, N_FORM + 1):
        deg = len(kern[n]) - 1
        for k in range(0, deg + 1):
            if c_form(n, k) != get(kern[n], k):
                kern_ok = False
            if c_form_m(n, k) != get(kern[n], k) or c_form_s(n, k) != get(kern[n], k):
                reparam_ok = False
    for n in range(1, N_FORM + 1):
        for k in range(0, len(B[n])):
            if b_form(n, k) != B[n][k]:
                b_ok = False
            if e_form(n, k) != get(E[n], k):
                e_ok = False
            if d_form(n, k) != get(D[n], k):
                d_ok = False
            if b_form(n, k) != e_form(n, k) + d_form(n, k):
                ed_ok = False
    check(kern_ok, "c_{n,k}=sum_j C(k-j,j)C(n-k+j+1,k+1) == [x^n t^k]1/D (n<=%d)" % N_FORM)
    check(reparam_ok, "reparameterizations m=k-j and s=2k-j agree (n<=%d)" % N_FORM)
    check(b_ok, "b_{n,k}=sum_m C(m+1,k+1-m)C(n-1-m,k) == recurrence (n<=%d)" % N_FORM)
    check(e_ok, "e_{n,k}=sum_j C(k-j,j)C(n-k+j-1,k) == E_n (n<=%d)" % N_FORM)
    check(d_ok, "d_{n,k}=sum_m C(m+1,k-m)C(n-2-m,k) == D_n (n<=%d)" % N_FORM)
    check(ed_ok, "b = e + d coefficientwise (n<=%d)" % N_FORM)
    # tables and kmax
    tab_b, tab_c, tab_e, tab_d = {}, {}, {}, {}
    km_b, km_c, km_e, km_d = [], [], [], []
    for n in range(1, N_ROUTE + 1):
        degb = len(B[n]) - 1
        tab_b[n] = {k: b_summand_list(n, k) for k in range(0, degb + 2)}
        km_b.append((n, degb))
        degc = len(kern[n]) - 1
        tab_c[n] = {k: c_summand_list(n, k) for k in range(0, degc + 2)}
        km_c.append((n, degc))
        if n <= N_ROUTE_ED:
            tab_e[n] = {k: e_summand_list(n, k) for k in range(0, degb + 2)}
            km_e.append((n, degb))
            tab_d[n] = {k: d_summand_list(n, k) for k in range(0, degb + 2)}
            km_d.append((n, degb))
    sl_b, sl_b_tot = slice_tests(tab_b, km_b, B)
    sl_c, sl_c_tot = slice_tests(tab_c, km_c, kern)
    sl_e, sl_e_tot = slice_tests(tab_e, km_e, E)
    sl_d, sl_d_tot = slice_tests(tab_d, km_d, D)
    check(sl_b_tot and sl_c_tot and sl_e_tot and sl_d_tot,
          "slice totals == exact LC margins (shift/reindex invariance identity)")

    # L1: C(a,b)^2 * b(a-b) == C(a,b-1)C(a,b+1)*(b+1)(a-b+1), and (b+1)(a-b+1)-b(a-b)=a+1>0
    l1_id = True
    l1_ge = True
    for a in range(1, N_LEMMA + 1):
        for b in range(1, a):
            lhs = C(a, b) ** 2 * b * (a - b)
            rhs = C(a, b - 1) * C(a, b + 1) * (b + 1) * (a - b + 1)
            if lhs != rhs:
                l1_id = False
            if (b + 1) * (a - b + 1) - b * (a - b) != a + 1:
                l1_ge = False
    check(l1_id, "L1 binomial-row LC ratio identity (exact, all a,b<=%d)" % N_LEMMA)
    check(l1_ge, "L1 ratio >=1 since (b+1)(a-b+1)-b(a-b)=a+1>0")
    # L2: f(m)=C(m+1,k+1-m) LC in m. Cleared inequality on interior 2m>k, m<=k+1:
    #   (m+1)(k+2-m)(2m+1-k)(2m+2-k) >= (m+2)(k+1-m)(2m-1-k)(2m-k)
    # substitute p=2m-k>=1, q=k+1-m>=0:
    #   LHS-RHS = (p+q)(q+1)(p+1)(p+2) - p q (p-1)(p+q+1) >= 0
    # because (p+q)(q+1)-q(p+q+1)=p>=0 and (p+1)(p+2)-p(p-1)=4p+2>0.
    l2_grid = True
    for k in range(0, N_LEMMA + 1):
        for m in range((k + 1) // 2, k + 2):
            f0 = C(m + 1, k + 1 - m)
            fm = C(m, k + 2 - m)
            fp = C(m + 2, k - m)
            if f0 * f0 < fm * fp:
                l2_grid = False
            if 2 * m > k and m <= k + 1:
                lhs = (m + 1) * (k + 2 - m) * (2 * m + 1 - k) * (2 * m + 2 - k)
                rhs = (m + 2) * (k + 1 - m) * (2 * m - 1 - k) * (2 * m - k)
                if lhs < rhs:
                    l2_grid = False
    check(l2_grid, "L2 Fibonacci-diagonal LC grid (all k,m<=%d)" % N_LEMMA)
    # symbolic verification of the (p,q) factorization identity in (m,k)
    m_ = bp_lin(1, 0, 0)
    k_ = bp_lin(0, 1, 0)
    one = {(0, 0): 1}

    def lin(im, ik, c):
        return bp_add(bp_add(bp_mul(m_, {(0, 0): im}), bp_mul(k_, {(0, 0): ik})),
                      {(0, 0): c})

    LHS = bp_mul(bp_mul(lin(1, 0, 1), lin(-1, 1, 2)),
                 bp_mul(lin(2, -1, 1), lin(2, -1, 2)))
    RHS = bp_mul(bp_mul(lin(1, 0, 2), lin(-1, 1, 1)),
                 bp_mul(lin(2, -1, -1), lin(2, -1, 0)))
    DIFF = bp_add(LHS, RHS, -1)
    p = lin(2, -1, 0)          # p = 2m-k
    q = lin(-1, 1, 1)          # q = k+1-m
    pq_form = bp_add(
        bp_mul(bp_mul(bp_add(p, q), bp_add(q, one)),
               bp_mul(bp_add(p, one), bp_add(p, {(0, 0): 2}))),
        bp_mul(bp_mul(bp_mul(p, q), bp_add(p, {(0, 0): -1})),
               bp_add(bp_add(p, q), one)), -1)
    check(DIFF == pq_form, "L2 cleared difference == (p,q) factorization (symbolic poly identity)")
    # nonneg pieces: A-C=p, B-D=4p+2
    A = bp_mul(bp_add(p, q), bp_add(q, one))
    Cc2 = bp_mul(q, bp_add(bp_add(p, q), one))
    Bp = bp_mul(bp_add(p, one), bp_add(p, {(0, 0): 2}))
    Dp = bp_mul(p, bp_add(p, {(0, 0): -1}))
    check(bp_add(A, Cc2, -1) == p, "(p+q)(q+1)-q(p+q+1)=p")
    check(bp_add(Bp, Dp, -1) == bp_add(bp_mul(p, {(0, 0): 4}), {(0, 0): 2}),
          "(p+1)(p+2)-p(p-1)=4p+2")
    b200 = hashlib.sha256(",".join(str(x) for x in B[200]).encode()).hexdigest()
    cert_b200 = "7f371305c516ac2697d470926f9ca1f9079235611c3ea813c45511200972bf2b"
    check(b200 == cert_b200, "B200 sha256 matches prior cert")
    check(all(is_lc(row) for row in B.values()), "B_n log-concave all n<=%d" % N_LC)
    return results, all(is_lc(row) for row in kern.values())


def main():
    B, E, D = run_dp()
    A, C, F = run_automaton()
    brute_b, brute_e, blocks, first, avoidance = brute()
    valid, runs, totals, initial, unique, local, states = verify_bijection(B, E, A, C, F)
    sizes = range(2, N_DP + 1)
    small = range(1, N_BRUTE + 1)
    digest = hashlib.sha256(",".join(map(str, B[200])).encode()).hexdigest()
    checks = {
        "avoidance": avoidance,
        "brute_B": all(B[n] == brute_b[n] for n in small),
        "brute_E": all(E[n] == brute_e[n] for n in small),
        "maximum_block": blocks,
        "first_entry": first,
        "split_and_sums": all(psub(B[n], E[n]) == D[n] for n in sizes) and closed_forms(B, E, D),
        "permutations": valid,
        "runs": runs,
        "neighbours": local,
        "word_totals": totals,
        "initial_part": initial,
        "bijection": unique,
        "state_weights": states,
        "readout": all(B[n] == padd(padd(A[n], [1]), mul_t(padd(C[n], F[n]))) for n in sizes),
        "recurrence_and_series": recurrence_gf_ok(B),
        "count": all(sum(B[n]) == 2**(n-1) for n in sizes),
        "degree": all(len(B[n])-1 == 2*(n-1)//3 for n in sizes),
        "row_200": digest == "7f371305c516ac2697d470926f9ca1f9079235611c3ea813c45511200972bf2b",
        "reduction_and_controls": margins(B, E, D, A, C, F) and barriers(B, E, D),
    }
    extra, lc_c = binomial_checks(B, E, D, A, C, F)
    failed = [name for name, ok in checks.items() if not ok]
    failed.extend(name for name, ok in extra.items() if not ok)
    print(json.dumps({"binomial_checks": extra, "LC_c": lc_c, "checks": checks, "failures": failed, "row_200_sha256": digest,
                      "limits": {"patterns": 7, "permutations": N_BRUTE,
                                 "words": N_WORD, "coefficients": N_DP}},
                     indent=2, sort_keys=True))
    if failed or len(checks) != 19 or len(extra) != 32 or lc_c:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
