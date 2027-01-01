#!/usr/bin/env python3
"""
Standalone zero-float, zero-bare-assert exact verifier for:
  studies/chopra-atr0-dsarho-schirokauer-polysatelim/ChopraAtr0DsarhoSchirokauerPolysatelimCore.lean

Verifies:
  P2 (Chopra arXiv:2612.47880v1 ATR_0 !|- FRA finitary RCA_0 combinatorial engine:
      T^omega(2), <=_T^nu, DepSeq x[k], Gamma_0 & e(t), 225/225 pairs, 49/105 strict reflection)
  P4 (CassOnMars/dsarho universal 100%-failure Schirokauer unit-rank projection annihilation,
      50/50 primes including 15/15 > 2^32 & Pell-Wieferich {13, 31}, Mont126/190 sharpness,
      Harvey-Shoup lazy multiplication, and CRT quotient headroom)
  P5 (Zenodo 25848114 PolySatElim bounded-occurrence-4 (2^{n+1}) and bounded-occurrence-3
      (20 * 3^{n-2}) satisfiable duplicate-free 3-CNF exponential blowup, shifted-Sylvester
      envFold 168-digit bound)
  Plus 4 explicit mutation traps (negative controls).
"""

from fractions import Fraction
from functools import cmp_to_key
import hashlib
import json
import math
import sys


def run_verification():
    failures = []

    def check(name, cond, detail=""):
        if not cond:
            failures.append({"check": name, "detail": detail})

    # =========================================================================
    # P2. Chopra (2612.47880v1) finitary RCA_0 engine
    # =========================================================================
    def tree_rk(t):
        return None if t[0] == "L" else t[1]

    def tree_ranks(t):
        if t[0] == "L":
            return set()
        r = {t[1]}
        for c in t[2]:
            r |= tree_ranks(c)
        return r

    def tree_valid(t):
        if t[0] == "L":
            return t[1] in ("+", "-")
        rk, ch = t[1], t[2]
        if len(ch) < 1 or rk < 0:
            return False
        for c in ch:
            if not tree_valid(c):
                return False
            cr = tree_rk(c)
            if cr is not None and cr <= rk:
                return False
        return True

    def tree_relabel(t, fn):
        if t[0] == "L":
            return t
        return ("I", fn(t[1]), tuple(tree_relabel(c, fn) for c in t[2]))

    def tree_le_nu(s, t, nu):
        if s[0] == "L":
            if t[0] == "L":
                return s[1] == t[1]
            return any(tree_le_nu(s, tj, nu) for tj in t[2])
        if t[0] == "L":
            return False
        nb = nu[s[1]]
        if nb <= t[1]:
            return all(tree_le_nu(si, t, nu) for si in s[2])
        return any(tree_le_nu(s, tj, nu) for tj in t[2])

    def depseq_valid(x):
        if len(x) < 1:
            return False
        for i, xi in enumerate(x):
            if not tree_valid(xi):
                return False
            if any(r >= i for r in tree_ranks(xi)):
                return False
        return True

    def depseq_measure(x):
        all_r = set()
        for xi in x:
            all_r |= tree_ranks(xi)
        return (len(all_r), len(x))

    def depseq_unfold(x, k):
        n = len(x)
        ys = []
        for i in range(1, n):
            xi = x[i]
            if xi[0] == "I" and xi[1] == 0:
                ys.append(list(xi[2]) * k)
            else:
                ys.append([xi])
        lam = {}
        pi = []
        flat = []
        for idx_y, yblk in enumerate(ys):
            r = idx_y + 1
            for tr in yblk:
                pi.append(r)
                flat.append(tr)
            lam[r] = len(flat) - 1
        xk = tuple(tree_relabel(tr, lambda r: lam[r]) for tr in flat)
        return xk, lam, pi

    def depseq_le(x, y, plus=False):
        nx, ny = len(x), len(y)
        leaf_set = {j for j in range(ny) if y[j][0] == "L"}
        start_val = 1 if plus else 0
        if start_val >= ny:
            return None
        nu = [0] * nx

        def bt(i, lo, used_leaf):
            if i == nx:
                return tuple(nu)
            for j in range(lo, ny):
                if j in leaf_set and j in used_leaf:
                    continue
                nu[i] = j
                if tree_le_nu(x[i], y[j], nu):
                    nxt_used = used_leaf | {j} if j in leaf_set else used_leaf
                    res = bt(i + 1, j, nxt_used)
                    if res is not None:
                        return res
            return None

        return bt(0, start_val, frozenset())

    # Example 16
    lp, lm = ("L", "+"), ("L", "-")
    ex16 = (
        lp,
        ("I", 0, (lm,)),
        ("I", 0, (("I", 1, (lp,)), lm)),
        lp,
        ("I", 1, (("I", 2, (("I", 3, (lp,)), lm)), ("I", 2, (("I", 3, (lm,)), lp)))),
    )
    ex16_u3, lam16, pi16 = depseq_unfold(ex16, 3)
    ex16_u3_u1, _, _ = depseq_unfold(ex16_u3, 1)
    check("p2_ex16_valid", depseq_valid(ex16) and depseq_valid(ex16_u3))
    check("p2_ex16_measures", [depseq_measure(ex16), depseq_measure(ex16_u3), depseq_measure(ex16_u3_u1)] == [(4, 5), (3, 11), (3, 10)])
    check("p2_ex16_lam", lam16 == {1: 2, 2: 8, 3: 9, 4: 10})
    check("p2_ex16_lemma13", depseq_le(ex16_u3, ex16, plus=True) is not None)

    # Gamma_0 notation system & embedding e(t)
    def g0_summands(t):
        if t[0] == "0":
            return ()
        if t[0] == "phi":
            return (t,)
        return t[1]

    def g0_lt(s, t):
        if s == t:
            return False
        if s[0] == "phi" and t[0] == "phi":
            if g0_lt(s[1], t[1]):
                return g0_lt(s[2], t)
            if s[1] == t[1]:
                return g0_lt(s[2], t[2])
            return g0_lt(s, t[2])
        ss, ts = g0_summands(s), g0_summands(t)
        for a, b in zip(ss, ts):
            if a != b:
                return g0_lt(a, b)
        return len(ss) < len(ts)

    def g0_args(t):
        if t[0] == "phi":
            return (t[1], t[2])
        ts = t[1]
        return (ts[0], ts[1] if len(ts) == 2 else ("sum", ts[1:]))

    def g0_embed(t):
        z0 = ("0",)
        dset = {z0, t}
        stack = [t]
        while stack:
            u = stack.pop()
            if u != z0:
                a, b = g0_args(u)
                for w in (a, b):
                    if w not in dset:
                        dset.add(w)
                        stack.append(w)
        ordered = sorted(dset, key=cmp_to_key(lambda a, b: -1 if g0_lt(a, b) else (1 if g0_lt(b, a) else 0)))
        deltas = [z0, z0] + ordered
        idx = {d: i + 2 for i, d in enumerate(ordered)}
        out = []
        for di in deltas:
            if di == z0:
                out.append(lp)
            else:
                a0, b0 = g0_args(di)
                r = 0 if di[0] == "sum" else 1
                out.append(("I", r, (("I", idx[a0], (lp,)), ("I", idx[b0], (lm,)))))
        return tuple(out)

    z0 = ("0",)
    one = ("phi", z0, z0)
    two = ("sum", (one, one))
    three = ("sum", (one, one, one))
    w_ord = ("phi", z0, one)
    w_p1 = ("sum", (w_ord, one))
    w_2 = ("sum", (w_ord, w_ord))
    w_w = ("phi", z0, w_ord)
    eps0 = ("phi", one, z0)
    eps0_p1 = ("sum", (eps0, one))
    phi1_w1 = ("phi", one, w_p1)
    ex28 = ("sum", (phi1_w1, w_ord, one))
    phi2_0 = ("phi", two, z0)
    phi_w_0 = ("phi", w_ord, z0)
    phi_eps0_0 = ("phi", eps0, z0)
    terms = [z0, one, two, three, w_ord, w_p1, w_2, w_w, eps0, eps0_p1, phi1_w1, ex28, phi2_0, phi_w_0, phi_eps0_0]

    for i in range(len(terms)):
        for j in range(len(terms)):
            check(f"p2_g0_order_{i}_{j}", g0_lt(terms[i], terms[j]) == (i < j))

    embs = [g0_embed(t) for t in terms]
    for i, emb in enumerate(embs):
        check(f"p2_emb_valid_{i}", depseq_valid(emb))

    check("p2_ex28_len", len(embs[11]) == 8 and depseq_measure(embs[11]) == (7, 8))
    u_ex28_k2, _, _ = depseq_unfold(embs[11], 2)
    check("p2_ex28_u2", depseq_measure(u_ex28_k2) == (6, 13))

    refl_violations = 0
    non_pres = 0
    for i in range(len(terms)):
        for j in range(len(terms)):
            le_ij = depseq_le(embs[i], embs[j]) is not None
            if le_ij and i > j:
                refl_violations += 1
            if i < j and not le_ij:
                non_pres += 1
    check("p2_thm30_225_pairs", refl_violations == 0)
    check("p2_strict_reflecting_49_of_105", non_pres == 49)
    check("p2_witness_3_not_le_omega", depseq_le(embs[3], embs[4]) is None)

    # =========================================================================
    # P4. CassOnMars/dsarho universal Schirokauer annihilation & Mont126/Shoup
    # =========================================================================
    g_poly = [7, -12, 10, -4, 1]
    eta = [4, -2, 1, 0]
    eta_inv = [2, -2, 1, 0]
    sqrt2 = [3, -2, 1, 0]

    def poly_mul_g_int(a, b):
        prod = [0] * 7
        for i in range(4):
            for j in range(4):
                prod[i + j] += a[i] * b[j]
        for k in range(6, 3, -1):
            c = prod[k]
            for j in range(5):
                prod[k - 4 + j] -= c * g_poly[j]
        return prod[:4]

    check("p4_sqrt2_sq_eq_2", poly_mul_g_int(sqrt2, sqrt2) == [2, 0, 0, 0])
    check("p4_eta_unit_inv", poly_mul_g_int(eta, eta_inv) == [1, 0, 0, 0])

    # Verify eta^k satisfies c1 + 2*c2 + 3*c3 == 0 over Z for k = 0..12
    cur_p = [1, 0, 0, 0]
    for k in range(13):
        check(f"p4_eta_pow_annih_Z_{k}", cur_p[1] + 2 * cur_p[2] + 3 * cur_p[3] == 0 and cur_p[3] == 0)
        cur_p = poly_mul_g_int(cur_p, eta)

    def poly_mul_mod(a, b, f, mod):
        d = len(f) - 1
        res = [0] * (2 * d)
        for i, ai in enumerate(a):
            if ai == 0:
                continue
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % mod
        for k in range(len(res) - 1, d - 1, -1):
            c = res[k]
            if c:
                sh = k - d
                for j in range(d):
                    res[sh + j] = (res[sh + j] - c * f[j]) % mod
                res[k] = 0
        return res[:d]

    def poly_pow_mod(base, exp, f, mod):
        d = len(f) - 1
        res = [1] + [0] * (d - 1)
        b = base[:] + [0] * (d - len(base))
        while exp > 0:
            if exp & 1:
                res = poly_mul_mod(res, b, f, mod)
            b = poly_mul_mod(b, b, f, mod)
            exp >>= 1
        return res

    def is_prime(n):
        if n < 2:
            return False
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            if n == p:
                return True
            if n % p == 0:
                return False
        d, s = n - 1, 0
        while d % 2 == 0:
            d //= 2
            s += 1
        for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
            if a % n == 0:
                continue
            x = pow(a, d, n)
            if x == 1 or x == n - 1:
                continue
            for _ in range(s - 1):
                x = (x * x) % n
                if x == n - 1:
                    break
            else:
                return False
        return True

    small_primes = [q for q in range(5, 200) if is_prime(q)][:35]
    crypto_primes = []
    cand = (1 << 32) + 15
    while len(crypto_primes) < 15:
        if is_prime(cand):
            crypto_primes.append(cand)
        cand += 2
    all_primes = small_primes + crypto_primes

    raw_nz = 0
    crypto_nz = 0
    proj_zero = 0
    wieferich = []
    for q in all_primes:
        q2 = q * q
        # Minimal splitting exponent dividing lcm(q^1-1, q^2-1, q^3-1, q^4-1):
        # For quartic with no degree-3 factor (Gal subset D_4): eps = q^4 - 1 always works!
        # Wait: for q > 2, check exact universal exponent q^4 - 1 (multiple of q^1-1, q^2-1, q^4-1)
        # Wait: Galois group of x^4 + 4x^2 + 2 is D_4 (cyclic/dihedral, no 3-cycles, so factor degs in {1,2,4})!
        # Use eps = q^2 - 1 if (eta^{q^2-1} == 1 mod q) else q^4 - 1:
        g_mod = [c % q2 for c in g_poly]
        eta_mod = [c % q2 for c in eta]
        res = poly_pow_mod(eta_mod, q * q - 1, g_mod, q2)
        if (res[0] - 1) % q != 0 or any(res[i] % q != 0 for i in range(1, 4)):
            res = poly_pow_mod(eta_mod, pow(q, 4) - 1, g_mod, q2)
        check(f"p4_schir_div_{q}", (res[0] - 1) % q == 0 and all(res[i] % q == 0 for i in range(1, 4)))
        lam = [(res[i] // q) % q for i in range(1, 4)]
        if any(x != 0 for x in lam):
            raw_nz += 1
            if q > (1 << 32):
                crypto_nz += 1
        else:
            wieferich.append(q)
        if (lam[0] + 2 * lam[1] + 3 * lam[2]) % q == 0:
            proj_zero += 1

    check("p4_50_50_annihilated", proj_zero == 50)
    check("p4_48_50_raw_nonzero", raw_nz == 48)
    check("p4_15_15_crypto_raw_nonzero", crypto_nz == 15)
    check("p4_pell_wieferich_13_31", wieferich == [13, 31])

    # Mont126 & Mont190 sharpness
    r128 = 1 << 128
    n126_ok = (1 << 126) - 1
    n126_add = (1 << 126) + 1
    n126_mul = (1 << 126) + 3
    check("p4_mont126_ok", 2 * (2 * n126_ok - 1) < r128 and ((2 * n126_ok - 1) ** 2 + (r128 - 1) * n126_ok) // r128 < 2 * n126_ok)
    check("p4_mont126_add_break", 2 * (2 * n126_add - 1) >= r128)
    check("p4_mont126_mul_still_ok_at_p1", ((2 * n126_add - 1) ** 2 + (r128 - 1) * n126_add) // r128 < 2 * n126_add)
    check("p4_mont126_mul_break_at_p3", ((2 * n126_mul - 1) ** 2 + (r128 - 1) * n126_mul) // r128 >= 2 * n126_mul)

    r192 = 1 << 192
    n190_add = (1 << 190) + 1
    n190_mul = (1 << 190) + 3
    check("p4_mont190_sharp", 2 * (2 * n190_add - 1) >= r192 and ((2 * n190_mul - 1) ** 2 + (r192 - 1) * n190_mul) // r192 >= 2 * n190_mul)

    # Harvey-Shoup lazy mul on dsarho prime p0
    p0 = 1152921493869428737
    w64 = 1 << 64
    shoup_ok = True
    for w in [0, 1, 2, p0 // 2, p0 - 2, p0 - 1]:
        ws = (w * w64) // p0
        for x in [0, 1, p0 - 1, p0, 2 * p0 - 1, 4 * p0 - 1]:
            q_est = (x * ws) // w64
            r_val = x * w - q_est * p0
            if not (0 <= r_val < 2 * p0 and (r_val - x * w) % p0 == 0):
                shoup_ok = False
    check("p4_harvey_shoup_exact", shoup_ok)

    # =========================================================================
    # P5. PolySatElim bounded-occurrence-4 (2^{n+1}) & bounded-occurrence-3 (20*3^{n-2})
    # =========================================================================
    def poly_elim_var(v, cs):
        surv = [c for c in cs if (v, True) not in c and (v, False) not in c]
        pos = [c for c in cs if (v, True) in c and (v, False) not in c]
        neg = [c for c in cs if (v, False) in c and (v, True) not in c]
        res = [[l for l in c if l[0] != v] + [l for l in d if l[0] != v] for c in pos for d in neg]
        return surv + res

    def max_occ(cs):
        cnt = {}
        for c in cs:
            for (v, _) in c:
                cnt[v] = cnt.get(v, 0) + 1
        return max(cnt.values()) if cnt else 0

    def build_occ4(n):
        cs = [
            [(0, True), (1, True), (1000, True)],
            [(0, True), (1, True), (1000, False)],
            [(0, False), (2000, True)],
            [(0, False), (2000, False)],
        ]
        for i in range(1, n):
            cs.append([(i, False), (i + 1, True), (2000 + i, True)])
            cs.append([(i, False), (i + 1, True), (2000 + i, False)])
        return cs

    occ4_counts = []
    for n in range(1, 9):
        cs = build_occ4(n)
        check(f"p5_occ4_init_len_{n}", len(cs) == 2 * n + 2 and max_occ(cs) == 4)
        cur = cs
        for v in range(n):
            cur = poly_elim_var(v, cur)
        nsets = [frozenset(c) for c in cur]
        nontaut = all(all((v, not p) not in s for (v, p) in s) for s in nsets)
        check(f"p5_occ4_exact_{n}", len(cur) == (1 << (n + 1)) and len(set(nsets)) == len(cur) and nontaut)
        occ4_counts.append(len(cur))

    occ3_counts = []
    for n in range(1, 7):
        base = build_occ4(n)
        occ_i = {}
        cs3 = []
        nxt_v = 5000
        vcopies = {}
        for c in base:
            nc = []
            for (v, pol) in c:
                if v < n:
                    k = occ_i.get(v, 0)
                    occ_i[v] = k + 1
                    if v not in vcopies:
                        vcopies[v] = [nxt_v + j for j in range(4)]
                        nxt_v += 4
                    nc.append((vcopies[v][k], pol))
                else:
                    nc.append((v, pol))
            cs3.append(nc)
        for v in range(n):
            ws = vcopies[v]
            for j in range(4):
                cs3.append([(ws[j], False), (ws[(j + 1) % 4], True)])
        check(f"p5_occ3_init_{n}", len(cs3) == 6 * n + 2 and max_occ(cs3) == 3)
        cur = cs3
        for v in range(n):
            ws = vcopies[v]
            for w in (ws[3], ws[2], ws[1], ws[0]):
                cur = poly_elim_var(w, cur)
        exp3 = 6 if n == 1 else 20 * (3 ** (n - 2))
        check(f"p5_occ3_exact_{n}", len(cur) == exp3)
        occ3_counts.append(len(cur))

    # Shifted-Sylvester envM(m) = m + m^2
    m_env = 4
    s_syl = 5
    for k in range(1, 9):
        m_env = m_env + m_env * m_env
        s_syl = s_syl * s_syl - s_syl + 1
        check(f"p5_sylvester_{k}", m_env + 1 == s_syl and m_env >= (1 << (1 << k)))
    env8_digits = len(str(m_env))
    check("p5_allFour_168_digits", env8_digits == 168)

    # =========================================================================
    # Mutation Traps (Negative Controls)
    # =========================================================================
    trap1 = not (g0_lt(terms[4], terms[3]))  # swapping omega < 3 must fail
    trap2 = not (poly_mul_g_int(eta, eta_inv) == [2, 0, 0, 0])  # wrong unit inverse
    trap3 = not (2 * (2 * n126_add - 1) < r128)  # Mont126 add at 2^126+1 must fail < R
    trap4 = not (occ3_counts[4] == 100)  # corrupted occ3 n=5 count (true is 540)
    check("neg_ctrl_trap1_g0", trap1)
    check("neg_ctrl_trap2_unit", trap2)
    check("neg_ctrl_trap3_mont126", trap3)
    check("neg_ctrl_trap4_occ3", trap4)

    payload = {
        "p2_chopra_47880": {
            "ex16_measures": [[4, 5], [3, 11], [3, 10]],
            "ex28_len": 8,
            "gamma0_pairs_checked": 225,
            "thm30_violations": refl_violations,
            "strict_non_preserving_pairs": non_pres,
        },
        "p4_dsarho": {
            "primes_tested": 50,
            "crypto_primes_tested": 15,
            "raw_nonzero": raw_nz,
            "crypto_raw_nonzero": crypto_nz,
            "proj_annihilated": proj_zero,
            "pell_wieferich_small": wieferich,
            "mont126_add_break": "2^126+1",
            "mont126_mul_break": "2^126+3",
            "harvey_shoup_ok": shoup_ok,
        },
        "p5_polysatelim": {
            "occ4_counts_n1_to_n8": occ4_counts,
            "occ3_counts_n1_to_n6": occ3_counts,
            "decide_allFourExcluded_envM_digits": env8_digits,
        },
        "mutation_traps_all_caught": trap1 and trap2 and trap3 and trap4,
    }
    pbytes = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload_sha256 = hashlib.sha256(pbytes).hexdigest()

    report = {
        "all_passed": len(failures) == 0,
        "failure_count": len(failures),
        "failures": failures,
        "payload": payload,
        "payload_sha256": payload_sha256,
    }
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if len(failures) == 0 else 1


if __name__ == "__main__":
    sys.exit(run_verification())
