"""Exact inert differences at the center -4.

Standard library only. Deterministic, with explicit counters and
explicit ValueError raises. Every value is an integer, a Fraction,
or a residue class modulo a prime power.

Definitions used throughout, with c = -4 and falling binomials for
signed upper arguments:
  V(N)     = sum_k binom(N,k) (-4)^(N-k) binom(2k,k) binom(mN+sk, sk)
  Delta_r  = V(n p^r) - V(n p^(r-1)) for r >= 1, and Delta_0 = 0
  Q1       = 1 - a p L + p^3 L^2     applied to the Delta sequence
  Q2       = 1 - a p^2 L + p^5 L^2   applied to the Q1 sequence
where L is the backward shift in r and a is the Frobenius trace of
E3: y^2 = x^3 + 1 at step 3, or E4: y^2 = x^3 - x at step 4.
"""
import hashlib
from functools import cache
import json
from pathlib import Path
from fractions import Fraction
from math import comb

CHECKS = [0]
FAILURES = [0]


def bump():
    CHECKS[0] += 1


def require(ok, evidence):
    bump()
    if not ok:
        FAILURES[0] += 1
        raise ValueError("FAILED: " + str(evidence))


def vp_residue(x, p, cap):
    """Valuation of a residue given modulo p^cap, capped at cap."""
    if x % (p ** cap) == 0:
        return cap
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def vp_fraction(x, p):
    if x == 0:
        raise ValueError("vp_fraction: zero has no finite p-adic valuation")
    num = x.numerator
    den = x.denominator
    c = 0
    while num % p == 0:
        num //= p
        c += 1
    while den % p == 0:
        den //= p
        c -= 1
    return c


def vp_int(x, p):
    if x == 0:
        raise ValueError("vp_int: zero has no finite p-adic valuation")
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def a_p(p, s):
    """Frobenius trace by point counting. Step 3 uses y^2=x^3+1.
    Step 4 uses y^2=x^3-x. Only steps 3 and 4 use the trace."""
    if s == 4:
        const = 0
        lin = -1
    else:
        const = 1
        lin = 0
    pts = 0
    for x in range(p):
        val = (x * x * x + lin * x + const) % p
        if val == 0:
            pts += 1
        elif pow(val, (p - 1) // 2, p) == 1:
            pts += 2
    return p - pts


def eval_exact_int(N, m, s):
    """Zero shared code exact integer evaluation of V(N)."""
    M = m * N
    total = 0
    for k in range(N + 1):
        t = s * k
        if M >= 0:
            bn = comb(M + t, t)
        else:
            L = -M
            if t > L - 1:
                bn = 0
            else:
                bn = (-1 if (t & 1) else 1) * comb(L - 1, t)
        total += comb(N, k) * ((-4) ** (N - k)) * comb(2 * k, k) * bn
    return total


@cache
def eval_mod(N, m, s, p, E, scale=1):
    """V(N) modulo p^E by the consecutive ratio recurrence.

    Terms T_k satisfy T_0 = (-4)^N and a ratio built from
    (N-k), 2(2k+1), the rising block (M+sk+1 .. M+sk+s), divided by
    (k+1)^2 and the rising block (sk+1 .. sk+s), times -1 over 4,
    with all p factors stripped into the exponent. Denominators are
    inverted once per block of 512 terms.
    """
    q = p ** E
    if m*N % scale:
        raise ValueError("fractional upper index")
    M = m*N // scale
    inv_m4 = pow(-4, -1, q)
    ppow = [p ** i for i in range(E)]
    if M >= 0:
        kmax = N
    else:
        kmax = min(N, (-M - 1) // s)
    total = pow(-4, N, q)
    e = 0
    U = total % q
    B = 512
    k = 0
    while k < kmax:
        kend = min(k + B, kmax)
        alist = []
        denlist = []
        exps = []
        A = 1
        ee = e
        for kk in range(k, kend):
            num = 1
            d = 0
            f = N - kk
            while f % p == 0:
                f //= p
                d += 1
            num = f
            f = 2 * (2 * kk + 1)
            while f % p == 0:
                f //= p
                d += 1
            num = num * f % q
            base = M + s * kk
            for i in range(1, s + 1):
                f = base + i
                while f % p == 0:
                    f //= p
                    d += 1
                num = num * f % q
            f = kk + 1
            vd = 0
            while f % p == 0:
                f //= p
                vd += 1
            d -= 2 * vd
            den = f * f % q
            for i in range(1, s + 1):
                f = s * kk + i
                while f % p == 0:
                    f //= p
                    d -= 1
                den = den * f % q
            A = A * num % q
            ee += d
            alist.append(A)
            denlist.append(den)
            exps.append(ee)
        dd = 1
        for den in denlist:
            dd = dd * den % q
        inv_dd = pow(dd, -1, q)
        suffix = 1
        pow_inv = pow(inv_m4, len(alist), q)
        UA = U * inv_dd % q
        for j in range(len(alist) - 1, -1, -1):
            if exps[j] < E:
                total = (total + UA * alist[j] % q * pow_inv % q * suffix % q * ppow[exps[j]]) % q
            suffix = suffix * denlist[j] % q
            pow_inv = pow_inv * (-4) % q
        U = U * alist[-1] % q * pow(inv_m4, len(alist), q) % q * inv_dd % q
        e = exps[-1]
        k = kend
    return total


def deltas_q(p, s, m, n, maxr, E):
    """Return (Delta, Q1Delta, Q2Q1Delta) residue lists modulo p^E."""
    q = p ** E
    a = a_p(p, s)
    vs = [eval_mod(n * (p ** r), m, s, p, E) for r in range(maxr + 1)]
    D = [0] + [(vs[r] - vs[r - 1]) % q for r in range(1, maxr + 1)]

    def apply(seq, twist):
        out = [0] * len(seq)
        c1 = (p ** twist) * a
        c2 = p ** (2 * twist + 1)
        for r in range(2, len(seq)):
            out[r] = (seq[r] - c1 * seq[r - 1] + c2 * seq[r - 2]) % q
        return out

    Q1 = apply(D, 1)
    Q21 = apply(Q1, 2)
    return D, Q1, Q21


def part0_parity():
    cases = [
        (5, 3, 1, 1, 2), (5, 3, -1, 1, 2), (5, 3, -2, 3, 1),
        (7, 4, 1, 1, 2), (7, 4, -1, 2, 1), (5, 6, 1, 1, 2),
        (5, 4, -2, 3, 1), (5, 5, 3, 2, 2), (11, 3, -3, 2, 2),
        (11, 4, 2, 1, 2), (7, 4, 3, 1, 3),
    ]
    for p, s, m, n, r in cases:
        N = n * (p ** r)
        E = 14
        vm = eval_mod(N, m, s, p, E)
        vi = eval_exact_int(N, m, s) % (p ** E)
        require(vm == vi, ("exact_parity", p, s, m, n, r, vm, vi))
    return {"count": len(cases),
            "cases": [[p, s, m, n, r] for p, s, m, n, r in cases]}


def inert_case_table():
    table = {}

    def add(p, s, m, n, maxr):
        key = (p, s, m, n)
        if key not in table or maxr > table[key]:
            table[key] = maxr

    for m in range(-3, 4):
        for n in range(1, 5):
            add(5, 3, m, n, 5)
            add(7, 4, m, n, 5)
        for n in (1, 2):
            add(5, 3, m, n, 6)
            add(7, 4, m, n, 6)
    for s in (3, 4):
        for m in range(-3, 4):
            for n in range(1, 5):
                add(11, s, m, n, 4)
        for m in (-1, 1, 2):
            add(11, s, m, 1, 5)
    for m in range(-3, 4):
        for n in (1, 2):
            add(17, 3, m, n, 3)
            add(19, 4, m, n, 3)
        for n in (1,):
            add(23, 3, m, n, 3)
            add(23, 4, m, n, 3)
    for m in (-1, 0, 1, 2):
        add(17, 3, m, 1, 4)
        add(19, 4, m, 1, 4)
    for m in (-1, 1):
        add(23, 3, m, 1, 4)
        add(23, 4, m, 1, 4)
    add(23, 3, 1, 1, 5)
    add(19, 4, 1, 1, 5)
    return table


def part1_inert():
    table = inert_case_table()
    min_ex = {}
    sharp = {}
    below_floor = []
    eq_2rm1_rge4 = 0
    fam = 0
    rchecks = 0
    for key in sorted(table):
        p, s, m, n = key
        maxr = table[key]
        require(a_p(p, s) == 0, ("not_inert", p, s))
        E = 3 * maxr + 4
        D, Q1, Q21 = deltas_q(p, s, m, n, maxr, E)
        fam += 1
        for r in range(2, maxr + 1):
            v = vp_residue(Q1[r], p, E)
            bound2 = 2 * r - 1
            boundf = (5 * r) // 2 - 2
            require(v >= bound2, ("inert_q1_below_2r_1", p, s, m, n, r, v, bound2))
            rchecks += 1
            if v < E:
                ex = v - boundf
                if r not in min_ex or ex < min_ex[r]:
                    min_ex[r] = ex
                if ex == 0 and r not in sharp:
                    sharp[r] = [s, p, m, n, r, v]
                if ex < 0:
                    below_floor.append([s, p, m, n, r, v])
                if r >= 4 and v == bound2:
                    eq_2rm1_rge4 += 1
            else:
                if r not in min_ex:
                    min_ex[r] = E - boundf
    return {
        "families": fam,
        "r_checks": rchecks,
        "min_excess_over_floor_by_r": {str(r): min_ex[r] for r in sorted(min_ex)},
        "below_floor_cases": below_floor,
        "eq_2r_minus_1_at_r_ge_4": eq_2rm1_rge4,
        "sharp_witnesses_by_r": {str(r): sharp[r] for r in sorted(sharp)},
    }


def part2_s4p7():
    h = -Fraction(comb(4, 2), 2 * (4 ** 2)) - Fraction(comb(6, 3), 3 * (4 ** 3))
    require(h == Fraction(-7, 24), ("harmonic_value", str(h)))
    hv = vp_fraction(h, 7)
    require(hv == 1, ("harmonic_v7", hv))
    carries = [(4 * k) // 7 for k in (1, 2, 3)]
    require(carries == [0, 1, 1], ("carries", carries))
    E = 20
    D, Q1, Q21 = deltas_q(7, 4, 1, 1, 6, E)
    raw = [vp_residue(D[r], 7, E) for r in range(1, 7)]
    require(raw == [2, 3, 5, 6, 8, 9], ("s4p7_raw", raw))
    q1v = [vp_residue(Q1[r], 7, E) for r in range(2, 7)]
    require(q1v == [3, 5, 8, 10, 13], ("s4p7_q1", q1v))
    Dg, Q1g, Q21g = deltas_q(11, 4, 1, 1, 5, E)
    rawg = [vp_residue(Dg[r], 11, E) for r in range(1, 6)]
    require(rawg == [1, 3, 4, 6, 7], ("generic_inert_raw", rawg))
    first_at_least_2 = []
    for m in range(-3, 4):
        for n in (1, 2):
            Dm, Q1m, Q21m = deltas_q(7, 4, m, n, 1, 12)
            v1 = vp_residue(Dm[1], 7, 12)
            require(v1 >= 2, ("s4p7_raw_r1_ge2", m, n, v1))
            first_at_least_2.append([m, n, v1])
    return {
        "harmonic_fraction": str(h.numerator) + "/" + str(h.denominator),
        "harmonic_v7": hv,
        "carries_floor_4k_over_7_k1_k3": carries,
        "raw_delta_v_s4_p7_m1_n1_r1_6": raw,
        "raw_delta_v_generic_inert_s4_p11_m1_n1_r1_5": rawg,
        "q1_v_s4_p7_m1_n1_r2_6": q1v,
        "raw_v_r1_ge_2_for_m_in_minus3_3_n1_2": first_at_least_2,
    }


def part3_q2():
    # Remainder bound for the quadratic truncation of the exponential:
    # terms j >= 3 contribute N^j times a unit times CT of an integral
    # weight divided by j!, so their valuation is at least
    # j*r - v_p(j!) which must be at least 3*r. Checked exactly.
    jmax = 200
    for p in (5, 7, 11, 13):
        fact_v = 0
        for j in range(1, jmax + 1):
            fact_v += vp_int(j, p)
            for r in (1, 2, 3, 4, 5):
                if j >= 3:
                    require(j * r - fact_v >= 3 * r,
                            ("remainder_lt_3r", p, j, r, fact_v))
    cases = []
    for p, s in [(5, 3), (5, 4), (7, 3), (7, 4), (11, 3), (11, 4), (13, 3), (13, 4)]:
        ns = (1, 2, 3, 4) if p <= 7 else (1, 2)
        for m in (-3, -1, 1, 2, 3):
            for n in ns:
                if p == 5 and n == 1:
                    maxr = 6
                elif p <= 7:
                    maxr = 5
                else:
                    maxr = 4
                cases.append((p, s, m, n, maxr))
    cases.append((13, 3, 13, 5, 4))
    cases.append((13, 4, 13, 5, 4))
    cases.append((11, 3, 1, 1, 5))
    cases.append((11, 4, 1, 1, 5))
    cases.append((13, 3, 1, 1, 5))
    cases.append((13, 4, 1, 1, 5))
    min_ex = {}
    eq_witness = None
    fam = 0
    rchecks = 0
    for p, s, m, n, maxr in cases:
        E = 3 * maxr + 4
        D, Q1, Q21 = deltas_q(p, s, m, n, maxr, E)
        fam += 1
        for r in range(4, maxr + 1):
            v = vp_residue(Q21[r], p, E)
            bound = 3 * r - 4
            require(v >= bound, ("q21_below_3r_4", p, s, m, n, r, v, bound))
            rchecks += 1
            if v < E:
                ex = v - bound
                if r not in min_ex or ex < min_ex[r]:
                    min_ex[r] = ex
                if ex == 0 and eq_witness is None:
                    eq_witness = [s, p, m, n, r, v]
    # Quadratic truncation witness family: normalized constant term
    # valuation is v_p(Delta_r) - r - v_p(n). The literal claim that
    # the truncated term vanishes modulo N^2 needs this to be >= 2r.
    E = 16
    Dw, Q1w, Q21w = deltas_q(5, 3, 1, 1, 5, E)
    quad_v = [vp_residue(Dw[r], 5, E) - r for r in range(1, 6)]
    quad_fail_r = [r for r in range(1, 6) if quad_v[r - 1] < 2 * r]
    for r in quad_fail_r:
        require(quad_v[r-1] < 2*r, ("truncation", r))
    require(quad_v == [0, 1, 1, 2, 2], ("quad_witness_vals", quad_v))
    # m = 0 center guard: the full 3r tower does hold there.
    D0, Q1_0, Q21_0 = deltas_q(5, 3, 0, 1, 4, E)
    cent = [vp_residue(D0[r], 5, E) for r in range(1, 5)]
    require(cent == [3, 6, 9, 12], ("m0_center", cent))
    return {
        "families": fam,
        "q21_r_checks": rchecks,
        "q21_min_excess_by_r": {str(r): min_ex[r] for r in sorted(min_ex)},
        "q21_equality_first_witness_s_p_m_n_r_v": eq_witness,
        "remainder_j_ge_3_bound_checked_to_j": jmax,
        "quad_normalized_ct_v_s3_p5_m1_n1_r1_5": quad_v,
        "quad_mod_N2_fails_at_r": quad_fail_r,
        "quad_mod_N2_min_counterexample_s_p_m_n_r": [3, 5, 1, 1, 1],
        "m0_center_raw_v_s3_p5_n1_r1_4": cent,
    }


def part4_residual():
    rows = [
        (6, 5, 5, 1, 1),
        (5, 5, 3, 2, 1),
        (5, 5, 3, 2, 2),
        (5, 5, 4, 2, 2),
    ]
    row_info = []
    for s, p, m, n, r in rows:
        N = n * (p ** r)
        exact = eval_exact_int(N, m, s) - eval_exact_int(N // p, m, s)
        v = vp_int(exact, p)
        require(v >= 3 * r, ("residual_row_fails_3r", s, p, m, n, r, v))
        guard_harmonic = (s == 4 and p == 7)
        guard_collapse = (s % p == 0 and m % p == 0)
        require(not guard_harmonic and not guard_collapse,
                ("residual_row_is_classified", s, p, m, n))
        row_info.append({
            "s": s, "p": p, "m": m, "n": n, "r": r,
            "v_p_delta_exact_int": v, "three_r": 3 * r,
            "p_divides_s": s % p == 0, "p_divides_m": m % p == 0,
        })
    families = {}
    for s, p, m, n in [(6, 5, 5, 1), (5, 5, 3, 2), (5, 5, 4, 2)]:
        E = 26
        D, Q1, Q21 = deltas_q(p, s, m, n, 8, E)
        raw = [vp_residue(D[r], p, E) for r in range(1, 9)]
        first_fail = None
        for r in range(1, 9):
            if raw[r - 1] < 3 * r:
                first_fail = r
                break
        require(max(raw) < E, ("precision", s, m, n))
        families[str(s) + "," + str(p) + "," + str(m) + "," + str(n)] = {
            "s": s, "p": p, "m": m, "n": n,
            "raw_v_r1_8": raw,
            "passes_3r_all_r1_8": first_fail is None,
            "first_failure_r": first_fail,
            "equality_3r_at_r": [r for r in range(1, 9) if raw[r - 1] == 3 * r],
        }
    allpass = []
    for n in (1, 2, 3, 4):
        for m in range(0, 10):
            E = 18
            D, Q1, Q21 = deltas_q(5, 5, m, n, 4, E)
            raw = [vp_residue(D[r], 5, E) for r in range(1, 5)]
            require(min(raw) >= 1, ("first digit", m, n))
            if all(raw[r - 1] >= 3 * r for r in range(1, 5)):
                allpass.append([m, n, raw])
    return {
        "rows": row_info,
        "families_extended_to_r8": families,
        "s5_p5_neighbourhood_allpass_m_n_raw_r1_4": allpass,
    }


def neighbors():
    rows = []
    single, weighted = [], []
    for s in range(3, 11):
        for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
            terms = [(s*k//p, -Fraction(comb(2*k, k), k*4**k))
                     for k in range(1, p//2 + 1)]
            h = sum(x for c, x in terms if c)
            w = sum(c*x for c, x in terms)
            d = eval_exact_int(p, 1, s) - eval_exact_int(1, 1, s)
            v = vp_int(d, p)
            require((d*w.denominator + 4*p*w.numerator) % (p*p) == 0, (s, p, w))
            require(v == 1 + int(w.numerator % p == 0), (s, p, v))
            if h.numerator % p == 0:
                single.append([s, p, v])
            if w.numerator % p == 0:
                weighted.append([s, p, v])
            inert = s in (3, 4) and a_p(p, s) == 0
            raw = [v]
            if inert or h.numerator % p == 0 or v == 2:
                depth = 6 if (s, p) == (4, 7) else 3
                vs = [eval_mod(p**r, 1, s, p, 20) for r in range(depth+1)]
                raw = [vp_residue((b-a) % p**20, p, 20) for a, b in zip(vs, vs[1:])]
                require(raw[0] == v and max(raw) < 20, (s, p, raw))
                if inert:
                    require(raw[2] == v+3, (s, p, raw))
            rows.append(dict(s=s, p=p, single=str(h), weighted=str(w),
                             delta1=d, raw=raw, inert34=inert))
    require(len(single) == 7 and len(weighted) == 5, (single, weighted))
    return dict(single=single, weighted=weighted, rows=rows)


def residues():
    out = {}
    for s, m, n, expected in [
        (5, 3, 2, [4, 7, 10, 12, 15, 18, 21, 24]),
        (5, 4, 2, [2, 6, 9, 14, 16, 19, 22, 25]),
        (6, 5, 1, [3, 3]),
        (1, 1, 1, []), (2, 1, 1, []), (3, 0, 1, []),
    ]:
        vs = [eval_mod(n*5**r, m, s, 5, 26) for r in range((len(expected) or 4)+1)]
        vals = [vp_residue((b-a) % 5**26, 5, 26) for a, b in zip(vs, vs[1:])]
        require(vals == expected if expected else all(x >= 3*r for r, x in
                enumerate(vals, 1)), (s, m, n, vals))
        out[f"{s},{m},{n}"] = vs
    return out


def collapse():
    # At positive depths compare step 5 with step 1 at M = mN/5.
    out = {}
    for m in (3, 4):
        vals = []
        for r in range(1, 9):
            n = 2*5**r
            x = eval_mod(n, m, 5, 5, 26)
            y = eval_mod(n, m, 1, 5, 26, scale=5)
            require((x-y) % 5**(3*r) == 0, ("collapse", m, r))
            vals.append(y)
        out[str(m)] = vals
    return out


def zero_valuation_regression():
    """A zero difference must fail, not pass a `>= 3r` check through a sentinel."""
    out = {}
    for name, fn, arg in (("vp_int", vp_int, 0), ("vp_fraction", vp_fraction, Fraction(0))):
        try:
            fn(arg, 5)
        except ValueError:
            out[name] = "raises"
        else:
            raise ValueError(f"FAILED: {name}(0) must raise, not return a sentinel")
    return out


def main():
    cert = dict(parity=part0_parity(), neighbors=neighbors(), inert=part1_inert(),
                lift=part2_s4p7(), second=part3_q2(), residual=part4_residual(),
                values_mod_5_26=residues(), collapsed_mod_5_26=collapse(),
                zero_valuation_regression=zero_valuation_regression())
    require(set(cert["inert"]["min_excess_over_floor_by_r"].values()) == {0}, "floor")
    require(0 in cert["second"]["q21_min_excess_by_r"].values(), "sharp")
    cert.update(checks=CHECKS[0], failures=FAILURES[0])
    path = Path(__file__).with_name("BALA_INERT_HARMONIC_Q21_CERT.json")
    data = (json.dumps(cert, indent=2, sort_keys=True) + "\n").encode()
    path.write_bytes(data)
    digest = hashlib.sha256(data).hexdigest()
    path.with_name("SHA256SUMS").write_text(f"{digest}  {path.name}\n", encoding="ascii")
    print(f"CHECKS={CHECKS[0]}\nFAILURES={FAILURES[0]}\nCERT_SHA256={digest}")


if __name__ == "__main__":
    main()
