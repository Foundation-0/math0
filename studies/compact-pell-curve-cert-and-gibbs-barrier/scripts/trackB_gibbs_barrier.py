#!/usr/bin/env python3
"""Track B: adversarial checks of Witt / tail-bound claims and the
logarithmic-gain barrier for the stock Gibbs count of lsernau/abc-lean@6b1a33c.

Exact integers / Fractions only: 0 floats, 0 bare asserts.  Every check goes through `need`.

Parts
  B1  Witt translation P(x) -> P(1+x) is filtered, not graded (Witt translation is filtered, not graded).
  B2  F_p kernel tomography of the two-centre vanishing system (centres 0 and 1), m = 0..3.
  B3  The union bound m q^c for P(U >= c) is tight: exact rational DP vs the Renyi lower bound
      1 - (1 - q^(c+P))^m  (naive union-bound improvement is false).
  B4  Rational certificate of the barrier constant kappa:  any (B, l, g, t) satisfying the stock
      count inequality, even with the tail bound replaced by the exact tail, has
      (t - g)/g >= kappa / (H_m + kappa).
"""
import sys
from fractions import Fraction as Fr

FAILS = []
PASSES = [0]


def need(cond, msg):
    if cond:
        PASSES[0] += 1
    else:
        FAILS.append(msg)


# ------------------------------------------------------------------ polynomials
def padd(a, b, mod=None):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + v
    return {k: (v % mod if mod else v) for k, v in r.items() if (v % mod if mod else v)}


def pmul(a, b, nvar, wts=None, wmax=None, mod=None):
    r = {}
    for ka, va in a.items():
        wa = sum(e * w for e, w in zip(ka, wts)) if wts else 0
        for kb, vb in b.items():
            if wts is not None and wmax is not None:
                if wa + sum(e * w for e, w in zip(kb, wts)) > wmax:
                    continue
            k = tuple(x + y for x, y in zip(ka, kb))
            r[k] = r.get(k, 0) + va * vb
    if mod:
        return {k: v % mod for k, v in r.items() if v % mod}
    return {k: v for k, v in r.items() if v}


def ppow(a, e, nvar):
    r = {tuple([0] * nvar): 1}
    for _ in range(e):
        r = pmul(r, a, nvar)
    return r


def witt_translate_by_one(p, m):
    """Integer polynomials y_0..y_m in x_0..x_m: Witt coordinates of (1,0,0,...) + x."""
    nv = m + 1
    one = {tuple([0] * nv): 1}
    ys = []
    for n in range(m + 1):
        # ghost: sum_i p^i y_i^(p^(n-i)) = 1 + sum_i p^i x_i^(p^(n-i))
        rhs = dict(one)
        for i in range(n + 1):
            mono = [0] * nv
            mono[i] = p ** (n - i)
            rhs = padd(rhs, {tuple(mono): p ** i})
        for i in range(n):
            rhs = padd(rhs, {k: -v * p ** i for k, v in ppow(ys[i], p ** (n - i), nv).items()})
        yn = {}
        for k, v in rhs.items():
            if v % (p ** n):
                raise RuntimeError("non-integral Witt polynomial")
            yn[k] = v // (p ** n)
        ys.append(yn)
    return ys


def weight(k, p):
    return sum(e * p ** j for j, e in enumerate(k))


# ------------------------------------------------------------------ B1
def part_b1():
    print("=== B1: Witt translation is filtered, not graded ===")
    for p in (2, 3, 5, 7):
        ys = witt_translate_by_one(p, 1)
        y1 = {k: v % p for k, v in ys[1].items() if v % p}
        low = sorted((weight(k, p), k, v) for k, v in y1.items() if weight(k, p) < p)
        need(len(low) > 0, f"(1+x)_1 has lower-weight terms mod {p}")
        print(f"p={p}: (1+x)_1 mod p has {len(low)} terms of weight < p, e.g. weight {low[0][0]} "
              f"monomial {low[0][1]} coeff {low[0][2]}")
    for p in (2, 3):
        ys = witt_translate_by_one(p, 2)
        y2 = {k: v % p for k, v in ys[2].items() if v % p}
        low = [k for k in y2 if weight(k, p) < p * p]
        high = [k for k in y2 if weight(k, p) > p * p]
        need(len(low) > 0 and len(high) == 0, f"(1+x)_2 filtered mod {p}")
        print(f"p={p}: (1+x)_2 mod p: {len(low)} terms of weight < p^2, 0 of weight > p^2")
    print()


# ------------------------------------------------------------------ B2
def monomials_upto(p, m, wmax):
    out = []

    def rec(j, cur, w):
        if j < 0:
            out.append(tuple(cur))
            return
        wj = p ** j
        e = 0
        while w + e * wj <= wmax:
            cur[j] = e
            rec(j - 1, cur, w + e * wj)
            e += 1
        cur[j] = 0

    rec(m, [0] * (m + 1), 0)
    return out


def level(k, p):
    return sum(j * e * p ** j for j, e in enumerate(k))


def tmin_for_g(p, m, g, Tmax, ysp, with_level=False):
    """Least T such that some nonzero P supported on weights in [g, T] has P(1+x) free of
    weights < g (P itself is free of weights < g, i.e. vanishes to weight-order g at 0)."""
    nv = m + 1
    wmax = g - 1
    wts = [p ** j for j in range(nv)]
    cond_index = {}
    for k in monomials_upto(p, m, wmax):
        cond_index[k] = len(cond_index)
    ncond = len(cond_index)
    # truncated powers of y_j
    pw = {}

    def ypow(j, e):
        if (j, e) not in pw:
            if e == 0:
                pw[(j, e)] = {tuple([0] * nv): 1}
            else:
                pw[(j, e)] = pmul(ypow(j, e - 1), ysp[j], nv, wts, wmax, p)
        return pw[(j, e)]

    def act(k):
        # least T at which the monomial is admissible: weight <= T and, with the pole
        # charts k < 0 (support form), weight + level <= T + g
        if with_level:
            return max(weight(k, p), weight(k, p) + level(k, p) - g)
        return weight(k, p)

    unknowns = [k for k in monomials_upto(p, m, Tmax) if weight(k, p) >= g and act(k) <= Tmax]
    unknowns.sort(key=lambda k: (act(k), k))
    pivots = {}  # pivot col -> row (list mod p)
    count = 0
    for k in unknowns:
        img = {tuple([0] * nv): 1}
        for j, e in enumerate(k):
            if e:
                img = pmul(img, ypow(j, e), nv, wts, wmax, p)
        row = [0] * ncond
        for kk, v in img.items():
            row[cond_index[kk]] = v % p
        count += 1
        # reduce
        for c in range(ncond):
            if row[c]:
                if c in pivots:
                    prow = pivots[c]
                    f = row[c] * pow(prow[c], p - 2, p) % p
                    row = [(a - f * b) % p for a, b in zip(row, prow)]
                else:
                    pivots[c] = row
                    break
        else:
            return act(k), ncond, count
    return None, ncond, count


def count_tmin(p, m, g, Tmax):
    """Least T for which the plain dimension count guarantees a kernel:
    #{weights in [g,T]} > #{weights < g}."""
    below = len(monomials_upto(p, m, g - 1))
    # count monomials with weight in [g, T]
    allm = monomials_upto(p, m, Tmax)
    ws = sorted(weight(k, p) for k in allm if weight(k, p) >= g)
    if len(ws) <= below:
        return None
    return ws[below]


def part_b2():
    print("=== B2: F_p kernel tomography, two centres (0 and 1), vanishing to weight-order g ===")
    print(f"{'p':>2} {'m':>2} {'g':>4} {'#cond':>6} {'T_true':>7} {'T_count':>8} {'T/g':>10} {'deficit':>8}")
    results = []
    plan = [(2, 0, [6, 12, 24]), (3, 0, [6, 12, 24]), (2, 1, [6, 12, 24, 36]),
            (3, 1, [6, 12, 24, 36]), (5, 1, [10, 20, 40]), (2, 2, [8, 16, 24, 32]),
            (3, 2, [9, 18, 27]), (2, 3, [16, 24, 32])]
    for (p, m, gs) in plan:
        ys = witt_translate_by_one(p, m)
        ysp = [{k: v % p for k, v in y.items() if v % p} for y in ys]
        for g in gs:
            Tmax = 3 * g
            T, ncond, cnt = tmin_for_g(p, m, g, Tmax, ysp)
            Tc = count_tmin(p, m, g, Tmax)
            if T is None:
                print(p, m, g, "no kernel up to", Tmax)
                continue
            deficit = (Tc - T) if Tc is not None else None
            results.append((p, m, g, T, Tc))
            ratio = Fr(T, g)
            print(f"{p:>2} {m:>2} {g:>4} {ncond:>6} {T:>7} {str(Tc):>8} {str(ratio):>10} {str(deficit):>8}")
            if m == 0:
                need(T == 2 * g, f"m=0 Hermite: T=2g at p={p}, g={g}")
            need(Tc is None or T <= Tc, f"kernel no later than count p={p} m={m} g={g}")
    print()
    return results


def part_b2b():
    print("=== B2b: same, with the k<0 pole charts in support form (weight + level <= T + g) ===")
    print(f"{'p':>2} {'m':>2} {'g':>4} {'T_vanish':>9} {'T_pole':>7} {'T_pole/g':>9}")
    plan = [(2, 1, [12, 24, 36]), (3, 1, [12, 24, 36]), (2, 2, [16, 24, 32]), (3, 2, [18, 27]),
            (2, 3, [24, 32])]
    out = []
    for (p, m, gs) in plan:
        ys = witt_translate_by_one(p, m)
        ysp = [{k: v % p for k, v in y.items() if v % p} for y in ys]
        for g in gs:
            T0, _, _ = tmin_for_g(p, m, g, 3 * g, ysp)
            T1, _, _ = tmin_for_g(p, m, g, 3 * g, ysp, with_level=True)
            need(T1 is not None and T0 is not None and T1 >= T0, f"pole charts only delay p={p} m={m} g={g}")
            print(f"{p:>2} {m:>2} {g:>4} {T0:>9} {T1:>7} {str(Fr(T1, g)):>9}")
            out.append((p, m, g, T0, T1))
    print()
    return out


# ------------------------------------------------------------------ B3
def tail_exact(p, m, q, c):
    """Exact P(U >= c) for U = sum_{i=1}^m p^i a_i, a_i geometric with ratio q^(i p^i)."""
    dist = [Fr(0)] * c
    dist[0] = Fr(1)
    for i in range(1, m + 1):
        r = q ** (i * p ** i)
        w = p ** i
        new = [Fr(0)] * c
        for s in range(c):
            if dist[s] == 0:
                continue
            k = 0
            while s + k * w < c:
                new[s + k * w] += dist[s] * (1 - r) * r ** k
                k += 1
        dist = new
    return 1 - sum(dist)


def part_b3():
    print("=== B3: the union bound m q^c is tight (Renyi), so naive Lemma B* is false ===")
    worst = None
    n = 0
    for p in (2, 3, 5, 7):
        for m in (1, 2, 3):
            P = sum(p ** i for i in range(1, m + 1))
            for q in (Fr(4, 5), Fr(9, 10), Fr(19, 20)):
                for c in range(1, 61, 3):
                    t = tail_exact(p, m, q, c)
                    ub = m * q ** c
                    lb = 1 - (1 - q ** (c + P)) ** m
                    need(lb <= t <= ub if ub <= 1 else lb <= t, f"B3 sandwich p={p} m={m} q={q} c={c}")
                    if ub <= 1:
                        ratio = t / ub
                        # tightness: ratio >= q^P (1 - (m-1) q^(c+P) / 2)
                        need(ratio >= q ** P * (1 - Fr(m - 1, 2) * q ** (c + P)),
                             f"B3 tightness p={p} m={m} q={q} c={c}")
                        if worst is None or ratio < worst[0]:
                            worst = (ratio, p, m, q, c)
                    n += 1
    print(f"{n} exact (p, m, q, c) cases: 1-(1-q^(c+P))^m <= P(U>=c) <= m q^c all hold")
    print(f"smallest P(U>=c)/(m q^c) where m q^c <= 1: {worst[0].numerator * 1000 // worst[0].denominator}/1000"
          f" at p={worst[1]} m={worst[2]} q={worst[3]} c={worst[4]} (q^P factor from rounding)")
    print()


# ------------------------------------------------------------------ B4
def ln2_bounds():
    # ln 2 = sum_{k>=1} 1/(k 2^k); tail after K terms <= 1/((K+1) 2^K)
    K = 40
    s = sum(Fr(1, k * 2 ** k) for k in range(1, K + 1))
    return s, s + Fr(1, (K + 1) * 2 ** K)


def exp_upper(x):
    """Upper bound for e^x, 0 <= x <= 4 rational: Taylor to 40 terms + geometric tail."""
    s = Fr(0)
    term = Fr(1)
    for k in range(0, 41):
        if k > 0:
            term = term * x / k
        s += term
    # remainder <= term * x/41 / (1 - x/41)
    return s + term * x / 41 / (1 - x / 41)


def exp_lower(x):
    s = Fr(0)
    term = Fr(1)
    for k in range(0, 41):
        if k > 0:
            term = term * x / k
        s += term
    return s


def ln_ratio_upper(num, den):
    """Upper bound for ln(num/den), num > den > 0: 2 artanh(y), y=(num-den)/(num+den)."""
    y = Fr(num - den, num + den)
    s = Fr(0)
    for k in range(0, 30):
        s += y ** (2 * k + 1) / (2 * k + 1)
    tail = y ** 61 / 61 / (1 - y * y)
    return 2 * (s + tail)


def kappa_lower(delta_hi, theta, a):
    """Certified lower bound for inf_x [ E(x-S)_+ + 8 ln2 P(S >= x+delta) ] over all m >= 1."""
    l2lo, _ = ln2_bounds()
    c0 = 8 * l2lo
    case1 = c0 * (1 - theta)
    # case 2 requires x >= a: if x < a then F(x+delta) <= 1 - e^{-(a+delta)} <= theta
    e_ad = exp_upper(a + delta_hi)
    ok_small_x = (1 / e_ad) >= (1 - theta)  # e^{-(a+delta)} >= 1 - theta
    # Bernoulli needs e^{a+delta} * ln(1/theta) <= 1
    lnt = ln_ratio_upper(theta.denominator, theta.numerator)
    if not ok_small_x or e_ad * lnt > 1:
        return None
    case2 = a * (1 - e_ad * lnt)
    return min(case1, case2)


def harmonic(m):
    return sum(Fr(1, i) for i in range(1, m + 1))


def part_b4():
    print("=== B4: logarithmic-gain barrier for the stock count ===")
    l2lo, l2hi = ln2_bounds()
    need(Fr(6931, 10000) < l2lo and l2hi < Fr(6932, 10000), "ln 2 bounds")
    # stock: B = 512 p^m, delta = beta * sum_{i<=m} p^i <= 2 ln2 / 512
    delta_stock = 2 * l2hi / 512
    best = None
    for tn in range(80, 96):
        theta = Fr(tn, 100)
        for an in range(5, 30):
            a = Fr(an, 10)
            k = kappa_lower(delta_stock, theta, a)
            if k is not None and (best is None or k > best[0]):
                best = (k, theta, a)
    kappa = best[0]
    need(kappa > Fr(66, 100), "stock kappa > 0.66")
    print(f"stock (B = 512 p^m): kappa >= {kappa.numerator * 10000 // kappa.denominator}/10000 "
          f"(theta={best[1]}, a={best[2]})")
    # general B >= p^m: delta <= 2 ln 2
    delta_gen = 2 * l2hi
    bestg = None
    for tn in range(90, 100):
        theta = Fr(tn, 100)
        for an in range(1, 20):
            a = Fr(an, 20)
            k = kappa_lower(delta_gen, theta, a)
            if k is not None and (bestg is None or k > bestg[0]):
                bestg = (k, theta, a)
    need(bestg is not None and bestg[0] > Fr(1, 10), "general kappa > 0.1")
    print(f"any B >= p^m:       kappa >= {bestg[0].numerator * 10000 // bestg[0].denominator}/10000")
    print()
    print("Barrier eps_count >= kappa/(H_m + kappa) vs stock (t-g)/g = 2640/(512(l+3)) and "
          "abc eps ~ 2900/(512(l+3))")
    print(f"{'l':>3} {'m=2^l':>8} {'barrier x1e4':>13} {'stock count x1e4':>17} {'stock abc x1e4':>15} {'ratio':>6}")
    for l in range(0, 15):
        m = 2 ** l
        H = harmonic(m) if l <= 12 else None
        if H is None:
            # H_m <= ln m + 1 = l ln2 + 1
            H = l * l2hi + 1
        bar = kappa / (H + kappa)
        stock = Fr(2640, 512 * (l + 3))
        abc = Fr(2900, 512 * (l + 3))
        need(stock >= bar, f"stock respects barrier l={l}")
        ratio = stock / bar
        need(ratio < 6, f"stock within factor 6 of barrier l={l}")
        r100 = ratio.numerator * 100 // ratio.denominator
        print(f"{l:>3} {m:>8} {int(bar * 10000):>13} {int(stock * 10000):>17} {int(abc * 10000):>15} "
              f"{r100 // 100}.{r100 % 100:02d}")
    # consequence: eps_count <= eps forces H_m >= kappa/eps - kappa, i.e. m >= exp(kappa/eps - kappa - 1)
    print("=> m >= exp(kappa/eps - kappa - 1): the Witt length is exponential in 1/eps for ANY "
          "re-parametrisation of the count and ANY sharper tail bound.")
    print()


def main():
    part_b1()
    part_b2()
    part_b2b()
    part_b3()
    part_b4()
    print(f"checks passed: {PASSES[0]}, failed: {len(FAILS)}")
    for f in FAILS:
        print("FAIL:", f)
    if FAILS:
        sys.exit(1)
    print("ALL OK")


if __name__ == "__main__":
    main()
