"""Round 2 independent oracle. Zero shared code with the Round 1 verifiers.

Every quantity is recomputed from the definitions with a different algorithm:
  * continuant periods by divisor scan (not KMP), plus direct checks of the
    reflection identity and the integral defect recursion used in the proof;
  * Franel valuations by direct math.comb rows and pow (not the half-row walk);
  * polygonal covers by a fresh sumset table and the dual gaps by literal
    triple-sum enumeration (not the base-set membership trick).
Standard library only, exact integers, no asserts, deterministic stdout.
"""
from math import comb, gcd
import json


def need(cond, *tag):
    if not cond:
        raise ArithmeticError(tag)


def nu(x, p):
    if x == 0:
        return 10 ** 9
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def divisors(n):
    ds = []
    i = 1
    while i * i <= n:
        if n % i == 0:
            ds.append(i)
            if i * i != n:
                ds.append(n // i)
        i += 1
    return sorted(ds)


def least_period(word, period):
    # word is one full known period; least period divides it.
    for p in divisors(period):
        if all(word[(i + p) % period] == word[i] for i in range(period)):
            return p
    return period


def continuants():
    counts = {"slope_modulus": 0, "reflection_steps": 0, "defect_cases": 0}
    plan = [(n, c) for n in range(1, 121) for c in range(n)]
    plan += [(n, 1) for n in range(121, 513)]
    for n, c in plan:
        L = n // gcd(n, c)
        a = [0, 1 % n]
        for i in range(1, 2 * L):
            a.append((c * i * a[i] + a[i - 1]) % n)
        # reflection identity at center L, checked step by step
        for j in range(1, L):
            dj = (a[L + j] - a[L - j]) % n
            djm = (a[L + j - 1] - a[L - j + 1]) % n
            djp = (a[L + j + 1] - a[L - j - 1]) % n
            rhs = (c * (L + j) * dj + djm + 2 * c * L * a[L - j]) % n
            need(djp == rhs, "reflect", n, c, j)
            counts["reflection_steps"] += 1
        need(a[2 * L - 1] == 1 % n, "mirror_endpoint")
        e = [a[2 * i] for i in range(L)]
        A = least_period(a, 2 * L)
        E = least_period(e, L)
        if L % 2:
            short = (a[L] == 0 and a[(L + 1) % (2 * L)] == 1 % n)
            need(E == L, "oddE", n, c)
            need(A == (L if short else 2 * L), "oddA", n, c)
        else:
            D = 8 if c % 2 else 4
            short = L % D == 0
            need(A == (L if short else 2 * L), "evenA", n, c)
            need(E == (L // 2 if short else L), "evenE", n, c)
        counts["slope_modulus"] += 1
    # integral defect recursion d_j and the d_{t-1} even claim when 16 | N (c=1)
    for n in range(16, 513, 16):
        t = n // 4
        a = [0, 1]
        for i in range(1, 2 * t + 2):
            a.append(i * a[i] + a[i - 1])
        need(a[t] % 2 == 0, "at_even", n)
        d = [0, a[t] // 2]
        for j in range(1, t):
            d.append((t + j) * d[j] + d[j - 1] + a[t - j])
        for j in range(t):
            need(2 * t * d[j] == a[t + j] - a[t - j], "defect_int", n, j)
            counts["defect_cases"] += 1
        need(d[t - 1] % 2 == 0, "defect_even", n)
        need(a[2 * t - 1] % (4 * t) == 1, "defect_concl", n)
    print("continuants", json.dumps(counts, sort_keys=True), flush=True)


def franel_row(n):
    return [comb(n, k) for k in range(n + 1)]


def franel_odd():
    cases = 0
    for p in (3, 5, 7, 11, 13, 17):
        q = 1
        while p ** q <= 500:
            P = p ** q
            n = P - 1
            row = franel_row(n)
            rs = set(range(2, 26, 2))
            rs |= {p + 1, p ** 2 + 1, p ** 3 + 1, 2 * p, 2 * p ** 2}
            for r in sorted(rs):
                if r < 2 or r % 2:
                    continue
                F = sum(pow(b, r, p ** (q + nu(r - 1, p) + 3)) for b in row)
                want = q + nu(r - 1, p)
                got = nu(F, p)
                need(got == want, "odd", p, q, r, got, want)
                cases += 1
            q += 1
    print("franel_odd", json.dumps({"cases": cases}, sort_keys=True), flush=True)


def franel_two():
    diff_cases = 0
    jump_cases = 0
    cert = {}
    for q in range(5, 13):
        n = 2 ** q - 1
        h = 3 * q - 2
        row = franel_row(n)
        V = 3 * q + 22
        M = 1 << V
        # difference formula for distinct u,v
        Fs = {}
        for u in range(0, 21):
            Fs[u] = sum(pow(b, 2 * u + 1, M) for b in row) % M
        for u in range(0, 21):
            for v in range(0, u):
                d = (Fs[u] - Fs[v]) % M
                want = h + nu(u - v, 2)
                need(nu(d, 2) == want, "diff", q, u, v, nu(d, 2), want)
                diff_cases += 1
        # direct S_j certificate (full row, not half-row)
        W = h + (q + 6).bit_length() + 6
        MW = 1 << W
        red = [b % MW for b in row]
        S = []
        for j in range(0, q + 7):
            S.append(sum(a * pow((a * a - 1) % MW, j, MW) for a in red) % MW)
        need(nu(S[1], 2) == h, "S1val", q)
        need((S[1] >> h) % 8 == 1, "S1mod8", q)
        need(nu(S[2], 2) == h + 2, "S2val", q)
        need((S[2] >> h) % 16 == 12, "S2mod16", q)
        for j in range(3, q + 5):
            need(nu(S[j], 2) >= h + 3 + (j.bit_length() - 1), "Sj", q, j)
        for j in range(q + 5, q + 7):
            need(nu(S[j], 2) >= 3 * j + 1, "Sjtail", q, j)
        cert[q] = {"S1_mod8": (S[1] >> h) % 8, "S2_mod16": (S[2] >> h) % 16}
        # F(2^m+1) jump formula for q<=8 (resolve n+2)
        if q <= 8:
            T = 2 ** q - 3 * q + 2
            Vj = n + 3
            Mj = 1 << Vj
            for m in sorted({1, 2, 3, T - 1, T, T + 1, n - 1, n, n + 1}):
                if m < 1:
                    continue
                F = sum(pow(b, (1 << m) + 1, Mj) for b in row) % Mj
                want = n + 2 if m == T else min(n, 3 * q + m - 3)
                got = nu(F, 2)
                need(got == want, "jump", q, m, got, want)
                jump_cases += 1
    print("franel_two", json.dumps({"diff_cases": diff_cases, "jump_cases": jump_cases,
                                   "cert": cert}, sort_keys=True), flush=True)


def franel_boundary():
    out = {}
    for q in (2, 3, 4):
        n = 2 ** q - 1
        h = 3 * q - 2
        row = franel_row(n)
        M = 1 << (h + 8)
        S1 = sum(b * (b * b - 1) for b in row)
        S2 = sum(b * (b * b - 1) ** 2 for b in row)
        out[q] = {"n": n, "h": h, "nu2_S1": nu(S1, 2),
                  "S1_over_2h_mod8": (S1 // (1 << h)) % 8 if nu(S1, 2) >= h else None,
                  "nu2_S2": nu(S2, 2),
                  "F3": sum(b ** 3 for b in row),
                  "nu2_F3": nu(sum(b ** 3 for b in row), 2)}
    print("franel_boundary", json.dumps(out, sort_keys=True), flush=True)


def P(j, x):
    return x + (j - 2) * x * (x - 1) // 2


def vals(j, B):
    out = []
    x = 0
    while P(j, x) <= B:
        out.append(P(j, x))
        x += 1
    return out


def polygonal():
    CERTS = {
        5: (923,
            [10, 11, 19, 20, 21, 25, 32, 33, 34, 38, 43, 46, 60, 65, 68, 75, 81, 84, 96,
             109, 134, 150, 154, 158, 227, 234, 243, 252, 273, 285, 286, 319, 361, 399,
             414, 439, 490, 571, 839, 923],
            [(3, 27), (3, 42), (3, 21), (3, 43), (3, 47), (3, 53), (4, 42), (4, 17),
             (4, 19), (3, 46), (4, 29), (4, 30), (4, 32), (5, 13), (3, 39), (3, 49),
             (8, 17), (9, 12), (9, 10), (3, 38), (3, 62), (5, 18), (7, 8), (6, 19),
             (5, 16), (5, 15), (10, 19), (7, 18), (3, 63), (10, 15), (5, 21), (8, 11),
             (10, 12), (9, 9), (3, 54), (3, 58), (5, 14), (3, 36), (3, 48), (10, 11)]),
        7: (1722,
            [10, 11, 12, 21, 30, 42, 45, 50, 51, 58, 61, 66, 73, 78, 108, 129, 152, 156,
             195, 211, 220, 274, 367, 923, 1722],
            [(3, 63), (3, 48), (3, 32), (3, 50), (5, 5), (5, 7), (3, 41), (3, 47),
             (5, 12), (5, 10), (4, 29), (4, 16), (3, 46), (6, 11), (3, 28), (4, 41),
             (4, 25), (4, 22), (4, 15), (6, 13), (10, 14), (9, 11), (7, 8), (7, 17),
             (4, 18)]),
    }
    SURV = {
        5: ({(3, k) for k in list(range(3, 21)) + [22, 24, 25, 28, 29, 30, 32, 37, 57]} |
            {(4, k) for k in list(range(4, 14)) + [15, 16, 18] + list(range(20, 26)) +
             [27, 28, 31, 33, 34]} |
            {(5, k) for k in list(range(6, 13)) + [20]} |
            {(6, k) for k in range(7, 11)} | {(7, 9), (7, 11), (8, 10), (9, 11)}),
        7: ({(3, k) for k in list(range(3, 20)) + list(range(21, 25)) +
             [26, 27, 29, 30, 34, 35, 36, 37, 38, 40, 43]} |
            {(4, k) for k in list(range(4, 12)) + [13, 14, 17, 19, 20, 23, 26, 38]} |
            {(5, 6), (5, 9), (6, 7), (8, 9)}),
    }
    summary = {}
    for m, (B, tests, dual) in CERTS.items():
        G = sorted({P(m, z) for z in range(-B, B + 1) if 0 <= P(m, z) <= B})
        Sj = {j: vals(j, B) for j in range(3, 11)}
        # fresh sumset table: Tj = G + Sj capped at B, as a boolean bytearray
        Tj = {}
        for j in range(3, 11):
            tab = bytearray(B + 1)
            for g in G:
                for x in Sj[j]:
                    s = g + x
                    if s > B:
                        break
                    tab[s] = 1
            Tj[j] = tab
        survivors = set()
        pairs = 0
        for j in range(3, 11):
            tab = Tj[j]
            for k in range(j, B + 2):
                pairs += 1
                Sk = vals(k, B)
                if all(any(tab[t - y] for y in Sk if y <= t) for t in tests):
                    need(all(any(tab[t - y] for y in Sk if y <= t) for t in range(B + 1)),
                         "falsepass", m, j, k)
                    survivors.add((j, k))
        need(survivors == SURV[m], "survivors", m, survivors ^ SURV[m])
        # dual gaps by literal triple-sum enumeration
        blocked = set()
        for (j, k) in dual:
            rep = set()
            for g in G:
                for x in vals(j, B):
                    if g + x > B:
                        break
                    for y in vals(k, B):
                        s = g + x + y
                        if s > B:
                            break
                        rep.add(s)
            gaps = set(range(B + 1)) - rep
            need(gaps, "nonempty", m, j, k)
            need(gaps.isdisjoint(blocked), "disjoint", m, j, k)
            need(len(gaps & set(tests)) == 1, "incidence", m, j, k)
            if (j, k) == (3, 39 if m == 5 else 46):
                need(gaps == {B}, "endpoint", m, j, k)
            blocked |= gaps
        need(len(tests) == len(dual), "size", m)
        summary[m] = {"prefix": B, "pairs": pairs, "survivors": len(survivors),
                      "optimum": len(dual), "disjoint_gap_union": len(blocked)}
    print("polygonal", json.dumps(summary, sort_keys=True), flush=True)


if __name__ == "__main__":
    continuants()
    franel_odd()
    franel_two()
    franel_boundary()
    polygonal()
    print("ROUND2_ORACLE_OK", flush=True)
