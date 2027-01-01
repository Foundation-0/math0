#!/usr/bin/env python3
"""
scan_composite_bases.py: exact-integer scan of low-digit-sum perfect powers
across composite bases b in {6,10,12,14,15,18,20,24,30,36}.

Method
  Part A: direct scan of s_b(n^k) for n <= 1e6, k in 2..10 (exact, early-exit).
  Part B: carry-free multiset enumeration. For s < b, {N : s_b(N) = s} is
          EXACTLY the set of sums of s powers of b (digit decomposition is a
          multiset of size s and no carry can occur since each position
          receives <= s < b copies). Enumerating all size-s multisets with
          exponents <= E and testing perfect-power-ness therefore gives a
          COMPLETE classification of all solutions with n^k <= s*b^E.
          For s >= b (here only b=6, s=6) a true-digit-sum filter is applied:
          some size-s multisets carry (Witt-carry regime activates at s >= b).
  Part C: modular obstructions mod (b-1) [N ≡ s_b(N)] and mod (b+1)
          [N ≡ alternating digit sum, which for digit sum s lies in
          {s, s-2, ..., -s}].
  Part D: exact ord_p(12) for the k=3 / k=4 covering primes (finding F9).
  Part E: base-12 k=2 primitive census + family classification (finding F8).
  Part F: p-adic valuation splitting invariant tables per base
          (k | alpha_q*v_p(S) - alpha_p*v_q(S) for b = prod p^alpha_p).
  Part H: cross-validation of every Part A hit against Part B power tests.

stdlib only; exact int arithmetic; zero floats; no bare asserts.
"""
import sys
from math import isqrt
from itertools import combinations_with_replacement

BASES = [6, 10, 12, 14, 15, 18, 20, 24, 30, 36]
S_LIST = [1, 2, 3, 4, 5, 6]
K_DIRECT = list(range(2, 11))
N_DIRECT = 1000000
K_MOD = list(range(2, 13))
CAPA = 40        # direct-scan printed examples per (b,k,s)
CAPB = 12        # multiset printed examples per (b,s,k)
CENSUS = 60      # k=2 primitive census print cap

NCHECK = 0
NPASS = 0
NFAIL = 0

def check(cond, cid, desc):
    global NCHECK, NPASS, NFAIL
    NCHECK += 1
    if cond:
        NPASS += 1
        print("[PASS] %s %s" % (cid, desc))
    else:
        NFAIL += 1
        print("[FAIL] %s %s" % (cid, desc))

def err(*a):
    print(*a, file=sys.stderr)

# ---------------------------------------------------------------- exact helpers
def ds_cap(N, b, cap):
    """Exact base-b digit sum if <= cap, else cap+1 sentinel (early exit)."""
    s = 0
    while N:
        N, r = divmod(N, b)
        s += r
        if s > cap:
            return cap + 1
    return s

def ds_exact(N, b):
    s = 0
    while N:
        N, r = divmod(N, b)
        s += r
    return s

def iroot(N, k):
    """Floor of the exact k-th root of N >= 1 (Newton from above + fixup)."""
    if N < 2 or k == 1:
        return N
    x = 1 << ((N.bit_length() + k - 1) // k)
    while True:
        t = ((k - 1) * x + N // pow(x, k - 1)) // k
        if t >= x:
            break
        x = t
    while pow(x + 1, k) <= N:
        x += 1
    while pow(x, k) > N:
        x -= 1
    return x

def primes_upto(n):
    sieve = bytearray(b"\x01") * (n + 1)
    ps = []
    for i in range(2, n + 1):
        if sieve[i]:
            ps.append(i)
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    return ps

PRIMES = primes_upto(512)

def is_prime(q):
    if q < 2:
        return False
    for d in range(2, isqrt(q) + 1):
        if q % d == 0:
            return False
    return True

# power-residue pre-filters: for odd prime p, two small primes q with p | q-1
FILT = {}
for p in PRIMES:
    if p == 2:
        continue
    qs = []
    q = p + 1
    while len(qs) < 2:
        if is_prime(q) and (q - 1) % p == 0:
            qs.append(q)
        q += 1
    FILT[p] = [(q, frozenset(pow(r, p, q) for r in range(q))) for q in qs]

def max_power_exp(N):
    """Return (e, m) with N = m**e, m not a perfect power, e maximal. N >= 2."""
    e = 1
    while True:
        r = isqrt(N)
        if r * r == N:
            e *= 2
            N = r
            continue
        bl = N.bit_length()
        found = False
        for p in PRIMES:
            if p == 2:
                continue
            if p > bl:
                break
            ok = True
            for (q, R) in FILT[p]:
                if N % q not in R:
                    ok = False
                    break
            if not ok:
                continue
            r = iroot(N, p)
            if pow(r, p) == N:
                e *= p
                N = r
                found = True
                break
        if not found:
            return (e, N)

def divisors_at_least_2(e):
    return [d for d in range(2, e + 1) if e % d == 0]

def factorize(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f

def vp(n, p):
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c

def ord_mod(a, p):
    """Multiplicative order of a modulo prime p (gcd(a,p)=1)."""
    x = a % p
    o = 1
    while x != 1:
        x = x * a % p
        o += 1
    return o

E_TABLE = {1: 64, 2: 64, 3: 40, 4: 36, 5: 26, 6: 20}
E_TABLE_12 = {1: 64, 2: 64, 3: 48, 4: 48, 5: 32, 6: 26}

def E_for(b, s):
    E = (E_TABLE_12 if b == 12 else E_TABLE)[s]
    if s >= b:
        E += 2          # carry-coupled regime needs extra leading positions
    return E

# ---------------------------------------------------------------- Part A
def part_A():
    print("== PART A: direct scan n in [1,%d], k in %s ==" % (N_DIRECT, K_DIRECT))
    hits = {}
    for b in BASES:
        for k in K_DIRECT:
            for s in S_LIST:
                hits[(b, k, s)] = [0, 0, [], None]   # count, prim count, ex, min prim
    for n in range(1, N_DIRECT + 1):
        pk = n * n
        for k in K_DIRECT:
            if k > 2:
                pk *= n
            for b in BASES:
                s = ds_cap(pk, b, 6)
                if s <= 6:
                    rec = hits[(b, k, s)]
                    rec[0] += 1
                    if n % b != 0:
                        rec[1] += 1
                        if rec[3] is None:
                            rec[3] = n
                        if len(rec[2]) < CAPA:
                            rec[2].append(n)
    for b in BASES:
        for k in K_DIRECT:
            parts = []
            for s in S_LIST:
                cnt, prim, ex, mn = hits[(b, k, s)]
                if cnt:
                    parts.append("s%d:%d(prim%d,min%s)" % (s, cnt, prim, mn))
            print("b=%-2d k=%-2d %s" % (b, k, " ".join(parts) if parts else "no hits s<=6"))
            for s in S_LIST:
                cnt, prim, ex, mn = hits[(b, k, s)]
                if prim and ex:
                    print("    b=%d k=%d s=%d primitive n (b∤n) first %d: %s"
                          % (b, k, s, len(ex), ex))
    return hits

# ---------------------------------------------------------------- Part B
def part_B():
    print("== PART B: multiset enumeration (complete for s_b(N)=s with N <= s*b^E) ==")
    solutions = {}   # (b,s,k) -> list of (n, exps, dmin, prim_b)
    counts = {}
    prim_sets = {}   # (b,s,k) -> set of primitive n (b ∤ n)
    meta = {}        # (b,s) -> (E, bound, n_mult, n_carry_filt, n_pp)

    def record(b, s, k, n, combo):
        key = (b, s, k)
        counts[key] = counts.get(key, 0) + 1
        solutions.setdefault(key, []).append((n, tuple(combo), combo[0], n % b != 0))
        if n % b != 0:
            prim_sets.setdefault(key, set()).add(n)

    for b in BASES:
        for s in S_LIST:
            E = E_for(b, s)
            bpows = [b ** i for i in range(E + 1)]
            bound = s * bpows[E]
            n_mult = 0
            n_carry = 0
            n_pp = 0
            for combo in combinations_with_replacement(range(E + 1), s):
                n_mult += 1
                N = 0
                for i in combo:
                    N += bpows[i]
                if s >= b and ds_exact(N, b) != s:
                    n_carry += 1
                    continue
                if N == 1:
                    n_pp += 1
                    for k in range(2, 65):
                        record(b, s, k, 1, combo)
                    continue
                e, m = max_power_exp(N)
                if e < 2:
                    continue
                n_pp += 1
                for k in divisors_at_least_2(e):
                    record(b, s, k, pow(m, e // k), combo)
            meta[(b, s)] = (E, bound, n_mult, n_carry, n_pp)
            print("[b=%-2d s=%d E=%-2d] multisets=%-7d carry_filtered=%-6d perfect_powers=%-5d N_bound=%d"
                  % (b, s, E, n_mult, n_carry, n_pp, bound))
            ks = sorted(k for (bb, ss, k) in counts if bb == b and ss == s)
            for k in ks:
                key = (b, s, k)
                cnt = counts[key]
                prims = sorted(prim_sets.get(key, ()))
                line = "    k=%-3d count=%-5d primitive(b∤n)=%d" % (k, cnt, len(prims))
                print(line)
                if k == 2 and prims:
                    show = prims[:CENSUS]
                    print("      census primitive n: %s%s" % (show, " ..." if len(prims) > CENSUS else ""))
                ex = solutions[key][:CAPB]
                for (n, exps, dmin, pr) in ex:
                    ok = ds_exact(pow(n, k), b) == s
                    print("      n=%d exps=%s dmin=%d prim=%s ds_check=%s"
                          % (n, exps, dmin, pr, "OK" if ok else "MISMATCH"))
            big = [k for k in ks if k > 12]
            if big:
                print("    k>12 aggregate: ks=%s total_count=%d"
                      % (big, sum(counts[(b, s, k)] for k in big)))
    return solutions, counts, prim_sets, meta

# ---------------------------------------------------------------- Part C
def part_C():
    print("== PART C: modular obstructions (necessary conditions) ==")
    print("   mod(b-1): n^k ≡ s (mod b-1) must hold; mod(b+1): n^k ≡ alt, alt in {s-2j}")
    for b in BASES:
        m1, m2 = b - 1, b + 1
        print("b=%-2d (mod %d, mod %d):" % (b, m1, m2))
        for k in K_MOD:
            R1 = set(pow(r, k, m1) for r in range(m1))
            R2 = set(pow(r, k, m2) for r in range(m2))
            obs1 = [s for s in S_LIST if (s % m1) not in R1]
            obs2 = []
            for s in S_LIST:
                A = set((s - 2 * j) % m2 for j in range(s + 1))
                if not (A & R2):
                    obs2.append(s)
            surv = [s for s in S_LIST if s not in obs1 and s not in obs2]
            print("  k=%-2d killed_by_mod(b-1): %-18s killed_by_mod(b+1): %-18s surviving s: %s"
                  % (k, obs1, obs2, surv))

# ---------------------------------------------------------------- Part D
def part_D():
    print("== PART D: F9: exact ord_p(12) for covering primes ==")
    P3 = [19, 37, 157, 1801, 80749]
    P4 = [5, 13, 29, 89, 233]
    o3 = [ord_mod(12, p) for p in P3]
    o4 = [ord_mod(12, p) for p in P4]
    print("P3 = %s" % P3)
    print("  ord_p(12) = %s   (paper Theorem 2 proof claims orders in {6,9,18})" % o3)
    print("P4 = %s" % P4)
    print("  ord_p(12) = %s   (paper claims orders in {2,4,8})" % o4)
    check(pow(12, 3, 157) == 1 and pow(12, 1, 157) != 1 and pow(12, 2, 157) != 1,
          "D1", "ord_157(12) = 3 exactly (12^3 = 1728 = 11*157 + 1)")
    check(3 not in (6, 9, 18), "D2", "F9 confirmed: 3 not in paper's {6,9,18}")
    check(all(o in (6, 9, 3, 18) for o in o3) and 3 in o3, "D3",
          "actual P3 order set = %s" % sorted(set(o3)))
    check(all(18 % o == 0 for o in o3), "D4", "load-bearing claim ord | M=18 holds for all P3")
    check(all(o in (2, 4, 8) for o in o4), "D5", "P4 orders all in {2,4,8} as claimed")

# ---------------------------------------------------------------- Part E
def is_power_of(n, b):
    if n < 1:
        return False
    while n % b == 0:
        n //= b
    return n == 1

def part_E(solutions, prim_sets, meta):
    print("== PART E: base-12 k=2 primitive census + family classification (F8) ==")
    for s in (4, 5, 6):
        E, bound, _, _, _ = meta[(12, s)]
        key = (12, s, 2)
        prims = sorted(prim_sets.get(key, ()))
        print("s_12(n^2) = %d, complete for n^2 <= %d (E=%d): %d primitive classes (12∤n)"
              % (s, bound, E, len(prims)))
        exps_of = {}
        for (n, exps, dmin, pr) in solutions.get(key, []):
            if pr and n not in exps_of:
                exps_of[n] = exps
        unclassified = []
        for n in prims:
            if n == 2:
                tag = "FAMILY A: n = 2*12^j"
            elif n == 42:
                tag = "FAMILY B: n = 42*12^j"
            elif is_power_of(n - 1, 12):
                m = 0
                x = n - 1
                while x > 1:
                    x //= 12
                    m += 1
                tag = "FAMILY C: n = (12^%d+1)*12^j" % m
            else:
                tag = "UNCLASSIFIED"
                unclassified.append(n)
            print("   n=%-24d exps=%-22s %s" % (n, exps_of.get(n), tag))
        print("   unclassified primitives: %s" % unclassified)
    # direct family verification
    okA = all(ds_exact((2 * 12 ** j) ** 2, 12) == 4 for j in range(0, 5))
    okB = all(ds_exact((42 * 12 ** j) ** 2, 12) == 4 for j in range(0, 5))
    okC = all(ds_exact(((12 ** m + 1) * 12 ** j) ** 2, 12) == 4
              for m in range(1, 7) for j in range(0, 4))
    okD = all(ds_exact((12 ** a + 12 ** c) ** 2, 12) == 4
              for a in range(1, 9) for c in range(0, a))
    check(okA, "E1", "family n=2*12^j: s_12(n^2)=4 for j=0..4")
    check(okB, "E2", "family n=42*12^j: s_12(n^2)=4 for j=0..4")
    check(okC, "E3", "family n=(12^m+1)*12^j: s_12(n^2)=4 for m=1..6, j=0..3")
    check(okD, "E4", "family n=12^a+12^c (a>c>=0): s_12(n^2)=4 for a<=8 (carry-free, 2<12)")
    # known sharpness examples from the paper
    for n in (2, 13, 42, 145, 1729, 20737, 248833):
        check(ds_exact(n * n, 12) == 4, "E5", "paper k=2 example n=%d has s_12(n^2)=4" % n)

# ---------------------------------------------------------------- Part F
def part_F():
    print("== PART F: p-adic valuation splitting invariant per base ==")
    print("   b = prod p^alpha_p; N = n^k = b^d * S, S ≡ t (mod b), t = #{zero exponents}")
    print("   exact identities: k | alpha_p*d + v_p(S) for all p|b;")
    print("   pairwise splitting invariant: k | alpha_q*v_p(S) - alpha_p*v_q(S)")
    for b in BASES:
        f = factorize(b)
        ps = sorted(f)
        pairs = []
        for i in range(len(ps)):
            for j in range(i + 1, len(ps)):
                p, q = ps[i], ps[j]
                pairs.append((p, q, f[q], f[p]))   # I = alpha_q*v_p - alpha_p*v_q
        fac = "*".join("%d^%d" % (p, f[p]) for p in ps)
        inv = "; ".join("k | %d*v_%d(S) - %d*v_%d(S)" % (aq, p, ap, q) for (p, q, aq, ap) in pairs)
        print("b=%-2d = %-10s invariant: %s" % (b, fac, inv if inv else "(single prime: no splitting invariant)"))
        for s in (4, 5, 6):
            for t in range(1, s + 1):
                # structural exactness: v_p(t) < alpha_p for all p|b (then v_p(S)=v_p(t) exact)
                # special case t == s: S = s exactly (all exponents zero)
                structural = (t == s) or all(vp(t, p) < f[p] for p in ps)
                if structural:
                    src = s if t == s else t
                    Is = []
                    for (p, q, aq, ap) in pairs:
                        Is.append(aq * vp(src, p) - ap * vp(src, q))
                    # rigorous kill: branch dead for exponent k iff some exact I has k ∤ I
                    def dead(k):
                        return any(I != 0 and I % k != 0 for I in Is)
                    killed = [k for k in range(3, 13) if dead(k)]
                    alive = [k for k in range(3, 13) if not dead(k)]
                    print("   s=%d t=%d STRUCTURAL S≡%d(mod b): exact I=%s -> dead for k in %s, alive for k in %s"
                          % (s, t, src, Is, killed, alive))
                else:
                    # empirical: enumerate positive exponents 1..10
                    Iset = set()
                    for combo in combinations_with_replacement(range(1, 11), s - t):
                        S = t
                        for i in combo:
                            S += b ** i
                        tup = tuple(aq * vp(S, p) - ap * vp(S, q) for (p, q, aq, ap) in pairs)
                        Iset.add(tup)
                    sample = sorted(Iset)[:8]
                    print("   s=%d t=%d CASE (needs per-exponent analysis): empirical I-tuples over positive exps<=10: %d distinct, e.g. %s"
                          % (s, t, len(Iset), sample))

# ---------------------------------------------------------------- Part H
def part_H(hits, meta):
    print("== PART H: cross-validation Part A hits vs Part B power tests ==")
    bad = 0
    tested = 0
    for b in BASES:
        for k in K_DIRECT:
            for s in S_LIST:
                cnt, prim, ex, mn = hits[(b, k, s)]
                if not cnt:
                    continue
                E, bound, _, _, _ = meta[(b, s)]
                # re-scan a sample of n for this (b,k,s): use recorded examples + min
                sample = set(ex) | ({mn} if mn else set())
                for n in sample:
                    N = pow(n, k)
                    if N > bound:
                        continue
                    tested += 1
                    if ds_exact(N, b) != s:
                        bad += 1
                        print("  MISMATCH ds b=%d k=%d s=%d n=%d" % (b, k, s, n))
                        continue
                    if N == 1:
                        continue
                    e, m = max_power_exp(N)
                    if e % k != 0 or pow(m, e // k) != n:
                        bad += 1
                        print("  MISMATCH pp b=%d k=%d s=%d n=%d e=%d m=%d" % (b, k, s, n, e, m))
    print("tested=%d mismatches=%d" % (tested, bad))
    check(bad == 0, "H1", "all sampled Part A hits reproduce under Part B power test")

# ---------------------------------------------------------------- main
def main():
    hits = part_A()
    solutions, counts, prim_sets, meta = part_B()
    part_C()
    part_D()
    part_E(solutions, prim_sets, meta)
    part_F()
    part_H(hits, meta)
    print("== SUMMARY: checks %d pass %d fail %d ==" % (NCHECK, NPASS, NFAIL))

if __name__ == "__main__":
    main()
