# Bell Number Periods and the 2-Adic Defect

The period of the Bell numbers modulo m, written a(m), behaves nothing like the period of a linear recurrence. For a prime p the Touchard congruence B_{n+p} ≡ B_n + B_{n+1} (mod p) makes a(p) divide (p^p − 1)/(p − 1); we check that equality holds for p = 2, 3, 5, 7, 11. For odd primes p ≤ 11 and the exponents we could compute we observe a(p^s) = p^{s−1} · a(p). The prime 2 refuses to cooperate. What we find instead is a tower a(2^s) = 3 · 2^s, certified for 2 ≤ s ≤ 8, preceded by an exceptional jump a(2) = 3 → a(4) = 12 where the factor is 4 rather than the expected 2, and a period-3 defect law that we have not found stated in the literature we checked. The tower and the defect law are **conjectures for general s**: each is proved below for the individual values s ≤ 8 only.

## What is proved and what is conjectured

* **Proved, for each listed modulus m (all n ≥ 0).** The exact minimal period of B_n mod m, for the moduli printed as `BELL_PERIOD` lines by the script (m ≤ 27 with a table entry, 2^s up to 256, and 49, 81, 121, 125, 343, 625, 1331, 2401). The proof is a finite computation plus the recurrence lemma below.
* **Proved, for each s = 2,…,8 separately (all n ≥ 0).** The defect law below. The script checks it on n < 2^{s+1} + 3 and the lemma extends it to every n.
* **Conjecture (open).** The defect law for every s ≥ 2, and hence the tower a(2^s) = 3 · 2^s for every s ≥ 2 (the law at level s together with a(2^s) = 3 · 2^s implies a(2^{s+1}) = 3 · 2^{s+1}, see the mechanism below; neither statement is proved for all s). Likewise a(p^s) = p^{s−1} · a(p) for odd primes is only observed: it is certified from Bell numbers for p^s ∈ {9, 27, 81, 25, 125, 625, 49, 343, 2401, 121, 1331}, not beyond.

### Recurrence lemma

Let L be the linear functional on Z[x] with L(x^n) = B_n. From B_{n+1} = Σ_j C(n,j) B_j we get L(x · g(x)) = L(g(x+1)) for every polynomial g, hence by induction L((x)_k · g(x)) = L(g(x+k)), where (x)_k = x(x−1)⋯(x−k+1). For k = m every coefficient of g(x+m) − g(x) is divisible by m, so with G_m = (x)_m − 1 we get L(G_m · g) ≡ 0 (mod m) for all g. In words: B_n mod m satisfies a monic linear recurrence of order m with unit constant term, so B_n mod m is determined by any m consecutive terms and is purely periodic, and any statement that is itself a linear-recurrence statement holds for all n once it holds on a finite window. This is used in `verify_bell_periods.py` (functions `certify_bell_period` and `certify_two_adic_law_all_n`).

## The 2-adic tower and the defect law

For 2 ≤ s ≤ 8 the minimal period modulo 2^s is exactly 3 · 2^s. The jump from s = 1 to s = 2 is anomalous: a(2) = 3 but a(4) = 12, a factor of 4 where doubling would predict 6. After that the tower follows the regular pattern a(8) = 24, a(16) = 48, a(32) = 96, …, a(256) = 768.

The defect law, with P = 3·2^s: for 2 ≤ s ≤ 8 and every n ≥ 0,

  v₂(B_{n + 3·2^s} − B_n) = s       if n ≡ 0 or 1 (mod 3)
  v₂(B_{n + 3·2^s} − B_n) ≥ s + 1   if n ≡ 2 (mod 3)

In other words, shifting by 3·2^s changes the Bell number by exactly 2^s (up to an odd factor) for two out of every three indices, and by at least 2^{s+1} for the remaining third. **Whether this holds for every s ≥ 2 is open**; we have proved it for each s ≤ 8 separately, and checked it directly on n < 4 · 3 · 2^s + 12 in the quotient ring Z/2^{s+2} for s = 2,…,8, and in exact integer arithmetic on n < 4 · 3 · 2^s for s = 2,…,6 only.

Mechanism (conditional on the law at level s). The factor 3 comes from a(2) = 3, which forces 3 | a(2^s). At n ≡ 0, 1 (mod 3) the valuation is exactly s, so the shift 3·2^s is *not* a period mod 2^{s+1} (for s = 2, n = 0: B_12 − B_0 = 4213596 ≡ 4 mod 8). At n ≡ 2 (mod 3) the valuation is at least s + 1, so there the shift 3·2^s does repeat mod 2^{s+1}. Adding two consecutive shifts, B_{n+2P} − B_n = (B_{n+2P} − B_{n+P}) + (B_{n+P} − B_n), with n and n + P in the same class mod 3: in the classes n ≡ 0, 1 the two terms each have valuation exactly s, so their sum has valuation at least s + 1, and in the class n ≡ 2 both have valuation at least s + 1. So 3·2^{s+1} is a period mod 2^{s+1} in every class, while 3·2^s is not; since a(2^s) = 3·2^s divides a(2^{s+1}), this gives a(2^{s+1}) = 3·2^{s+1}. Hence if the law held for every s ≥ 2 the tower would follow by induction from a(4) = 12; the law itself is what remains unproved.

The Lean file contains only **finite checks**, not all-n statements: `bell_2adic_defect_s2` checks, for n < 24 (a full period of n ↦ B(n+12) − B(n) mod 8), that B(n+12) ≡ B(n) (mod 4) and that the mod-8 equality holds exactly when n ≡ 2 (mod 3); `bell_2adic_defect_s3` does the same at the next level with shift 24, moduli 8 and 16, and n < 48. The period theorems `bell_period_mod_{2,3,4,8}` check B(n+a) ≡ B(n) on the initial range n < a (resp. n < 9 for mod 2) and refute smaller shifts by witnesses; periodicity for all n is not proved in Lean and rests on the lemma above, which is used by the Python script, not formalized.

## Odd primes lift regularly

For p ∈ {3, 5, 7, 11} and s ∈ {2, 3, 4} the script computes the exact multiplicative order of x in the ring (Z/p^sZ)[x]/(x^p − x − 1) and finds p^{s−1} · (p^p − 1)/(p − 1). The polynomial x^p − x − 1 is irreducible over F_p by the Artin–Schreier theorem (a root α would give the p roots α + i, i ∈ F_p, and α ∉ F_p since α^p − α = 1 ≠ 0; so no proper factor exists). The Bell state vector is cyclic because its Hankel determinant is nonzero mod p. The first-layer defect (the analogue of a Wieferich prime) is nonzero for all four primes tested, which is what makes the ring order lift regularly.

**These are ring orders, not Bell periods.** Bell numbers mod p^s with s ≥ 2 do not satisfy B_{n+p} = B_n + B_{n+1} (mod 9: B_3 = 5 but B_0 + B_1 = 2), so they do not live in that ring, and we do not know a theorem identifying the Bell period with this ring order. What we do is compute a(p^s) from the Bell numbers themselves with the recurrence lemma (printed as `BELL_PERIOD` lines) and compare: the two agree at every modulus where both were computed (9, 27, 81, 25, 125, 625, 49, 343, 2401, 121, 1331; printed as `RING_VS_BELL`). Only for 11^4 = 14641 is the value a ring order alone (polynomial arithmetic of degree 14641 was not feasible here), so a(14641) = 37974983358191 rests on the observed agreement, not on a certificate.

## Hankel determinants

For every prime p from 2 to 47 we computed the p × p Hankel determinant det(B_{i+j})_{0≤i,j<p} exactly using the Bareiss algorithm and confirmed it equals ∏_{k=0}^{p−1} k!. This identity is what makes the Bell state cyclic modulo p, and it is the reason the sequence minimal polynomial is exactly x^p − x − 1 rather than a proper divisor.

## OEIS A054767

The table below gives a(m) for the listed m. Every entry is the minimal period of B_n mod m, certified from the Bell numbers themselves (the `BELL_PERIOD` lines of the script, via the recurrence lemma above); none is derived from other entries. The coprime LCM law a(mn) = lcm(a(m), a(n)) for coprime m, n follows from the Chinese remainder theorem; the script checks it on the composite entries 6, 10, 12, 15, 20, 24 as a consistency check between the independently certified values.

| m | a(m) | m | a(m) | m | a(m) |
|---|------|---|------|---|------|
| 1 | 1 | 10 | 2343 | 20 | 9372 |
| 2 | 3 | 11 | 28531167061 | 24 | 312 |
| 3 | 13 | 12 | 156 | 25 | 3905 |
| 4 | 12 | 15 | 10153 | 27 | 117 |
| 5 | 781 | 6 | 39 | | |
| 7 | 137257 | 8 | 24 | | |
| 9 | 39 | | | | |

The closed forms certified from Bell numbers: a(2^s) = 3·2^s for 2 ≤ s ≤ 8; a(3^s) = 13·3^{s−1} for s ≤ 4; a(5^s) = 781·5^{s−1} for s ≤ 4; a(7^s) = 137257·7^{s−1} for s ≤ 4; a(11^s) = 28531167061·11^{s−1} for s ≤ 3. Beyond these ranges they are conjectural (a(11^4) is a ring order only, see above).

## Scope

Everything here is exact integer or finite-ring computation. No floating point, no randomness. The all-s statements (the defect law and the tower a(2^s) = 3·2^s for every s ≥ 2, and the lifting a(p^s) = p^{s−1}·a(p)) are **unproved conjectures**; what is proved is the list of individual cases stated at the top. The Python script `verify_bell_periods.py` produces 111 certificate lines and exits nonzero on any failure. The Lean file `lean/BellPeriods.lean` contains six theorems, each a finite check by `decide` over the Bell triangle computed directly on `Nat` in pure `Init` (Lean 4.36.0), with zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`; none of them states an all-n result. The only axiom reported by `#print axioms` is `propext`.

The 2-adic defect law is, to our knowledge, not stated in the cited literature (Hall 1934; Williams 1945; Levine–Dalton 1962; Lunnon–Pleasants–Stephens 1979; Montgomery–Nahm–Wagstaff 2010). We flag it as a candidate novelty, not an established result: it is proved here for each s ≤ 8 separately (script, all n, via the recurrence lemma), and checked on the finite ranges n < 24 (s = 2) and n < 48 (s = 3) in Lean.

## Reproducibility

```
# Python certificates (three invocations, identical output)
python3 -I -B verify_bell_periods.py
python3 -I -O -B verify_bell_periods.py
python3 -I -B -W error verify_bell_periods.py

# Lean kernel certificates
cd lean
lake build
lake env leanchecker --fresh BellPeriods
```
