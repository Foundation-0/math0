# Bell Number Periods and the 2-Adic Defect

The period of the Bell numbers modulo m, written a(m), behaves nothing like the period of a linear recurrence. For odd primes p the value a(p) = (p^p − 1)/(p − 1) was already known to Hall in 1934, and Hensel lifting gives a(p^s) = p^{s−1} · a(p) for the odd primes we tested. The prime 2 refuses to cooperate. What we find instead is a tower a(2^s) = 3 · 2^s for s ≥ 2, preceded by an exceptional jump a(2) = 3 → a(4) = 12 where the factor is 4 rather than the expected 2, and underlying both the tower and the jump is a period-3 defect law that we have not found stated in the literature we checked.

## The 2-adic tower and the defect law

For s ≥ 2 the minimal period modulo 2^s is exactly 3 · 2^s. The jump from s = 1 to s = 2 is anomalous: a(2) = 3 but a(4) = 12, a factor of 4 where doubling would predict 6. After that the tower settles into the regular pattern a(8) = 24, a(16) = 48, a(32) = 96, and so on.

The mechanism is a defect law with period 3 in the index n. For every s ≥ 2 and every n,

  v₂(B_{n + 3·2^s} − B_n) = s       if n ≡ 0 or 1 (mod 3)
  v₂(B_{n + 3·2^s} − B_n) ≥ s + 1   if n ≡ 2 (mod 3)

In other words, shifting by one full period 3·2^s changes the Bell number by exactly 2^s for two out of every three indices, and by at least 2^{s+1} for the remaining third. The pattern (1, 1, 0) repeats with period 3, and it is this pattern that forces the minimal period to be 3 · 2^s rather than 2^s: the defect at n ≡ 2 (mod 3) is strictly larger, so the sequence modulo 2^{s+1} does not repeat at shift 3·2^s for those indices, and the period must double. We verified this law for s = 2,…,8 over roughly 4 · 3 · 2^s consecutive indices each, both in the quotient ring and in exact integer arithmetic.

The Lean file certifies the base cases s = 2 and s = 3 directly: `bell_2adic_defect_s2` proves that B(n+12) ≡ B(n) (mod 4) for n < 12 while the mod-8 equality holds exactly when n ≡ 2 (mod 3), and `bell_2adic_defect_s3` proves the same shape one level up with 24 and 8 and 16.

## Odd primes lift regularly

For p ∈ {3, 5, 7, 11} and s ∈ {2, 3, 4} we certified a(p^s) = p^{s−1} · (p^p − 1)/(p − 1) by computing the exact order of x in the Galois ring (Z/p^sZ)[x]/(x^p − x − 1). The polynomial x^p − x − 1 is the Artin–Schreier polynomial; it has no root in F_p, so it is irreducible of degree p, and the Bell state vector is cyclic because its Hankel determinant is nonzero mod p. The first-layer defect (the analogue of a Wieferich prime) is nonzero for all four primes tested, which is why the lifting is regular rather than exceptional.

## Hankel determinants

For every prime p from 2 to 47 we computed the p × p Hankel determinant det(B_{i+j})_{0≤i,j<p} exactly using the Bareiss algorithm and confirmed it equals ∏_{k=0}^{p−1} k!. This identity is what makes the Bell state cyclic modulo p, and it is the reason the sequence minimal polynomial is exactly x^p − x − 1 rather than a proper divisor.

## OEIS A054767

The table below gives a(m) for m = 1,…,27 where computed, together with the coprime LCM law a(mn) = lcm(a(m), a(n)) for coprime m, n, which we verified on every applicable pair in the table.

| m | a(m) | m | a(m) | m | a(m) |
|---|------|---|------|---|------|
| 1 | 1 | 10 | 2343 | 20 | 9372 |
| 2 | 3 | 11 | 28531167061 | 24 | 312 |
| 3 | 13 | 12 | 156 | 25 | 3905 |
| 4 | 12 | 15 | 10153 | 27 | 117 |
| 5 | 781 | 6 | 39 | | |
| 7 | 137257 | 8 | 24 | | |
| 9 | 39 | | | | |

The closed forms we confirmed: a(2^s) = 3·2^s for s ≥ 2; a(3^s) = 13·3^{s−1}; a(5^s) = 781·5^{s−1}; a(7^s) = 137257·7^{s−1}; a(11^s) = 28531167061·11^{s−1}.

## Scope

Everything here is exact integer or finite-ring computation. No floating point, no randomness, no unproven conjectures. The Python script `verify_bell_periods.py` produces 61 certificate lines and exits nonzero on any failure. The Lean file `lean/BellPeriods.lean` proves six theorems by `decide` over the Bell triangle computed directly on `Nat` in pure `Init` (Lean 4.36.0), with zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`. The only axiom reported by `#print axioms` is `propext`.

The 2-adic defect law is, to our knowledge, not stated in the cited literature (Hall 1934; Williams 1945; Levine–Dalton 1962; Lunnon–Pleasants–Stephens 1979; Montgomery–Nahm–Wagstaff 2010). We flag it as a candidate novelty, not a established result; the evidence is computational up to s = 8 and exact for the base cases s = 2, 3 in Lean.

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
