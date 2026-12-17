# Theorems and the why-ladder

Status tags: **[U]** proved here unconditionally (exact algebra, elementary number theory or a finite exact computation); **[M]** a manuscript result, cited and not re-proved; **[C]** conditional on a named open conjecture.

Throughout, A = (n+3)/2, B = (n+5)/4, C = (n+4)/3, and the manuscript's predicates are

- `Exceptional(n)`: A, B, C are prime integers;
- `Parameters(n)`: (n+4 = 4h, h ≥ 4) ∨ (n+6 = 4h, h ≥ 5) ∨ (n+3 = 2ab, a ≥ 2, b ≥ 3) ∨ (n+5 = 2ab, a, b ≥ 3) ∨ (n+4 = 3ab, a, b ≥ 3).

## Theorem 0 (bridge) [M]

For n ≥ 12, the sixfold excess m = 16 is realized by some n-cube polycube iff `Parameters(n)`. The arithmetic half, `Parameters(n) ⟺ ¬Exceptional(n)`, is kernel-checked in the manuscript as `parameter_iff`. At n = 119 the three values are 61, 31 and 41, and the hull volume 365/3 that would be needed satisfies 6(365/3 − 119) = 16.

*Check here:* the five disjuncts are tested literally, by divisor enumeration and without using the theorem being checked, on every n in [12, 10^6]. There are 0 mismatches, 279 exceptional n, and the first two are 119 and 839.

## Theorem 1 (the progression) [U]

`Exceptional(n)` with n ≥ 12 implies n = 24t − 1 for some t ≥ 1, and then

  n + 3 = 2(12t+1),  n + 5 = 4(6t+1),  n + 4 = 3(8t+1).

Conversely n = 24t − 1 is exceptional iff 6t+1, 8t+1 and 12t+1 are all prime, and this forces t ≢ 1 (mod 3).

*Proof.* Integrality of B and C gives n ≡ 3 (mod 4) and n ≡ 2 (mod 3). For n ≥ 12 we have B, C > 2, so primality makes them odd. B odd means n + 5 ≡ 4 (mod 8), so n ≡ 7 (mod 8), and C odd is automatic for odd n. By CRT, n ≡ 23 (mod 24). The three identities are polynomial identities in t. Finally, if t ≡ 1 (mod 3) then 8t+1 ≡ 0 (mod 3) and 8t+1 > 3. ∎

## Theorem 2 (local densities and admissibility) [U]

Let ν_p be the number of residues t mod p at which p divides (6t+1)(8t+1)(12t+1). Then ν₂ = 0, ν₃ = 1, and ν_p = 3 for every p ≥ 5, so ν_p < p for all p and the triple is admissible. More generally, every triple (at+1, bt+1, ct+1) with positive integer slopes is admissible.

*Proof.* All three forms are odd, so ν₂ = 0. Modulo 3, 6t+1 ≡ 12t+1 ≡ 1 and only 8t+1 vanishes, at t ≡ 1, so ν₃ = 1. For p ≥ 5 the roots −1/6, −1/8, −1/12 are pairwise distinct because the pairwise slope differences multiply to (6−8)(6−12)(8−12) = −48, which only 2 and 3 divide. For the general statement, t ≡ 0 is never a root because every constant term is 1, so ν_p ≤ min(3, p−1) < p. The bound is sharp in the sense that (2t+1, 2t+3, 2t+5) has ν₃ = 3 and is inadmissible. ∎

*Check here:* ν_p is computed directly for all 9592 primes p ≤ 10^5.

## Theorem 3 (singular series) [U]

  S = ∏_p (1 − ν_p/p)(1 − 1/p)^{−3} = 8 · (9/4) · ∏_{p≥5} p²(p−3)/(p−1)³,

and S ∈ [11.432678904385404, 11.433021899615659].

*Proof.* For p ≥ 5, writing u = p − 1, the factor equals 1 − 3/u² − 2/u³ ∈ (0, 1), so the partial products decrease, and the exact rational product over p ≤ 10^5 is an upper bound. Since ∏(1 − d_p) ≥ 1 − Σd_p, the tail over p > 10^5 loses at most Σ_{u≥P} (3/u² + 2/u³) ≤ 3/(P−1) + 1/(P−1)² with P = 10^5. The decimals come from exact integer long division. ∎

## Theorem 4 (not Carmichael) [U]

Let n(t) = (6t+1)(8t+1)(12t+1) = 576t³ + 216t² + 26t + 1, so n − 1 = 2t·Q with Q = 288t² + 108t + 13. For every t ≥ 1, none of 6t, 8t, 12t divides n − 1. Hence n(t) is not a Carmichael number whenever 6t+1 is prime, and in particular whenever all three factors are prime.

*Proof.* 6t | 2tQ ⟺ 3 | Q, 8t | 2tQ ⟺ 4 | Q, and 12t | 2tQ ⟺ 6 | Q. But Q ≡ 13 ≡ 1 both mod 3 and mod 4. If p = 6t+1 is prime, then p | n and p − 1 ∤ n − 1, so Korselt's criterion fails. ∎

Chernick's (6t+1)(12t+1)(18t+1) behaves the opposite way: it satisfies Korselt at all three factors whenever they are prime (checked for t ≤ 2000), so the residue Q ≡ 1 (mod 3) is precisely what separates the slopes (6, 8, 12) from (6, 12, 18). When 6t+1 is composite, no claim is made.

## Theorem 5 (exact counts) [U]

Let N(T) be the number of t ≤ T with 6t+1, 8t+1, 12t+1 all prime. Then N(10)=1, N(10²)=5, N(10³)=18, N(10⁴)=95, N(10⁵)=577, N(10⁶)=3556, N(10⁷)=22940, and the hits begin t = 5, 35, 51, 56, 96, … The number of exceptional n ≤ X is N(⌊(X+1)/24⌋), and by Theorem 0 [M] these are the missing n, which gives 49, 279, 1767 and 11234 for X = 10^5, 10^6, 10^7 and 10^8. Minimality of 119 is direct: t = 1, 2, 3, 4 fail at 9, 25, 25, 49. The value n = 143 is not missing because (143+4)/3 = 49 = 7².

## Prediction (bounds [U], meaning [C])

The verifier encloses I(T) = ∫₁^T dt / (ln(6t+1) ln(8t+1) ln(12t+1)) between Darboux sums on a geometric partition. Each logarithm is bounded by an atanh series with a proved tail and rounded outward in 60-bit fixed point, so the enclosure of S·I(T) is a theorem about a number. Reading that number as the expected count is the Bateman–Horn heuristic, which is **[C]**.

| T | N(T) | ratio N(T) / (S·I(T)), outward-rounded enclosure |
| --- | --- | --- |
| 10 | 1 | 0.3331–0.4792 |
| 10³ | 18 | 0.6662–0.6945 |
| 10⁴ | 95 | 0.8206–0.8303 |
| 10⁵ | 577 | 0.9554–0.9596 |
| 10⁶ | 3556 | 0.9952–0.9981 |
| 10⁷ | 22940 | 0.9989–1.0015 |

## The why-ladder

1. **What is missing?** The value m = 16 at n = 119, 839, 1223, … [M]
2. **Why three primality tests?** Removing the geometry leaves five box constructions. Even n always have one (n+4 = 4h or n+6 = 4h). For odd n those two fail, and each of the other three needs a quotient to be a composite integer: (n+3)/2 for the third, (n+5)/2 for the fourth, (n+4)/3 for the fifth. A test fails when its quotient is prime, and also when the quotient is not an integer, for instance when 3 does not divide n+4. The exact case split is the content of `parameter_iff` (Theorem 0), which is cited and not re-derived here. Its upshot is that all five fail together only when A, B and C are prime integers. [M], re-swept [U]
3. **Why n = 24t − 1?** Integrality and parity of the three quotients force the class 23 mod 24, and the quotients become the affine forms 12t+1, 6t+1, 8t+1 (Theorem 1). [U]
4. **Why can residues never rule the triple out?** The constant term 1 keeps t ≡ 0 free modulo every prime, so no finite sieve kills every t (Theorem 2). [U]
5. **Is it secretly a Carmichael family?** No. Q ≡ 1 (mod 3) blocks Korselt, and this is exactly where it parts from Chernick (Theorem 4). [U]
6. **Are there infinitely many gaps?** This is Dickson's conjecture for one admissible linear triple, and it is open. The counts and the Bateman–Horn agreement are evidence, not proof. [C]

The ladder ends at a classical open conjecture, and nothing new turned up along the way that was left unexamined. In that sense the peel reaches bedrock: every step above step 6 is proved or certified, and step 6 is a named problem outside current reach.

## Neighbouring questions, scoped honestly

- **Other excess values.** Only the m = 16 classifier is available. Theorem 2 shows that any excess whose arithmetic reduces to +1 triples meets no congruence obstruction, but deriving those triples needs the general geometric classifier, which is not done here.
- **Longer tuples.** For k forms a_i t + 1 the same argument gives ν_p ≤ min(k, p−1), so the local-density and singular-series machinery transfers unchanged, and infinitude remains a generalized Dickson question **[C]**.
- **Upper versus lower spectrum.** The lower-spectrum obstruction is the Boolean predicate "n ≡ 23 (mod 24) and the triple is prime". A residue filter that discards 119 is unsound, since 119 is a genuine gap.
- **Other transfers.** n + 3, n + 4, n + 5 are 2, 3 and 4 times the three primes, and the slopes give the Egyptian-fraction identity 1/6 + 1/8 + 1/12 = 3/8. Both are exact and both are cosmetic, and the substantive transfer is the Korselt contrast.
