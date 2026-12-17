# Polycube excess 16 and the affine prime triple (6t+1, 8t+1, 12t+1)

For a face-connected polycube P of n unit cubes, write m = 6(vol(conv P) − n) for the sixfold hull excess. A recent manuscript shows that for n ≥ 12 the value m = 16 is missing from the hull-volume spectrum exactly when (n+3)/2, (n+5)/4 and (n+4)/3 are all prime, and n = 119 (primes 61, 31, 41) is the first such n, which contradicts the first clause of Kurz's Conjecture 3. This study strips the geometry away and asks what the arithmetic underneath actually is. The answer is a single affine prime triple: every exceptional n (a missing n, by the manuscript's bridge) has the form n = 24t − 1, and the three primes are 12t+1, 6t+1 and 8t+1. That triple has no congruence obstruction, its product is not a Carmichael number whenever 6t+1 is prime (which sets it apart from Chernick's (6t+1)(12t+1)(18t+1)), and its exact counts follow the Bateman–Horn prediction closely, with an observed/predicted ratio of 0.9989–1.0015 at t ≤ 10^7. Whether infinitely many such t exist is Dickson's conjecture for this triple, and nothing here proves it.

## Scope

| Claim | Status | Checked by |
| --- | --- | --- |
| Arithmetic dichotomy `Parameters(n) ⟺ ¬Exceptional(n)` for n ≥ 12 | Kernel-checked in the source manuscript (Lean); re-verified here by a literal five-disjunct sweep of [12, 10^6] with 0 mismatches and 279 exceptional n | `verify_polycube_prime_triples.py` |
| Exceptional n are exactly n = 24t − 1 with 6t+1, 8t+1, 12t+1 prime, and t ≢ 1 (mod 3) | **Unconditional** (CRT and exact polynomial identities) | verifier, Section 1–2 |
| Local densities ν₂ = 0, ν₃ = 1, ν_p = 3 for p ≥ 5, so the triple is admissible; every triple (at+1, bt+1, ct+1) is admissible | **Unconditional** | verifier, Section 3 (all 9592 primes ≤ 10^5) |
| Singular series S = 8 · (9/4) · ∏_{p≥5} p²(p−3)/(p−1)³ ∈ [11.432678904385404, 11.433021899615659] | **Unconditional** (exact rational partial product to 10^5 plus a proved tail bound) | verifier, Section 4 |
| (6t+1)(8t+1)(12t+1) is not Carmichael whenever 6t+1 is prime; Chernick's (6,12,18) family is Carmichael whenever its factors are prime | **Unconditional** | verifier, Section 5 |
| Exact counts: 3556 hits for t ≤ 10^6, 22940 for t ≤ 10^7; 49 / 279 / 1767 / 11234 exceptional n up to 10^5 / 10^6 / 10^7 / 10^8 (these are missing n only through Theorem 0 [M]) | **Unconditional** (finite exact sieve) | verifier, Section 6; `extend_counts_1e7.py` |
| Rigorous bounds on S · ∫₁^T dt / (ln(6t+1) ln(8t+1) ln(12t+1)) | **Unconditional** as bounds on a number (fixed-point integer Darboux sums, no floats) | verifier, Section 7; extension |
| That those bounds predict the count; ratio 0.9952–0.9981 at T = 10^6 and 0.9989–1.0015 at T = 10^7 (decimals rounded outward: lower ends down, upper ends up) | **Conditional** (Bateman–Horn / Hardy–Littlewood heuristic, reported and never used as a pass/fail gate) | same |
| Infinitely many exceptional n, i.e. infinitely many prime triples (missing n by Theorem 0 [M]) | **Conditional** (Dickson 1904, Bateman–Horn 1962); open | none |
| Geometric bridge: the five box families exactly realize the excess-16 spectrum | Manuscript result, cited and not re-proved here | none |

## What is new here and what is not

**N0 (taken as input):** the geometric classifier and the Lean theorem `parameter_iff` from the manuscript, the first gap at 119, the count of 49 exceptions below 10^5, and the classical results of Korselt, Chernick, Dickson and Bateman–Horn.

**N1 (derived and checked here):** the reduction to n = 24t − 1 with the mod-3 refinement, the exact local densities and the general admissibility of +1 triples, the certified enclosure of the singular series, the not-Carmichael obstruction (Q = 288t² + 108t + 13 ≡ 1 mod 3 and mod 4) together with the sharp contrast to Chernick, exact counts up to t ≤ 10^7, and rigorous bounds on the prediction integral. Each of these is elementary, so we claim them as new to this repository and fully certified, not as new to the literature.

## Reproduce

```bash
cd studies/polycube-excess-prime-triples
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  PYTHONDONTWRITEBYTECODE=1 python3 ${flags} verify_polycube_prime_triples.py
done
PYTHONDONTWRITEBYTECODE=1 python3 -I -B extend_counts_1e7.py
sha256sum -c SHA256SUMS
```

The verifier uses only the standard library and Python ≥ 3.11. It runs 50 checks in about 6 s, and every check goes through a counting `check()` rather than `assert`, so `-O` cannot silence one. It rewrites `POLYCUBE_PRIME_TRIPLES_CERT.json` deterministically, which means `sha256sum -c` afterwards confirms the run reproduced the committed certificate byte for byte. The extension sieves to 12·10^7 + 1 (about 250 MiB, about 5 s) and rewrites `POLYCUBE_PRIME_TRIPLES_1E7.json` the same way. Section 8 holds six negative controls (excess 16 changed to 15, t = 4 treated as a hit, ν₃ changed to 0, 143 treated as exceptional, a Korselt divisibility at t = 5, a wrong product expansion). Each one evaluates a fixed false statement and checks that it is rejected. They do not edit the verifier source, so they test the checking logic on known-false inputs and are not a mutation test of the script.

## Files

- `THEOREMS_AND_PEEL.md`: statements and proofs, followed by the why-ladder down to the open conjecture.
- `FUTURE_BACK_UNLOCKS.md`: what is reusable and what stays open.
- `verify_polycube_prime_triples.py` and `POLYCUBE_PRIME_TRIPLES_CERT.json`: the main exact verifier and its certificate.
- `extend_counts_1e7.py` and `POLYCUBE_PRIME_TRIPLES_1E7.json`: the t ≤ 10^7 extension and the 10^7 prediction bounds.
- `SHA256SUMS`

## References

- Missing-volume manuscript and Lean file `MissingVolume.lean` (`Parameters`, `Exceptional`, `parameter_iff`): <https://github.com/mgpai22/math>, `math-sprint/results/missing-119`.
- S. Kurz, arXiv:2612.18485v1, Part II §II.6, Conjecture 3.
- A. Korselt (1899); J. Chernick, *On Fermat's simple theorem*, Bull. AMS 45 (1939).
- L. E. Dickson, *A new extension of Dirichlet's theorem on prime numbers*, Messenger of Math. 33 (1904).
- P. T. Bateman and R. A. Horn, *A heuristic asymptotic formula concerning the distribution of prime numbers*, Math. Comp. 16 (1962).
