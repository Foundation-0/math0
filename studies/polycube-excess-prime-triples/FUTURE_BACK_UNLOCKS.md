# Open directions and reusable pieces

## Reusable now (proved and certified here)

1. **Admissibility of +1 tuples.** Any tuple (a₁t+1, …, a_kt+1) with positive slopes has ν_p ≤ min(k, p−1), so no congruence ever kills it. Any classification whose arithmetic reduces to such a tuple inherits this immediately.
2. **The not-Carmichael residue.** For (6t+1)(8t+1)(12t+1), n − 1 = 2t(288t² + 108t + 13) and the quadratic is ≡ 1 mod 3 and mod 4. The same test (does the cofactor of n − 1 have a fixed nonzero residue against p − 1?) separates any slope triple from Chernick-type families in one line.
3. **Certified singular series.** An exact `Fraction` partial product combined with the tail bound 3/(P−1) + 1/(P−1)² gives a proved enclosure for any admissible linear triple with ν_p = 3 for large p. Changing the tail coefficients adapts it to k-tuples.
4. **Float-free Bateman–Horn bounds.** The fixed-point atanh logarithm with outward rounding and decreasing-integrand Darboux sums gives rigorous enclosures of ∫ dt / ∏ ln(a_i t + 1), at roughly a second per checkpoint.
5. **A regression truth table.** Any proposed classifier or cover for the excess-16 spectrum has to agree with 119 (gap), 143 (not a gap, since 49 = 7²) and 839 (second gap), and with the 279 exceptions in [12, 10^6].

## Open, and not claimed

- **Infinitude** of t with 6t+1, 8t+1, 12t+1 all prime (Dickson 1904; Bateman–Horn 1962). Counting further does not prove it.
- **The asymptotic** N(T) ~ S·I(T). The ratio at 10^7 is 0.9989–1.0015, which is consistent with it, and the convergence is empirical.
- **General excess m.** The geometric classifier exists only for m = 16. Deriving the arithmetic skeleton for other even m, and the m = 11 and m = 13 clauses of Kurz's conjectures, needs geometric input first. Once that input exists, the machinery above applies directly.
- **Higher-dimensional excess.** If d-dimensional analogues produce longer +1 tuples, admissibility is automatic and infinitude is again a generalized Dickson question.

## Natural next steps

- A small pure-`Init` Lean file stating Theorems 1, 2 and 4. All three are decidable residue arguments, so a constructive kernel check should be short.
- A table of certified singular series and prediction ratios across the other affine tuples that turn up in neighbouring problems.
