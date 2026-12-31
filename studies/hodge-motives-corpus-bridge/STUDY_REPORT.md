# Corpus × Hodge theory and motives

**Outcome.** Two theorems about threefolds, an exact identification of a three-point semidefinite optimum with the Hodge index theorem, a self-contained table of bounds for equiangular lines, and a precise list of what our invariants cannot see. "N1_prov" means: not found in a short literature search. No priority is claimed and nothing is refereed. Proofs are in `MANUSCRIPT.md`.

## Theorems

1. **Full-cone obstruction (Theorem 4, using cited semiampleness).** No smooth complex projective threefold X with K_X ≡ 0 has the cubic form of J₃(𝕆) and nef cone equal to the closed positive cone.
   - *Why:* a finite étale cover π : X̃ → X is a simply connected Calabi–Yau threefold. For each positive integer m, after clearing denominators in f₁, f₂, w and q, take f(±m) = f₁ ± m·w + m²q·f₂ with the sign of larger c₂-degree. This class is integral of rank one, and c₂(X̃)·π\*f(±m) ≥ m²q·c₂(X̃)·π\*f₂ > 0. Using Lazić–Oguiso–Peternell [Proposition 2.2(ii)](https://arxiv.org/html/1601.01273v3), which makes this nef class semiample since its c₂-degree is positive, it gives a K3 fibration on X̃. This is an external geometric input.
   - *Contradiction:* the smooth K3 fibre has c₂-degree 24, and the primitive generator of its ray at most 24. The selected divisors have c₂-degree at most 24·|ℓ(π\*f₁)| for one fixed integral form ℓ, but it grows like m². (24 is not a bound for multiples: twice a fibre has 48.)
   - *Relevance:* this excludes the "ample cone = positive cone" version of a question discussed by Günaydin–Kidambi and raised more generally by Looijenga–Lunts. The case of a smaller nef cone stays **open**.
2. **Nef canonical class (Theorem 3, N1_prov).** Any smooth projective threefold over an algebraically closed field with the cubic form of J₃(ℝ), J₃(ℂ), J₃(ℍ) or J₃(𝕆) has K nef, and ν(K) is the Jordan rank of K. The powers E³ of elliptic curves realise ℝ, ℂ and (in characteristic p) ℍ cubic forms; all have K ≡ 0, not ν = 1, 2 or 3.
3. **Three-point optimum = Hodge index (Theorem 6).** Let a > 1 and 2 ≤ d < a². For n **unit vectors** in ℝᵈ spanning distinct lines, with |⟨xᵢ,xⱼ⟩| = 1/a for i ≠ j, the index inequality on Eᵈ for L and Σxᵢxᵢᵗ is exactly n ≤ R = d(a²−1)/(a²−d).
   - For a ≥ 5, a ≤ d ≤ a²−2, R is also the optimum of the sign-symmetrised three-point programme with continuous equivariant positive semidefinite kernels of all degrees. This is proved here for P with polynomial certificates. De Laat et al. [§5.1.2](https://arxiv.org/html/1812.06045v2) already report SDP equality in this range; no priority claim is made.
   - At a = 7 and d = 14,…,40 the proved upper bounds are 18 21 23 25 27 29 32 36 38 41 45 50 53 58 64 68 74 81 89 98 108 120 131 148 164 186 212. They are below ⌊R⌋ in **16** dimensions (14, 19, 20, 22, 23, 24, 26, 29, 30, 31, 32, 33, 36, 38, 39, 40) and equal to it in 11. So ⌊R⌋ exceeds the true maximum in at least 16. At d = 30: 74 against 75. Every entry is derived in Appendix A.
4. **Glennie and polarisations (Theorem 5).**
   - Self-adjoint endomorphisms of a polarised motive, with the symmetrised composition, always satisfy Glennie's identity (N0).
   - Two exact triples share all 20 intersection numbers of 1, A, B, C but have Q₈ = −4 and 0. So no inequality in these 20 numbers sees G₈. The cubic form on all of J does determine it.
   - The sharp bound det Γ₂(det Γ₃)²/2592 holds for every E in the positive cone of the algebraic Albert model, with Γ minus the Hodge–Riemann form (no geometric Albert-cubic realization is exhibited), **conditional** on the unit inequality below.
5. **Relative position (Theorems 7, 8).** `m_ij` is the Hodge–Deligne second difference (N0). With Wʲ = W_{−j}, `pos(F, W)` is the multiset of −k−p. `pos(F, F̄)` = {±3, (±1)²⁷} both where the fixed form ±S polarises and where it does not. It therefore cannot detect positivity for that form. That opposition does not imply polarisation is standard. The comparison with `pos` is what we add.

**Known synthesis, verified exactly (N0):** Jordan product on classes = cup product + inverse Lefschetz map on divisor classes; Hodge index at the unit ⇔ f₅ ≠ 0; boundary Hodge numbers of the E₇ domain; [E₆/P₁] − [F₄/P₄] = 𝕃⁸(1+𝕃⁴+𝕃⁸), with a count over 𝔽₂.

**What is separated.** Three examples: the exceptional triple (index (1,26), but G₈ ≠ 0); J₃(ℝ) at diag(1,−1,−1) (G₈ ≡ 0, but index (3,3)); 75 lines in dimension 30 (index inequality holds, no configuration). We do not claim that sign, Jordan identity and congruences are independent in general, nor that only congruences improve the index bound.

## Dependencies

| Item | Used in | Status |
|---|---|---|
| Unit Glennie inequality ‖G₈‖² ≤ det Γ₂(det Γ₃)²/2592 ([Theorem 4 of the merged study #530](https://github.com/Foundation-0/math0/blob/323051c19e1fa3bce2f65d9a3a5390bc61948aab/studies/j3o-f4-reduction-g8-vector/MANUSCRIPT.md); issue `math0#523`) | Theorem 5(c) only | **Imported, conditional.** Not independently reproved here. Not refereed |
| Equiangular bounds and three-point optimum (`math0#524`, `math0#527`) | Theorem 6(c), (d) | **Internal.** Proved in §6 and Appendix A |
| Classification of `ShtukaCondition` (door 5, Theorem 4.1) | none | **Not used.** Theorem 7(d) is proved from the quoted definition |
| Sharpness or attainment of the F₄-reduced bounds for G₈, Q₈ | none | **Not used.** Equality in Theorem 5(c) is an explicit triple |
| Literature: Beauville–Bogomolov, Miyaoka–Yau, Garibaldi–Petersson–Racine Remark 12.5, Lazić–Oguiso–Peternell Propositions 2.1, 2.2(ii), Kollár Main Theorem 1.1 | Theorems 3, 4 | Cited. Oguiso's original paper was not read directly |

## Rejected or left open

- Scissors congruence: **dropped**. No matching operator was found in `incentre-lattices`, `bayt-al-hikma` or `continuum`.
- Discrete Hodge decompositions and Lorentzian Gram matrices in `math0`: shared words or signatures only.
- `ShtukaCondition` against Griffiths transversality: the finite condition for all nearby pairs implies the infinitesimal one, not conversely. A continuous solution is zero because it vanishes outside a compact interval.
- Frobenius shortness: open. No map from Hodge or weight filtrations to that axiom is defined. A similitude S(φx,φy) = qS(x,y) has |eigenvalue|² = q if S is definite or φ preserves a Hodge structure polarised by S.
- The Rost invariant g₃ vanishes over ℝ and ℚ, so no statement of our corpus over these fields can see it. The motivic decomposition of Nikolenko–Semenov–Zainoulline needs an anisotropic variety that splits over a cubic extension.

## Next strikes

| # | Repo | Target | Kill gate | Scope |
|---|---|---|---|---|
| 1 | `math0` | Albert cubic on a Calabi–Yau threefold with smaller nef cone | one (lattice, c₂, cone) passing Riemann–Roch, contraction tests and c₂·g = 24/r on primitive g | N2 / N1 |
| 2 | `math0` | Degree-2 Hodge–Riemann (Gram₄) bound at a = 7, d = 30, n = 75 | exact feasible averaged point at n = 75 | N1 |
| 3 | `math0#523` | Do triple numbers with inverse-Lefschetz products determine Q₈²? | two triples, equal numbers, different Q₈² | N1 |
| 4 | `continuum` | Lean: `pos` is blind to signature, on dimension 14 | definitions need new axioms | N0 maths |
| 5 | `incentre-lattices` | Self-stress space as a Lefschetz primitive part | dimension differs from h₂ − h₁ | N0/N1 |

## Verification

- Verifier: 140 checks in 18 groups, integers and fractions only. Mutation test: 200 mutants, 0 survivors, 0 misattributed, 0 exception-only. 192 change a formula or input, 8 only a claimed value.
- `R4 PASS` in `-I -B`, `-I -O -B` and `-I -B -W error`. Hashes are in `SHA256SUMS.txt`, run details in `R4_RECEIPT.json`.
- The machine checks cover the finite algebra, not the cited geometry. **Review first:** Theorem 4, then Appendix A.
