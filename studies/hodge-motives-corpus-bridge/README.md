# Hodge theory and motives: exact bridges from the corpus

This study tests what corpus objects on disk say about Hodge theory and Grothendieck's motives, and records where the vocabulary fails. Proofs are in `MANUSCRIPT.md`; a condensed summary is in `STUDY_REPORT.md`. The tag N1_prov means the statement was not found in a short, non-systematic literature search. No priority is claimed and nothing here has been refereed.

## Main results

**Theorem 3 (N1_prov).** A smooth projective threefold over an algebraically closed field whose cubic form on divisor classes matches that of J₃(K) for K = ℝ, ℂ, ℍ or 𝕆 has nef canonical class, and ν(K_X) equals the Jordan rank of K. Powers E³ of elliptic curves realise the ℝ, ℂ and (in characteristic p) ℍ cases.

**Theorem 4 (N1_prov).** No smooth complex projective threefold X with K_X ≡ 0 has the cubic form of the Albert algebra J₃(𝕆) and nef cone equal to the closed positive cone. A finite étale cover yields a simply connected Calabi-Yau threefold; integral divisor classes f(±m) of rank one have c₂-degree growing like m², contradicting the K3 fibration bound c₂ = 24. The smaller-nef-cone case stays open.

**Theorem 5.** Self-adjoint endomorphisms of a polarised motive under symmetrised composition satisfy Glennie's identity (N0). Two exact triples share all 20 intersection numbers of 1, A, B, C but have Q₈ = −4 and 0, so those 20 numbers cannot see G₈. The sharp bound det Γ₂(det Γ₃)²/2592 holds for every polarisation, conditional on the unit Glennie inequality imported from #530; that import is not reproved here.

**Theorem 6 (N1_prov for the identification).** For n unit vectors in ℝᵈ spanning distinct lines with |⟨xᵢ,xⱼ⟩| = 1/a, the Hodge index inequality on Eᵈ for L and Σxᵢxᵢᵗ gives exactly n ≤ R = d(a²−1)/(a²−d). For a ≥ 5, a ≤ d ≤ a²−2, R is also the optimum of the sign-symmetrised three-point programme with continuous equivariant positive semidefinite kernels of all degrees, proved with polynomial certificates.

The 27-entry Appendix A table at a = 7, d = 14 to 40 gives proved upper bounds below ⌊R⌋ in 16 dimensions, including d = 30 where 74 < 75. Earlier versions of the equiangular arguments are in #527.

**Theorems 7 and 8.** The invariant `pos(F, W)` is the multiset of −k−p, where m_ij is the Hodge-Deligne second difference (N0). On the E₇ domain, `pos(F, F̄)` = {±3, (±1)²⁷} both where the fixed form ±S polarises and where it does not, so it cannot detect positivity for that form. The comparison with `pos` is what this study adds (N1_prov).

**Known synthesis, verified exactly (N0).** Jordan product on classes equals cup product plus inverse Lefschetz map on divisor classes; Hodge index at the unit iff f₅ ≠ 0; boundary Hodge numbers of the E₇ domain; [E₆/P₁] − [F₄/P₄] = 𝕃⁸(1+𝕃⁴+𝕃⁸), with a count over 𝔽₂.

## Dropped and open

Scissors congruence is dropped. No matching operator was found in the corpus. Frobenius shortness is open. No map from Hodge or weight filtrations to that axiom is defined. The smaller-nef-cone Albert Calabi-Yau threefold case is open. Discrete Hodge decompositions and Lorentzian Gram matrices share words or signatures only.

## Verification

The verifier runs 140 checks in 18 groups, integers and fractions only. The mutation test kills 200 of 200 mutants with 0 survivors, 0 misattributed, 0 exception-only. Output is identical across three interpreter modes. Hashes are in `SHA256SUMS.txt`; run details are in `R4_RECEIPT.json`. The machine checks cover the finite algebra, not the cited geometry.

## Reproduce

```sh
python3 -I -B run_r4.py --check --jobs 2
sha256sum -c SHA256SUMS.txt
```

## Context

The breakthrough tracker for this line of work is #54.
