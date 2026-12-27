# Findings | December 26, 2026 Central

[Excavation and SOP-23 queue](FULL_EXCAVATION_REPORT.md) · [Proofs](conjecture_strike/PROOFS.md) · [Laver audit](laver_audit/AUDIT.md) · [Why-peel](SOP27_WHY_PEEL_CONJECTURES_LAVER.md)

## Three contributions for independent review
1. FC #12502. For a₀=0, a₁=1, aᵢ₊₁=i aᵢ+aᵢ₋₁ modulo N>0, the least period is N or 2N.
   The least period of a₂ᵢ is N/2 if 8 divides N, otherwise N. Reflection and two neighboring equations prove both conjectures.
   The general integer-slope theorem passed 131,328 slope/modulus tests through N=512. See the [Lean period proofs](lean4/Continuants.lean).
2. FC #12529. Put n=2^q−1, F(r)=Σ binom(n,k)^r. For 2≤q≤20 and distinct u,v≥0,
   ν₂(F(2u+1)−F(2v+1))=3q−2+ν₂(u−v). The [Lean proof](lean4/FranelValuations.lean) uses kernel-checked moments and a uniform tail bound.
   For m≥1, ν₂(F(2^m+1))=min(n,3q+m−3), except m=n−3q+3 gives n+2. At (q,m)=(5,19) it is 33, not 31.
   The fixed-threshold disproof has prior art. For odd p, n=p^q−1, every even r≥2 gives ν_p(F(r))=q+ν_p(r−1) by tail summation.
3. FC issue #9678. For generalized m-gonal plus two ordinary polygonal summands with 3≤j≤k, the exact minimum test counts
   reproducing the full prefixes 0…923 (m=5) and 0…1722 (m=7) are 40 and 25. Disjoint gap families prove optimality.
   There are 67 and 52 surviving pairs. Universality remains open. Worldwide priority for these contributions is unverified.

## Portal and Laver verdicts
* SC 71c3345fe. Since Dec 25, 91 main and 330 research commits, 74 added result READMEs and 27 formalization records.
  Highlights include the √3 critical-point radius, three isosceles maxima and Property B growth above 10⁻¹⁸·2ⁿ√n. Five branches, 12 open PRs.
* FC d3dbc6f0. Same main as the Dec 26 scout, 250 commits since Dec 23, new rank-three Davenport, Cayley and KPZ targets.
  Erdős 69 is marked solved. 41 branches and 2,605 open PRs screened. The ledgers distinguish claims from proof status.
* Mira 85b63806. Across 82 branches and one open PR, no matching manuscript or Lean verification surfaced.
  The reconstructed formulas passed A₁…A₁₀ with 1,227,133,512 triples per table law and 1,398,096 pairs per projection.
  First-row periods 1,2,4,4,8,8,8,8,16,16. Of 2,046 masks, 518 are maximal. All 4,355 cut triples and 3,025 number triples per graph passed.
  Keep identity as top cut, exclude spurious maxima and overflow. Dense countable elementary substructures prevent blanket first-order separation.

## Round 2 and seal
See [Round 2 proofs, audit and reproduction](FINDINGS_ROUND2_LEAN.md). No upstream writes.
Law 5 had 2/7 lexical hits. The independently identified operators include depth minimum, valuation cancellation and packing/covering.
[R4](R4.tsv) passed in all three modes with identical stdout per program. Strike SHA-256 follows.
`fa0e12c08834126cffedf3f9b9ab22a97f0ddfb136114320a65c72837b107e35`
Laver SHA-256 `be3321a957b5993587381a5d1c0f981d5db962f1a6ef4b32ecb0a01d03ea6f6b`.
The current SHA256SUMS covers the deliverable except the manifest itself and Lake caches. The Python checks use the CPU and standard library.
