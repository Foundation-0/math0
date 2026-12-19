# Tropical total-nonnegativity breakpoints — an exact-ℚ study

**Ahraz Arifuddin**

This project compares, in exact arithmetic over ℚ, the classical characteristic-polygon degrees of totally nonnegative matrices with their tropical counterparts on eight families and three standalone instances, and gives exact witnesses where the two differ. It states no general criterion for when they coincide.

The verifier `verify_tropical_tn_breakpoints.py` runs 91 checks using integers and fractions only: zero floats, zero bare asserts, standard library only. It emits `TROPICAL_TN_BREAKPOINTS_CERT.json`. All 91 checks pass.

Conventions follow arXiv:2610.06887, "Spectral Equality for Tropical Totally Nonnegative Matrices: Dominant Cancellation and Newton Polygons": entries `A_ij = c_ij t^{w_ij}` with positive rational coefficients, degrees taken at `t → ∞`, and `B(A)` the set of upper-hull slopes of the points `(k, deg e_k)`, counted with multiplicity.

The spectral-equality question and the Karp max-cycle-mean / Bellman–Ford dual characterisation are from arXiv:2610.06887 and the classical tropical linear algebra it cites. The signed rank-one witness, the exact half-integer Puiseux split, and the family-by-family rank-one audit are new in this study.

## Results

The verifier runs 91 checks. Each item below says whether it is checked, and how directly.

**Rank-one valuations are checked only on constructed families, where the degree equality survives maximal ties.** The three `TP_rank1_LW` families are built as `A_ij = a_ij t^{r_i + c_j}` with `a` a constant totally positive matrix, and `Cauchy3_TP` is a constant Cauchy matrix scaled by diagonal powers of `t`, so `W_ij = r_i + c_j` holds by construction in all four and the verifier's rank-one test restates that rather than deriving it. On these families every cycle cover of every principal submatrix ties, yet `deg e_k = trop e_k` for every `k` with a positive leading coefficient, because the totally positive coefficient matrix blocks leading cancellation. The equality holds even at the maximal tie observed: 120 tied cycle covers at `e_5` of a 5×5 Loewner–Whitney family.

The stronger claim that global total positivity (positivity for all `t > 0`) alone forces rank-one valuations is a prose argument, not a checked result. The verifier tests total positivity only on `[2, ∞)`, and `Vandermonde3_TP` and the block `[[t⁴, t²], [t³, t⁴]]` below pass that test without being rank-one.

**The naive total-nonnegativity claim is false, with an exact bidiagonal witness.** The claim, suggested by the path-family positivity discussed in arXiv:2610.06887 rather than stated there as a theorem, is that leading-term positivity transfers from path families to all permutation covers. For `LW3_bidiag_TN` — the product `L(2t, 3t²) · D(t, 2t³, t²) · U(t, 2t²)` — the classical determinant is `2t⁶` while the tropical permanent degree is 11: the three tied degree-11 covers cancel exactly, `48 − 24 − 24 = 0`. The witness has non-monomial entries (its `(3,3)` entry is `12t⁷ + t²`), so it sits outside the monomial convention above, and it refutes the claim only for the leading-term valuation of this bidiagonal product. Zeros in the support break the rank-one valuation structure, so the positivity that path families enjoy does not transfer to permutation covers.

**A signed rank-one witness separates positivity from cancellation.** Starting from a totally positive rank-one-valuation matrix with `e_1 = 2t³ + t²`, flipping the sign of the `(2,2)` entry gives `1 + (−1) = 0` at exponent 3, a breakpoint of `B(A) = {3, 2}`; the signed matrix then has `deg e_1 = 2`, so its classical point `(1, 2)` lies strictly below the tropical point `(1, 3)`, while the tropical polygons of the two matrices are identical.

**Every tropical slope is certified by exact Karp Bellman–Ford dual potentials.** Each slope of every family equals the maximum cycle mean of a principal submatrix, witnessed by exact rational potentials satisfying `u_i − u_j ≤ w_ij − λ` together with a zero-slack critical cycle; non-trivial potentials already occur on a 2×2 asymmetric example, and a standalone four-node ring instance has `λ = 3/2` with `2v + 2 = (2, 0, 1, 3)`.

**A two-way tie splits by an exact half-integer Puiseux correction.** For the totally positive block `[[t⁴, t²], [t³, t⁴]]` on `[2, ∞)`, one has `e_1 = 2t⁴` with `B(A) = {4}` of multiplicity 2, and the eigenvalues split exactly as `λ = t⁴ ± t^{5/2}`, verified by substituting `t = z²` and checking `λ = z⁸ ± z⁵` against the characteristic polynomial. The correction exponent is the half-integer `5/2`, with leading gap `3/2`.

## Interpretation (prose, not checked)

**Positivity over ℝ_{>0} and finite-field residue cancellation are structurally separate scopes.** The breakpoint operator is the same Legendre–Fenchel hull-slope map on the tropical tie locus in both settings, but the outcomes are opposite: the positive cone forbids leading cancellation, hence degree equality, whereas residue cancellation in a finite field drives the strict bend. Identifying the two as a single operator erases precisely the sign/residue datum that decides which outcome holds — the signed witness and the bidiagonal counterexample each show the equality dying once signs or support-zeros are admitted. This bullet, and the `LAW5` entry it comes from, is a prose interpretation with no check behind it, and the finite-field Faulhaber bend it refers to is not part of this study.

## Reproduce

```
cd projects/tropical-tn-breakpoints
python3 -I -B verify_tropical_tn_breakpoints.py        # exit 0, checks=91 failed=0
python3 -I -O -B verify_tropical_tn_breakpoints.py
python3 -I -B -W error verify_tropical_tn_breakpoints.py
```

Each run prints `all_checks_passed=true` and rewrites `TROPICAL_TN_BREAKPOINTS_CERT.json`; the certificate is bit-identical across all three isolated modes (compare SHA-256).
