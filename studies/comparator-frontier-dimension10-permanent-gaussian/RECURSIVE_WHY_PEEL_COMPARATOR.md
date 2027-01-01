# Recursive why-peel for the three certificates

The proof and adversarial checks use the same upstream inputs. The two programs construct their own witnesses. The four tests below record what survives when a plausible shortcut is challenged.

## T1 · Strip labels

| Source | Bare mathematical question | Tempting shortcut to discard |
|---|---|---|
| DimensionTenPair | Can two nonzero linear functionals on ten coordinates have zero sets covering the evaluation vectors? | A large codimension by itself excludes products. |
| FourRowPermanent | Can the cost of perturbing 24 weights be bounded by the quadratic slack in four normalized rows? | A fixed additive continuity estimate gives uniform robustness near equality. |
| AtomicGaussian | Are the signed 20-coordinate systems invertible, and how close are they to singularity? | Taking absolute values preserves contraction. |

## T2 · Expose the bare operator

* **Pair.** Symmetric block Grams give the transpose identities. The exterior compression supplies 15 integer matrices after removing the common invertible column scaling. The 225 composite rows have rank at least 80. A separate 20-point evaluation matrix supplies the matching upper bound. Orthogonality alone is insufficient. The identity complement and each single-sign change give rank 100. A reflected leading block produces the negative partial-transpose value −108.
* **Permanent.** Average over an unordered pair and its complement. The exact variance identity for the pair gives loss at least \(D/16\). The four marginal identities remove the linear terms. The eleven remaining products cost at most \(22\,\mathrm{TV}\,D\). At exponent \(79/40\) the norm side costs at most \(D/20\). Total mass follows from the marginals, and positivity follows from mass and the small variation radius.
* **Gaussian.** The shift of the even polynomial, the omitted origin pair and the use of \(H\) on all retained columns fix the actual matrix. One calculation uses polynomial convolution and 512-bit dyadic interval endpoints. The other uses inversion from 36 samples and a residual check. With \(A=|R|\) entrywise, all coordinates of \(A^{26}\mathbf1\) exceed those of \(A^{25}\mathbf1\) by a factor greater than \(106058479/10^8\).

## T3 · Reason backwards from a failure

1. **A product survives.** Its factors would need to cover 19 points. At least one would vanish at ten. That forces a ten-row determinant to vanish, impossible by one basis and the full permutation action. At 18 tests two disjoint nines work in exactly 48,620 ordered ways. This realizes the first failure on deleting tests.
2. **A perturbed law beats the row norms.** With nonconstant normalized rows this would consume more than the uniform slack. Inside the stated radius the remainder is at least \(3D/2000\). At \(D=0\) there is equality. Without marginals, the one-row tilt from the proof yields a first-order gain in the row perturbation for any fixed positive bias. The cyclic law and the four-spike input separately test the radius and exponent.
3. **A system is singular.** That would force a zero of the characteristic polynomial at 1 or −1, contradicted by the determinant intervals. A singular perturbation must have maximum absolute row sum at least the reciprocal inverse norm. A change in the maximizing column attains that bound. A positive diagonal contraction would require \(Aw<w\) for some positive \(w\), contradicted by comparing against \(A^{25}\mathbf1\) at a minimum ratio.

## T4 · Peel to the certified facts

| Finite check | Why the conclusion follows | NO_FORCED_LINK |
|---|---|---|
| Commuting rational reductions, cyclic basis, squarefree cycles at 13, 19 and 41, modular ranks | Cardinal-polynomial reduction lifts the cycles. Double transitivity and a transposition give every permutation. Exact evaluation rank excludes complex products. Graded dimension growth makes the 81 bound sharp. | The channel construction supplies an upper bound on dimension. It gives no lower bound for channels. |
| Pair coefficient identity, exact tangent factorization, subset multiplicities, rational gap | Pointwise estimates extend the identities to all nonnegative real rows. The zero-row case is separate. | Neither endpoint of the optimal robustness region is determined. |
| Outward elementary-function bounds, determinant and inverse intervals, coefficient dominance, signed root bracket | The adjugate identity proves inversion. A continuous root count after two squarings leaves one simple positive outer root. The positive-vector comparison rules out every weighted maximum contraction. | The prescribed linear systems do not settle the infinite tail, Fourier positivity, contact or pointwise minorization. |

Both verifiers are finite checks supporting the proofs. Their output agreement refers to the mathematical facts. Byte identity is tested separately across the three interpreter modes for each program. The Lean snippets are `uncompiled_source`.
