# Adversarial audit of three comparator statements

**Mathematical review passed for all three statements below.** The proof blueprints are `uncompiled_source`. The source declarations retain their original `sorry`. This review makes no claim of kernel verification, novelty, or resolution of other declarations.

The parallel inventory covered 497 eligible modules. I independently matched all 679 indexed declaration ranges and their SHA-256 digests to the files under `refs/ComparatorChallenges/`, including line endings. The selection combines a universal order estimate, a dimension-specific strict inequality and a necessary condition for a Ramsey property.

`verify_comparator_wave3_independent.py` reads only the three source files. It pins all their bytes and emits the following exact target ranges. It neither imports the companion script nor consumes its results. The test cases below exercise the finite calculations. Arguments for arbitrary fields, directions and colorings are audited separately against `COMPARATOR_WAVE3_FULL_SOLVES.md`.

## FormulaHitting

[refs/ComparatorChallenges/FormulaHitting.lean:57-62](refs/ComparatorChallenges/FormulaHitting.lean#L57-L62)

```lean
theorem universal_hitting (n s : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s)
    (F : Type u_2) [Field F] [CharZero F] (f : Formula F n)
    (hsize : f.size ≤ s) (hf : ∃ w, f.coeff w ≠ 0) :
    f.eval (Matrix.scalar (Fin (dimension n s)))
      (fun i r q => (generator n s i r q : F)) ≠ 0 := by
  sorry
```

**Word direction and truncation.** Lines 8-44 split a word at every cut, including both empty factors. The first letter is the outer integration operator in the matrix product. With pole parameter \(a=i.\mathrm{val}+1\), the coefficient equation
\(ar y_r=z_{r-1}-(r-1)y_{r-1}\), \(y_0=0\), follows from \((t+a)y'=z\).

It reproduces the alternating sign, the divisor \(r\) and the exponent \(r-q\) in lines 48-53. Multiplication cannot propagate higher rows back into the leading square. The ordinary formula alone would lose the variable in the exceptional dimension of line 46. Both admissible leaf types pass with the prescribed scalar one.

**Independence.** In F2, normalize one coefficient among the longest words before differentiating. Differentiation of a letter shortens a word. The new relation therefore either has smaller maximal length or fewer terms at that length if it has any terms at all. All coefficients vanish by the two minimality choices.

The original top coefficients are then constants, since a rational function of derivative zero over a characteristic-zero field is constant. At the next length, a nonzero top coefficient would require a rational derivative with exactly a simple pole at one of the distinct \(-a\). A pole of order \(k>0\) instead differentiates to one of order \(k+1\).

No analysis at a singularity of an integral, algebraic closure or order on the field is needed.

**Rank and determinant.** In F3, \(D_iD_w=D_{wi}\) for left residuals. The product residual includes \(u(\epsilon)D_iv\). Omitting that term fails already on \(1\cdot X\). The coordinate row products \(bM_w\) span by definition of the space. The evaluation column \(c\) is nonzero since some \(bM_wc\ne0\).

This justifies completing it as the first column of an invertible constant matrix, so the Wronskian contains the desired target. Joint nilpotence follows from finite word length. In F4, the leading determinant after scaling the derivative rows is a Vandermonde even when some derivative orders exceed the leading exponents. The corresponding falling factorials vanish.

The original first column gives the order bound independently of the temporary column operations. Both \(P\) and \(\det Y\) are units at zero. With \(1\le r\le s+1\), twice the slack in the last order estimate is
\[
2\left(ns^2-(n-1)\binom r2-r+1\right)
=(n+1)s(s-1)+(s+1-r)((n-1)(s+r)+2)\ge0.
\]

This includes rank one and \(n=1\). Hence \(h\le ns^2<2ns^2\) in the ordinary branch.

**Exact stress tests.** The independent computation reconstructs residuals by elimination on all suffix coordinates, checks ordered matrix products against actual cuts and obtains integral coefficients by the recurrence above. It checks the formal system, polynomial numerator rows, column completion, determinant identity and leading orders using exact coefficients.

For determinant degree bound \(B=(n-1)\binom r2\) it takes \(B+r+3\) coefficients before differentiation, retaining more than degree \(B\) after the largest derivative. For the rank-two family the cleared partial fractions equal \(t^{n-1}\) coefficientwise for \(1\le n\le12\). For the commutator the computed residual basis orders \(Y\) before \(X\).

Exchanging these two columns reproduces \(\det V=-(t+1)^2(t+2)^2\) in the stated order. The rank-two leading term is \(t^n/(n\,n!)\). Sharpness concerns the rank-two order estimate under ordinary integration.

| Input | Residual rank | First nonzero entry in column zero | Failed variant |
|---|---:|---|---|
| \(X-2Y\), size 5 | 2 | row 2, \(-1/4\) | the entire square of order 2 vanishes |
| \(XY-YX\), size 9 | 4 | row 3, \(-5/24-(-1/6)=-1/24\) | the entire square of order 3 vanishes, as does the commutator with equal poles |

## ProjectionVolume

[refs/ComparatorChallenges/ProjectionVolume.lean:45-55](refs/ComparatorChallenges/ProjectionVolume.lean#L45-L55)

```lean
theorem product_counterexample :
    (IsCompact productWitness ∧ Convex ℝ productWitness ∧
      (interior productWitness).Nonempty) ∧
    normalizedProjectionVolume productWitness / simplexConstant 20 =
      (121 * (Nat.choose 20 10 : ℝ)) / (21 * (2 : ℝ) ^ 20) ∧
    normalizedProjectionVolume productWitness / simplexConstant 20 =
      (22355476 : ℝ) / 22020096 ∧
    1 < normalizedProjectionVolume productWitness / simplexConstant 20 ∧
    (volume (projectionBody productWitness)).toReal >
      simplexConstant 20 * (volume productWitness).toReal ^ 19 := by
  sorry
```

**Measure, endpoints and signs.** Lines 17-25 measure the projected image in the orthogonal complement. When \(u=0\) the space is full dimensional and the prefactor is zero. For \(u\ne0\), a final point of a compact fiber must saturate a constraint with positive directional slope.

If all saturated slopes were nonpositive, the finite set of remaining slack constraints would permit a further step. Two visible facets above one projected point can meet only at the same final point. Their independent normals force a null overlap after projection. This handles parallel directions without counting their parallel facets.

The determinant with appended unit direction gives the induced Euclidean volume because subtracting its multiples projects the other columns and an orthonormal change of basis preserves absolute determinant.

**Independent calculations.** I generated each facet from the vertices in lines 33-43 and took signed maximal minors of its tangent matrix. The outward cofactor vectors are exactly the negative coordinate directions and the positive block sums. Their squared lengths agree with the Gram determinants. Each contributes its positive pairing times \(1/((d-1)!\,d!)\) to brightness.

The two blocks have an explicit interior box with center \(1/(2d)\) in each coordinate and radius \(1/(4d)\) in the maximum norm.

The tests \(e_i,-e_i,e_i-e_j\) confine the coordinates to \([-1,1]\) and spread at most one. The shift \(t=\max(0,\max_i y_i)\) then gives precisely the claimed cube plus diagonal segment. The cell of nonpositive points is necessary. The other cells have determinant of absolute value one and overlap only on ties or zero boundaries.

As a second volume calculation, among the \(\binom{22}{20}=231\) maximal generator minors, exactly 121 have absolute value one and 110 vanish. One must omit one generator per block for a nonsingular minor. Their total matches the cell calculation \(11^2\) before dilation.

The original volume is \(1/(10!)^2\), so the exponent 19 in lines 30-31 and 53-54 preserves strictness after clearing positive factors. The ratio has numerator \(22355476\), denominator \(22020096\) and positive difference \(335380\). With the same construction at block size 9 the difference is \(4862000-4980736<0\). Deleting the oblique facets also fails on the all-positive direction.

## EuclideanRamseySpherical

[refs/ComparatorChallenges/EuclideanRamseySpherical.lean:19-22](refs/ComparatorChallenges/EuclideanRamseySpherical.lean#L19-L22)

```lean
theorem ramsey_cospherical {s d : ℕ} (a : Fin s → Space d)
    (ha : Function.Injective a) (hR : Ramsey a) :
    EuclideanGeometry.Cospherical (Set.range a) := by
  sorry
```

**Quantifiers and edge cases.** Lines 9-17 fix the number of colors before the ambient dimension. Empty range admits center and radius zero. A singleton is a genuine instance, even with source dimension zero. For a nonempty range, a representation \(\|a_i\|^2=2\langle c,a_i\rangle+t\) makes every squared distance to \(c\) equal.

Choosing one actual distance as radius avoids a sign assumption on \(t\). Failure of that representation yields the real separating weights. Injectivity is unused.

**Transport and obstruction.** Put \(D_{ij}=\|b_i-b_j\|^2\). Congruence gives \(D\lambda=\mathbf1\). Since the weights sum to zero, the quadratic form \(\lambda^\mathsf{T}D\lambda=-2\|\sum_i\lambda_i b_i\|^2=0\). Thus the weighted sum of points is zero and the weighted sum of squared norms is one in the new space.

For \(s>0\), \(M=2s+1\) gives \(M^s\ge2\) colors independently of the dimension. Each floor uses the fractional part even for negative coefficients. Comparing coordinate \(i\) at \(b_i\) to the same coordinate at a fixed anchor yields an integer within \(s/M<1/2\) of \(1/2\) under monochromaticity. That is impossible.

**Controls.** Row elimination recovers \((1/2,-1,1/2)\) directly from \((0,1,2)\). The code checks \(b_i=(2,-3)+i(3/5,4/5)\), the 149 companion test cases and 726 grid triples and a planar obstruction embedded in three dimensions. It tests every anchor and the base-\(M\) encoding.

A one-bin coloring misses the obstruction, as does the raw fractional squared norm on the integer triple. Dropping the factor \(1/2\) also fails on \((1/2,3/2,5/2)\), whose squared norms differ from the first by 2 and 6. Empty, singleton, two-point and circular controls have no separating weights.

## T1-T4 review

I checked all twelve entries in `RECURSIVE_WHY_PEEL_COMPARATOR_WAVE3.md` against the source, the proof and the controls. Each T3 fills the specific implication challenged at T2.

| Target | T1, exact scope | T2, possible failure | T3, decisive argument | T4, matched control |
|---|---|---|---|---|
| FormulaHitting | fixed generators and every eligible field | cancellation or a missing output column | independence, full residual span and a unit-times-polynomial determinant | merged poles, shorter squares, sharp rank two |
| ProjectionVolume | three body properties and four comparisons with intrinsic volume | double counting or wrong dimension | terminal facets, common shift and cell volumes | both ends double brightness, one cell lost per block multiplies the ratio by \((10/11)^2\), block size 9 fails |
| EuclideanRamseySpherical | fixed color count, arbitrary copy | translation and real weights | separation, distance transport and simultaneous bins | one bin, raw residues and the missing divisor |

The linear-independence assertion concerns **nontrivial** constant combinations. The proof file supplies this quantifier via \(gx=0\Rightarrow x=0\). `NO_FORCED_LINK` applies to optimality of the supplied matrix dimension, global maximality of the projection example, the converse Ramsey implication and any inference of a universal theorem from a finite test alone.

## Reproducibility

I ran each script with `-I -B`, `-I -O -B` and `-I -B -W error`. In each row all three runs returned zero with byte-identical stdout, 0 B stderr and `PYCACHE=0`. The output formats differ between scripts. Both use only the standard library. The syntax trees contain no assert statements or floating-point constants. I checked that numerical divisions use rational operands.

| Script | Stdout bytes | Stdout SHA-256 |
|---|---:|---|
| `verify_comparator_wave3.py` | 614 | `f675ba5fff0f396b7998ec67cdeb9eef96f4aad6923595dd361f53147ea81b4e` |
| `verify_comparator_wave3_independent.py` | 430 | `50dff38151edcb052988f319f493e3c301bf9c78985ff24461e719a0231530b5` |

Nine one-change tests on in-memory copies of the independent script all failed as intended. They removed sign alternation, reversed operator order, flipped the denominator derivative sign, changed a facet factorial, doubled all generator minors, used truncation for negative inputs, removed the factor of two, doubled the normalized weights or changed a source digest.

The manifest covers this audit. Its own verification follows the freeze to avoid a circular digest.
