# Three complete mathematical proofs for ComparatorChallenges

All three proofs address the statements below as written. The Lean 4 blueprints have status `uncompiled_source`. The tactic fragments below are entries into the proofs. Each leaves the indicated mathematical subgoal for the accompanying blueprint. No kernel check or originality claim is made. The source is the local snapshot of `openai/math`. The quoted `sorry` lines are part of that snapshot.

| Target | Conclusion proved | Key step |
|---|---|---|
| FormulaHitting | The prescribed rational matrices hit every eligible nonzero formula over every characteristic-zero field. | A polynomial determinant bounds the first nonzero coefficient. |
| ProjectionVolume | The stated product has exactly the claimed ratio, strictly greater than one. | Compute the projected facet determinants and tile the resulting body. |
| EuclideanRamseySpherical | Every Ramsey configuration in the statement is cospherical. | A single finite coloring works against every copy of a nonspherical configuration in every dimension. |

`COMPARATOR_WAVE3_SCAN.tsv` indexes the 679 named theorem or lemma declarations in the 497 eligible modules. Its hashes cover the original lines from each declaration through its proof placeholder, including line endings. The selection favors different mathematical mechanisms with complete proofs. The index records coverage, with no claim to have resolved the other entries.

## 1. FormulaHitting

[refs/ComparatorChallenges/FormulaHitting.lean:57-62](refs/ComparatorChallenges/FormulaHitting.lean#L57-L62)

```lean
theorem universal_hitting (n s : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s)
    (F : Type u_2) [Field F] [CharZero F] (f : Formula F n)
    (hsize : f.size ≤ s) (hf : ∃ w, f.coeff w ≠ 0) :
    f.eval (Matrix.scalar (Fin (dimension n s)))
      (fun i r q => (generator n s i r q : F)) ≠ 0 := by
  sorry
```

### Conventions and the exceptional branch

Use lines 8-44 for words, multiplication, size and evaluation, and lines 46-53 for the matrices. Write \(p=f.\mathrm{coeff}\), \(\epsilon=[]\), and \(a_i=i.\mathrm{val}+1\) viewed in \(F\). The \(a_i\) are distinct and nonzero by characteristic zero. All series in a commuting variable \(t\) below are formal.

If \(n=s=1\), every allowable formula is a leaf, since leaves have size one and a binary node has size at least three. A scalar must be nonzero by the coefficient hypothesis and the variable maps to the one-by-one matrix with entry one. This proves the exceptional branch. Henceforth \(D=2ns^2\).

Denote the convolution in lines 11-14 by juxtaposition. Induction on the word gives
\[
(uv)(w)=\sum_{w=xy}u(x)v(y).
\]

The empty first part supplies the first summand in the cons case. Every other split removes the leading letter from the first part. It follows that each formula has finite support, and its matrix evaluation is the finite sum of its coefficients times the corresponding ordered products of matrices, with empty product the identity.

Indeed, multiplication groups the ordered pairs of words by their concatenation, and the scalar map sends \(c\) to \(cI\).

### F1. Encode the prescribed entries by formal integration

Put \(I_\epsilon=1\). For a letter \(i\), define \(T_i h\) by zero constant term and
\[
(T_i h)'=h/(t+a_i),\qquad I_{iw}=T_i I_w .
\]
Every positive integer is invertible in \(F\), so these conditions uniquely define a power series. Expanding the geometric series for \((t+a_i)^{-1}\) gives

\[
[t^r]T_i(t^q)=
\begin{cases}
(-1)^{r-q-1}/(r a_i^{r-q})&q<r,\\
0&q\ge r.
\end{cases}
\]

The operator raises order by at least one and descends modulo \(t^D\). Thus the given generator, cast from the rationals, is precisely its matrix in increasing degree order. The product for \(iw\) acts by applying the product for \(w\) first. Consequently column zero of the evaluated formula is the coefficient vector through degree \(D-1\) of
\[
H(t)=\sum_w p(w) I_w(t).
\]

We show that \(H\ne 0\) and its order at zero is at most \(ns^2\).

### F2. Independence over rational functions

The family \((I_w)_w\) is linearly independent over \(F(t)\) in the fraction field of \(F[[t]]\). The inclusion is injective because a nonzero polynomial has a nonzero coefficient. Extend the formal derivative by the quotient rule.

Suppose there is a nontrivial finite relation \(\sum_w R_w I_w=0\). Minimize first its maximum word length \(L\), then the number of nonzero terms at length \(L\). Length zero is impossible. Divide by one top coefficient to make it one. In the differentiated relation the coefficients are
\[
R_v'+\sum_i R_{iv}/(t+a_i)
\]

with absent entries zero. At length \(L\) at least the normalized coefficient has disappeared, and no new word of that length has appeared. By minimality **all** the displayed coefficients are zero.

In particular the top \(R_w\) are constants. Indeed, for a nonzero reduced fraction \(A/B\) of derivative zero, \(A'B=AB'\) implies \(A\mid A'\) and \(B\mid B'\), forcing both constant by degree and characteristic zero. At length \(L-1\),
\[
R_v'=-\sum_i R_{iv}/(t+a_i).
\]

A rational derivative cannot have a simple pole. At a point where the function is regular its derivative is regular. At a pole of order \(k\ge1\) write it as \((t-c)^{-k}U\) with \(U\) regular and nonzero at \(c\). Its derivative has order of pole \(k+1\) since the leading factor is \(-kU(c)\ne0\). At \(-a_i\) only the corresponding summand on the right can have a pole.

Thus every \(R_{iv}=0\), contradicting the normalized coefficient. This argument takes place in rational functions after differentiation, so no evaluation of the formal integrals at a pole is required.

### F3. A small vector space of left residuals

For a series on words write \((D_w u)(v)=u(wv)\) and \(W(u)=\operatorname{span}_F\{D_wu\}\). Each \(D_i\) preserves \(W(u)\), since \(D_iD_w=D_{wi}\). We have
\[
W(u+v)\subseteq W(u)+W(v),\qquad
W(uv)\subseteq W(u)v+W(v).
\]
For the product the space on the right contains \(uv\) and is stable under all letters by the exact rule
\[
D_i(hv)=(D_i h)v+h(\epsilon)D_i v .
\]

Right multiplication by \(v\) is linear. A scalar leaf has residual dimension at most one, a variable at most two. Both binary nodes have dimension at most the sum of their children's dimensions. Induction using the source size recursion gives
\[
1\le r=\dim W(p)\le f.\mathrm{size}+1\le s+1.
\]
The lower bound follows from \(p\ne0\).

Fix a basis \(u_1,\ldots,u_r\) of \(W(p)\). Use row coordinates. Let \(b\) represent \(p\), let row \(j\) of \(M_i\) represent \(D_i u_j\), and put \(c_j=u_j(\epsilon)\) in a column. For a word \(w\), let \(M_w\) be its ordered product. Then
\[
bM_w=[D_wp],\qquad p(w)=bM_wc,\qquad
\operatorname{span}\{bM_w\}=F^{1\times r}.
\]

In particular \(c\ne0\). If the support of \(p\) has maximum length \(m\), every residual, hence every element of its span, vanishes on longer words. Thus \(M_w=0\) for \(|w|>m\). This gives a finite sum even before truncation.
\[
Y=\sum_w M_w I_w,\qquad
Y(0)=I_r,\qquad Y'=A Y,\qquad
A=\sum_i M_i/(t+a_i).
\]

The derivative follows by removing the first letter, using \(M_{iv}=M_iM_v\). The apparent top terms on the right vanish by the length bound.

Complete \(c\) to an invertible constant matrix \(C\) with first column \(c\). Set \(g=bYC\). Its first entry is exactly \(H\). For a constant column \(x\), \(gx=0\) forces \(bM_wCx=0\) for all \(w\) by F2. Spanning gives \(Cx=0\), hence \(x=0\). All \(r\) entries of \(g\) are independent over \(F\). Keeping the target as the first column avoids any choice of a minor that might omit it.

### F4. Wronskian and order bound

Let \(\mathcal W\) have rows \(g^{(j)}\) for \(0\le j<r\). Its determinant is nonzero. Here is a formal proof. By invertible constant column operations, choose a basis of the entries of \(g\) with strictly increasing initial degrees \(m_k\). At each step pick a function of least order and subtract its multiples to kill that degree in the remaining functions.

Independence keeps all remaining functions nonzero. Multiply derivative row \(j\) by \(t^j\). Column \(k\) is divisible by \(t^{m_k}\), and after dividing, its constant entries are the nonzero leading coefficient of that function times

\(m_k(m_k-1)\cdots(m_k-j+1)\), with empty product one. This also holds for \(j>m_k\), giving zero. These falling factorials are monic of successive degrees. Their evaluation determinant is the Vandermonde determinant by triangular change of basis, nonzero since the \(m_k\) are distinct in \(F\). Thus the original determinant is nonzero.

Clear denominators with \(P=\prod_i(t+a_i)\), \(U=PA=\sum_i M_i\prod_{k\ne i}(t+a_k)\). Define polynomial rows
\[
V_0=b,\qquad V_{j+1}=P V_j'-jP' V_j+V_jU .
\]

Differentiating gives \(P^j g^{(j)}=V_jYC\) by induction. Each entry of \(V_j\) has degree at most \(j(n-1)\). A derivative of a nonconstant polynomial loses one degree, a constant differentiates to zero, and \(P'\) and the entries of \(U\) have degree at most \(n-1\). Stacking the first \(r\) rows into \(V\) gives

\[
P^{\binom r2}\det\mathcal W=\det V\det Y\det C,\qquad
\deg\det V\le (n-1)\binom r2 .
\]
The degree inequality follows termwise in the permutation expansion. Since \(P(0)\ne0\), \(Y(0)=I_r\) and \(C\) is invertible, \(\det V\ne0\) and the order of \(\det\mathcal W\) equals that of \(\det V\), at most the displayed degree bound.

If \(H\) has order \(h\), each entry in the first column of the original \(\mathcal W\) is divisible by \(t^{\max(0,h-r+1)}\). Expansion along that column now gives
\[
h\le (n-1)\binom r2+r-1
\le (n-1)s^2+s\le ns^2 < D.
\]

Here \(\binom{s+1}2\le s^2\) for \(s\ge1\). Hence the matrix entry in row \(h\), column zero is nonzero. This proves the exact universal claim. In the ordinary branch, even the first \(ns^2+1\) rows and columns suffice.

### Hypotheses and controls

Over \(\mathbb Q\) the scalar one and every variable meet the nonzero condition. More stringently, take \(X,Y\) with \(a_X=1,a_Y=2\). Subtraction is expressible by adding a scalar multiple. For \(X-2Y\) the first nonzero coefficient is \(-1/4\) at degree two. For \(XY-YX\) it is \(-1/24\) at degree three, from \(-5/24-(-1/6)\).

The entire smaller matrices at dimensions two and three respectively vanish. In the linear test every column after zero has order at least two, and in the commutator test every such column has order at least three because each term uses two integrations. Identifying the two poles also kills the commutator.

The exceptional size-one variable would be lost by the ordinary strictly triangular rule at dimension one.

**Sharpness at residual dimension two.** Take the linear formula \(\sum_i c_i X_i\) with
\[
c_i=\frac{(-a_i)^{n-1}}{\prod_{j\ne i}(a_j-a_i)} .
\]

Its residual space is spanned by this nonzero linear polynomial and the constant one. The degree-at-most-\(n-1\) polynomial \(\sum_i c_i P/(t+a_i)\) equals \(t^{n-1}\) by agreement at the \(n\) distinct points \(-a_i\). Thus \(H'=t^{n-1}/P\) and \(H(0)=0\), so \(h=n\), attaining F4 for \(r=2\). In fact \([t^n]H=1/(n\,n!)\).

This concerns the first column under the ordinary integration rule.

### Lean 4 blueprint · `uncompiled_source`

Use a companion file importing Mathlib for formal series, polynomial, field and linear algebra infrastructure. Preserve the original namespace, definitions, field universe and goal.

At line 62 the following reduction leaves precisely the column witness proved above. Here and below, helper names in the plans are local names for lemmas to prove.

```lean
  let E := f.eval (Matrix.scalar (Fin (dimension n s)))
    (fun i r q => (generator n s i r q : F))
  suffices hcol : ∃ i j : Fin (dimension n s), j.val = 0 ∧ E i j ≠ 0 by
    obtain ⟨i, j, _, hij⟩ := hcol
    intro hz
    change E = 0 at hz
    exact hij (by simp [hz])
  -- Split n = 1 ∧ s = 1. Otherwise use the order of H for i and zero for j.
```

1. Prove `convolution_splits` by induction on the list using all cuts, then `coeff_finite` and `eval_word_sum` by induction on `Formula`. Use functions on words with finite support proved as a predicate, or transport to finitely supported functions.

2. Define `integralLetter` by coefficients on `PowerSeries F` and prove the derivative equation by coefficient extensionality. Prove `generator_mul_coeffs` on the vector indexed by `Fin D` using the finite geometric coefficient formula. Induct on words for `column_zero` and use the scalar-matrix action.

3. Work in the fraction field of power series with the quotient derivative. Embed polynomials and their fractions by coefficient injectivity. For `integrals_independent` represent a relation by a finitely supported function and induct lexicographically on maximum length and top support cardinality.

Prove the simple-pole exclusion by factoring powers of \(t-c\) from numerator and denominator.

4. Define `residualSpan` as a submodule, prove letter stability by span induction and `residual_finrank_le` using map and supremum dimension bounds. Index a basis by `Fin r`. Use row products for successive derivatives on words. Form \(Y\) by summing over lists of length at most \(m\), then prove the linear ODE and constant term by entries. Extend the nonzero column to a basis.

5. Prove `wronskian_ne_zero` by the column elimination and scaled-row argument in F4. For the order comparison it suffices to use divisibility by powers of the series variable and constant-term units. Apply determinant multiplicativity to the diagonal matrix of \(P^j\), then bound the polynomial determinant via the permutation sum.

Finally split the special `if` before using `column_zero` and exhibit the in-range row with nonzero coefficient.

## 2. ProjectionVolume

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

### P1. Identify the witness and the measures

Use the Euclidean coordinates of lines 15-43. For \(d\ge2\), set
\[
\Delta_d=\{x\in\mathbb R^d:x_i\ge0,\ \textstyle\sum_i x_i\le1\},\qquad K=\Delta_d\times\Delta_d .
\]

The coefficients of the coordinate vectors and the origin are respectively \(x_i\) and \(1-\sum_i x_i\), so these inequalities describe precisely the given convex hull. At \(d=10\) the source block maps take the first ten and last ten standard coordinates. The joint map preserves the inner product and volume, so \(K\) represents exactly `productWitness`.

It is closed, bounded and convex by its inequalities. The point all of whose entries are \(1/(2d)\) satisfies them strictly and therefore belongs to the interior.

In orthonormal coordinates, volume on any Euclidean space used here, including a subspace in line 21, is Lebesgue measure. Write \(|S|\) for the real volume in the indicated dimension. All bodies, facets and their linear images used for volume are compact and have finite volume there. Slicing the last coordinate at \(t\in[0,1]\) gives a copy of \((1-t)\Delta_{d-1}\).

Starting at the unit interval, Fubini and \(\int_0^1(1-t)^{d-1}\,dt=1/d\) give \(|\Delta_d|=1/d!\), hence \(|K|=1/(d!)^2>0\).

### P2. Compute brightness directly

For \(u=(u^1,u^2)\ne0\), put \(v=u/\|u\|\) and project onto \(v^\perp=u^\perp\). A facet given by a tight inequality \(n\cdot x\le b\) will be used exactly when \(n\cdot v>0\). The images of these facets cover the projection. Indeed, on each nonempty fiber, the point furthest in direction \(v\) exists by compactness.

Some tight inequality has positive slope, since otherwise the finitely many slack inequalities permit a further positive step and the tight ones do not obstruct it. Conversely each point on such a facet is the last point of its fiber. Thus an overlap of two images comes from the intersection of the facets.

Distinct intersecting facets here have independent normals, so the intersection has dimension at most \(2d-2\). Its image is null in \(v^\perp\), of dimension \(2d-1\). This proves additivity of the projected volumes even in directions parallel to some facets.

Parametrize each facet by \(\Delta_{d-1}\times\Delta_d\) with the constrained block first, exchanging blocks if needed. If \(B\) is the matrix of the \(2d-1\) linear columns, the projected volume equals
\[
\frac{|\det[B\ v]|}{(d-1)!\,d!}.
\]

Indeed, subtracting a multiple of the last column from each other column projects that column orthogonally. In an orthonormal basis ending in \(v\), expansion on the last column gives the ordinary determinant for the projected affine map to the subspace. Change of variables supplies its absolute value.

This fixes the measure normalization without any ambient-volume convention for a hyperplane.

* On \(x_i=0\) the columns are the other coordinate vectors, including the whole other block. The absolute determinant is \(|v_i|\) in the constrained block. The outward normal is \(-e_i\), so the contribution uses the negative entries only.

* On \(\sum_i x_i=1\) the constrained columns are \(e_j-e_d\) for \(j<d\), using indices \(1,\ldots,d\), and the other block again has all its coordinate vectors. Eliminate that block from the last column. Adding the first \(d-1\) rows of the constrained block to the last gives absolute determinant \(|\sum_i v_i|\) for this block. The sign condition is \(\sum_i v_i>0\).

Write \(z_+=\max(0,z)\), \(c_d=1/((d-1)!\,d!)\), and \(L(w)=\sum_i(-w_i)_++(\sum_i w_i)_+\). Summing the contributions and multiplying by \(\|u\|\) gives
\[
\operatorname{brightness}(K,u)=c_d\big(L(u^1)+L(u^2)\big).
\]
For \(u=0\) the source normal hyperplane is the entire space, and the prefactor zero makes the same formula true.

### P3. Determine the body and tile it

Let \(\mathbf1\) denote the all-ones vector and put
\[
B_d=\{z+t\mathbf1:z\in[-1,0]^d,\ 0\le t\le1\}.
\]
Every element has dot product with \(w\) at most \(L(w)\), attained by maximizing each coordinate and the common shift separately. Conversely, if \(w\cdot y\le L(w)\) for all \(w\), test \(e_i,-e_i,e_i-e_j\) to get
\[
-1\le y_i\le1,\qquad y_i-y_j\le1 .
\]

Then \(t=\max(0,\max_i y_i)\in[0,1]\) satisfies \(t-1\le y_i\le t\) for every \(i\). Thus \(y\in B_d\). Testing one block at a time after dividing by \(c_d>0\), and adding the two inequalities for the converse, now gives exactly
\[
\operatorname{projectionBody}(K)=c_d(B_d\times B_d).
\]

The portion of \(B_d\) with no positive coordinate is the unit cube \([-1,0]^d\). For each index \(i\), take the cell
\[
0\le y_i\le1,\qquad y_i-1\le y_j\le y_i\quad(j\ne i).
\]

These cells together with the cube cover \(B_d\) by choosing a largest coordinate when it is positive. Conversely each cell lies in the body with shift \(t=y_i\). Each cell has volume one by slicing at \(y_i\), since all other intervals have length one. Overlaps are contained in the hyperplanes \(y_i=0\) or \(y_i=y_j\), hence null. Thus \(|B_d|=d+1\), and
\[
|\operatorname{projectionBody}(K)|=c_d^{2d}(d+1)^2.
\]

### P4. Exact arithmetic and strictness

Use the source exponent \(2d-1\) on the original volume. The normalized projection volume is
\[
\frac{c_d^{2d}(d+1)^2}{((d!)^{-2})^{2d-1}}
=\frac{(d+1)^2 d^{2d}}{(d!)^2}.
\]
Dividing by the positive constant \((2d+1)(2d)^{2d}/(2d)!\) in lines 12-13 gives
\[
R_d=\frac{(d+1)^2\binom{2d}{d}}{(2d+1)2^{2d}}.
\]

At \(d=10\), \(\binom{20}{10}=184756\), so this is \(121\cdot184756/(21\cdot1048576)=22355476/22020096\). The numerator exceeds the denominator by \(335380\). Multiplying the strict inequality by the positive simplex constant and \(|K|^{19}\) proves the final conjunct. The witness is a convex body with explicit interior and positive volume.

As a control, \(R_9=4862000/4980736<1\), so this argument genuinely uses the stated dimension.

### Lean 4 blueprint · `uncompiled_source`

At line 55 reduce the conjunction to the two unnormalized volumes and the convex-body conditions. The final arithmetic uses only natural numbers and rational operations in the reals.

```lean
  suffices h :
      (IsCompact productWitness ∧ Convex ℝ productWitness ∧
        (interior productWitness).Nonempty) ∧
      (volume productWitness).toReal = 1 / (Nat.factorial 10 : ℝ) ^ 2 ∧
      (volume (projectionBody productWitness)).toReal =
        (11 : ℝ) ^ 2 * (1 / ((Nat.factorial 9 : ℝ) * (Nat.factorial 10 : ℝ))) ^ 20 by
    obtain ⟨hK, hv, hp⟩ := h
    have hc : Nat.choose 20 10 = 184756 := by decide
    refine ⟨hK, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [normalizedProjectionVolume, hp, hv, simplexConstant, hc]
      norm_num [Nat.factorial]
  -- P1 gives the first two components. P2 and P3 give the last one.
```

1. Implement `simplex_iff` by the explicit barycentric coefficients on `Option (Fin d)`. Use the coordinate split into two orthogonal blocks or a single coordinate permutation. Establish Euclidean volume in orthonormal coordinates and `simplex_vol` by slicing. Use `ENNReal.toReal` on finite measures only, proving finiteness by compactness.

2. Index the facets by a block and `Option (Fin d)`. Define the two affine charts above and check their images by inequalities. For nonzero \(u\), maximize the line parameter on a compact fiber, or take the minimum of the positive-slope upper bounds. Prove the overlap inclusion using uniqueness of the last parameter.

Use the nullity of proper affine subspaces in the target hyperplane.

3. For `projected_chart_volume`, choose orthonormal coordinates on `normalHyperplane u` and append the unit direction in the ambient space. Use determinant column subtraction and affine change of variables in equal dimensions. Sum over positive facets using pairwise null intersections. Handle zero separately before normalization.

4. For `body_iff` use the three test directions and the finite maximum in P3. Use finite additivity up to null sets once more, or parametrize each cell by a unit cube via a shear of absolute determinant one. Apply product volume and dilation in dimension 20. Clear positive denominators and evaluate the factorials and binomial by integer normalization.

## 3. EuclideanRamseySpherical

[refs/ComparatorChallenges/EuclideanRamseySpherical.lean:19-22](refs/ComparatorChallenges/EuclideanRamseySpherical.lean#L19-L22)

```lean
theorem ramsey_cospherical {s d : ℕ} (a : Fin s → Space d)
    (ha : Function.Injective a) (hR : Ramsey a) :
    EuclideanGeometry.Cospherical (Set.range a) := by
  sorry
```

### R1. Extract real weights

Use `Space`, `Congruent` and `Ramsey` from lines 9-17. For \(s=0\) use center zero and radius zero, since the range is empty. For \(s>0\), fix an index \(o\). Suppose the range is not cospherical. Let \(q_i=\|a_i\|^2\). The vector \(q\) lies outside the image of the real linear map
\[
(c,t)\longmapsto (2\langle c,a_i\rangle+t)_i .
\]

Otherwise \(\|a_i-c\|^2=\|c\|^2+t\) would be independent of \(i\), and nonnegativity of distances would give the sphere with center \(c\) and radius \(\operatorname{dist}(a_o,c)\).

Extend a basis of the image by \(q\) and then to a basis of \(\mathbb R^s\). The functional taking value one on \(q\) and zero on all other basis elements is \(x\mapsto\sum_i\lambda_i x_i\) in standard coordinates. It annihilates the constant vector and each vector of inner products. Testing the latter with \(c=\sum_i\lambda_i a_i\) gives

\[
\sum_i\lambda_i=0,\qquad \sum_i\lambda_i a_i=0,\qquad
\sum_i\lambda_i\|a_i\|^2=1.
\]
No rationality hypothesis on these weights is needed.

### R2. Transport the obstruction by distances

For any congruent copy \(b\) in any dimension and each \(j\), expand the squares to obtain
\[
1=\sum_i\lambda_i\|a_i-a_j\|^2=\sum_i\lambda_i\|b_i-b_j\|^2
=Q-2\langle B,b_j\rangle,
\quad B=\sum_i\lambda_i b_i,\quad Q=\sum_i\lambda_i\|b_i\|^2.
\]
Multiply by \(\lambda_j\) and sum in \(j\). This gives \(0=-2\|B\|^2\), hence \(B=0\) and then \(Q=1\). This step uses only distances. The copy can be translated arbitrarily.

### R3. One number of colors for every dimension

Let \(M=2s+1\), \(r=M^s\ge2\). Use a fixed bijection from the tuples in \((\operatorname{Fin} M)^s\) to \(\operatorname{Fin} r\). In the dimension supplied by `hR` for this \(r\), color \(x\) by the tuple with entries
\[
\left\lfloor M\{\lambda_i\|x\|^2/2\}\right\rfloor,
\qquad \{z\}=z-\lfloor z\rfloor\in[0,1).
\]

The floor here works for negative weights too. Ramsey supplies a congruent monochromatic \(b\). For each \(i\), compare coordinate \(i\) of the colors of \(b_i\) and \(b_o\). Their fractional parts in that coordinate differ by less than \(1/M\). With \(t_i(x)=\lambda_i\|x\|^2/2\) set
\[
N=\sum_i\big(\lfloor t_i(b_i)\rfloor-\lfloor t_i(b_o)\rfloor\big)\in\mathbb Z .
\]

By R1 and R2 the sum before flooring is \((Q-\|b_o\|^2\sum_i\lambda_i)/2=1/2\). Thus
\[
|1/2-N|\le\sum_i|\{t_i(b_i)\}-\{t_i(b_o)\}|<s/M<1/2,
\]
impossible for an integer. This proves cosphericity.

### Hypotheses and controls

The proof also works with repeated points, so `ha` is harmless. For a nonempty instance satisfying the hypotheses, a singleton in dimension one is Ramsey in dimension one for every allowed color count. The statement also covers zero ambient dimension.

For the injective triple \((0,1,2)\) on the line, the weights \((1/2,-1,1/2)\) satisfy all three identities. For example, they still do so on translating and rotating to \(b_i=(2,-3)+i(3/5,4/5)\). A color based only on the fractional part of the unweighted squared norm misses the original triple because all three squared norms are integers.

A single bin per coordinate also fails. Even with seven bins, omitting the division by two fails on \((1/2,3/2,5/2)\). The squared norms differ from the first by \(0,2,6\), giving identical fractional parts after multiplication by every weight. The division by two creates the half-integer obstruction.

### Lean 4 blueprint · `uncompiled_source`

At line 22 the following reduction preserves the order of the dimension and coloring quantifiers. It leaves the single-color-count obstruction of R1-R3.

```lean
  by_contra hnon
  suffices hbad : ∃ r : ℕ, 2 ≤ r ∧ ∀ D : ℕ, 1 ≤ D →
      ∃ c : Space D → Fin r, ∀ b : Fin s → Space D,
        Congruent a b → ¬ ∃ k : Fin r, ∀ i, c (b i) = k by
    obtain ⟨r, hr, bad⟩ := hbad
    obtain ⟨D, hD, good⟩ := hR r hr
    obtain ⟨c, avoid⟩ := bad D hD
    obtain ⟨b, hb, mono⟩ := good c
    exact avoid b hb mono
  -- Use hnon to produce the separating weights before choosing r.
```

1. Case split on `IsEmpty (Fin s)` and eliminate the empty range immediately. Package the map of R1 as a linear map out of the product. Show membership of \(q\) in its range implies `EuclideanGeometry.Cospherical` by expanding squared distances and fixing one radius.

2. For range nonmembership use basis extension, or the residual \(z\) of \(q\) after orthogonal projection onto the range in \(\mathrm{EuclideanSpace}\). The latter choice gives \(\lambda_i=z_i/\|z\|^2\) since \(\langle z,q\rangle=\|z\|^2>0\). Prove the three sums by testing constants and inner products.

3. Prove `weighted_dist_sq` in an arbitrary finite real Euclidean space by distributing sums and inner products. Apply it to both tuples and use the second weighted sum in R2. No extension of an isometry is needed.

4. Set the color count to `Fintype.card (Fin s → Fin M)`, simplify to \(M^s\), and use `Fintype.equivFin` to encode. Define each bin with a natural floor of a nonnegative quantity and prove its bound from the fractional-part inequalities. Use integer floors in the definition of \(N\).

Apply the equivalence's injectivity, function congruence at \(i\), and the triangle inequality for a finite sum. Split \(N\le0\) or \(1\le N\) for the contradiction.
