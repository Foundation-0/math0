# Three exact comparator proofs

Each result below proves the whole named proposition on paper. The stronger bounds are part of the arguments. None of the source holes has been filled in a checked Lean build. The `uncompiled_source` sections give formalization plans. The two independent programs test finite instances, identities and failure modes. The general quantifiers are discharged by the proofs.

| Target | Conclusion | Strengthening |
| --- | --- | --- |
| Finite entropy regularization | All seven clauses, including the integral of conditional relative entropy | Least uniform dimension threshold 3 |
| Nine points on the circle | Injective, unit radius, non-Ramsey | Seven independent parameters suffice |
| Finite congruence criterion | Both directions | Same carrier size, unary operations in the converse |

Source is `openai/math` under `refs/ComparatorChallenges/` (upstream provenance only; source files not redistributed here). Each line range is inclusive. The `sorry` lines inside quotations belong to the challenges.

## 1. Finite entropy regularization

GaussianFiniteEntropy.lean:184-199
```lean
def FiniteEntropyStatement : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ Q : Cell n, ∀ P : Measure (Coordinate n),
    IsProbabilityMeasure P → P ≪ uniformCell Q → InformationTheory.klDiv P (uniformCell Q) ≠ ∞ →
      (∀ᵐ z ∂P, Terminates P Q z) ∧ Measurable (terminalLog P Q) ∧
      (∀ h : Log n, P {z | terminalLog P Q z = h} ≠ 0 →
        Descendant Q (terminalCell P Q h) ∧ Regular (terminalLaw P Q h) (terminalCell P Q h)) ∧
      Integrable (fun z => (depth P Q z : ℝ)) P ∧
      Integrable (fun z => (attempts P Q z : ℝ)) P ∧
      (∫ z,(attempts P Q z : ℝ) ∂P) ≤ 2*(1+∫ z,(depth P Q z : ℝ) ∂P) ∧
      (∫⁻ z,InformationTheory.klDiv (terminalLaw P Q (terminalLog P Q z))
          (uniformCell (terminalCell P Q (terminalLog P Q z))) ∂P) +
        ENNReal.ofReal ((Real.log 2/4)*n*(∫ z,(depth P Q z : ℝ) ∂P)) ≤
          InformationTheory.klDiv P (uniformCell Q) + ENNReal.ofReal (2/Real.exp 1)

theorem finite_expected_regularization : FiniteEntropyStatement := by
  sorry
```

**Scope and hypotheses.** Work with the cell, threshold and recursion defined earlier in the same file. We prove this with \(n_0=3\). In fact we will replace the additive \(2/e\) by \(\log 2\). The separately defined `MainStatement` about Gaussian experiments is outside this theorem. `NO_FORCED_LINK` applies to any inference to that statement. The hypotheses here hold for the uniform probability on any cell, which immediately stops. Nonconstant bounded densities on a cell are further examples after normalization.

### The tree represented by the program

Write \(L=\log 2,\ b=nL/4,\ a=e^{-2b}=2^{-n/2}\). Write \(U_S\) for uniform probability on a cell \(S\), identifying it with its cell set when taking probabilities. The affine change of each coordinate to \(\sqrt n\,x+1/2\) turns the grid into half-open dyadic cubes in \([0,1)^n\). Thus each cell has positive finite volume. Two cells are disjoint or nested by the unique coarser address of each finer cell. An \(h\)-level descendant has relative volume \(2^{-nh}\). There are countably many cells, letters and finite logs.

At a live node with current cell \(S\) and positive event \(A\subseteq S\), let \(\mu=P(\,\cdot\mid A)\). The root event is the starting cell \(Q\), of probability one by absolute continuity. The selected cells \(R\) are strict descendants of increment \(h\) with mass \(t=\mu(R)>a^h\) and no earlier heavy ancestor strictly below \(S\). Every heavy descendant lies in one of these first heavy cells by taking the least heavy level on its finite chain. They are pairwise disjoint. Their complement **within** \(S\) is the residual \(B\) of mass \(p\). The next events are \(A\cap R\) with new cell \(R\), and \(A\cap B\) with unchanged cell \(S\). The latter stops exactly for \(p\ge1/2\). A retry uses the new conditional law.

This describes the recursion literally. On \(Q\), start with the empty log. Along a valid log with no earlier stop, membership in its folded event is equivalent to following the indicated branches by induction, since the chosen first heavy cell through a point is unique and the residual is the other case. A stopped log is held fixed. Arbitrary log extensions after a stop are never appended. Conditional probabilities on each positive child are also obtained by conditioning its parent law there, by cancellation of the parent mass. All zero-probability branches may be discarded for expectations, as their union over finite histories is null.

The cell sets and all residuals are Borel. For fixed history the output letter has measurable fibers on the whole space, including the complement of the current cell where the letter is `none`. This argument needs no properties of the conditional measure on impossible histories. Induct over the fuel using the countable partition into log fibers to get measurability of every `run`. The stop events are countable unions of fibers. The first stopping time has measurable level sets by finite differences, with the extra nontermination set assigned value zero as in `attempts`. Selecting the run at that value gives measurable `terminalLog` for the full powerset on logs. The terminal numerical functions and the divergence integrand are measurable by countability as well.

### A conditional identity, including infinite branching

For probabilities \(\mu\ll U\) use \(D(\mu\|U)=\int f\log f\,dU\) with \(f=d\mu/dU\) and \(0\log0=0\). This is the probability case of `klDiv`, in which the total-mass correction vanishes and the log-likelihood integral against \(\mu\) equals this integral by change of measure. The negative part is bounded by \(1/e\), and \(x\log x\ge x-1\) gives nonnegativity. Finite divergence therefore gives absolute integrability. These facts also identify the extended nonnegative values if the positive part is infinite.

At a node of finite divergence relative to \(U_S\), a positive branch \(E\) has mass \(t\), new cell \(T\), and increment \(h\), taking \(T=S,h=0\) for the residual. With \(v=2^{-nh}\), its conditional density relative to \(U_T\) is \(v f\,1_E/t\) on \(T\). Consequently
\[
 \int_E f\log f\,dU_S
 = tD(\mu(\cdot\mid E)\|U_T)+t(\log t+nhL).
\]
In particular every positive child has finite divergence. Sum over the countable partition. The left integrals are absolutely summable, the divergence terms are nonnegative, and for heavy terms \(\log t+nhL>nhL/2\). Only the single residual correction may be negative. Thus both the expected depth increment and the expected child divergence are finite, and no subtraction of infinities occurs.

Let \(\Delta\) denote the depth increment, \(J\) the indicator of a newly stopped branch, \(D'\) the new divergence and \(D\) the current one. At this node
\[
 D-\mathbb E[D'+b\Delta]
   =F+p\log p,\qquad
 F=\sum_{\rm heavy}\phi_h(t),\qquad
 \phi_h(t)=t(\log t+3bh)\ \ge bht .
\]
We prove
\[
 \mathbb E[D'+b\Delta]\le D+L\mathbb E[J],
 \qquad \mathbb E[\Delta+J]\ge 1/2. \tag{1}
\]
If \(p\ge1/2\), the loss \(-p\log p\le Lp\) is paid by the stopping mass, and every outcome either stops or increases depth. If \(p<1/2\) then \(q=1-p>1/2\) is the heavy mass, giving the second inequality. It remains to prove \(F\ge-p\log p\). Convexity of \(p\log p\), or differentiation of \(-p\log p/(1-p)\) using \(\log p\le p-1\), gives \(-p\log p\le Lq\) on this interval, including zero by continuity. For \(n\ge4\), \(b\ge L\) suffices.

### The boundary dimension

For \(n=3\) put \(k_h=\#\{\text{selected cells of increment }h\}\). Here \(b=3L/4,\ a^2=1/8\). We use the rational bounds
\[
 693/1000<L<694/1000,\quad 367/1000<1/e<368/1000,\quad
 7/20<a<9/25,\quad \log(10/3)<121/100 .
\]
In particular \(k_1\le2\).

* With \(k_1=0\), \(F\ge 2bq\ge Lq\).
* With \(k_1=2\), \(p<3/10<1/e\). Since \(-x\log x\) increases up to \(1/e\), its value here is at most \((3/10)\log(10/3)<2ba\le F\).
* With \(k_1=1,\ k_2\ge2\), \(F\ge b(a+4a^2)>1/e\ge-p\log p\).
* With \(k_1=1,\ k_2\le1\), use \(\phi_1(t)\ge3bt-1/e\). For \(t\ge1/8\), the function \(\phi_2(t)-3bt=t(\log t+3b)\) is increasing since its derivative at \(1/8\) is \(1-b>0\), and its value there is \(-b/8\). For \(h\ge3\) we have \(\phi_h(t)\ge3bt\). Hence
\[
 F-Lq\ \ge\ (3b-L)q-1/e-b/8
 \ \ge\ (17/32)L-1/e>0.
\]
These cases prove (1).

### From bounded fuel to the exact conclusion

After \(N\) units of fuel write \(D_N\) for the divergence conditional on the reached event against its current uniform cell, \(H_N\) for the increase in level from \(Q\), \(A_N\) for log length and \(S_N\) for the stopped indicator. On null histories set the divergence to zero. For stopped nodes all changes vanish. Averaging (1) over live nodes and summing the resulting inequalities from time zero gives
\[
 \mathbb E D_N+b\mathbb E H_N\le D(P\|U_Q)+L\mathbb E S_N,\qquad
 \mathbb E A_N\le 2(\mathbb E H_N+\mathbb E S_N).
\]
In the second inequality log length increases once per live step. These finite expectations follow by induction from the first bound and nonnegativity. Both depth and length are nondecreasing almost surely. Their limits are integrable by monotone convergence since \(b>0,\ S_N\le1\). Nontermination would force length \(N\) for every \(N\), hence has probability zero. On terminating paths the two limits equal `depth` and `attempts` because exactly one letter was appended on each step up to the first stop. This proves both requested integrabilities and the expectation inequality.

A positive terminal log now comes from a true stop, since nontermination and the exterior of \(Q\) are null. Its fiber agrees up to a null set with the final folded event, so its `terminalLaw` is precisely the positive residual conditional law. The final cell descends from \(Q\) and has full conditional mass. Any strict descendant which was heavy just before stopping lies inside a removed first heavy cell and now has zero mass. Any other strict descendant had mass at most its threshold, which conditioning on the residual increases by a factor at most two. This is `Regular`, including threshold equality.

Almost every path eventually has \(D_N\) equal to the displayed terminal divergence. Fatou's lemma applied to \(D_N+bH_N\) gives the asserted integral inequality with additive \(L<2/e\). Both terms on the left are nonnegative, so the translation to the lower integral and `ENNReal.ofReal` preserves the bound.

### Sharpness, with an exact branching control

For \(n=2\) take \(Q\) the root. Label the four children of every square in a fixed order. Use six independent successive labels with probabilities
\[
 w=(r,sr,s^2 u,s^2(1-u)),\qquad
 r=33/64,\quad s=31/64,\quad u=3/5,
\]
then uniform volume inside each depth-six square. This bounded probability density satisfies both measure hypotheses. At each fresh square above level six, and after each residual retry there, the successive conditional lists are \(w,(r,su,s(1-u)),(u,1-u),(1)\). The first child in each list has mass greater than \(1/2\). Every other child has mass at most \(2/5\). For any \(1\le h\le6\), a descendant through such another child has mass at most \((2/5)r^{h-1}\le2^{-h}\) since \(2r>1\) and \(64(2/5)r^5<1\). The maximum unconditioned child weight is \(r\), and subsequent uniform refinement multiplies mass by \(1/4\) per level, so the bound continues past six. Removed children have zero mass. Thus the only first heavy child is the first remaining one. The residual always has mass below half until a child is taken. Inside that child the product law resumes. At depth six there are no heavy descendants and stopping is immediate. Terminal laws are uniform, depth is six and the integral of terminal divergence is zero.

Write \(H(v)=-v\log v-(1-v)\log(1-v)\). Expanding the four logarithms of \(w\) gives entropy \((1+s)H(r)+s^2H(u)\). Independence adds these entropies over the six levels. The initial divergence is therefore
\[
 6\{2L-(1+s)H(r)-s^2H(u)\}<5/4<4/3<3L-2/e .
\]
Indeed \(\log(64/33),\log(64/31),\log(5/3),\log(5/2)\) exceed respectively \(662,724,510,916\) divided by \(1000\). The requested left side equals \(3L\), contradicting the bound in dimension two. Thus 3 is the least possible \(n_0\). Changing the last split to \(u=r\) breaks the construction's justification. In the two-child retry the second child then contains a depth-three descendant of mass \(sr^2>1/8\), so looking only one generation ahead gives the wrong tree.

For reproducibility, all logarithm bounds above follow by setting \(y=(x-1)/(x+1)\) for \(x\ge1\), summing \(2\sum_{j=0}^{11}y^{2j+1}/(2j+1)\) and bounding the remaining sum by \(2y^{25}/[25(1-y^2)]\). Integrate the finite geometric expansion of \(2/(1-y^2)\) from zero to obtain the formula. For \(e\), sum \(1/j!\) through \(j=8\) and bound the remaining sum by \(10/(9\cdot9!)\) since successive ratios after the first omitted term are at most \(1/10\). Take reciprocals in reverse order. The bounds on \(a\) follow by squaring.

### Formalization blueprint · `uncompiled_source`

Inside `OAI.RepeatedLocalization.FiniteEntropy`, start `unfold FiniteEntropyStatement` then `refine ⟨3, ?_⟩` and introduce the dimension, cell, law and hypotheses. Useful intermediate declarations, in dependency order, are the following.

1. On each coordinate prove the ancestor address formula by division of the finer index by \(2^h\), including the half-open right endpoint. Deduce disjointness and the `uniformCell` ratio by finite product volume. Obtain a first heavy ancestor by `Nat.find` on levels. Prove log and letter countability from finite levels, then prove fiber measurability for `run` by induction on fuel.
2. Index the stage partition by reachable logs with positive mass. Prove the event identity on `cellSet Q` by induction using `List.foldl_append`, splitting the stopped flag before using the disjointness lemma. Represent conditional densities by restricting to the event and scaling. Prove the identity first in ℝ for each positive branch, then use absolute integrability and separate the residual to pass to the countable sum.
3. Prove (1) as two real inequalities for a live log. Sum with weights equal to the masses of the log fibers and induct over fuel. For length and depth use lower integrals of nonnegative casts before deriving `Integrable`. Recover the `Nat.find` stopping time by induction up to the first stop, then use the terminal fiber identity, the two regularity cases and Fatou on the sum. Finish the seven conjuncts in source order.

The real finite-horizon invariant can be packaged separately after summing the live-node inequalities. Here D, H, A and S stand for the respective expectations, so a stopped node contributes zero to each difference.

```lean4
example (D H A S : ℕ → ℝ) (b L : ℝ)
    (hH : H 0 = 0) (hA : A 0 = 0) (hS : S 0 = 0)
    (hd : ∀ i, D (i+1) + b * (H (i+1) - H i) ≤ D i + L * (S (i+1) - S i))
    (ha : ∀ i, A (i+1) - A i ≤ 2 * ((H (i+1) - H i) + (S (i+1) - S i)))
    (N : ℕ) :
    D N + b * H N ≤ D 0 + L * S N ∧ A N ≤ 2 * (H N + S N) := by
  induction N with
  | zero => simp [hH, hA, hS]
  | succ i ih =>
    constructor
    · linarith only [hd i, ih.1]
    · linarith only [ha i, ih.2]
```

## 2. Seven independent circle parameters suffice

EuclideanRamseyNine.lean:26-31
```lean
theorem nine_circle_configuration (t : Fin 9 → ℝ)
    (ht : AlgebraicIndependent ℚ t) :
    Function.Injective (literalCircleConfig t) ∧
      (∀ i, dist (literalCircleConfig t i) 0 = 1) ∧
      ¬ Ramsey (literalCircleConfig t) := by
  sorry
```

For a real parameter \(t\) write
\[
 a=(1-t^2)/(1+t^2),\qquad b=2t/(1+t^2),\qquad z=a+\mathrm i b .
\]
Then \(a^2+b^2=1\) by expanding both sides after multiplication by \((1+t^2)^2\), and \(1+a=2/(1+t^2)>0\) gives \(t=b/(1+a)\). Algebraic independence rules out equal parameters at distinct indices by the nonzero polynomial \(X_j-X_k\). This proves the first two conjuncts. The hypothesis can be met by choosing parameters successively outside the countable set of algebraic elements over the countable field generated by the preceding parameters over \(\mathbb Q\). Countability follows by enumerating rational expressions and then polynomial roots. For a nonzero polynomial relation, a nonzero coefficient in the last variable would remain nonzero upon evaluation of the earlier parameters by induction. This would make the last parameter algebraic over its predecessors.

### Three tools for the obstruction

**Congruence.** Any three distinct points on this circle are noncollinear, since restriction of the circle equation to a line gives a genuine quadratic. Given any congruent copy \(x_j\) in a real Euclidean space, take differences from point zero. Squared distances determine all their inner products by polarization. Two source differences form a basis of the plane, and their copy differences have the same invertible Gram matrix. The linear map matching these two pairs preserves inner products. It sends every other source difference to its counterpart since the squared norm of the error, expanded with the same Gram entries, is zero. Restoring translation gives
\[
 x_j=x+a_j u+b_j v,\qquad u\cdot u=v\cdot v=1,\quad u\cdot v=0.
\]
If the ambient dimension cannot contain this pair, no copy exists to begin with.

**Derivations.** For either field \(K=\mathbb R\) or \(\mathbb C\), prescribe arbitrary values in \(K\) for \(Dt_j\). These extend to an additive \(D:K\to K\) with \(D(xy)=xDy+yDx\). Indeed extend the independent set to a maximal algebraically independent set over \(\mathbb Q\) by the maximal principle, since chains have independent unions by finite dependence. All of \(K\) is algebraic over the generated field, or another element could be added. Give the remaining generators derivative zero. On polynomials differentiate formally in their finitely many variables and multiply by the assigned values, summing over variables. Independence makes this well defined. The product rule gives the quotient rule on rational functions, independent of the fraction representation by differentiating cross products.

For an algebraic element \(\alpha\) over any intermediate field already equipped with such a derivation into \(K\), take its minimal polynomial \(m\). Its derivative \(m'\) is nonzero of smaller degree in characteristic zero, hence \(m'(\alpha)\ne0\). With \(D_c\) differentiating coefficients only, set \(D\alpha=-(D_c m)(\alpha)/m'(\alpha)\). The rule \(Df(\alpha)=(D_c f)(\alpha)+f'(\alpha)D\alpha\), interpreted as the derivative of the value, kills every multiple of \(m\) by the product rule and so defines a derivation on the simple extension. It is forced by \(m(\alpha)=0\). Iterating over finite subsets and using uniqueness on their unions gives the desired extension on all of \(K\). In particular \(D\mathrm i=0\) in the complex case. No continuity or compatibility with complex conjugation is assumed.

**Coloring.** Suppose \(m\) labeled points in every copy satisfy
\(\sum_{j<m} F_j(x_j)=1/2\) for fixed real-valued functions on the ambient space with \(\sum_{j<m}F_j(y)=0\) for every single \(y\). For an integer \(B>2m\) color \(y\) by the \(m\) integers
\[
 \left(\left\lfloor B\{F_j(y)\}\right\rfloor\right)_{j<m}
\]
where braces mean fractional part in \([0,1)\), also for negative values. Encode in base \(B\) as an element of `Fin` \(B^m\). If all points have the color of \(x_0\), then \(F_j(x_j)-F_j(x_0)\) differs from an integer by strictly less than \(1/B\) for each \(j\). Their sum is \(1/2\), within \(m/B<1/2\) of an integer, a contradiction. The same number of colors works in all dimensions.

### The seven-point identity

Use the first seven parameters. In \(\mathbb C\) prescribe
\[
 Dt_j=(1+t_j^2)z_j^2/2.
\]
The quotient rule gives \(Da_j=-b_j z_j^2,\ Db_j=a_j z_j^2\), hence \(Dz_j=\mathrm i z_j^3\) and \(D(z_j^{-1})=-\mathrm i z_j\). Apply \(D\) coordinatewise. Extend the dot product bilinearly, so it has **no conjugation**. Put \(P=(u-\mathrm i v)/2,\ Q=(u+\mathrm i v)/2\). We have \(P\cdot P=0,\ 2P\cdot Q=1,\ P\cdot DP=0\), the last by differentiation. The formula \(x_j=x+Pz_j+Q/z_j\) yields
\[
 Dx_j=Dx+(DP-\mathrm i Q)z_j+DQ/z_j+\mathrm i P z_j^3 .
\]
For any real vector \(y\) put \(Y(y)=Dy\cdot Dy\in\mathbb C\). Squaring the preceding Laurent expression bilinearly, the only possible exponent above four is six with coefficient \(-P\cdot P=0\). The coefficient of exponent four is
\(2\mathrm i P\cdot(DP-\mathrm i Q)=1\).
The minimum exponent is at least minus two. Thus \(z_j^2Y(x_j)\) is the evaluation at \(z_j\) of a single monic polynomial of degree six, allowed to depend on the copy.

For distinct nodes define
\[
 w_j=\frac{z_j^2}{\prod_{k<7,\ k\ne j}(z_j-z_k)} .
\]
For a polynomial of degree at most six, subtract its values times the seven Lagrange basis polynomials \(\prod_{k\ne j}(Z-z_k)/(z_j-z_k)\). The difference vanishes by seven roots, so comparison of leading coefficients gives \(\sum w_jY(x_j)=1\). Applying the same comparison to \(Z^2\) gives \(\sum w_j=0\). The coloring lemma with \(F_j(y)=\operatorname{Re}(w_jY(y))/2\) and \(B=16\) excludes all seven-point copies. Since a monochromatic nine-point copy restricts to one on those seven indices, \(r=16^7\ge2\) disproves the exact `Ramsey` quantifiers. These colorings may be nonmeasurable, as allowed by the statement.

### A second proof using only real derivations

Use all nine points, with \(d=(0,0,0,0,0,1,1,1,2)\), and prescribe \(Dt_j=(1+t_j^2)d_j/2\) on \(\mathbb R\). Now \(Da_j=-b_jd_j,\ Db_j=a_jd_j\). With \(X=Dx,\ U=Du,\ V=Dv\), differentiation gives \(u\cdot U=v\cdot V=0,\ u\cdot V=-v\cdot U\). Dropping the point index,
\[
 \|Dx_j\|^2=\|X+aU+bV\|^2+
 2d(-b X\cdot u+a X\cdot v+U\cdot v)+d^2 .
\]
Here the cross term uses \(a^2+b^2=1\). This vector of values equals the column \(d^2\) plus a linear combination of the eight columns
\(1,a,b,a^2,ab,da,db,d\).

The resulting nine columns are independent. In a vanishing linear combination the first five rows annihilate the combination of the first five columns. Multiplying by \((1+t^2)^2\) gives a polynomial of degree at most four with five distinct roots. Its odd coefficients force both coefficients of \(b,ab\) to vanish. The even polynomials \((1+t^2)^2,1-t^4,(1-t^2)^2\) are independent by comparison of coefficients. At the next three rows the remaining equation is affine in \(a,b\) with constant the sum of the \(d,d^2\) coefficients. Noncollinearity kills both linear coefficients and that sum. The last row gives a second independent equation since \(d=2\). This proves invertibility.

Choose real weights \(c_j\) annihilating the first eight columns and pairing to \(1/2\) with the last. Apply the coloring lemma with \(F_j(y)=c_j\|Dy\|^2,\ B=20\). This alternative excludes the whole nine-point configuration directly. Rational parameters in the finite tests check the interpolation and differentiation identities as formal substitutions only. A derivation kills rational numbers, so these tests do not instantiate algebraic independence.

### Formalization blueprint · `uncompiled_source`

Use the real route for the exact theorem. In `OAI.EuclideanRamsey.NineStatement`, split into injectivity, distances and the negation. For the last take `r = 20 ^ 9` and specialize a hypothetical `Ramsey` witness. Work in coordinates on `Fin D → ℝ` for the derivation. Obtain the congruent frame from the two-difference Gram matrix, record the differentiated orthonormal identities as three scalar sums, and use `Finset.sum_add_distrib` and `ring` to collect the nine columns. Prove the polynomial root bound after clearing \(1+t^2\) twice, then invert the transpose of the evaluation matrix on the last coordinate scaled by \(1/2\). Encode tuples by `Fintype.equivFin` and `Fintype.card_fun`. For the contradiction use the integer sum of floor differences and the strict estimate from equal bins. In the stronger route all coordinate sums must be bilinear over ℂ. The coefficient calculation reduces to this fragment.

```lean4
example (p_dp p_q : ℂ) (h : p_dp = 0) (k : 2 * p_q = 1) :
    2 * Complex.I * (p_dp - Complex.I * p_q) = 1 := by
  calc
    _ = -(Complex.I ^ 2) * (2 * p_q) := by rw [h]; ring
    _ = 1 := by rw [Complex.I_sq, k]; norm_num
```

## 3. A graph criterion at each carrier size

FiniteCongruenceGraph.lean:57-59
```lean
theorem graph_criterion (Lat : Type) [Fintype Lat] [Lattice Lat] [OrderBot Lat] :
    Representable Lat ↔ HasGraphWitness Lat := by
  sorry
```

Throughout, order equivalence relations by inclusion as in the source. A congruence is an equivalence relation compatible with every listed operation on coordinatewise related tuples. Write \(C\) for the finite carrier of positive size. For a map \(c:C^2\to L\), an admissible placement \(g:C\to C\) satisfies \(c(gx,gy)\le c(x,y)\) for all pairs. A marked edge is an ordered seed pair mapped by such a placement. Connectedness is the equivalence relation generated by the marked edges, allowing symmetry and reflexivity.

### From algebra to coloring

Let \(\Phi:L\simeq_o\operatorname{Con}(A)\) be the supplied order isomorphism. The universal relation is compatible and any intersection of congruences is compatible, by applying each operation in each relation separately. Thus there is a smallest congruence \(\theta_{xy}\) containing a given pair, obtained by intersecting all congruences containing it. Define \(c(x,y)=\Phi^{-1}(\theta_{xy})\). The key identity is
\[
                 c(x,y)\le l\quad\Longleftrightarrow\quad x\,\Phi(l)\,y. \tag{2}
\]
The forward implication uses membership of the pair, and the reverse uses minimality and order reflection.

Symmetry follows from (2) and symmetry of every congruence. Equality is the least congruence, so color bottom is equivalent to equality. At level \(l=c(x,z)\vee c(z,y)\), transitivity in \(\Phi(l)\) gives \(c(x,y)\le l\). If \(l\not\le u\), the relation \(\Phi(l)\) is not contained in \(\Phi(u)\), so a pair in the difference supplies the separation witness.

It remains to verify connectivity for a nonempty finite seed set \(S\). Let \(E\) be the equivalence closure of its marked edges. Identity is admissible and admissible maps compose by transitivity of the order. Thus \(S\subseteq E\), and every admissible map preserves \(E\). Indeed it sends each generating edge to a generating edge by composition, and maps the reflexive, symmetric and transitive derivations to the corresponding derivations.

Every elementary translation of the algebra, obtained by fixing all but one input of an operation, preserves each congruence by compatibility and reflexivity on the fixed inputs. Taking the congruence at level \(c(x,y)\) shows by (2) that it is admissible. Therefore \(E\) is a congruence. For two coordinatewise \(E\)-related tuples, change coordinates in order one at a time. Each change gives \(E\)-related outputs by the elementary translation property, and transitivity combines them. For an operation of arity zero the tuples coincide and reflexivity suffices.

Write \(E=\Phi(e)\) using surjectivity. Since \(E\) contains the seeds, their color join \(s=\bigvee_{(x,y)\in S}c(x,y)\) satisfies \(s\le e\). By (2) every pair of color at most \(s\) belongs to \(E\). Conversely every marked edge has color at most \(s\) by admissibility, so its equivalence closure lies in \(\Phi(s)\). This proves \(E=\Phi(s)\), in particular the final witness clause.

### From coloring to algebra

Given the graph witness on \(C\), enumerate the finite set of **all** admissible placements by a bijection from `Fin numOps`, where `numOps` is its cardinality. For each index set the arity to one and apply the corresponding map to tuple entry zero. This has exactly the required finite signature.

For each \(l\in L\), let \(R_l(x,y)\) mean \(c(x,y)\le l\). Symmetry and the bottom clause give symmetry and reflexivity. If two successive colors are at most \(l\), so is their join, hence so is the endpoint color by the witness triangle inequality. Every listed map preserves this equivalence relation by admissibility. The resulting map \(l\mapsto R_l\) is monotone and reflects order by the separation clause, so it is injective.

For an arbitrary congruence \(T\) of this unary algebra take the finite set of **all ordered pairs of \(T\)** as seeds. There is at least one diagonal seed because the carrier is nonempty. Let \(s\) be the join of the seed colors. Directly \(T\subseteq R_s\). Every marked edge is in \(T\) because its placement occurs in the enumeration and preserves \(T\). Thus the generated equivalence is contained in \(T\). The last graph clause gives \(R_s\subseteq T\), proving surjectivity. This constructs an order isomorphism on exactly the original carrier. Both existential implications follow. The proof gives no blanket existence of witnesses for all finite lattices. `NO_FORCED_LINK` applies to such a claim.

### Nonvacuity and a necessary condition

* On one point the unique bottom coloring witnesses the singleton lattice, including the case of an algebra with no operations. With three points and distinct atom colors on the three unordered pairs, one obtains the five-element diamond. The triangle inequality holds since different atoms join to top. Single-atom seeds already connect the required pair and seeds of two different atoms connect the whole triangle. The diagonal case is reflexive. Atom colors witness separation, including lower level top against a proper upper level by choosing a missing atom.
* In the four-element Boolean lattice take \(c(0,1)=a,\ c(1,2)=b,\ c(0,2)=1\), where \(a,b\) are the atoms. Use symmetry and diagonal bottom. Thresholds are equivalences and separate the four levels. Seeds of colors \(a,b\) together connect the three vertices. A seed of color top can be mapped to \(01\) or \(12\) by the admissible maps with respective value lists \((0,1,1)\) and \((1,1,2)\), reversing paths if needed. Other seeds are handled by identity and reflexivity.
* On four vertices instead use \(c(0,1)=a,\ c(2,3)=b\) and top on all cross pairs. The thresholds are still equivalences and separate the levels. Yet seeds \(01,23\) have join top and their admissible images cannot cross between the two pairs. Thus the first four clauses alone do not imply the fifth. This is a failure of this coloring, and the preceding three-point example represents the same lattice.
* For the two-element lattice with all distinct pairs colored top on three points, all maps are admissible and one off-diagonal seed generates every pair. Restricting to identity and constants would leave the third point disconnected from seed \(01\). This checks why preservation by the whole enumerated family matters in the reverse argument.

### Formalization blueprint · `uncompiled_source`

In `OAI.FiniteCongruence`, split by `constructor`. For the forward implication define a `Setoid` by quantification over all congruences containing the pair, prove `Compatible` pointwise, then apply `Φ.symm`. Use `Finset.sup_le_iff` to compare seed colors with the level of the generated congruence. For the translation argument interpolate tuples by `fun i => if i.val < k then right i else left i` and induct on \(k\) up to the arity. For the reverse implication use `classical` and `Fintype.ofFinite` for the admissible subtype, enumerate by `(Fintype.equivFin _).symm`, and take `Finset.univ.filter` on ordered pairs for the seed set. Package the bijection by `Equiv.ofBijective` and the threshold inclusion iff for `OrderIso.map_rel_iff'`. The following is the closure step, within the original namespace with the original definitions available.

```lean4
theorem map_connected {L C : Type} [Preorder L] {c : C → C → L}
    {S : Finset (C × C)} {g : C → C} (hg : Admissible c g)
    {x y : C} (h : Connected c S x y) : Connected c S (g x) (g y) := by
  unfold Connected at *
  induction h with
  | rel x y hxy =>
    obtain ⟨f, hf, e, he, hx, hy⟩ := hxy
    exact Relation.EqvGen.rel _ _
      ⟨g ∘ f, fun a b => le_trans (hg (f a) (f b)) (hf a b),
        e, he, congrArg g hx, congrArg g hy⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm x y h ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z hxy hyz ihxy ihyz => exact Relation.EqvGen.trans _ _ _ ihxy ihyz
```

## Certificate boundaries

Both verifiers run standalone from this directory. When `refs/ComparatorChallenges/` is present the primary program pins the three input hashes and checks the quoted ranges byte for byte; when absent those upstream line-pin checks skip gracefully. All mathematical checks run unchanged in both cases. The primary program tests conditional trees on uniform subcells, bounds all scalar constants by rational arithmetic, computes both interpolation identities, and rebuilds finite congruence lattices from operations. Its negative controls deliberately perturb one premise or calculation. The second program is independently written. Neither computation is used as a proof by extrapolation.
