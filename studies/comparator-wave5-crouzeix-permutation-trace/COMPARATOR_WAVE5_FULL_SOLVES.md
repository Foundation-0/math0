# Operator geometry, permutation Fourier bounds and trace ideals

## Scope and reading guide

The three primary targets are **HilbertCrouzeix**, **PartialPermutation** and **TraceIdealTransportSupport**. They have disjoint lists of declarations. A fourth file, **HadamardCubeFiber**, has a short independent solution. **DirectCrouzeix** contributes only its sharpness theorem. Together these give 24 mathematical proofs, 23 in four complete files and one separate theorem. The appendix quotes the literal obligations, including their original proof placeholders. The Lean 4 blueprints are tagged `uncompiled_source`. No elaboration or kernel check is claimed.

|File under `refs/ComparatorChallenges/`|Declaration lines, inclusive of source placeholders|Result|
|---|---|---|
|`HilbertCrouzeix.lean`|115–118, 120–129, 131–134, 136–137|4 of 4|
|`PartialPermutation.lean`|110–111, expanding 93–108|1 of 1|
|`TraceIdealTransportSupport.lean`|61–66, 71, 72–73, 74–75, 76–78, 79–80, 91, 92–93, 94–95, 134–135, 157, 158, 159–160, 164–165, 193–195, 225–227, 229–231|17 of 17|
|`HadamardCubeFiber.lean`|28–33|1 of 1|
|`DirectCrouzeix.lean`|37–38|1 of 2, lower bound only|

The first pass covered the fifteen nominated candidates. The additional operator and matrix files and the single sharpness result were selected after that pass. The local Lean statements and companion declaration lists from `openai/math` determine the scope. No other challenge is used as a premise. The similarly named `CrouzeixHilbert.hilbert` is outside the claim. Complex inner products are conjugate linear in the first argument.

## 1. HilbertCrouzeix

### Numerical closure geometry · `HilbertCrouzeix.lean:115–118`

Write \(W=\{\langle x,Ax\rangle:\|x\|=1\}\) and \(K=\overline W\). Cauchy–Schwarz gives \(|z|\le\|A\|\) on \(W\), hence on \(K\). This closed bounded subset of the real plane is compact. On a zero space \(W=K=\varnothing\), convex by definition. Every endomorphism then equals the identity, even the zero map, and is a unit. The spectrum is empty.

For convexity take two witnessing vectors. If their span has dimension one the two values coincide by unit-modulus scaling. Otherwise choose an orthonormal basis of their span by normalizing the first and then the orthogonal remainder of the second. Put \(a_{ij}=\langle e_i,Ae_j\rangle\). No invariance assumption is needed. For a unit coordinate pair \((u,v)\) put
\[
 s=|u|^2-|v|^2,\qquad t+iw=2\bar u v .
\]
Then \(s^2+t^2+w^2=1\). Every point of this sphere occurs. For \(s>-1\) use \(u=\sqrt{(1+s)/2}\), \(v=(t+iw)/(2u)\), and at the other pole use \((0,1)\). The numerical value is
\[
 \tfrac12\big[a_{11}+a_{22}+(a_{11}-a_{22})s+
              a_{12}(t+iw)+a_{21}(t-iw)\big].
\]
Its real-linear part maps three real dimensions to two, so it kills a unit vector \(h\). Any point \(p\) of the closed unit ball can be moved along \(p+\lambda h\) to the sphere without changing the image. The squared length is continuous, starts at most one and tends to infinity. Thus this affine image of the sphere is the image of the convex ball. It contains the full segment between the given numerical values, still in \(W\). Taking limits of segments proves convexity of \(K\).

For nonzero \(H\) and \(z\notin K\), choose \(\delta=\operatorname{dist}(z,K)>0\). With \(T=zI-A\), scaling gives for every \(x\)
\[
 \delta\|x\|^2\le|\langle x,Tx\rangle|\le\|x\|\|Tx\|.
\]
Thus \(T\) is injective and its range is closed, since convergence of \(Tx_n\) forces \(x_n\) Cauchy and \(H\) is complete. If \(y\) lies outside the range, choose range vectors \(v_n\) whose distances to \(y\) tend to the infimum \(r\). The parallelogram identity gives
\(\|v_n-v_m\|^2\le2\|y-v_n\|^2+2\|y-v_m\|^2-4r^2\).
Their limit \(v\) is in the range. Minimizing along \(v+tq\) and \(v+itq\) for real \(t\) and range vectors \(q\) gives \(\langle y-v,q\rangle=0\). Substitution \(x=y-v\ne0,\ q=Tx\) contradicts the displayed bound. The linear inverse is bounded by \(1/\delta\) and gives a two-sided unit. This proves the spectral inclusion, with equality in the inverse estimate for \(A=\alpha I,\ z\ne\alpha\).

### Finite compression · `HilbertCrouzeix.lean:120–129`

Here the source explicitly omits completeness. With the coordinate basis \(e_j\) of \(\mathbb C^m\) write the **algebraic** tensor \(\xi=\sum_j x_j\otimes e_j\) by distributing each pure summand. Set
\[
 E=\operatorname{span}_{\mathbb C}\{A^k x_j:0\le k\le d,\ 1\le j\le m\}.
\]
It has dimension at most \(m(d+1)\). Its orthogonal projection \(P\) exists even in an incomplete ambient space, by taking coefficients in a finite orthonormal basis. Put \(J:E\hookrightarrow H,\ C=PAJ\), and let \(\eta\) be the image in the completion of \(\sum_j(x_j\text{ in }E)\otimes e_j\). The completed inclusion sends it to \(\xi\) in the ambient completion. For \(0\le k\le d\),
\(JC^k(x_j\text{ in }E)=A^kx_j\)
by induction, since at the next required step \(A^{k+1}x_j\in E\) and projection fixes this vector. Tensor with \(B_k e_j\) and sum over \(j,k\). This is exactly the second equality since each completed map agrees with its original map on embedded vectors. Empty sums give \(E=0\) when \(m=0\) or when all \(x_j=0\), and \(d=0\) needs only the initial vectors. No assertion about \(A(E)\subset E\) was used.

The dimension bound is sharp for a single polynomial and a single tensor. For \(m>0\) take an orthonormal basis \(v_{j,k}\) indexed as above, let \(A\) shift each chain forward with last image zero, \(x_j=v_{j,0}\), and take only \(B_d=I_m\) nonzero. Any solution has \(x_j\in E\) and \(JC^d(x_j\text{ in }E)=v_{j,d}\) by reading tensor coordinates. Indeed for finite-dimensional \(E\) the coefficient map is already onto \(E^m\) and isometric by orthogonality, so completion introduces no extra vectors. Each step of the projected shift is contractive, and the initial and final norms are one. Every intervening projection preserves norm and therefore fixes its input by Pythagoras. Induction forces every basis vector into \(E\), also for \(d=0\).

### Rational denominators · `HilbertCrouzeix.lean:131–134`

Fix \(i,j\). Nontriviality produces a normalized vector, hence a point of \(K\). By `hR` the denominator \(p\) is nonzero there and has no root anywhere on \(K\). A nonconstant complex polynomial has a root by the following minimum argument. Its modulus tends to infinity by domination by the leading term, so it attains a global minimum at \(z_0\) on a sufficiently large closed disk. If \(p(z_0)\ne0\), divide the expansion there by \(p(z_0)\), obtaining \(1+c w^\ell+O(|w|^{\ell+1})\) with \(c\ne0,\ \ell\ge1\). Choose a direction with \(c w^\ell=-|c|\,|w|^\ell\) by dividing the required angle by \(\ell\). At sufficiently small positive radius the remainder has modulus at most half the decrease and the new modulus is strictly smaller. Dividing out roots and inducting factors \(p\) into a nonzero constant and linear factors \(X-z\). By the geometry proof each \(A-zI\) is a unit, since so is its negative. Polynomial evaluation preserves this product, including the constant-only case. This proves `IsUnit`. For \(m=0\) the entry quantifiers are empty.

The exclusion of zeros on the closure matters. On \(\ell^2(\mathbb N)\) take \(Ae_j=(j+1)^{-1}e_j\), \(j\ge0\). All numerical values are strictly positive, but \(0\in K\) by the basis sequence and \(A\) has no bounded inverse. The rational function \(1/X\) tests precisely that failure. Conversely, a pole in \(K\) need not force noninvertibility, as \(2E_{12}\) below has \(1\in W\) and \((I-2E_{12})^{-1}=I+2E_{12}\).

### Zero space · `HilbertCrouzeix.lean:136–137`

A subsingleton normed group consists of zero, so has no unit vector. The empty branch of `normSup` gives zero for every \(m,F\), with no boundedness requirement. Tensoring the zero space gives zero by pure-tensor generation, and a singleton remains a singleton on completion by density. Every continuous endomorphism of this amplification is zero. This applies simultaneously to the polynomial, holomorphic and rational terms, whatever the choices inside their definitions. Each inequality is \(0\le0\). This covers all positive sizes requested and even size zero. The zero space and \(\mathbb C\) respectively realize the two dimension regimes.

### Lean 4 blueprint · `uncompiled_source`

* For geometry split on `subsingleton_or_nontrivial H`. Prove a lemma realizing the real unit sphere by two complex coordinates and a kernel lemma for the real-linear map `(Fin 3 → ℝ) →ₗ[ℝ] ℂ`. Expand `inner_add_left` and scalar products in the two-vector span. Use closure convexity and closed bounded compactness on ℂ. Outside the closure derive the inner estimate by normalization, use completeness to close the range and apply the orthogonal complement argument. Package the bounded inverse as a unit and unfold spectrum.
* For compression introduce a lemma on pure tensors for `tensorInclusion` and `tensorOp` after coercion into the completion. Either distribute in the standard basis or use `TensorProduct.induction_on` to obtain a finite list of pure tensors. Span the finite image of the list indices times `Fin (d+1)` under the power map. Install `letI` for finite dimension, then use the projection-on-members lemma in the power induction. Push the maps through both finite sums. Keep this proof inside `omit [CompleteSpace H]`.
* For the rational goal specialize `hR` at each root, use splitting over ℂ and `Polynomial.aeval` on constants and \(X-Cz\), then multiply units. For the last goal derive a subsingleton on the tensor product by induction and on its completion by density. Apply `Subsingleton.elim` to endomorphisms, unfold `ZeroConclusion` and simplify `normSup` with the empty range.

## 2. PartialPermutation

### Complementary cosets · `PartialPermutation.lean:93–111`

Write \(G=S_X\), \(H_i=S_{M_i}\) extended by the identity, \(d=\dim V\), \(D=d^{1/b}\), and \(T=\sum_g f(g)\rho(g)\). Irreducibility gives \(d\ge1\). An element fixing the complement of a block permutes the block by bijectivity. The \(H_i\) commute elementwise across different indices and their product is a direct product, since a product equal to the identity restricts to the identity on each block. All blocks are nonempty and \(b>0\). The caps imply \(B\ge0\) even for \(f=0\), by applying any one of them to the identity coset.

We first justify the degree convention, then prove that `symmetricDegreeConstant` is an actual finite upper bound, then apply it to the two squared norms.

#### Counting types with their correct multiplicity

For a finite group \(L\), average any positive definite inner product over \(L\) to obtain an invariant one. Orthogonal complements of invariant subspaces are invariant, so repeated splitting gives irreducible summands. For irreducibles, a nonzero intertwiner is an isomorphism by kernel and image, and an intertwining endomorphism is scalar by subtracting one eigenvalue (the polynomial argument in Section 1 applies). Thus the average
\[
 |L|^{-1}\sum_h \sigma(h) Q \pi(h)^*
\]
is zero for inequivalent unitary types and is \(\operatorname{tr}(Q) I/r\) for identical models of dimension \(r\), by trace invariance. Taking matrix units gives, for one representative per type,
\[
 \mathbb E_h\,\sigma(h)_{ab}\overline{\pi(h)_{cd}}
 ={\bf1}_{\sigma=\pi}\delta_{ac}\delta_{bd}/r_\sigma .
\]
In particular irreducible characters (traces) are orthonormal in the space of functions constant on conjugacy classes. Conversely a unitary representation whose character has squared norm one is irreducible, since this norm is the sum of squares of multiplicities.

Every irreducible occurs in the source left regular representation. For a fixed nonzero linear functional \(\ell\), the map \(v\mapsto[h\mapsto\ell(\sigma(h^{-1})v)]\) is a nonzero intertwiner and hence injective. Group-algebra submodules are exactly invariant complex subspaces, by linearity and the basis group elements. In a fixed irreducible splitting, projections to the summands intertwine. Thus the sum of all simple submodules of a given type is precisely the direct sum of the copies of that type in the splitting. Distinct types give distinct nonzero components. This identifies `IrreducibleIndex` with types and ensures that `componentSimple` selects **one** copy of the right degree, independently of choice.

For \(S_n\) we give the needed dimension estimate without invoking a dimension formula. A partition \(\lambda\) of \(n\) is a diagram of left-justified rows of decreasing weak lengths. A filling \(U\) uses each label once. A tabloid \(\{U\}\) retains the sets in the numbered rows. Give the permutation space \(M^\lambda\) on these tabloids its orthonormal basis. Let \(C_U\) permute labels within each column independently, and put
\[
 K_U=\sum_{c\in C_U}\operatorname{sgn}(c)c,\qquad e_U=K_U\{U\}.
\]
The coefficient of \(\{U\}\) is one since a row and a column meet at most once. We have \(K_U^*=K_U\) and \(K_U^2=|C_U|K_U\) by inversion and multiplication in \(C_U\).

On a tabloid of shape \(\mu\), \(K_U\) vanishes if two labels of a column of \(U\) lie in the same tabloid row, by pairing terms using their transposition. Otherwise, writing \(\lambda'_j\) for column heights, for every \(a\)
\[
 \sum_{i\le a}\mu_i\le\sum_j\min(a,\lambda'_j)=\sum_{i\le a}\lambda_i .
\]
When \(\mu=\lambda\), every individual column attains its capacity for every \(a\). Its labels therefore occupy exactly its initial \(\lambda'_j\) rows in the tabloid. The tabloid is \(c\{U\}\) for some \(c\in C_U\), and its image is \(\pm e_U\). Thus \(K_U M^\lambda=\mathbb C e_U\). The span \(S^\lambda\) of all the \(e_U\) is invariant by relabeling. Each nonzero invariant subspace of it contains a vector with nonzero inner product against some \(e_U\). Applying the self-adjoint \(K_U\) gives a nonzero multiple of that \(e_U\), hence relabeling gives the entire span. This proves irreducibility. If \(S^\lambda\) embeds in \(M^\mu\), \(K_U\) acts nontrivially there since it acts by \(|C_U|\) on \(e_U\). The displayed inequalities follow. Isomorphism of \(S^\lambda,S^\mu\) gives both directions and hence \(\lambda=\mu\). Finally conjugacy classes in \(S_n\) correspond to partitions by cycle lengths, since relabeling the cycles conjugates any two permutations of the same type. Character orthogonality bounds the number of types by that many classes. Our list is exhaustive.

A standard filling increases along every row and column. Its \(e_U\) has leading tabloid \(\{U\}\) in the lexicographic order on the row numbers of labels \(1,\ldots,n\), least first. Indeed the least label moved by a nonidentity column permutation has a larger preimage lower in that column. Its new row number increases while earlier ones stay fixed. Distinct standard fillings have distinct leading tabloids since row sorting recovers the filling. Hence these vectors are independent by triangularity.

Let \(M\) be the larger of width and height, \(k=n-M\), and \(L=\max_{(i,j)\in\lambda}(i+j-1)\) in one-based coordinates. List cells by increasing antidiagonal index \(i+j-1\), assigning consecutive labels in any order within a layer. Each assignment is standard and each layer up to \(L\) occurs by taking a path to a maximizing cell. With layer sizes \(m_t\),
\[
 r_\lambda=\dim S^\lambda\ge\prod_{t=1}^L m_t!\ \ge 2^{n-L}\ \ge 2^{k/2}.
\]
For the middle bound use \(m!\ge2^{m-1}\) for \(m\ge1\). A first-row or first-column index is at most \(M\). For \(i,j\ge2\), the filled rectangle gives \(n\ge ij\ge 2(i+j-1)-2\) and \(M\ge2\). Thus \(L\le(n+M)/2\) in all cases. This argument concerns the largest **index**, irrespective of the largest layer size.

For fixed \(n,k\) there are at most \(2p(k)\) such diagrams, by transposing if needed and deleting the first row of length \(n-k\), with \(p(0)=1\). For \(q=2^{-u/2}\in(0,1)\), every finite partial sum up to \(N\) of \(\sum p(k)q^k\) is bounded by \(\prod_{j=1}^N(1-q^j)^{-1}\), by expanding the geometric factors according to part multiplicities. Its logarithmic upper bound is \(\sum_{j=1}^N q^j/(1-q^j)\le q/(1-q)^2\), using \(-\log(1-x)\le x/(1-x)\) by integration. Consequently
\[
 Z_n(u)=\sum_{\lambda\vdash n}r_\lambda^{-u}\le2\exp(q/(1-q)^2).
\]
The set defining the real supremum is nonempty (take \(n=1\)) and bounded above. Write \(Z(u)\) for its supremum. Relabeling each nonempty block therefore gives \(Z_{|M_i|}(u)\le Z(u)\). The positivity of \(u\) enters here.

#### A projection estimate that retains the left cosets

The irreducibles of \(\prod_i H_i\) are the tensor products of the individual irreducibles. Indeed their characters are products, orthonormal by factoring finite sums. The norm-one criterion gives irreducibility and distinctness. Their number equals the product of the numbers of classes, which counts all classes of the product, so orthogonality leaves no more. Split \(V\) orthogonally under this product. Every occurring tensor type has \(\prod_i r_i\le d\), hence some \(r_i\le D\). Let \(P_i\) project onto all summands with \(i\)-th degree at most \(D\). These projections are diagonal on the same splitting and cover each summand at least once. In an adapted orthonormal basis, summing column norms gives
\[
 \|T\|_{\rm HS}^2\le\sum_i\|TP_i\|_{\rm HS}^2.
\]

Fix \(H=H_i\), and form the central function
\[
 e(h)=|H|^{-1}\sum_{r_\pi\le D}r_\pi\,\overline{\chi_\pi(h)} .
\]
On an irreducible \(H\)-type, \(\sum_h e(h)\pi(h)\) is scalar by centrality and its trace, by character orthogonality, is its dimension or zero according to the cutoff. Thus \(\sum_h e(h)\rho(h)=P_i\). Define on functions on \(G\)
\[
 (Qf)(g)=\sum_{h\in H}e(h) f(gh^{-1}).
\]
This is an orthogonal projection for counting measure. Indeed \(e(h^{-1})=\overline{e(h)}\) gives self-adjointness by change of variables. For idempotence the convolution square has coefficients
\(\sum_h e(h)e(h^{-1}k)=e(k)\), obtained by expanding the second character as
\(\overline{\chi_\pi(h^{-1}k)}=\sum_{a,b}\pi(h)_{ab}\overline{\pi(k)_{ab}}\)
and using the preceding scalar action. Changing variables \(g=xh\) gives exactly
\(\sum_g (Qf)(g)\rho(g)=TP_i\).
In particular the sum over \(h\) uses the **left** coset \(gH\).

Set \(R_i=\sum_{r_\pi\le D}r_\pi^2\). Unitarity gives \(|e(h)|\le R_i/|H|\). Since \(f\ge0\), the cap and \(|H|[G:H]=|G|\) give
\[
 |Qf(g)|\le B R_i/|G|,\qquad
 \sum_g |Qf(g)|^2=\langle f,Qf\rangle\le B R_i/|G|.
\]
The last step uses \(\sum f\le1\). For any complex function \(v\) on \(G\), orthogonality of the \(d^2\) conjugated entries of \(\rho\), scaled by \(\sqrt{d/|G|}\) for counting measure, gives
\[
 \frac{d}{|G|}\left\|\sum_g v(g)\rho(g)\right\|_{\rm HS}^2\le\sum_g |v(g)|^2
\]
by subtracting the orthogonal projection and taking squared norms. Using \(v=Qf\) gives \(\|TP_i\|_{\rm HS}^2\le B R_i/d\). Since \(r^2\le D^{u+2}r^{-u}\) on the cutoff, summing yields precisely
\[
 \|T\|_{\rm op}^2\le\|T\|_{\rm HS}^2\le b B Z(u)\,d^{-1+(u+2)/b}.
\]
Here the trace of \(T^*T\) is the sum of squared column lengths, real already, and the first inequality follows by Cauchy–Schwarz on a unit linear combination of those columns. Finite dimension makes the continuous map in the source the same linear action. No normality of \(T\) is assumed.

#### Attainment and controls

Uniform probability on \(G\) satisfies every cap with \(B=1\), including singleton blocks. For \(X\) a singleton, \(b=1,\ d=1\), all inequalities through the **local** degree sum \(Z_1=1\) are equalities. The global supremum is at least \(Z_2=2\). We make no optimality claim about that final relaxation. A genuinely non-normal equality in the operator versus Hilbert–Schmidt step occurs on the sum-zero plane of \(S_3\). It is irreducible since any nonzero vector has two unequal coordinates, so subtracting its transposition gives a multiple of a coordinate difference and the orbit spans. With \(s=(12),\ g=(123)\) give mass \(1/2\) each to \(g,gs\), and take one full block and \(B=1\). The transform is \(g(I+s)/2\), a rank-one partial isometry there with distinct initial and final lines, hence both squared norms equal one. If the mass bound is dropped, on one point set \(B=f=Z(u)+1\). The transform squared exceeds \(BZ(u)\). This uses the proven finiteness of \(Z(u)\).

### Lean 4 blueprint · `uncompiled_source`

1. Work with finite sums and an orthonormal basis. Model the averaging operator on rectangular matrices, prove the intertwiner identity by reindexing, and specialize to matrix units. Identify simple `ℂ[G]` submodules with invariant subspaces by expansion on `MonoidAlgebra.single`. Decompose by dimension induction and group summands by type. Prove that any chosen simple inside a component has the same finrank by projection to a summand.
2. Encode diagrams by finite decreasing lists of positive naturals, tabloids by row assignments with prescribed fiber sizes, and \(K_U\) by a finite signed sum. Prove transposition cancellation and capacities, then use the leading row-index words for linear independence. Count conjugacy classes by cycle type and bound the finite sums by the finite geometric products above. Use `csSup_le` and `le_csSup` with the explicit uniform bound and membership witnesses.
3. Restrict to the block product via permutations extended by identity. Use the character norm criterion to index the orthogonal splitting. Define the central kernels and prove the displayed convolution identity with `Finset.sum_comm` and multiplication equivalences. Prove the left-coset bound before taking the inner product. Apply the orthogonal-family Bessel inequality to conjugate coordinate functions. Rewrite trace and operator norms in the orthonormal basis. Use positive finrank and `Real.rpow` multiplication laws only with positive bases to finish both conjuncts.

## 3. TraceIdealTransportSupport

Denote the source positive cone by \(A_+\), and use \(x^*\) for star. Write \(N_\tau=\{x:\tau(x^*x)<\infty\}\), \(F_\tau=\overline{N_\tau}\) and \(Z_\tau=\{x:\tau(x^*x)=0\}\). Below we prove that the source `finIdeal` and `zeroIdeal` have carriers \(F_\tau\) and \(Z_\tau\), respectively. No density of the finite part, boundedness of a trace, unit in \(A\), or faithfulness is required.

### Elementary order and ideal facts used in the proof

Neither a quotient representation theorem nor a continuity assertion about traces is needed. The source star order says that the positive cone consists of finite sums of \(x^*x\), including zero. It is proper, stable under sandwiches \(a\mapsto y^*ay\), and closed under scaling by nonnegative reals by scaling the squares. If \(A=0\), the cone and closed ideal lattice are singletons, all trace values are forced zero and all of the following identities hold directly. Otherwise work temporarily in the unital algebra \(U=\mathbb C I+L(A)\) of operators on the normed space \(A\), with \(L_a x=ax\). The operator norm of \(L_a\) equals \(\|a\|\), by testing on \(a^*\) for \(a\ne0\) and using the C*-identity. Its image is closed by completeness and adjoining the one-dimensional span of \(I\) keeps it closed (take the image in the normed quotient by \(L(A)\)). Identify \(A\) with this ideal.

For \(T=\alpha I+L_a\), put \(T^\dagger=\bar\alpha I+L_{a^*}\). The formula \((Tx)^*y=x^*(T^\dagger y)\) makes this independent of presentation, since \(x^*z=0\) for every \(x\in A\) forces \(z=0\). This is a conjugate-linear involutive anti-automorphism. From
\(\|Tx\|^2=\|x^*((T^\dagger T)x)\|\le\|x\|^2\|T^\dagger T\|\)
and submultiplicativity, first \(\|T\|\le\|T^\dagger\|\) for \(T\ne0\), then equality by involution, and then the C*-identity on \(U\). Write star also for this involution. Use the finite-sum-of-squares cone on \(U\). If both \(a\) and \(-a\) are positive there, then \(x^*ax=0\) for all \(x\in A\) by properness in \(A\). Expanding on \(x+y\) and \(x+iy\) yields \(x^*ay=0\) for all \(x,y\), forcing \(a=0\) as an operator. Thus the cone on \(U\) is proper.

For a self-adjoint contraction \(t\) define
\[
 s(t)=1-\sum_{j\ge1}c_j t^j,\qquad
 c_j=\frac{\binom{2j}{j}}{4^j(2j-1)}.
\]
With \(a_j=\binom{2j}{j}/4^j\), \(c_j=a_{j-1}-a_j\) and \(a_j=\prod_{l=1}^j(1-1/(2l))\to0\) by divergence of the harmonic series. Thus \(\sum c_j=1\), giving absolute convergence even at norm one. The formal scalar series satisfies \(2(1-t)s'=-s\) by the coefficient ratios and \(s(0)=1\). Hence the formal derivative of \(s^2/(1-t)\) vanishes and \(s(t)^2=1-t\) by absolute multiplication. Also \(s(t)\) is self-adjoint and \(\|1-s(t)\|\le1\).

For \(0\le h\) in \(U\) with \(\|h\|\le1\), \(h+i s(h^2)\) is unitary by commutation and the square identity. Its imaginary part has norm at most one, so \(\|1-h^2\|\le1\). Put \(b=s(1-h^2)\). Then \(b^2=h^2,\ \|1-b\|\le1\), and \(b=s(1-b)^2\ge0\). The commuting self-adjoint \(w=b-h\) satisfies \(w(b+h)w=0\). Properness forces \(wbw=whw=0\), giving \(w^3=0\) and then \(\|w\|^4=\|w^4\|=0\). Thus \(h=b\) and \(\|1-h\|\le1\). It follows that \(s(1-h)\) is a self-adjoint square root of \(h\), commuting with everything commuting with \(h\). Rescale for arbitrary positive \(h\). When \(h\in A\) is positive in \(U\), this root lies in \(A\), since for a positive contraction the series equals \(\sum c_j[1-(1-h)^j]\) with all terms in the closed ideal \(A\). This proves that the order restricts exactly to the given order and the root of any positive element of a closed ideal lies in that ideal.

Commuting positives have positive product, by sandwiching one by a commuting self-adjoint root of the other. A self-adjoint contraction \(p\) has \(1-p=s(p)^2\ge0\), so every positive \(c\) satisfies \(c\le\|c\|1\), with zero handled directly. Conversely if \(0\le p\le1\), take commuting self-adjoint roots \(v^2=p,\ w^2=1-p\) as above. Then \(v+iw\) is unitary, so \(\|v\|\le1\) and \(\|p\|\le1\). These facts give norm monotonicity on positives by rescaling.

Let \(I\) be any ideal as in lines 61–64. It is also a two-sided ideal in \(U\) by scalar stability. For \(c\in I,\ 0\le c,\ R>0,\ R\ge\|c\|\), put \(u=1-c/R\), so \(0\le u\le1\). For \(m\ge1\),
\[
 (2m+1)u^{2m}c\ \le\ \sum_{j=0}^{2m}u^j c
 = R(1-u^{2m+1})\le R1 .
\]
Indeed consecutive terms decrease by \(u^j c^2/R\ge0\). For \(y^*y\le c\), sandwiching and monotonicity give \(\|yu^m\|^2\le R/(2m+1)\). But \(y(1-u^m)\in I\) by polynomial expansion and tends to \(y\). Thus
\[
 x^*x\in I\ \Longleftrightarrow\ x\in I\ \Longleftrightarrow\ xx^*\in I,
 \qquad 0\le a\le c\in I\ \Longrightarrow\ a\in I.
\]
Use \(y=x\) for the first equivalence and star stability for the other. For the final implication use \(y\) a self-adjoint square root of \(a\), then square it. This establishes heredity with the exact closedness assumption.

### Weight existence and the finite square ideal

**`TraceIdealTransportSupport.lean:61–66`.** Define \(\omega_I(a)=0\) on positive elements in \(I\) and \(\infty\) elsewhere. It sends zero to zero. By heredity \(a+b\in I\) iff both positive summands belong, yielding extended additivity. Scaling by a strictly positive real preserves membership in both directions and preserves these two values under multiplication. The square equivalences give traciality. For any finite threshold \(t\in[0,\infty)\), the strict superlevel set is the complement of \(I\) in \(A_+\), open in its relative topology. For threshold \(\infty\) it is empty. This proves lower semicontinuity and constructs the requested trace. Its specification fixes it uniquely by function extensionality and proof irrelevance, so `ClosedIdeal.weight` obtained by choice has these values.

**Lines 71–80.** Any extended trace is monotone on \(A_+\), by writing the greater element as the smaller plus their positive difference. Zero belongs to \(N_\tau\) by `map_zero`. Star preserves it by traciality. Scalar multiplication uses \((cx)^*(cx)=|c|^2 x^*x\), applying the scaling axiom only for \(c\ne0\) and using zero separately. The remaining two estimates are
\[
 (x+y)^*(x+y)\le 2(x^*x+y^*y),\qquad
 (xy)^*(xy)\le\|x\|^2 y^*y .
\]
For the first subtract the left side to obtain \((x-y)^*(x-y)\). For the second sandwich \(x^*x\le\|x\|^2 1\) by \(y\). Monotonicity, additivity and finite positive scaling give the add and left-multiply lemmas, handling \(x=0\) directly. These constants are sharp already for equal nonzero scalars in the first and nonzero scalars in the second. Both products belong to \(A\). Star and left multiplication also give right multiplication by taking adjoints.

**Lines 91–95.** The topological closure \(F_\tau\) is closed. Multiplication on either side by a fixed element is continuous by submultiplicativity, so limits of sequences from \(N_\tau\) prove both ideal laws in its closure. The source subalgebra closure has precisely that carrier.

**Lines 134–135.** The strict superlevels of `supportWeight` at finite thresholds are exactly \(\{\tau>0\}\), open by lower semicontinuity. At \(\infty\) the superlevel is empty. In particular the finite square set for this weight is \(Z_\tau\), already closed since \(x\mapsto x^*x\) into \(A_+\) is continuous and \(\{\tau=0\}\) is closed. Thus `zeroIdeal` has exactly carrier \(Z_\tau\).

### Classification and transport

**Lines 157–160.** Pointwise addition fixes \(\omega_I+\omega_I=\omega_I\) since both possible values are idempotent. Its finite square set is \(I\) by the square equivalences, so its closure is \(I\). If \(I\subseteq J\), pointwise \(\omega_I+\omega_J=\omega_I\). Conversely this equality applied to \(x^*x\) for \(x\in I\) forces \(x^*x\in J\), hence \(x\in J\). This also fixes the inclusion direction.

**Lines 164–165.** If \(\tau+\tau=\tau\), every finite value is zero by ordinary finite addition. Thus \(N_\tau=Z_\tau\) is closed. For \(a\ge0\) take a self-adjoint root \(v^2=a\). Then
\[
 \tau(a)=0\iff v\in N_\tau=F_\tau\iff a\in F_\tau
\]
by the ideal square equivalence. The only remaining value is \(\infty\). Hence \(\omega_{F_\tau}=\tau\).

**Lines 193–195.** For the additive bijection \(e\), \(e(\omega_I)\) is idempotent by additivity. The composed equivalence in the source sends \(I\) to \(L(I)=F_{e(\omega_I)}\) as a closed ideal. The preceding paragraph gives \(\omega_{L(I)}=e(\omega_I)\). The bijection on ideals follows also by the same argument for \(e^{-1}\), which is additive by injectivity of \(e\). The addition test on weights gives order preservation and reflection.

**Lines 225–231.** Two separate identities recover the entire transport:
\[
 \tau+\omega_I=\tau\iff F_\tau\subseteq I,\qquad
 \tau+\omega_I=\omega_I\iff I\subseteq Z_\tau .
\]
For the first, the equality says every positive \(a\) of finite value is in \(I\). Taking \(a=x^*x\) gives \(N_\tau\subseteq I\), hence the closure inclusion. Conversely a finite positive input \(a\) has a self-adjoint square root in \(N_\tau\), so lies in \(I\) under that inclusion. Infinite inputs always satisfy the equality. For the second, the equality says \(\tau\) vanishes on \(I_+\). Testing \(x^*x\) gives the inclusion and taking roots inside \(I\) gives the converse. Outside \(I\) the right hand side is absorbing.

Apply the two tests to \(e=F.\mathrm{toEquiv}\) and \(\sigma=e(\tau)\). By additivity, injectivity and the weight formula, for every closed ideal \(I\),
\[
 L(F_\tau)\subseteq L(I)\iff F_\sigma\subseteq L(I),\qquad
 L(I)\subseteq L(Z_\tau)\iff L(I)\subseteq Z_\sigma.
\]
Surjectivity lets \(L(I)\) be either member of each proposed equality. Antisymmetry proves both. This uses a subset of the structure fields, so no implicit assumption about convergence of filters or cuts is needed.

**Non-vacuity and separation.** The identity trace-cone equivalence preserves the specified convergence definition by substitution for every filter. On \(\mathbb C^3\) take \(\tau(a,b,c)=b+\infty\cdot c\) on nonnegative coordinates, with \(0\cdot\infty=0\). This is the sum of a continuous coordinate trace and the closed-ideal weight for \(c=0\). Here \(Z_\tau=\mathbb C\times0\times0\) and \(F_\tau=\mathbb C^2\times0\). They differ and both are proper. To see why closure matters, on the nonunital algebra \(c_0\) with supremum norm take \(\tau(a)=\sum_{j\ge1}a_j\) on positive sequences. It is lower semicontinuous as the supremum of continuous partial sums and satisfies all trace axioms by nonnegative summation and commutativity. Finite sequences are dense, yet \(x_j=1/\sqrt j\) gives \(\tau(x^*x)=\infty\). Thus \(x\in F_\tau\setminus N_\tau\).

### Lean 4 blueprint · `uncompiled_source`

* Prove local helpers for monotonicity of a trace and for the ideal square test and heredity. Use the C*-unitization with its order embedding and the geometric sum estimate, or the existing continuous functional calculus for square roots and commuting products. For the approximation prove the norm bound tends to zero and use `IsClosed.mem_of_tendsto`. Unpack the star subalgebra and the two separate multiplication hypotheses.
* Build the weight record by cases on membership. Use open strict superlevels in the positive subtype and `ENNReal` addition and multiplication, splitting zero scalars before invoking `map_scale`. With `τ` explicit, reduce membership to finiteness and use the two order estimates. For multiplication in the closure apply continuity of fixed multiplication on the indicated side. Identify `zeroIdeal` via the closed preimage under `Positive.starMul`.
* Extract the formula for the chosen weight by `Classical.choose_spec`. Use structure extensionality on traces and subtype extensionality on ideals. For idempotents split finite versus top, taking `ENNReal.toReal` only on the finite branch. Unfold the composite equivalence to the finiteness ideal of the image and rewrite by idempotence. Prove the two absorption equivalences separately, transfer by `map_add` and injectivity, and instantiate the ideal variable by both inverse images before applying `le_antisymm`.

## 4. HadamardCubeFiber

### Two moments · `HadamardCubeFiber.lean:28–33`

For either square matrix \(U=H,H^{\circ 2}\), the column identity \(U^*U=6I\) gives the left inverse \(U^*/6\). A square matrix with a left inverse is injective, hence surjective in finite dimension, so \(UU^*=6I\) as well. For \(i\ne j\) and \(z_k=H_{ik}\overline{H_{jk}}\), the two off-diagonal entries give
\[
 S_1=\sum z_k=0,\qquad S_2=\sum z_k^2=0 .
\]
Every \(z_k\) has modulus one, hence \(z_k^2=z_k^3\overline{z_k}\). With \(A_a=\sum_{z_k^3=a}z_k\), the disjunction and \(a\ne b\) give
\[
 0=S_2-b\overline{S_1}=(a-b)\overline{A_a}.
\]
Cancellation proves the exact filtered sum. Neither fiber is assumed occupied. With both occupied each must have size three. Indeed after dividing by one member of that fiber every term is a cube root of unity. In a vanishing sum of \(1,\omega,\omega^2\) with \(\omega=e^{2\pi i/3}\), substituting \(\omega^2=-1-\omega\) and comparing imaginary and real parts forces equal counts. This observation describes the conditional sizes only.

**Witness and failures.** Use the matrix with entries \(\omega^{t_{ij}}\), exponent rows
`000000`, `001122`, `010221`, `012012`, `022101`, `021210`.
Subtracting any two different strings modulo three gives each residue twice (the strings are also the columns). This verifies both Gram identities. With \(a=1,b=-1\) the selected fiber has all six indices and swapping the values makes it empty. At the level of the two moments alone the list \((1,\omega,\omega^2,-1,-\omega,-\omega^2)\) realizes the split \(3+3\). We need no assertion that this particular split extends to a full matrix.

Without the second Gram hypothesis the order-six Fourier matrix \(H_{jk}=\exp(2\pi i jk/6)\) is a counterexample to the weakened claim. Its columns are orthogonal by summing geometric progressions. Rows 3 and 0 have alternating ratios \(1,-1\), second moment six, and sum three on the \(a=1\) fiber with \(b=-1\). Without the first Gram condition, flip the sign of just the upper left entry in the displayed cubic matrix. The entrywise square is unchanged. For rows 0 and 1 the unique ratio with cube \(-1\) is now \(-1\), so the filtered sum there is nonzero.

### Lean 4 blueprint · `uncompiled_source`

Derive a square-matrix row Gram lemma by multiplying the conjugate transpose by \(6^{-1}\) and reversing a one-sided inverse. Evaluate the two products at `i j` using `Matrix.mul_apply` and `hij`. Normalize `star_pow` and `mul_pow`. Prove \(z\bar z=1\) by the two norm-one hypotheses. Convert the filtered sum with `Finset.sum_filter`, rewrite conjugation of the sum termwise, and use `hab` by cases to prove the displayed subtraction identity. Cancel `a-b` with `sub_ne_zero.mpr hne` and apply injectivity of conjugation.

## 5. DirectCrouzeix

### Uniform sharpness only · `DirectCrouzeix.lean:37–38`

Use \(n=2,\ m=1,\ d=1,\ A=2E_{12}\) in one-based notation, \(B_0=[0], B_1=[1]\). For unit \((u,v)\) the numerical value \(2\bar u v\) has modulus at most \(|u|^2+|v|^2=1\) with equality at \(u=v=1/\sqrt2\). The polynomial is \([z]\), whose Euclidean operator norm is \(|z|\). The attained maximum is one, so the source real supremum is one. Tensor evaluation is \(A\otimes[1]\), identical to \(A\) under the isometric coordinate relabeling. Its norm is two since it maps \((u,v)\) to \((2v,0)\) and attains two on the second basis vector. Specializing `hc` therefore gives \(2\le c\). This also realizes the numerical data in `CrouzeixHilbert.SharpConstant` by the singleton coefficient identification. This proves the implication by a concrete test. No existence claim for a universal constant or proof of a universal upper bound is inferred. Replacing \(A\) by the normal diagonal matrix \(\operatorname{diag}(1,-1)\) gives ratio one.

### Lean 4 blueprint · `uncompiled_source`

Use `!![0, 2; 0, 0]` and two singleton coefficient matrices. Expand `Fin.sum_univ_two` and `Matrix.kronecker_apply`. Use the Euclidean coordinate norm formula to prove the two upper estimates and evaluate on the indicated unit vectors for the lower estimates. Get `rangeMaximum = 1` via `IsGreatest.csSup_eq` on the image set. Apply the hypothesis at the literal positive dimensions and simplify. This argument has no dependency on `complete_crouzeix`.

## 6. How the operator arguments connect

|Connection|Exact implication|Boundary|
|---|---|---|
|Finite matrices to operators|If a finite matrix polynomial estimate with a nonnegative constant holds uniformly in the base dimension for positive coefficient size, the compression in Section 1 transfers it to complete \(H\) for polynomials. Identify \(E\) with coordinates by an orthonormal basis. The tensor entries become the Kronecker entries, and \(W(PAJ)\subseteq W(A)\) since \(J\) is isometric and \(P=J^*\). Bound the norm on each embedded algebraic tensor using the two equalities and isometry, handling \(E=0\) directly. The numerical supremum is finite by boundedness of \(W(A)\) and continuity on its compact closure. Pass to the completion by density.|`NO_FORCED_LINK` This is a conditional transfer. It supplies no universal polynomial upper constant or contour calculus.|
|Permutation Fourier projections and non-normal matrices|The right factor \(P_i\) selects columns. Orthogonality controls their squared lengths, with possible overlap counted in the upper bound. The \(S_3\) example attains \(\|T\|_{\rm op}^2=\operatorname{tr}(T^*T)\) for a non-normal operator. The matrix \(2E_{12}\) has the same equality and unequal norm and numerical radius.|`NO_FORCED_LINK` Both spectral and numerical radii can be strictly smaller than operator norm. Upper bounds for the radii alone do not yield the same operator norm bound. There is no transfer of a permutation cap to arbitrary operators.|
|Finite spectral geometry|The two Hadamard Gram identities annihilate two moments. Their linear combination isolates a cubic fiber. The real-linear image of a sphere in Section 1 instead fills a convex planar set by a kernel direction.|`NO_FORCED_LINK` An entrywise square differs from operator composition. These finite identities give no Euclidean Ramsey coloring theorem.|
|Trace and positive operators|On finite matrices the ordinary trace of \(T^*T\) is the same column sum used in Section 2. The inequality for \(xy\) in Section 3 is the positive order inequality underlying its left ideal property.|`NO_FORCED_LINK` General extended traces can take infinity. A finite matrix experiment cannot prove ideal closure, transport between infinite algebras or a group-ring determinant assertion.|

## 7. Literal source appendix

Each heading gives a path relative to `refs/ComparatorChallenges/` and the exact inclusive lines in the following code block. The source placeholders are preserved for comparison. These are quotations, separate from the proof blueprints.


### `HilbertCrouzeix.lean:1–143`

```lean
import Mathlib

namespace OAI

noncomputable section

open Complex Set
open scoped TensorProduct Matrix.Norms.L2Operator Classical ComplexConjugate

namespace HilbertCrouzeix

universe u

abbrev Coeff (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
abbrev CoeffSpace (m : ℕ) := EuclideanSpace ℂ (Fin m)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def numericalRange (A : H →L[ℂ] H) : Set ℂ :=
  {z | ∃ x : H, ‖x‖ = 1 ∧ inner ℂ x (A x) = z}

def numericalClosure (A : H →L[ℂ] H) : Set ℂ := closure (numericalRange A)

abbrev Amplification (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : ℕ) := UniformSpace.Completion (H ⊗[ℂ] CoeffSpace m)

def tensorOp {m : ℕ} (A : H →L[ℂ] H) (B : Coeff m) :
    Amplification H m →L[ℂ] Amplification H m :=
  (TensorProduct.mapL A (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) B)).completion

def matrixPolynomial {m d : ℕ} (B : Fin (d + 1) → Coeff m) (z : ℂ) : Coeff m :=
  ∑ k : Fin (d + 1), z ^ k.val • B k

def polynomialEval {m d : ℕ} (A : H →L[ℂ] H) (B : Fin (d + 1) → Coeff m) :
    Amplification H m →L[ℂ] Amplification H m :=
  ∑ k : Fin (d + 1), tensorOp (A ^ k.val) (B k)

def normSup {E : Type*} [Norm E] (S : Set ℂ) (f : ℂ → E) : ℝ :=
  if S.Nonempty then sSup ((fun z => ‖f z‖) '' S) else 0
def contourIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (γ : ℝ → ℂ) (f : ℂ → E) : E :=
  ∫ t : ℝ in (0 : ℝ)..1, deriv γ t • f (γ t)

def contourIndex (γ : ℝ → ℂ) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * contourIntegral γ (fun w => (w - z)⁻¹)

def IsCauchyContour (K U : Set ℂ) (γ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 γ ∧ γ 0 = γ 1 ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U \ K) ∧
  (∀ z ∈ K, contourIndex γ z = 1) ∧
  (∀ z ∉ U, contourIndex γ z = 0)

def chosenContour (K U : Set ℂ) : ℝ → ℂ :=
  Classical.epsilon (IsCauchyContour K U)

variable [CompleteSpace H]

def dunfordIntegral (A : H →L[ℂ] H) (γ : ℝ → ℂ) (f : ℂ → ℂ) : H →L[ℂ] H :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    contourIntegral γ (fun z => f z • resolvent A z)

def holomorphicCalculus (A : H →L[ℂ] H) (U : Set ℂ) (f : ℂ → ℂ) : H →L[ℂ] H :=
  dunfordIntegral A (chosenContour (numericalClosure A) U) f

def matrixUnit {m : ℕ} (i j : Fin m) : Coeff m := Matrix.single i j 1

def holomorphicEval {m : ℕ} (A : H →L[ℂ] H) (U : Set ℂ) (F : ℂ → Coeff m) :
    Amplification H m →L[ℂ] Amplification H m :=
  ∑ i : Fin m, ∑ j : Fin m,
    tensorOp (holomorphicCalculus A U (fun z => F z i j)) (matrixUnit i j)
abbrev RationalMatrix (m : ℕ) := Matrix (Fin m) (Fin m) (RatFunc ℂ)

def poleFreeSet {m : ℕ} (R : RationalMatrix m) : Set ℂ :=
  {z | ∀ i j, (R i j).denom.eval z ≠ 0}

def rationalFunction {m : ℕ} (R : RationalMatrix m) (z : ℂ) : Coeff m :=
  fun i j => RatFunc.eval (RingHom.id ℂ) z (R i j)

def rationalCalculus (A : H →L[ℂ] H) (r : RatFunc ℂ) : H →L[ℂ] H :=
  Polynomial.aeval A r.num * Ring.inverse (Polynomial.aeval A r.denom)

def rationalEval {m : ℕ} (A : H →L[ℂ] H) (R : RationalMatrix m) :
    Amplification H m →L[ℂ] Amplification H m :=
  ∑ i : Fin m, ∑ j : Fin m, tensorOp (rationalCalculus A (R i j)) (matrixUnit i j)
def ZeroConclusion (A : H →L[ℂ] H) : Prop :=
  numericalRange A = ∅ ∧
  (∀ (m : ℕ) (F : ℂ → Coeff m), normSup (numericalRange A) F = 0) ∧
  ∀ (m : ℕ), 0 < m →
    (∀ T : Amplification H m →L[ℂ] Amplification H m, T = 0) ∧
    (∀ (d : ℕ) (B : Fin (d + 1) → Coeff m), polynomialEval A B = 0 ∧
      ‖polynomialEval A B‖ ≤ 2 * normSup (numericalRange A) (matrixPolynomial B)) ∧
    (∀ (U : Set ℂ) (F : ℂ → Coeff m), holomorphicEval A U F = 0 ∧
      ‖holomorphicEval A U F‖ ≤ 2 * normSup (numericalRange A) F) ∧
    (∀ (R : RationalMatrix m), rationalEval A R = 0 ∧
      ‖rationalEval A R‖ ≤ 2 * normSup (numericalRange A) (rationalFunction R))

section CompressionDefinitions
omit [CompleteSpace H]

def compression (A : H →L[ℂ] H) (E : Submodule ℂ H) [E.HasOrthogonalProjection] :
    E →L[ℂ] E := E.orthogonalProjectionOnto.comp (A.comp E.subtypeL)
def completedIsometry {V : Type*} {W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℂ V] [NormedSpace ℂ W]
    (f : V →ₗᵢ[ℂ] W) : UniformSpace.Completion V →ₗᵢ[ℂ] UniformSpace.Completion W :=
  { f.toContinuousLinearMap.completion.toLinearMap with
    norm_map' := f.isometry.completion_map.norm_map_of_map_zero
      (f.toContinuousLinearMap.completion.map_zero) }

def tensorInclusion (E : Submodule ℂ H) (m : ℕ) :
    Amplification E m →ₗᵢ[ℂ] Amplification H m :=
  completedIsometry (TensorProduct.mapIsometry E.subtypeₗᵢ (.id : CoeffSpace m →ₗᵢ[ℂ] CoeffSpace m))

end CompressionDefinitions

theorem numericalClosure_geometry (A : H →L[ℂ] H) :
    IsCompact (numericalClosure A) ∧ Convex ℝ (numericalClosure A) ∧
      spectrum ℂ A ⊆ numericalClosure A := by
  sorry

omit [CompleteSpace H] in
theorem exists_finite_compression {m d : ℕ} (A : H →L[ℂ] H)
    (B : Fin (d + 1) → Coeff m) (ξ : H ⊗[ℂ] CoeffSpace m) :
    ∃ (E : Submodule ℂ H) (hE : FiniteDimensional ℂ E),
      letI : FiniteDimensional ℂ E := hE
      ∃ η : Amplification E m,
        tensorInclusion E m η = (↑ξ : Amplification H m) ∧
        tensorInclusion E m (polynomialEval (compression A E) B η) =
          polynomialEval A B (↑ξ) := by
  sorry

theorem rational_denominator_isUnit [Nontrivial H] (A : H →L[ℂ] H)
    {m : ℕ} (R : RationalMatrix m) (hR : numericalClosure A ⊆ poleFreeSet R)
    (i j : Fin m) : IsUnit (Polynomial.aeval A (R i j).denom) := by
  sorry

theorem zeroConclusion [Subsingleton H] (A : H →L[ℂ] H) : ZeroConclusion A := by
  sorry

end HilbertCrouzeix

end

end OAI
```

### `PartialPermutation.lean:1–116`

```lean
import Mathlib

namespace OAI

open scoped Classical BigOperators ComplexConjugate MonoidAlgebra
namespace PartialPermutation
noncomputable section

def IsUnitary {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : Representation ℂ G V) : Prop :=
  ∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
def hsNormSq (A : Module.End ℂ V) : ℝ :=
  (LinearMap.trace ℂ V (LinearMap.adjoint A * A)).re

end

def complexFourier {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (f : G → ℂ) : Module.End ℂ V := ∑ g, f g • ρ g

section
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
noncomputable def componentSimple (c : isotypicComponents ℂ[G] ρ.asModule) :
    Submodule ℂ[G] ρ.asModule := c.property.choose

instance components_finite : Finite (isotypicComponents ℂ[G] ρ.asModule) := by
  let : IsNoetherian ℂ[G] ρ.asModule := isNoetherian_of_tower ℂ inferInstance
  infer_instance

end

section
variable (G : Type*) [Group G] [Fintype G]
def regularRep : Representation ℂ G (EuclideanSpace ℂ G) where
  toFun g :=
    { toFun := fun f => WithLp.toLp 2 (fun h => f (g⁻¹ * h))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext f h; simp
  map_mul' := by
    intro x y
    ext f h
    change f ((x * y)⁻¹ * h) = f (y⁻¹ * (x⁻¹ * h))
    simp [mul_assoc]

end

section
variable {G : Type*} [Group G] [Fintype G]
abbrev IrreducibleIndex (G : Type*) [Group G] [Fintype G] :=
  isotypicComponents ℂ[G] (regularRep G).asModule

noncomputable instance irreducibleIndex_fintype : Fintype (IrreducibleIndex G) :=
  Fintype.ofFinite _

abbrev irreducibleSpace (c : IrreducibleIndex G) :=
  (Subrepresentation.ofSubmodule' (componentSimple (regularRep G) c)).toSubmodule

abbrev irreducibleDegree (c : IrreducibleIndex G) := Module.finrank ℂ (irreducibleSpace c)

end

def mass {G : Type*} [Fintype G] (f : G → ℝ) : ℝ := ∑ g, f g

def LeftCosetCap {G : Type*} [Group G] [Fintype G]
    (f : G → ℝ) (H : Subgroup G) (B : ℝ) : Prop :=
  by classical exact ∀ g, ∑ h : H, f (g * h) ≤ B / H.index

def blockSubgroup {X : Type*} (M : Set X) : Subgroup (Equiv.Perm X) where
  carrier := {g | ∀ x, x ∉ M → g x = x}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh x hx
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    simp [Equiv.Perm.mul_apply, hh x hx, hg x hx]
  inv_mem' := by
    intro g hg x hx
    exact ((Equiv.eq_symm_apply g).mpr (hg x hx)).symm

def inverseDegreeSum (G : Type*) [Group G] [Fintype G] (u : ℝ) : ℝ :=
  ∑ c : IrreducibleIndex G, (irreducibleDegree c : ℝ)^(-u)

def symmetricInverseDegreeSum (n : ℕ) (u : ℝ) : ℝ :=
  inverseDegreeSum (Equiv.Perm (Fin n)) u

def symmetricDegreeConstant (u : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = symmetricInverseDegreeSum n u}

def ComplementaryCosetsFiniteStatement : Prop :=
  ∀ (X : Type*) [Fintype X] [DecidableEq X] (b : ℕ) (_ : 0 < b) (M : Fin b → Set X),
    (∀ i, (M i).Nonempty) →
    Pairwise (fun i j => Disjoint (M i) (M j)) → (⋃ i, M i) = Set.univ →
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [FiniteDimensional ℂ V] (ρ : Representation ℂ (Equiv.Perm X) V),
      Representation.IsIrreducible ρ → IsUnitary ρ →
      ∀ (f : Equiv.Perm X → ℝ) (B u : ℝ),
      (∀ g, 0 ≤ f g) → mass f ≤ 1 → 0 < u →
      (∀ i, LeftCosetCap f (blockSubgroup (M i)) B) →
      (hsNormSq (complexFourier ρ (fun g => f g)) ≤
        b * B * symmetricDegreeConstant u *
          (Module.finrank ℂ V : ℝ)^(-1+(u+2)/(b : ℝ))) ∧
      (‖LinearMap.toContinuousLinearMap (complexFourier ρ (fun g => f g))‖^2 ≤
        b * B * symmetricDegreeConstant u *
          (Module.finrank ℂ V : ℝ)^(-1+(u+2)/(b : ℝ)))

theorem complementaryCosets_finite : ComplementaryCosetsFiniteStatement := by
  sorry

end
end PartialPermutation

end OAI
```

### `TraceIdealTransportSupport.lean:1–237`

```lean
import Mathlib

namespace OAI

noncomputable section
open Filter Topology Classical
open scoped NNReal ENNReal

namespace TraceConeClassification
variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

abbrev Positive := {a : A // 0 ≤ a}

namespace Positive
variable {A}
def zero : Positive A := ⟨0, le_rfl⟩
def add (a b : Positive A) : Positive A := ⟨a.1 + b.1, add_nonneg a.2 b.2⟩
def scale (r : ℝ≥0) (a : Positive A) : Positive A :=
  ⟨(r : ℝ) • a.1, smul_nonneg r.2 a.2⟩
def starMul (x : A) : Positive A := ⟨star x * x, star_mul_self_nonneg x⟩
def mulStar (x : A) : Positive A := ⟨x * star x, mul_star_self_nonneg x⟩
def cut (a : Positive A) (ε : ℝ≥0) : Positive A :=
  ⟨cfcₙ (fun t : ℝ => max (t - (ε : ℝ)) 0) a.1,
    cfcₙ_nonneg (fun _ _ => le_max_right _ _)⟩
end Positive

structure ExtendedTrace where
  toFun : Positive A → ℝ≥0∞
  map_zero : toFun Positive.zero = 0
  map_add : ∀ a b, toFun (Positive.add a b) = toFun a + toFun b
  map_scale : ∀ (r : ℝ≥0), 0 < r → ∀ a,
    toFun (Positive.scale r a) = (r : ℝ≥0∞) * toFun a
  tracial : ∀ x : A, toFun (Positive.starMul x) = toFun (Positive.mulStar x)
  lowerSemicontinuous : LowerSemicontinuous toFun

instance : CoeFun (ExtendedTrace A) (fun _ => Positive A → ℝ≥0∞) :=
  ⟨ExtendedTrace.toFun⟩

def CanonicalConvergence {ι : Type*} (l : Filter ι) (τ : ι → ExtendedTrace A)
    (σ : ExtendedTrace A) : Prop :=
  ∀ (a : Positive A) (ε : ℝ≥0), 0 < ε →
    Filter.limsup (fun i => τ i (Positive.cut a ε)) l ≤ σ a ∧
    σ a ≤ Filter.liminf (fun i => τ i a) l

variable {A}
namespace ExtendedTrace

def scale (r : ℝ≥0) (τ : ExtendedTrace A) : ExtendedTrace A where
  toFun a := (r : ℝ≥0∞) * τ a
  map_zero := by rw [τ.map_zero, mul_zero]
  map_add a b := by rw [τ.map_add, mul_add]
  map_scale s hs a := by rw [τ.map_scale s hs]; ac_rfl
  tracial x := by rw [τ.tracial x]
  lowerSemicontinuous :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous
      τ.lowerSemicontinuous (fun _ _ h => mul_le_mul_of_nonneg_left h bot_le)

end ExtendedTrace

-- The proof obligations below make the ideal and equivalence constructions well typed.
theorem closed_ideal_weight_exists
    (I : NonUnitalStarSubalgebra ℂ A) (hI : IsClosed (I : Set A))
    (hleft : ∀ (x y : A), y ∈ I → x * y ∈ I)
    (hright : ∀ (x y : A), x ∈ I → x * y ∈ I) :
    ∃ τ : ExtendedTrace A, ∀ a : Positive A, τ a = if a.1 ∈ I then 0 else ∞ := by
  sorry

namespace ExtendedTrace
variable (τ : ExtendedTrace A)
def finiteSquareSet : Set A := {x | τ (Positive.starMul x) < ∞}
lemma zero_mem_finiteSquareSet : (0 : A) ∈ τ.finiteSquareSet := by sorry
lemma star_mem_finiteSquareSet {x : A} (hx : x ∈ τ.finiteSquareSet) :
    star x ∈ τ.finiteSquareSet := by sorry
lemma smul_mem_finiteSquareSet (c : ℂ) {x : A} (hx : x ∈ τ.finiteSquareSet) :
    c • x ∈ τ.finiteSquareSet := by sorry
lemma add_mem_finiteSquareSet {x y : A}
    (hx : x ∈ τ.finiteSquareSet) (hy : y ∈ τ.finiteSquareSet) :
    x + y ∈ τ.finiteSquareSet := by sorry
lemma mul_mem_finiteSquareSet_left (x : A) {y : A} (hy : y ∈ τ.finiteSquareSet) :
    x * y ∈ τ.finiteSquareSet := by sorry

def finiteSquareAlgebra : NonUnitalStarSubalgebra ℂ A where
  carrier := τ.finiteSquareSet
  zero_mem' := τ.zero_mem_finiteSquareSet
  add_mem' := τ.add_mem_finiteSquareSet
  smul_mem' := τ.smul_mem_finiteSquareSet
  mul_mem' := fun _ hy => τ.mul_mem_finiteSquareSet_left _ hy
  star_mem' := τ.star_mem_finiteSquareSet

def finiteIdeal : NonUnitalStarSubalgebra ℂ A := τ.finiteSquareAlgebra.topologicalClosure
lemma isClosed_finiteIdeal : IsClosed (τ.finiteIdeal : Set A) := by sorry
lemma mul_mem_finiteIdeal_left (x : A) {y : A} (hy : y ∈ τ.finiteIdeal) :
    x * y ∈ τ.finiteIdeal := by sorry
lemma mul_mem_finiteIdeal_right {x : A} (hx : x ∈ τ.finiteIdeal) (y : A) :
    x * y ∈ τ.finiteIdeal := by sorry
end ExtendedTrace

end TraceConeClassification

namespace TraceConeClassification
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace ExtendedTrace
def add (τ σ : ExtendedTrace A) : ExtendedTrace A where
  toFun a := τ a + σ a
  map_zero := by rw [τ.map_zero, σ.map_zero, add_zero]
  map_add a b := by rw [τ.map_add, σ.map_add]; ac_rfl
  map_scale r hr a := by rw [τ.map_scale r hr, σ.map_scale r hr, mul_add]
  tracial x := by rw [τ.tracial x, σ.tracial x]
  lowerSemicontinuous := τ.lowerSemicontinuous.add σ.lowerSemicontinuous

def zero : ExtendedTrace A where
  toFun _ := 0
  map_zero := rfl
  map_add _ _ := (add_zero _).symm
  map_scale _ _ _ := (mul_zero _).symm
  tracial _ := rfl
  lowerSemicontinuous := lowerSemicontinuous_const

end ExtendedTrace

def ClosedIdeal (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] :=
  {I : NonUnitalStarSubalgebra ℂ A // IsClosed (I : Set A) ∧
    (∀ (x y : A), y ∈ I → x * y ∈ I) ∧ (∀ (x y : A), x ∈ I → x * y ∈ I)}

namespace ExtendedTrace

def finIdeal (τ : ExtendedTrace A) : ClosedIdeal A :=
  ⟨τ.finiteIdeal, τ.isClosed_finiteIdeal, fun x _ hy => τ.mul_mem_finiteIdeal_left x hy,
    fun _ y hx => τ.mul_mem_finiteIdeal_right hx y⟩

lemma lowerSemicontinuous_supportWeight (τ : ExtendedTrace A) :
    LowerSemicontinuous (fun a : Positive A => if τ a = 0 then (0 : ℝ≥0∞) else ∞) := by sorry

def supportWeight (τ : ExtendedTrace A) : ExtendedTrace A where
  toFun a := if τ a = 0 then 0 else ∞
  map_zero := by simp [τ.map_zero]
  map_add a b := by
    rw [τ.map_add]
    by_cases ha : τ a = 0 <;> by_cases hb : τ b = 0 <;> simp [ha, hb]
  map_scale r hr a := by
    rw [τ.map_scale r hr]
    by_cases ha : τ a = 0 <;> simp [ha, ENNReal.coe_ne_zero.mpr hr.ne']
  tracial x := by rw [τ.tracial x]
  lowerSemicontinuous := τ.lowerSemicontinuous_supportWeight

def zeroIdeal (τ : ExtendedTrace A) : ClosedIdeal A := τ.supportWeight.finIdeal
end ExtendedTrace


namespace ClosedIdeal
instance : PartialOrder (ClosedIdeal A) := inferInstanceAs (PartialOrder (Subtype _))
def weight (I : ClosedIdeal A) : ExtendedTrace A :=
  (closed_ideal_weight_exists I.1 I.2.1 I.2.2.1 I.2.2.2).choose
theorem weight_idempotent (I : ClosedIdeal A) : I.weight.add I.weight = I.weight := by sorry
theorem finiteIdeal_weight (I : ClosedIdeal A) : I.weight.finiteIdeal = I.1 := by sorry
theorem le_iff_add_weight (I J : ClosedIdeal A) :
    I ≤ J ↔ I.weight.add J.weight = I.weight := by sorry
end ClosedIdeal

namespace ExtendedTrace
theorem idempotent_eq_weight {τ : ExtendedTrace A} (hτ : τ.add τ = τ) :
    τ.finIdeal.weight = τ := by sorry
end ExtendedTrace

def IdempotentTrace (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] := {τ : ExtendedTrace A // τ.add τ = τ}

def closedIdealEquivIdempotent : ClosedIdeal A ≃ IdempotentTrace A where
  toFun I := ⟨I.weight, I.weight_idempotent⟩
  invFun τ := τ.1.finIdeal
  left_inv I := Subtype.ext (ClosedIdeal.finiteIdeal_weight I)
  right_inv τ := Subtype.ext (ExtendedTrace.idempotent_eq_weight τ.2)

variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

def idempotentTraceEquiv (e : ExtendedTrace A ≃ ExtendedTrace B)
    (he : ∀ τ σ, e (τ.add σ) = (e τ).add (e σ)) : IdempotentTrace A ≃ IdempotentTrace B where
  toFun τ := ⟨e τ.1, by rw [← he, τ.2]⟩
  invFun σ := ⟨e.symm σ.1, by
    apply e.injective
    rw [he, e.apply_symm_apply, σ.2]⟩
  left_inv τ := Subtype.ext (e.symm_apply_apply τ.1)
  right_inv σ := Subtype.ext (e.apply_symm_apply σ.1)

def closedIdealEquivOfAdditive (e : ExtendedTrace A ≃ ExtendedTrace B)
    (he : ∀ τ σ, e (τ.add σ) = (e τ).add (e σ)) : ClosedIdeal A ≃ ClosedIdeal B :=
  closedIdealEquivIdempotent.trans ((idempotentTraceEquiv e he).trans
    closedIdealEquivIdempotent.symm)

lemma closedIdealEquivOfAdditive_weight (e : ExtendedTrace A ≃ ExtendedTrace B)
    (he : ∀ τ σ, e (τ.add σ) = (e τ).add (e σ)) (I : ClosedIdeal A) :
    (closedIdealEquivOfAdditive e he I).weight = e I.weight := by sorry

def closedIdealOrderEquivOfAdditive (e : ExtendedTrace A ≃ ExtendedTrace B)
    (he : ∀ τ σ, e (τ.add σ) = (e τ).add (e σ)) : ClosedIdeal A ≃o ClosedIdeal B where
  toEquiv := closedIdealEquivOfAdditive e he
  map_rel_iff' := by
    intro I J
    rw [ClosedIdeal.le_iff_add_weight, ClosedIdeal.le_iff_add_weight,
      closedIdealEquivOfAdditive_weight, closedIdealEquivOfAdditive_weight, ← he]
    exact e.injective.eq_iff

def PreservesCanonicalConvergence (f : ExtendedTrace A → ExtendedTrace B) : Prop :=
  ∀ (l : Filter (ExtendedTrace A)) (σ : ExtendedTrace A),
    CanonicalConvergence A l id σ → CanonicalConvergence B l f (f σ)

structure TraceConeEquiv (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (B : Type v) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] where
  toEquiv : ExtendedTrace A ≃ ExtendedTrace B
  map_add : ∀ τ σ, toEquiv (τ.add σ) = (toEquiv τ).add (toEquiv σ)
  map_zero : toEquiv ExtendedTrace.zero = ExtendedTrace.zero
  map_scale : ∀ (r : ℝ≥0), 0 < r → ∀ τ, toEquiv (τ.scale r) = (toEquiv τ).scale r
  continuous_toFun : PreservesCanonicalConvergence toEquiv
  continuous_invFun : PreservesCanonicalConvergence toEquiv.symm

namespace TraceConeEquiv
variable (F : TraceConeEquiv A B)
def idealOrderIso : ClosedIdeal A ≃o ClosedIdeal B :=
  closedIdealOrderEquivOfAdditive F.toEquiv F.map_add

theorem idealOrderIso_finIdeal (τ : ExtendedTrace A) :
    F.idealOrderIso τ.finIdeal = (F.toEquiv τ).finIdeal := by
  sorry

theorem idealOrderIso_zeroIdeal (τ : ExtendedTrace A) :
    F.idealOrderIso τ.zeroIdeal = (F.toEquiv τ).zeroIdeal := by
  sorry

end TraceConeEquiv
end TraceConeClassification
end

end OAI
```

### `HadamardCubeFiber.lean:1–37`

```lean
import Mathlib

namespace OAI

/-! Cancellation of row ratios on a prescribed cubic fibre. -/

open scoped BigOperators Matrix

namespace HadamardSix

abbrev Index := Fin 6
abbrev Matrix6 := Matrix Index Index ℂ

def Unimodular (H : Matrix6) : Prop := ∀ i j, ‖H i j‖ = 1

def IsComplexHadamard (H : Matrix6) : Prop :=
  Unimodular H ∧ H.conjTranspose * H = (6 : ℂ) • (1 : Matrix6)

def entrywiseSquare (H : Matrix6) : Matrix6 := fun i j => H i j ^ 2

noncomputable def cubeFiber (v : Index → ℂ) (z : ℂ) : Finset Index := by
  classical
  exact Finset.univ.filter (fun i => v i ^ 3 = z)

noncomputable def rowRatio (H : Matrix6) (i j : Index) : Index → ℂ :=
  fun k => H i k * star (H j k)

lemma rowRatio_cubeFiber_sum_zero {H : Matrix6} (hH : IsComplexHadamard H)
    (hs : IsComplexHadamard (entrywiseSquare H)) {i j : Index} (hij : i ≠ j)
    (a b : ℂ) (hne : a ≠ b)
    (hab : ∀ k, rowRatio H i j k ^ 3 = a ∨ rowRatio H i j k ^ 3 = b) :
    ∑ k ∈ cubeFiber (rowRatio H i j) a, H i k * star (H j k) = 0 := by
  sorry

end HadamardSix

end OAI
```

### `DirectCrouzeix.lean:7–32`

```lean
open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace DirectCrouzeix

def numericalRange {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Set ℂ :=
  {z | ∃ u : EuclideanSpace ℂ (Fin n), ‖u‖ = 1 ∧
    inner ℂ u (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A u) = z}

def polynomialValue {m d : ℕ} (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ)
    (z : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  ∑ k : Fin (d + 1), z ^ (k : ℕ) • B k

def tensorEvaluation {n m d : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  ∑ k : Fin (d + 1), (A ^ (k : ℕ)) ⊗ₖ (B k)

def rangeMaximum {n m d : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  sSup ((fun z => ‖polynomialValue B z‖) '' numericalRange A)

def UniversalBound (c : ℝ) : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m →
    ∀ (A : Matrix (Fin n) (Fin n) ℂ)
      (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ),
      ‖tensorEvaluation A B‖ ≤ c * rangeMaximum A B
```

### `DirectCrouzeix.lean:37–38`

```lean
theorem uniform_sharpness (c : ℝ) (hc : UniversalBound c) : 2 ≤ c := by
  sorry
```
