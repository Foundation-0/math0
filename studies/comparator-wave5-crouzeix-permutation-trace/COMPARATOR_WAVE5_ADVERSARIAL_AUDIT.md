# Adversarial audit of the operator and matrix proofs

## Scope

I checked the mathematical arguments in [the proof packet](COMPARATOR_WAVE5_FULL_SOLVES.md) against the local statements. The four complete files contain 23 obligations. One additional sharpness implication brings the total to **24**. The source quotations retain their placeholders. The blueprints have status `uncompiled_source`. There is no kernel certificate.

| File under `refs/ComparatorChallenges/` | Source checked | Declarations covered |
|---|---|---:|
| `HilbertCrouzeix.lean` | 1–143 | 4 of 4 |
| `PartialPermutation.lean` | 1–116 | 1 of 1 |
| `TraceIdealTransportSupport.lean` | 1–237 | 17 of 17 |
| `HadamardCubeFiber.lean` | 1–37 | 1 of 1 |
| `DirectCrouzeix.lean` | 7–32 and 37–38 | 1 of 2 |

I compared each of the six quoted blocks byte for byte with the indicated slice, including line breaks. I also compared the local lemma and theorem names and placeholder counts with the companion declaration lists. The sole omitted goal in the five lists is `DirectCrouzeix.complete_crouzeix`. No part of the similarly named `CrouzeixHilbert.hilbert` counts as a solved declaration here.

[The independent verifier](verify_comparator_wave5_independent.py) was written from the statements, proof ideas and witnesses before the companion implementation appeared in the workspace. It imports only the standard library. The two implementations share no executable code, data file or generated tables. The checks below distinguish mathematical arguments for arbitrary inputs from exact computations on selected inputs.

## Numerical range, compression and sharpness

**Geometry, lines 115–118.** The first argument of the complex inner product is conjugated. In the two-dimensional span the coefficient of the upper right entry is therefore \(\bar u v\). The real-linear map from three real coordinates to two has a kernel direction even at rank zero. Moving a point of the ball along that direction to the sphere proves the convexity step. One-dimensional spans and the empty numerical range require separate treatment. Outside the closure the lower bound for \(zI-A\) gives injectivity and closed range by completeness. Surjectivity uses a second argument. A nonzero vector orthogonal to the range would contradict the same numerical lower bound on that vector. The minimizing sequence and parallelogram estimate in the packet supply such a vector if the range is proper. A lower norm bound alone would also hold for a unilateral shift, which misses the first basis vector.

The independent calculation normalizes quadratic forms by the squared length, avoiding irrational vector coordinates. It checks 624 nonzero vectors from four integer coordinates in \([-2,2]\), their rank-one projectors, the affine formula, adjoint signs and resolvent lower bounds. The vector \((1,i)\) distinguishes opposite phase signs for \(2E_{12}\). A scalar operator attains the inverse estimate at distance five.

**Compression, lines 120–129.** The ambient space can be incomplete. The input is algebraic, the span uses powers through degree \(d\) inclusive, and projection onto a finite-dimensional space exists by an orthonormal basis. The completed maps agree on the embedded pure tensors. No global intertwining or invariance of the span follows. For two nonorthogonal chains the verifier forms the coordinate projection using \((J^*J)^{-1}J^*\). It compares the explicit Kronecker sum on the compressed space with the ambient recurrence using \(X B_k^{\mathsf T}\), where tensor coefficients are the rows of \(X\). An adjoint in place of the needed transpose, or one missing endpoint, changes the answer. The zero coefficient size and degree zero also pass.

For the sharp dimension test only the full subspace among 64 coordinate choices retains both endpoints for two orthogonal chains of length four. For an arbitrary subspace the proof needs the equality case of every norm contraction. Pythagoras forces all projection errors to vanish and hence all intermediate directions to be present.

**Rational and zero cases, lines 131–137.** The pole exclusion is on the closure. The diagonal with entries \(1/j\), \(j\ge1\), has strictly positive numerical values but lacks a bounded inverse. Finite sections exhibit growth of inverse norms only. In the proof each excluded root gives the negative of a resolvent unit and the nonzero constant gives a scalar unit. The verifier compares a repeated-root factorization with its nilpotent Taylor evaluation and both inverse products. It rejects the opposite sign in \((zI-N)^{-1}=z^{-1}I+z^{-2}N\) for \(N=2E_{12}\). At zero the denominator \(X\) fails, whereas at the numerical value one the shifted matrix is invertible. On a singleton space there is no unit vector, the empty supremum branch returns zero, and the identity endomorphism equals zero. Every amplification is a singleton even after completion. No regularity of the contour data is needed.

**Separate sharpness implication, lines 37–38 of DirectCrouzeix.** The singleton coefficient polynomial \([z]\) and \(2E_{12}\) have attained supremum one and evaluation norm two. The norm comes from \(N^*N=\operatorname{diag}(0,4)\), while \(N^2=0\). The normal control \(\operatorname{diag}(1,-1)\) has ratio one. The sharpness proof specializes the assumed universal bound to a legal instance.

**NO_FORCED_LINK.** The finite witnesses supply no universal upper bound. The transfer via density in the proof packet requires a uniform finite estimate as input. A finite inverse computation cannot establish surjectivity on an arbitrary Hilbert space.

## Complementary cosets and the degree constant

**Quantifiers, lines 54–111.** The source takes one simple module in each isotypic component. Counting every regular copy, or using the dimension of an entire isotypic component, would change the sum. The intertwining map from a simple module into the regular representation is injective because it is nonzero. Intertwining projections onto irreducible summands then identify the required degree. Nonempty disjoint blocks have positive index and a direct product action. The caps force \(B\ge0\), including when the mass vanishes.

**Uniformity.** The proof constructs one irreducible per partition by column antisymmetrization, uses dominance in both directions to distinguish types and exhausts the character dimension bound. Leading tabloid words prove independence of the standard polytabloids. The key index is the *largest* \(i+j-1\), denoted by \(L\). In the interior of the diagram the rectangle has \(ij\ge 2(i+j-1)-2\) cells. Thus \(n-L\ge (n-M)/2\) for longer side \(M\). The shape \((2,2)\) defeats the stronger substitution \(L=M\). Removing the long side leaves at most \(2p(k)\) choices for \(k=n-M\). For every real \(u>0\) the geometric product at \(q=2^{-u/2}<1\) has logarithm at most \(q/(1-q)^2\). This uniform estimate and the one-point group justify the real supremum.

The verifier enumerates 1,994 shape/tabloid tests through size five, including collision cancellation, the antisymmetrizer square and adjoint, dominance and leading terms. For all 4,507 shapes through size 22 it checks the diagonal estimate against corner recursion, cross-checks hook products and regular dimensions, and tests the geometric majorant at two rational values of \(q\). The dimension formulas used to check finite examples are unnecessary in the proof.

**Projection and norms.** Restriction to the product decomposes into tensor types of dimensions at most \(d\). Some block degree satisfies \(r_i^b\le d\) on each summand. Overlap is allowed in the column estimate. Substituting \(g=xh\) in \(Qf(g)=\sum_h e(h)f(gh^{-1})\) gives \(T P_i\). The summation uses \(gH_i\). Idempotence and self-adjointness give \(\|Qf\|_2^2=\langle f,Qf\rangle\). Positivity, the mass bound and the cap then give \(B R_i/|G|\). Counting-measure Bessel on the conjugated coefficients introduces \(d/|G|\), leaving \(B R_i/d\). The final operator estimate uses squared column lengths, with no normality assumption.

* The verifier computes characters from permutation actions on points and pairings, forms the subgroup convolution directly, and compares it to the standard representation in ambient coordinates with the constant line removed. It checks all 728 nonzero weights in \(\{0,1,2\}^{S_3}\) for Plancherel, plus a complex change of basis. The two-atom example on the sum-zero plane has distinct initial and final projections of rank one. The singleton attains the local bound. No sharpness of the global supremum follows.
* In \(S_8\) with two size-four blocks the standard degree is seven. Each low projection has rank four and charge six. With \(g=(0\ 4)\), uniform mass on \(g,(0\ 1)g,(0\ 2)g\) gives maximum left-coset mass \(1/3\) for each block and right-coset mass one for the first. The required \(B\) is 560. The wrong projection side gives a different matrix. Four size-two blocks also test a negative exponent. Rational comparisons are raised to the positive block count.
* Signed weights with zero total defeat the pointwise cap argument. A doubled point mass defeats the unit-mass energy step. A single standard component of a point mass detects an extra division by degree. These controls target specific intermediate estimates. The proof packet separately gives a failure of the full relaxed claim without the mass hypothesis by choosing mass larger than the proven finite supremum.

**NO_FORCED_LINK.** No finite list of degrees controls the supremum over all symmetric groups. The partition argument supplies that step. The cap has no stated analogue for general bounded operators.

## Extended traces and closure

**Order and ideals, lines 61–95.** The left multiplication construction is faithful by testing on the adjoint. Its unital span is closed. The adjoint identity with an arbitrary pair of elements gives a well-defined involution even if the algebra already has a unit. Sandwiching into the original algebra and polarizing proves properness of the enlarged cone. The binomial coefficients telescope in absolute value, so the square identity holds also at norm one. The proof that \(b=h\) uses positivity, commutation and the self-adjoint nilpotent \(b-h\). Opposite signed roots show why equality of squares alone is insufficient. The convergent expression in powers of \(1-h\) puts the root back in the closed ideal.

For \(y^*y\le c\in I\) the packet sandwiches by \(u^m\), \(u=1-c/R\). The commuting factors are \(c,u\). There is no commutativity assumption on \(y^*y,c\). The norm estimate forces \(y(1-u^m)\to y\) inside the closed ideal. This gives both heredity and the square test. Thus the two-valued weight is additive on positives, tracial and lower semicontinuous in the relative topology. Scalar zero requires a separate case in the finite square set. Right multiplication follows by taking adjoints, then continuity gives both ideal laws on the closure.

The verifier checks 64 nonconstant binomial coefficients, 49 ordered matrix pairs and a noncommuting sandwich through power 24. For the operator inequality it uses the larger root \(\lambda\) of the two-dimensional Gram polynomial. Reducing the determinant modulo that polynomial and testing signs before squaring compares exact rational expressions even for irrational \(\lambda\). Dropping the two in the sum inequality, omitting the norm square or reversing multiplication fails. The diagonal subalgebra contains \(E_{12}^*E_{12}\) without containing \(E_{12}\), so the ideal condition matters.

**Transport, lines 134–231.** Lower semicontinuity closes the zero square set. A trace idempotent for addition takes only zero and infinity, making its finite square set closed too. For a general trace \(N_\tau\) may be nonclosed. In \(c_0\) the sequence \(j^{-1/2}\) is a norm limit of finite sequences but has divergent square trace. The verifier checks the dyadic harmonic increments underlying this example. Write \(F_\tau=\overline{N_\tau}\) and \(Z_\tau=\{x:\tau(x^*x)=0\}\). Testing squares and taking roots gives two different absorption rules.

| Identity | Equivalent inclusion |
|---|---|
| \(\omega_I+\omega_J=\omega_I\) | \(I\subseteq J\) |
| \(\tau+\omega_I=\tau\) | \(F_\tau\subseteq I\) |
| \(\tau+\omega_I=\omega_I\) | \(I\subseteq Z_\tau\) |

An additive bijection carries idempotents to idempotents in both directions. It therefore transports the ideal weights and the two tests, so the inclusions characterize both image ideals by antisymmetry. The continuity and scaling fields of the given equivalence are unused. The identity equivalence does satisfy them. The verifier checks the three-coordinate example and 4,096 pairs of weights and ideals across four summands, with infinity treated as a distinct formal value. A scaled coordinate permutation detects incorrect identification of the transported ideal. Exchanging the two absorption rules fails on a finite positive coordinate.

**NO_FORCED_LINK.** The finite checks cannot establish norm closure or lower semicontinuity on a general algebra. The arguments for both properties precede transport. No group-ring determinant conclusion follows.

## Cubic fibres

**Lines 28–33.** Both column Gram identities reverse because both matrices are square. For the unit ratios the exact identity is \(z^2=z^3\bar z\). Subtracting \(b\overline{S_1}\) from \(S_2\) leaves \((a-b)\overline{A_a}\). Cancellation needs the stated distinct labels and allows an empty fibre. The verifier uses the basis \(1,z,z^2,z^3\) modulo \(z^4-z^2+1\) for twelfth roots. It checks both Gram identities for the displayed matrix and a phased variant. Among the six-term multisets from these roots, four with one occupied cube label and six with two satisfy both moments. The latter all split into two triples.

Removing the second Gram condition permits the Fourier example with selected sum three. Flipping one sign preserves the squared matrix but removes the first Gram condition and gives selected sum minus one. Equal rows yield six.

**NO_FORCED_LINK.** A split ratio list alone gives no matrix extension. Entrywise squaring is distinct from multiplication of operators. No coloring result follows.

## T1–T4 review

All five sections of the [false-bedrock sieve](RECURSIVE_WHY_PEEL_COMPARATOR_WAVE5.md) contain all four tests and a scope boundary. I checked their content against the arguments and controls above.

| Test | Result | Decisive check |
|---|---|---|
| T1, statement and non-vacuity | PASS | The algebraic input and completeness distinction, positive degrees and block sizes, extended values and empty fibres match the source. The separate sharpness result is an implication. |
| T2, derivation | PASS | Closed range needs the orthogonal residual argument. The degree supremum needs the uniform product bound. Trace transport needs the closed ideal tests and surjectivity. Both Gram identities are used. |
| T3, falsification | PASS | Altered conjugation, missing Krylov endpoint, reversed cosets, swapped absorption, missing domination and single Gram controls all fail at the indicated step. |
| T4, scope and reproduction | PASS | Each finite test has an identified mathematical role. The proof of each infinite statement supplies the missing analytic or uniform argument. No upper Crouzeix inequality is claimed. |

The review caught a mismatched pair in the primary slack check. It now evaluates \(2\cdot1\cdot2<1^2+2^2\). The transfer statement also makes the nonnegative constant explicit and distinguishes bounds for the two radii from a bound for the operator norm.

I independently recomputed several of the primary totals after completing the separate script. In the second \(S_8\) experiment, compose \((0\ 4)\) on the left of the size-four permutations of lexicographic ranks \(0,3,\ldots,21\), with successive weights \(1/36,\ldots,8/36\). Unranking by factorial digits gives left/right maxima \((1,1/2)\) and \((2/9,2/9)\). The resulting cap constant is 1680. The squared Hilbert–Schmidt norm is \(1417/324\) and the sum over the two projected terms is \(1741/324\). The 408 incorrect layer substitutions, 234 absorption swaps and 340 inclusion reversals also agree. Restricting the multiset calculation to sixth roots and weighting by the number of orderings gives counts \(90,720,90\) for fibre sizes \(0,3,6\), respectively.

## Execution evidence

I ran each file separately with interpreter flags `-I -B`, `-I -O -B` and `-I -B -W error`. All six processes exited successfully. Raw stdout matched byte for byte across the three modes for each script. Every stderr stream was empty and the workspace contained no bytecode cache before or after any run. Syntax-tree inspection found no assertion statements, float or complex literals, or optimization-dependent branches. The only numerical division operator in the independent file has a rational numerator and denominator. The primary file uses the division token for path joins. Neither imports the other.

| Script | stdout bytes per run | stderr bytes per run | SHA-256 of stdout |
|---|---:|---:|---|
| `verify_comparator_wave5.py` | 671 | 0 | `79e4842fe3673e036a2a76b9fd42aab1401903e068697dd24c9afd2402ecb142` |
| `verify_comparator_wave5_independent.py` | 434 | 0 | `7a6c62b7c206258af877b9c6f92cefb48e034e6f9710aaabc21bff989dcdf1a0` |

The separate package manifest covers the files themselves, including this report. Its integrity check follows the freeze so it can include the final report bytes.
