# Why the finite obstruction has this size

## Structural review

Read with [Finite defects and the price of positivity](ARITHMETIC_MOTIVES_TENSOR_OBSTRUCTION_MONOGRAPH.md). Each pass starts with an admissible instance (T1), changes its representation (T2), tests a proposed shortcut while retaining its premises (T3), then states the last justified inference and what would be needed to continue (T4).

The executable names below refer to functions in the [exact verifier](verify_math_unification_monograph.py).

## 1. Why restrict the form before counting negative directions?

**T1 · Prototype.** On $\mathbb Q^3$ hide every input, demand $x=0$ and test $-x^2-y^2+z^2$. The plane spanned by the first two coordinate vectors consists of failures away from zero. The last coordinate line is safe. Two tests separate these spaces.

**T2 · Representation change.** Why does this work with mixed terms? A complement to the exact kernel maps injectively to the charge space. A nonzero component there suffices for failure whatever the mixed terms do. On the kernel, congruence supplies a negative definite space. Their direct sum gives the lower certificate.

Adjoining the positive part and radical on the other side accounts for every dimension. In the bordered form a change of multiplier coordinates absorbs all mixed terms involving the charged complement. The surviving hyperbolic planes count precisely the charge rank.

**T3 · Attempt to break the count.** Adding one charge to the two unrestricted negative squares predicts three. The safe last coordinate disproves it. Taking the larger of one charge and one restricted negative direction predicts one. No row can be injective on the unsafe plane. Even checking two separate negative basis vectors would be inadequate.

With diagonal entries $-1,-1$ and off-diagonal $2$, their sum has positive square two. The functions `algebra` and `verify_bad` test the whole span, including dependent equations and zero pivots.

**T4 · Stop.** The charge rank plus the restricted negative index is exact for the common silent space (§3). A least residual norm, a decoder of prescribed rank and an alteration of the original form are different objectives. **NO_FORCED_LINK** to any of them without a reduction identifying feasible solutions and costs.

## 2. Why can one list be cheapest at every price schedule?

**T1 · Prototype.** Give $y-z$ price one and make $x$ available at three. The surviving line $(0,t,t)$ has zero square. Its vectors need not be radical in the original form. For example the pairing of $(0,1,1)$ with the $y$ axis is $-1$.

**T2 · Representation change.** Why does the equality case survive extension? Adjoin the radical of the form on the exact kernel. After projection to the positive part the only possible lost directions are now radical. Add the orthogonal complement of that projection in the positive part. This fills a largest safe subspace without losing the original line.

Apply the construction from the last silent space backwards. Maximal dimension forces the final space to intersect each earlier constraint space in exactly the chosen space there. Dualising turns these prescribed intersections into the successive dimensions $d_0-d_i$ of available annihilators. A basis adapted to them gives the same tail counts for every price schedule.

**T3 · Attempt to break simultaneous attainment.** Replace $y-z$ by $z$. This preserves the number, prices and independence of available tests. The negative $y$ axis now survives. Opening the full dual at price five gives tail counts $2,2,1,0$, so the cheapest level is unused. Also, if only individual coordinate rows can be purchased, the form $-(x-y)^2$ requires two rows.

Their linear span contains a single sufficient row $x-y$. This is why closure under linear combination is explicit. The functions `solve`, `check_purchase` and `simultaneous` check visibility, sign, levels and optimality separately.

**T4 · Stop.** Nested rational row spaces and nondecreasing nonnegative prices give the simultaneous minimum (§3.3). A final positive defect is a proof of impossibility even with unlimited repetitions. **NO_FORCED_LINK** to individually priced dictionaries or incomparable availability constraints.

## 3. Why does a closed modification remember the path?

**T1 · Prototype.** Take heights $(0,0),(1,0),(0,1),(0,0)$. The middle step has actual displacement and determinant degree zero. Its diagonal measurement at $2$ is $(-1,1)$ with second moment two.

**T2 · Representation change.** A mixed difference counts a quotient because the two successor intersections meet in the diagonal successor. Its marginal sums match adjacent inventories. Matching labels produces integral trajectories. Conversely spans of the labels at each specified height construct flags.

On each fixed array the terminal diagonal records column totals, while the proper prefix diagonal tests each intermediate height. The local lattice sees the signed exponents $j-i$ by a separate basis comparison. The square's positive trace is a sum of squares of evaluations on those exponents.

**T3 · Attempt to discard order.** Reverse the two scalar unit jumps. Both orders conserve the column total. Only the upward first step is payable. No shorter balanced column or smaller nonzero jump can fail. At rank two the data $(0,2),(-1,1),(-2,0)$ have nonnegative aggregate prefixes but odd final entries in either column. Replacing the last row by $(-1,-1)$ allows two labelled returns.

The functions `labelled` and `assignment_count` compare the full search with deletion of negative exponents after each product.

**T4 · Stop.** Zero minimum over integral assignments decides the adjacent types (§4). A prescribed assignment, a prescribed whole chain of flags and the unit determinants of each edge of a square carry different information. **NO_FORCED_LINK** from a positive local trace or a total degree to global Langlands data.

## 4. Why can a positive realisation omit a class?

**T1 · Prototype.** The surface with $h^2=t$, $he=0$, $e^2=-t$ has signed primitive norms one. Multiplying by $h$ generates a three-dimensional string. The remaining primitive $e$ is fixed after the prescribed twist.

**T2 · Representation change.** Why distinguish two domains for the same row? Restricting the complementary pairing to the image tests the image radical. Applying the same tests to the ambient domain measures its annihilator of the complementary image. When the restricted tests are perfect the latter dimension is the codimension of the image.

The primitive cone has a separate test with zero charge. Its negative index vanishes for a positive semidefinite form, and full rank supplies strictness. The function `surface` checks the multiplication table, signs, weights and both observation domains.

**T3 · Attempt to deduce fullness.** The image generated by $h$ has middle row $(1,0)$ in ambient coordinates. Removing $e$ from the available tests preserves perfection on the image. Restoring $-e$ as a test detects $e$ with value one. In ranks below four the powers and the two endpoint conditions leave no possible omission in this class.

**T4 · Stop.** A finite perfect image can be strictly smaller than a chosen fixed space (§5). Producing cycles requires a specified geometric realisation and a surjectivity argument. **NO_FORCED_LINK** to the global Hodge conjecture or from a comparison of globular cells to the required algebraic maps.

## 5. Why does a finite Weil matrix decide more than one Li sign?

**T1 · Prototype.** The reciprocal quartic at $q=2$ in §6.3 gives $7/2$ followed by $-9/4$. The leading three principal determinants are positive. A cubic nevertheless has square $-36$.

**T2 · Representation change.** Why do the probes have rational coordinates? Reduction modulo the monic reciprocal characteristic polynomial preserves evaluations. Inversion exchanges $X$ and $q/X$, so the square of $1-q^{-n}X^{2n}$ is twice the finite Li sum. Interpolation gives independent values at the distinct nodes.

In the Hermitian extension a fixed node gives a positive line and an exchanged pair a hyperbolic block. Rational congruence has the same inertia. The function `weil` compares the reduced probes with Newton traces.

**T3 · Attempt to shorten the criterion.** The first positive value hides the real pair $1,2$ because of the contribution of the imaginary nodes. The second sign exposes it. In degree two $q\lambda_1=4q-a^2$ already tests the entire circle condition. Replacing the coefficient three by two in the quartic restores circle support.

In the separate Jensen calculation a repeated real root gives a singular nonnegative Hermite matrix, so a strict determinant rule would reject a valid input.

**T4 · Stop.** The finite matrix decides the specified reciprocal circle problem. The equivalence with the infinite list of finite Li sums uses simultaneous approximation, beyond any run of the program. **NO_FORCED_LINK** to analytic Li coefficients, a global Riemann hypothesis or a particular multiplier sequence.

## 6. Why can a signed flip calculation lose a component?

**T1 · Prototype.** In the four-atom scalar library both $XV$ and $U_2U_2$ represent four with two terms. The two allowed undirected moves span the kernel of the length and evaluation rows.

**T2 · Representation change.** Why does a difference of moves suffice for every linear invariant? Each invariant annihilates both signed differences and hence their rational span. The endpoint difference is the second minus the first. On whole states a different dual space contains component indicators.

An indicator can distinguish these endpoints precisely because it need not be linear in atom counts. The function `tensors` checks both quotients and tests the edge reversal identities.

**T3 · Attempt to cancel a common summand.** With one extra $X$ a path exists. Deleting it from the endpoints leaves a repeated pair with no legal flip in any cyclic order. There is no smaller positive format and no shorter pair of distinct canonical endpoints at one nonzero target.

For rank, `target222` substitutes the three displayed matrices and recovers a slice pencil with just one projective rank-one point. Three contractions of rank two still leave a tensor of rank three.

**T4 · Stop.** Length and coefficients are conserved, and the marked quotient detects exactly the linear invariants (§7). Paths require intermediate states. A rank lower bound beyond flattening needs further structure. **NO_FORCED_LINK** to an exponent for asymptotic matrix multiplication.

## 7. Why are the four maps part of the answer?

**T1 · Prototype.** Under the specified common grading and four maps, the separate restricted inputs each have defect one. Independent variables therefore cost four tests. On the shared variables the exact outputs use the same $x$, and the aggregate cost in unrestricted rows is two.

**T2 · Representation change.** Restrict the direct sum along the listed map in §8. The two charge images have a common one-dimensional source. The forms pull back to $-2x^2$, $x^2$, $-y^2+z^2$ and zero. Their sum and the exact kernel now determine the price profile. The variables are chosen before doing the linear algebra.

**T3 · Attempt to infer canonical arrows.** The same scalar library with both moves retained kills the fourth charge on $\delta$. It leaves the first three constructions untouched. Giving the four inputs independent coordinates also preserves the separate examples and changes the joint index. The four source objects alone cannot determine the joint experiment.

**T4 · Stop.** The common theorem concerns the typed pairings and their specified maps. **NO_FORCED_LINK** between the originating categories is needed or proved.

## Decision record

* **T4_CERTIFIED_BEDROCK** applies to the rational obstruction theorem, the sharp price formula, the four marked constructions and the stated minimality classes. Universal claims rest on the proofs.

* **FALSE_BEDROCK_SUSPECT** marks each shortcut with a matched failure above. In particular passing every linear invariant of atom counts is insufficient for a path.

* **OPEN_BOUNDARY** marks the extra geometric, analytic or algorithmic statements that need independent hypotheses. The finite checks neither settle nor refute those statements.
