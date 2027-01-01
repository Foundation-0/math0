# Adversarial audit of the three comparator proofs

The three named propositions pass mathematical review. The universal arguments are in `COMPARATOR_WAVE2_SOLVES.md`. The source still contains its original proof holes. All proposed Lean fragments are `uncompiled_source`. The independent verifier uses only the standard library, integer arithmetic and exact fractions, including pairs of fractions for complex coefficients. It imports no code or saved answers from the other program.

## Source fidelity

Three whole-file SHA-256 pins protect the definitions and hypotheses as well as the statements. The verifier parses inclusive line ranges, compares raw bytes including whitespace, requires the full list below and checks every additional cited block in the deliverable Markdown. For each quotation it rejects both a shifted range and one extra space. The three separately labeled proof fragments are original sketches.

| Source | Inclusive lines | Content |
| --- | ---: | --- |
| GaussianFiniteEntropy.lean | 184-199 | Seven conjuncts and the named theorem |
| EuclideanRamseyNine.lean | 26-31 | Injectivity, unit radius and negated Ramsey property |
| FiniteCongruenceGraph.lean | 57-59 | Both existential implications |

## Conditional entropy and the sharp dimension

**Events and measurability.** Half-open boxes give unique ancestor addresses even at grid faces. A heavy descendant has only finitely many ancestors up to the current cell. The first heavy boxes are therefore disjoint, even for an infinite collection. A reachable event is intersected with the branch. Replacing it with the entire current cell on a retry would bring back previously excluded points. After a stop, extensions can have the same folded state without being runs. The proof identifies fibers only for actual histories on the starting cell. Countable log fibers also handle the exterior and the default zero time on nonterminating paths. Only after proving almost sure termination can one equate a positive terminal fiber with a stopping event modulo null sets.

**Density and limits.** In a jump of height \(h\), the child density against its new uniform law is the restricted parent density times \(2^{-nh}/t\), for branch probability \(t\). Thus the correction in the parent's divergence is \(t\log(t2^{nh})\). A residual keeps the old cell and contributes \(p\log p\), even if its support has shrunk. The negative part of \(f\log f\) is integrable against a probability law. At finite divergence, the branch integrals are absolutely summable. Every heavy correction is positive and only one residual can have negative correction. This justifies the countable split before any rearrangement. Stopped states contribute no further changes. Bounded expectations of increasing length and depth give integrable limits and rule out infinite runs of positive mass. Fatou applies to the nonnegative divergence plus depth charge. No monotonicity of divergence is needed.

**Dimension three.** With \(L=\log 2\) and \(b=3L/4\), the threshold squared at height one is \(1/8\). At most two first-level cells can be heavy. On a retry, splitting by the first count and then the second count covers every possibility. In the tight case of one first-level cell and at most one second-level cell, the derivative of \(t(\log t+3b)\) at \(1/8\) is \(1-b>0\). Its minimum on that range is \(-b/8\). The remaining margin is at least \((17/32)L-1/e>0\), even using the displayed rounded rational bounds. For dimension at least four the per-level gain already dominates \(L\) times the heavy mass. The stop allowance is \(L\) times the new stopped mass and is charged at most once. This proves the stated budget because \(L<2/e\).

**Finite tests.** The verifier stores uniform subcells as disjoint finite addresses. The heavy test uses squared integer mass comparisons, also valid in odd dimensions. Refining below a uniform block multiplies mass by \(2^{-n}\) per level, so it cannot reveal a first violation missed at the block itself. A counter of prime exponents times rational weights reconstructs the full entropy balance. Integrating a geometric series after reducing logarithms to \([1,2]\) gives rational enclosures. Alternating partial sums bound \(e^{-1}\). Each live split in dimensions at least three is checked against the local entropy and attempt inequalities. In addition to 64 small dimension-three laws, five targeted laws and four dyadic fixtures exercise the boundary cases. Dimension-eight controls include the following.

| Law | Check that distinguishes the intended rule |
| --- | --- |
| Uniform cell | One attempt and zero depth |
| One child of mass \(3/4\), four of mass \(1/16\) | Equality is light. After a retry the four masses become \(1/4\). Premature stopping violates regularity. |
| Grandchild of mass \(1/2\), eight other first-level cells of mass \(1/16\) | Exactly half stops. The heavy parent precedes the grandchild. The factor two in regularity is attained. |
| Sixteen grandchildren of mass \(1/16\) in distinct parents | The first jump is two levels. Searching only the next generation fails. |

**Dimension-two obstruction.** In the proposed six-fold product, all remaining conditional lists select exactly the first child. The largest other mass is \(2/5\), and \((2/5)(33/64)^{h-1}<2^{-h}\) through height six. Reverting the final split from \(3/5\) to \(33/64\) introduces a hidden descendant of mass \((31/64)(33/64)^2>1/8\). The corrected product gives 4,096 terminal squares, depth six, mean attempts \(121621/10240\) and zero terminal divergence. The full leaf computation agrees with the product entropy formula, with initial divergence below \(5/4\) and \(3L-2/e>4/3\). Thus dimension two fails the original inequality, proving minimality of the uniform threshold three regardless of dimension one.

## Circle configurations

**Quantifiers and field extensions.** Independent parameters exist by successive countable avoidance. The rational inverse \(b/(1+a)\) is valid since \(1+a>0\). Two independent differences and the distance Gram matrix recover an isometric plane plus translation, including in higher dimensions. A dimension too small for that plane has no such copy. A derivation specified on independent generators extends through a transcendence basis. In characteristic zero the minimal polynomial derivative is nonzero at the root, forcing the extension and consistency on finite overlaps. In the complex argument the derivation kills the algebraic element \(\mathrm i\). It need not commute with conjugation. The coloring may depend on the parameters and ambient dimension, while the color count stays fixed.

**Independent algebra.** The verifier differentiates the cleared rational parametrization. It then expands the symmetric bilinear square in the real frame, reducing by the differentiated orthonormality identities. The coefficient of the real speed squared is one. The mixed rotation term is \(+2d\,Du\cdot v\). For the real test the columns are \(1,a,b,a^2,ab,d,da,db,d^2\). A signed subset determinant agrees with two cleared Vandermonde factors and the last speed factor two. At parameters zero through eight it equals \(4608/2172015625\). Cofactors give zero on the first eight columns and one half on the ninth. Replacing the last speed by one makes the last and sixth columns identical.

In the complex calculation substitute \(d=z^2\), \(a=(z+z^{-1})/2\), \(b=(z-z^{-1})/(2\mathrm i)\) in the differentiated frame. Symbolic cancellation leaves powers from \(-2\) to \(4\) with top coefficient one. The seven weights annihilate each lower power and extract the top one. They sum to zero. A repeated node breaks interpolation. Either omitting the shift by \(z^2\) or replacing the square by a Hermitian norm gives zero in the stationary frame instead of one. Rational test inputs check polynomial identities only. Derivations vanish on rationals.

The bin errors are strictly bounded even at a negative integer or a bin boundary. The sums are below \(7/16\) or \(9/20\), each less than the distance of a half-integer from the integers. For each size, a rational control table with row sums zero and diagonal sum one half is monochromatic with half the point count rounded down as the bin count. The finer bins distinguish all its rows. This tests the last arithmetic step only. Seven independent points suffice for the obstruction by restriction. Injectivity of all nine uses distinctness of all nine.

## Congruences and colorings

Principal congruences exist by intersection, with the total relation as an upper bound. Their thresholds are exactly the original relations. Admissible maps preserve the marked equivalence closure because they compose and carry paths to paths. An elementary translation fixes the other entries, so each replacement preserves the closure. Nullary operations require only reflexivity. Conversely all admissible maps can be indexed as unary operations because the carrier is finite. Separation gives order reflection. Taking the ordered pairs of any congruence as seeds is legitimate even for equality, since positive carrier size supplies a diagonal. Their color join recovers the congruence by connectivity.

The independent census works directly with families of partitions. The static axioms make the thresholds distinct equivalences closed under intersections, containing equality and the total relation. Conversely in such a family color a pair by the intersection of members containing it. This reproduces the thresholds, and the least member containing both legs of a triangle contains the endpoints. Hence the census covers all such families on each labeled carrier, up to relabeling lattice elements. It compares the actual congruences of the admissible maps to the threshold family and separately computes closure of marked seed images.

| Carrier size | Pass all clauses | Fail connectivity after passing the static clauses |
| ---: | ---: | ---: |
| 1 | 1 | 0 |
| 2 | 1 | 0 |
| 3 | 8 | 0 |
| 4 | 303 | 1,789 |

Reversing a seed or adding a loop changes neither its join nor the generated equivalence. The empty edge mask is realized by a diagonal seed. All directed nonempty seed sets are also replayed through size three. Direct checks of quotient operations against elementary translations cover every single nullary, unary and binary operation on up to three points and every ternary operation on up to two points. The 19,683 binary tables on three points yield eight distinct congruence families. A separate check of all 256 unary operations on four points yields 137 families. Both diamonds pass. Two disjoint atom pairs on four points leave a disconnected join. Restricting placements to constants and identity misses the third point in the two-level example. These controls isolate failures of particular constructions.

## T1-T4 review

All twelve entries in `RECURSIVE_WHY_PEEL_COMPARATOR_WAVE2.md` were checked against the proofs and controls.

| Test | Entropy | Circle | Congruences |
| --- | --- | --- | --- |
| T1 · Scope and existence | Bounded densities on a cell | Countable avoidance and the rational inverse | Singleton and two nontrivial diamonds |
| T2 · Reduction | Residual keeps the same reference cell | Differentiate the frame before collecting powers | Compose admissible maps before replacing coordinates |
| T3 · Falsification | Hidden descendant with the original split, corrected by the final split | Hermitian square loses the leading term | Disjoint atom pairs separate levels but fail connectivity |
| T4 · Closure | Fuel limit and terminal fibers | One fixed color count for every dimension | Same carrier with a finite unary signature |

**NO_FORCED_LINK** applies to the separate experiment and disclosure problem, measurable colorings, minimality of seven points, representation of every finite lattice, and formal compilation. No conclusion on those questions follows from these tests.

## Reproducibility

Run each file with `PYTHONDONTWRITEBYTECODE=1` under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. In each row the three stdout byte streams matched by direct comparison. Each run returned zero with 0 B stderr and `PYCACHE=0`. A syntax-tree check found no bare assertions, floating-point literals or nonstandard imports. Both verifiers run standalone. When `refs/ComparatorChallenges/` is absent the upstream source line-pin checks skip gracefully; all mathematical proof and certificate checks run unchanged.

| Verifier | Stdout bytes | SHA-256 of stdout |
| --- | ---: | --- |
| `verify_comparator_wave2.py` | 509 | `14d5d0bb030a700bec0addaa4ccf1e9dcf175855a4379c3ce4d98ad0b1778d00` |
| `verify_comparator_wave2_independent.py` | 394 | `636c40051860cac60daffd1d9f11c72117d4bc088912e4222f08b69f484a4795` |

The release integrity check is `sha256sum -c SHA256SUMS.txt` in the directory containing the two programs. It covers the frozen artifacts separately from the runtime source checks.
