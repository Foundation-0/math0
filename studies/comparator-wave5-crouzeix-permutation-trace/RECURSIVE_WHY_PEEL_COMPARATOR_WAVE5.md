# Recursive why-peel and false-bedrock sieve

Use the exact quotations and proof sections of `COMPARATOR_WAVE5_FULL_SOLVES.md` with the line ranges below. Each chain starts with a tempting stopping point and asks what actually licenses it. The final test states the limit of the result.

|Test|Question|Required evidence|
|---|---|---|
|T1 · Statement|What does the declaration quantify over, and is the situation realizable?|Check source and definitions, type classes, exceptional dimensions and examples.|
|T2 · Derivation|Why does each decisive implication hold?|Reduce it to an explicit identity, construction or proved limit argument.|
|T3 · Falsification|Which nearby plausible shortcut fails?|Give a witness or a matched perturbation. Mark checks that are purely mathematical.|
|T4 · Scope and reproduction|How far does the evidence reach?|Separate the proof from each finite test and check the same statement independently.|

## HilbertCrouzeix.lean:115–118, 120–129, 131–134, 136–137

**T1.** The ambient space may be zero in the geometry goal. Completeness is omitted for compression, whose input is algebraic. Only the denominator goal demands nontriviality. Zero and one-dimensional complex spaces and a finite truncated shift realize the regimes. The empty coefficient index makes the entry assertion automatic, while compression still requires a subspace.

**T2.** Why is a two-dimensional calculation enough? Two unit witnesses span at most two dimensions and only their inner products against their images are used. Why does the sphere fill its image? The affine map has a real kernel direction, so every point of the ball has a lift to the sphere. Why does a lower bound yield a unit? Completeness closes the range, then a minimizing sequence yields an orthogonal residual, ruled out by the quadratic-form estimate. Mere injectivity would leave surjectivity open. Why do compressed powers agree? The orbit includes its endpoint for each tensor coordinate, so every required projection fixes the next vector. Why are rational entries safe? Factor each nonvanishing denominator over ℂ and use the resolvent for each root. The empty-space conclusion uses density of the singleton in its completion, without assumptions on the contour.

**T3.** Reversing conjugation changes the affine calculation on the sampled points. Removing the last layer of the shift loses the whole final tensor, and one extra power in the five-dimensional test exits the chosen subspace. On the unilateral shift the norm lower bound alone does not imply surjectivity, since the range misses the first basis vector. The positive diagonal with entries \(1/(j+1)\) has no zero numerical value, yet its inverse fails every proposed bound by testing a basis vector. This last infinite argument is mathematical, with the script checking finite prefixes.

**T4.** The verifier compares explicit powers before and after compression, detects the lost endpoint and tests resolvents on both sides. The independent check uses a separate compression construction. The dimension bound is sharp for the stated single tensor. `NO_FORCED_LINK` The polynomial transfer still requires a finite bound as an input. The four goals neither assume nor establish a sharp complete inequality.

## PartialPermutation.lean:93–111

**T1.** The group is the full finite symmetric group. The subgroups fix complements pointwise, and the cap sums over \(gH_i\). A positive number of nonempty blocks makes \(X\) nonempty. A unitary irreducible has positive dimension. Uniform probability realizes the cap at \(B=1\), and the zero function allows \(B=0\). The real supremum over all positive orders needs boundedness.

**T2.** Why count simple types once? Projections in an irreducible splitting intertwine, identifying the source components. The left regular coefficient map includes every type. Why does the list end at the partitions? Column antisymmetrizers give irreducibility, row capacities separate types, and orthogonal characters fit in the class functions. Why does the degree sum stay bounded? Standard fillings have different leading tabloids. Ordering cells by antidiagonal yields a factorial product and \(r^2\ge2^k\). Stripping the longest side costs at most \(2p(k)\) choices. A geometric product then bounds the sum uniformly for each \(u>0\). Why can projections overlap? Each joint component has a small factor by the product dimension. Summing squared column norms over a cover can only increase the sum. Why just one power of \(B\)? Idempotence and self-adjointness turn the squared norm into \(\langle f,Qf\rangle\), so the cap controls one factor and mass controls the other.

**T3.** Substituting maximum layer size for maximum layer index already fails for the single row of size two. At \(u=0\) the partition counts grow without bound, since even two-row shapes grow in number. Dropping the mass bound fails on a singleton as shown in the proof. A translated sparse measure on \(S_8\) distinguishes left and right coset maxima and distinguishes the two Fourier projection sides. The standard \(S_3\) rank-one example has distinct initial and final lines. Treating general transforms as normal would discard it.

**T4.** The primary verifier counts standard fillings by deleting corners, checks the regular dimension sum and tests the antidiagonal bound through order 19. Its \(S_8\) cutoff retains degrees \(1,1,2\) for each \(S_4\), computed by the matching action. The independent oracle uses its own dimension and projection checks. `NO_FORCED_LINK` The finite cutoff cannot certify a supremum over all orders. The partition proof supplies that step. Local equality does not imply global sharpness of the relaxed bound.

## TraceIdealTransportSupport.lean:61–95, 134–165, 193–195, 225–231

**T1.** The 17 obligations concern arbitrary nonunital C*-algebras, with extended nonnegative traces. In \(\mathbb C^3\) coefficients \((0,1,\infty)\) distinguish the zero and finite ideals. The identity equivalence satisfies every structure field including both convergence requirements. The zero algebra is covered separately.

**T2.** Why does ideal membership act additively on positive inputs? The sandwich estimate for \(u=1-c/R\) approximates any \(y\) with \(y^*y\le c\in I\) by \(y(1-u^m)\in I\). Why is the estimate available without a unit? Left multiplication embeds the algebra isometrically, the enlarged cone is proper by sandwiches, and the norm-convergent square-root series proves the order facts used in the geometric sum. Why is the zero square set already closed? The zero-level preimage of a lower semicontinuous nonnegative function is closed. Why can the finite and zero ideals be transported independently? The equations \(\tau+\omega_I=\tau\) and \(\tau+\omega_I=\omega_I\) detect opposite inclusions. Transfer both by the additive bijection, then use all target ideals by surjectivity. The filter and scaling fields are stronger than needed.

**T3.** Reversing the first inclusion fails with \(I=0\) and the identically zero trace on \(\mathbb C\). Swapping the two absorption equations fails for the ordinary trace there with \(I=\mathbb C\). On \(c_0\), finite sequences approximate \(x_j=j^{-1/2}\) in supremum norm, but the sum of its squares diverges by grouping dyadic blocks. Thus closing the finite square set can introduce infinite values. For the geometric estimate, \(c=1/2,\ R=1,\ m=1,\ y^*y=2\) violates the bound after dropping domination. For matrices, \(XX^*\) and \(X^*X\) can differ while having equal squared Hilbert–Schmidt norms. A separate projection changes the norm when factors are reversed.

**T4.** Finite tests use all eight coordinate ideals, mixed trace coefficients, permutations and explicit sandwich remainders. The independent checker tests the same absorption directions independently. `NO_FORCED_LINK` Neither finite examples nor finite power-series coefficients establish closure or convergence. The analytic proof uses a summable coefficient sequence and the limit \(R/(2m+1)\to0\).

## HadamardCubeFiber.lean:28–33

**T1.** The two inputs are column Gram identities for square matrices. The source does not require both cube fibers occupied. The six explicit exponent strings realize full and empty selected fibers.

**T2.** Why do the identities apply to rows? The scaled adjoint is a left inverse of a square matrix. Why does one fiber vanish? The two row moments and \(z^2=z^3\bar z\) give the filtered sum multiplied by \(a-b\). The field permits cancellation.

**T3.** The ordinary order-six Fourier matrix loses the second Gram condition and gives selected sum three. One sign flip of the cubic example loses the first and gives selected sum minus one. Equal row indices in the cubic example would give sum six at \(a=1,b=-1\).

**T4.** Both oracles use exact arithmetic. The primary checker enumerates all \(6^6\) lists of sixth roots and evaluates both moments, detecting 900 lists with both zero. `NO_FORCED_LINK` The list calculation does not extend a two-fiber list to a full matrix. The proof handles arbitrary complex entries satisfying the hypotheses.

## DirectCrouzeix.lean:37–38

**T1.** The premise is a universal bound with a real constant. The test dimensions are positive and the explicit matrix and coefficients are admissible. We prove an implication. Existence of a universal constant is outside this proof.

**T2.** Why two? The maximum for the linear scalar polynomial is one by the two-coordinate inequality with equality at equal coordinates. The Kronecker evaluation attains norm two on a basis vector. A single specialization of the premise gives the result.

**T3.** The diagonal normal comparison gives ratio one. The nilpotent has only zero eigenvalues while the exact norm is two. Replacing the norm by spectral radius loses the obstruction.

**T4.** The Gram diagonal and attaining vectors are checked independently. `NO_FORCED_LINK` Sharpness from below leaves `DirectCrouzeix.lean:34–35` outside the result. No universal upper bound is certified.

## Reproduction

The primary script pins five source hashes, matches six literal blocks, and compares declaration names with the source metadata. The two scripts are separate implementations. For each, compare stdout across `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error` with the script path appended. Require successful exits, empty stderr and no bytecode artifacts. Output is compared within each implementation. The receipt records the results. The mathematical derivations and `uncompiled_source` blueprints remain distinct from those tests.

